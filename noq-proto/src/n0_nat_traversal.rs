//! n0's (<https://n0.computer>) NAT Traversal protocol implementation.

use alloc::{sync::Arc, vec::Vec};
use core::{
    fmt::Display,
    net::{IpAddr, SocketAddr},
    time::Duration,
};

use tracing::{debug, trace};

use crate::{
    FourTuple, FxHashMap, FxHashSet, Instant, Side, VarInt,
    connection::spaces::PendingReachOutFrames,
    frame::{AddAddress, ReachOut, RemoveAddress},
    hash_map::Entry,
};

/// Maximum number of times we send a NAT probe to the same remote address in a round.
///
/// This is a trade-off between several factors:
/// - Probe packets could be lost. This allows recovery.
/// - We may need two probes to reach the NAT firewall to get through.
/// - We may be sending probes to innocent bystanders on the internet.
/// - A round never "finishes": probing of remotes only stops when:
///   1. A new round is started.
///   2. A probe was successful.
///   3. This number of attempts is exhausted.
///
/// See [`State::retry_delay`] for the capped exponential backoff used. With this we send
/// probes for up to 4s by default.
pub(crate) const MAX_NAT_PROBE_ATTEMPTS: u8 = 9;

/// Screens the addresses NAT traversal may probe: it returns `true` to allow one.
///
/// It sees each address in canonical form (an IPv4-mapped IPv6 address as IPv4). On the
/// client it screens the addresses the server advertises in ADD_ADDRESS frames; on the
/// server, the addresses the client names in REACH_OUT frames. A refused address is never
/// stored or probed. See [`crate::TransportConfig::nat_traversal_address_filter`].
pub type AddressFilter = Arc<dyn Fn(SocketAddr) -> bool + Send + Sync>;

/// How many NAT traversal rounds a client may start at once before the interval applies.
const ROUND_BURST: u32 = 2;

/// How many rounds a server takes at once: one more than a client starts, so a client
/// pacing itself by the same interval keeps its round when one of its REACH_OUT frames is
/// retransmitted or arrives late, while the long-run bound stays one round per interval.
const SERVER_ROUND_BURST: u32 = ROUND_BURST + 1;

/// The local limits on NAT traversal, from [`crate::TransportConfig`].
#[derive(Clone, Default)]
pub(crate) struct Limits {
    /// Screens the addresses to probe; `None` allows all.
    pub(crate) filter: Option<AddressFilter>,
    /// The least time between rounds, after a burst of [`ROUND_BURST`] (a client) or
    /// [`SERVER_ROUND_BURST`] (a server); `None` for no limit.
    pub(crate) round_interval: Option<Duration>,
}

impl Limits {
    fn allows(&self, address: CanonicalIpPort) -> bool {
        self.filter
            .as_ref()
            .is_none_or(|filter| filter(address.as_canonical_addr()))
    }
}

impl core::fmt::Debug for Limits {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Limits")
            .field("filter", &self.filter.is_some())
            .field("round_interval", &self.round_interval)
            .finish()
    }
}

/// Paces the start of rounds: a burst at once, then one per interval.
///
/// A generic cell rate algorithm: `next` is when the bucket would be empty again.
#[derive(Debug, Default)]
struct RoundPacer {
    next: Option<Instant>,
}

impl RoundPacer {
    /// Whether a round may start at `now`; if so, counts it.
    ///
    /// An interval so long that the arithmetic overflows refuses the round.
    fn admit(&mut self, interval: Option<Duration>, burst: u32, now: Instant) -> bool {
        let Some(interval) = interval else {
            return true;
        };
        let next = self.next.map_or(now, |next| next.max(now));
        let latest = interval
            .checked_mul(burst.saturating_sub(1))
            .and_then(|tolerance| now.checked_add(tolerance));
        let after = next.checked_add(interval);
        match (latest, after) {
            (Some(latest), Some(after)) if next <= latest => {
                self.next = Some(after);
                true
            }
            _ => false,
        }
    }
}

/// An IP & port.
///
/// Invariant: This value should always be in the ip family that the local
/// socket operates in.
/// E.g. if the local socket is ipv4, then all `IpPort`s should only have
/// IPv4 addresses, and if the socket supports ipv6, then all `IpPort`s
/// should be IPv6 addresses or IPv6-mapped IPv4 addresses.
///
/// See also [`map_to_local_socket_family`], which powers this conversion.
type IpPort = (IpAddr, u16);

/// An IP & port in canonical form.
///
/// Avoids using ipv6-mapped ipv4 addresses.
/// This is the primary type used to send ip addresses around remotely
/// and the primary type used to canonicalize received addresses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct CanonicalIpPort {
    canonical_ip: IpAddr,
    port: u16,
}

impl CanonicalIpPort {
    pub(crate) fn ip(&self) -> IpAddr {
        self.canonical_ip
    }

    pub(crate) fn port(&self) -> u16 {
        self.port
    }

    /// Converts this into a local-socket-family-mapped IP & port.
    ///
    /// Instead of using ipv4 and ipv6 addresses, this tries to match `ipv6`, which
    /// should indicate whether the local socket supports ipv6 or not.
    ///
    /// If ipv6 is supported, all ipv4 addresses are mapped using ipv6-mapped ipv4
    /// addresses.
    /// If ipv6 is not supported, then this returns `None` for ipv6 addresses.
    ///
    /// See also [`map_to_local_socket_family`].
    pub(crate) fn as_local_socket_family(&self, ipv6: bool) -> Option<IpPort> {
        Some((
            map_to_local_socket_family(self.canonical_ip, ipv6)?,
            self.port,
        ))
    }

    /// Returns this address as-is with the canonical IP used in a `SocketAddr`.
    pub(crate) fn as_canonical_addr(&self) -> SocketAddr {
        SocketAddr::new(self.canonical_ip, self.port)
    }
}

impl Display for CanonicalIpPort {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.as_canonical_addr().fmt(f)
    }
}

impl From<SocketAddr> for CanonicalIpPort {
    fn from(addr: SocketAddr) -> Self {
        Self {
            canonical_ip: addr.ip().to_canonical(),
            port: addr.port(),
        }
    }
}

impl From<IpPort> for CanonicalIpPort {
    fn from((ip, port): IpPort) -> Self {
        Self {
            canonical_ip: ip.to_canonical(),
            port,
        }
    }
}

/// Errors that the nat traversal state might encounter.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// An endpoint (local or remote) tried to add too many addresses to their advertised set
    #[error("Tried to add too many addresses to their advertised set")]
    TooManyAddresses,
    /// The operation is not allowed for this endpoint's connection side
    #[error("Not allowed for this endpoint's connection side")]
    WrongConnectionSide,
    /// The extension was not negotiated
    #[error("n0's nat traversal was not negotiated")]
    ExtensionNotNegotiated,
    /// Not enough addresses to complete the operation
    #[error("Not enough addresses")]
    NotEnoughAddresses,
    /// Nat traversal attempt failed due to a multipath error
    #[error("Failed to establish paths {0}")]
    Multipath(super::PathError),
    /// Attempted to initiate NAT traversal on a closed, or closing connection.
    #[error("The connection is already closed")]
    Closed,
    /// A new round would start sooner than the configured round interval allows.
    #[error("A NAT traversal round started too recently")]
    TooSoon,
}

/// Event emitted when the client receives ADD_ADDRESS or REMOVE_ADDRESS frames.
#[derive(Debug, Clone)]
pub enum Event {
    /// An ADD_ADDRESS frame was received.
    AddressAdded(SocketAddr),
    /// A REMOVE_ADDRESS frame was received.
    AddressRemoved(SocketAddr),
}

/// State kept for n0's nat traversal
#[derive(Debug, Default)]
pub(crate) enum State {
    #[default]
    NotNegotiated,
    ClientSide(ClientState),
    ServerSide(ServerState),
}

impl State {
    pub(crate) fn new(
        max_remote_addresses: u8,
        max_local_addresses: u8,
        side: Side,
        limits: Limits,
    ) -> Self {
        match side {
            Side::Client => Self::ClientSide(ClientState::new(
                max_remote_addresses.into(),
                max_local_addresses.into(),
                limits,
            )),
            Side::Server => Self::ServerSide(ServerState::new(
                max_remote_addresses.into(),
                max_local_addresses.into(),
                limits,
            )),
        }
    }

    pub(crate) fn is_negotiated(&self) -> bool {
        match self {
            Self::NotNegotiated => false,
            Self::ClientSide(_) | Self::ServerSide(_) => true,
        }
    }

    pub(crate) fn client_side(&self) -> Result<&ClientState, Error> {
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(client_side) => Ok(client_side),
            Self::ServerSide(_) => Err(Error::WrongConnectionSide),
        }
    }

    pub(crate) fn client_side_mut(&mut self) -> Result<&mut ClientState, Error> {
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(client_side) => Ok(client_side),
            Self::ServerSide(_) => Err(Error::WrongConnectionSide),
        }
    }

    pub(crate) fn server_side_mut(&mut self) -> Result<&mut ServerState, Error> {
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(_) => Err(Error::WrongConnectionSide),
            Self::ServerSide(server_side) => Ok(server_side),
        }
    }

    /// Adds a local address to use for nat traversal.
    ///
    /// When this endpoint is the server within the connection, these addresses will be sent to the
    /// client in add address frames. For clients, these addresses will be sent in reach out frames
    /// when nat traversal attempts are initiated.
    ///
    /// If a frame should be sent, it is returned.
    pub(crate) fn add_local_address(
        &mut self,
        address: SocketAddr,
    ) -> Result<Option<AddAddress>, Error> {
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(client_state) => {
                client_state.add_local_address(address)?;
                Ok(None)
            }
            Self::ServerSide(server_state) => server_state.add_local_address(address),
        }
    }

    /// Removes a local address from the advertised set for nat traversal.
    ///
    /// When this endpoint is the server, removed addresses must be reported with remove address
    /// frames. Clients will simply stop reporting these addresses in reach out frames.
    ///
    /// If a frame should be sent, it is returned.
    pub(crate) fn remove_local_address(
        &mut self,
        address: SocketAddr,
    ) -> Result<Option<RemoveAddress>, Error> {
        let address = IpPort::from((address.ip(), address.port()));
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(client_state) => {
                client_state.remove_local_address(&address);
                Ok(None)
            }
            Self::ServerSide(server_state) => Ok(server_state.remove_local_address(&address)),
        }
    }

    pub(crate) fn get_local_nat_traversal_addresses(&self) -> Result<Vec<SocketAddr>, Error> {
        match self {
            Self::NotNegotiated => Err(Error::ExtensionNotNegotiated),
            Self::ClientSide(client_state) => Ok(client_state
                .local_addresses
                .iter()
                .map(CanonicalIpPort::as_canonical_addr)
                .collect()),
            Self::ServerSide(server_state) => Ok(server_state
                .local_addresses
                .keys()
                .map(CanonicalIpPort::as_canonical_addr)
                .collect()),
        }
    }

    /// Returns the next ready probe's address.
    ///
    /// If this is actually sent you must call [`Self::mark_probe_sent`].
    pub(crate) fn next_probe_addr(&self) -> Option<IpPort> {
        match self {
            Self::NotNegotiated => None,
            Self::ClientSide(state) => state.next_probe_addr(),
            Self::ServerSide(state) => state.next_probe_addr(),
        }
    }

    /// Marks a probe as sent to the address with the challenge.
    pub(crate) fn mark_probe_sent(&mut self, remote: IpPort, challenge: u64) {
        match self {
            Self::NotNegotiated => (),
            Self::ClientSide(state) => state.mark_probe_sent(remote, challenge),
            Self::ServerSide(state) => state.mark_probe_sent(remote, challenge),
        }
    }

    /// Re-queues probes that have not yet succeeded or reached 0 remaining retries.
    ///
    /// After calling [`Self::retry_delay`] must be checked.
    pub(crate) fn queue_retries(&mut self, ipv6: bool) {
        match self {
            Self::NotNegotiated => (),
            Self::ClientSide(state) => state.queue_retries(ipv6),
            Self::ServerSide(state) => state.queue_retries(),
        };
    }

    /// Marks a remote as successful if the response matches a sent probe.
    ///
    /// Returns true if it was a response to one of the NAT traversal probes and a path
    /// needs to be opened. Note that the NAT probes are not padded to 1200 bytes so only
    /// the address is validated, but not the entire path.
    pub(crate) fn handle_path_response(&mut self, src: FourTuple, challenge: u64) -> bool {
        match self {
            Self::NotNegotiated => false,
            Self::ClientSide(state) => state.handle_path_response(src, challenge),
            Self::ServerSide(state) => state.handle_path_response(src, challenge),
        }
    }

    /// Returns the delay to arm the `NatTraversalProbeRetry` timer.
    ///
    /// `initial_rtt` must be [`TransportConfig::initial_rtt`] so retries are scaled to this
    /// value.
    ///
    /// [`TransportConfig::initial_rtt`]: crate::TransportConfig::initial_rtt
    pub(crate) fn retry_delay(&self, initial_rtt: Duration) -> Option<Duration> {
        match self {
            Self::NotNegotiated => return None,
            Self::ClientSide(state) => {
                if !state
                    .remote_addresses
                    .values()
                    .any(|(_, probes)| probes.remaining() > 0)
                {
                    return None;
                }
            }
            Self::ServerSide(state) => {
                if !state.remotes.values().any(|probes| probes.remaining() > 0) {
                    return None;
                }
            }
        }

        let attempt = match self {
            Self::NotNegotiated => return None,
            Self::ClientSide(state) => state.attempt,
            Self::ServerSide(state) => state.attempt,
        };

        // Retries follow at an exponential backoff, capped at max 2s interval. The base
        // delay is initial_rtt/10, which for the default value means 33.3ms. Just under
        // 10_000 km at the speed of light.
        const MAX_BACKOFF_EXPONENT: u8 = 8;
        const MAX_INTERVAL: Duration = Duration::from_secs(2);
        let base = initial_rtt / 10;
        let attempt = attempt.min(MAX_BACKOFF_EXPONENT) as u32;
        let interval = match attempt {
            0 => base * 2u32.pow(attempt),
            _ => base * 2u32.pow(attempt) - base * 2u32.pow(attempt - 1),
        };
        Some(interval.min(MAX_INTERVAL))
    }
}

#[derive(Debug)]
pub(crate) struct ClientState {
    /// Max number of remote addresses we allow
    ///
    /// This is set by the local endpoint.
    max_remote_addresses: usize,
    /// Max number of local addresses allowed
    ///
    /// This is set by the remote endpoint.
    max_local_addresses: usize,
    /// Candidate addresses the remote endpoint advertises.
    ///
    /// These are addresses on which the server is potentially reachable, to use for NAT
    /// traversal attempts.
    ///
    /// They are indexed by their ADD_ADDRESS sequence id and stored in **canonical
    /// form**. Not in the socket-native form as usual. This because we need to store them
    /// so we have the correct sequence IDs.
    remote_addresses: FxHashMap<VarInt, (CanonicalIpPort, ProbeState)>,
    /// Candidate addresses for the local endpoint.
    ///
    /// These are addresses on which we are potentially reachable, to use for NAT traversal
    /// attempts.
    ///
    /// They are stored in **canonical form**, not in socket-native form as usual. We may
    /// nave a reflexive address that is IPv6 even if our local socket can only handle IPv4.
    local_addresses: FxHashSet<CanonicalIpPort>,
    /// Current nat traversal round.
    round: VarInt,
    /// The probing attempt in the round.
    ///
    /// Probes are sent to all remotes at the same time in a round, at intervals from
    /// [`State::retry_delay`]. This is the number of times probes have been sent.
    attempt: u8,
    /// The data of PATH_CHALLENGE frames sent in probes.
    ///
    /// These are cleared when a new round starts, so any late-arriving PATH_RESPONSEs will
    /// have no effect.
    ///
    /// They are stored in the usual socket-native form.
    sent_challenges: FxHashMap<u64, IpPort>,
    /// Queued probes to be sent in the next [`poll_transmit`] call.
    ///
    /// [`poll_transmit`]: crate::connection::Connection::poll_transmit
    ///
    /// They are stored in the usual socket-native form. Probes to address families not
    /// addressable by the family are never inserted.
    pending_probes: FxHashSet<IpPort>,
    /// Network paths that were successfully probed but not yet opened.
    ///
    /// When we do not have enough CIDs or free path IDs we might not have been able to open
    /// a new path. This allows us to try re-open the path when we get new CIDs or a new
    /// MAX_PATH_ID.
    // TODO(flub): perhaps there should be a time-limit on these?
    paths_to_be_opened: Vec<FourTuple>,
    /// The local screen of remote addresses and the round interval.
    limits: Limits,
    /// Paces the rounds this client starts.
    pacer: RoundPacer,
}

impl ClientState {
    fn new(max_remote_addresses: usize, max_local_addresses: usize, limits: Limits) -> Self {
        Self {
            max_remote_addresses,
            max_local_addresses,
            remote_addresses: Default::default(),
            local_addresses: Default::default(),
            round: Default::default(),
            attempt: 0,
            sent_challenges: Default::default(),
            pending_probes: Default::default(),
            paths_to_be_opened: Default::default(),
            limits,
            pacer: Default::default(),
        }
    }

    fn add_local_address(&mut self, address: SocketAddr) -> Result<(), Error> {
        let address = CanonicalIpPort::from(address);
        if self.local_addresses.len() < self.max_local_addresses {
            self.local_addresses.insert(address);
            Ok(())
        } else if self.local_addresses.contains(&address) {
            // at capacity, but the address is known, no issues here
            Ok(())
        } else {
            // at capacity and the address is new
            Err(Error::TooManyAddresses)
        }
    }

    fn remove_local_address(&mut self, address: &IpPort) {
        let address = CanonicalIpPort::from(*address);
        self.local_addresses.remove(&address);
    }

    /// Initiates a new nat traversal round.
    ///
    /// A nat traversal round involves advertising the client's local addresses in
    /// `REACH_OUT` frames, and initiating probing of the known remote addresses. When a new
    /// round is initiated, the previous one is cancelled.
    ///
    /// `ipv6` indicates if the connection runs on a socket that supports IPv6. If so, then
    /// all addresses returned [`PendingReachOutFrames`] will be IPv6 addresses (and
    /// IPv4-mapped IPv6 addresses if necessary). Otherwise they're all IPv4 addresses.  See
    /// also [`map_to_local_socket_family`].
    ///
    /// # Returns
    ///
    /// The REACH_OUT frames that need to be sent to the peer and the probed addresses. The
    /// probed addresses are only informational, the pending probes are stored in
    /// [`Self::pending_probes`].
    ///
    /// If the probed addresses are non-empty the `NatTraversalProbeRetry` timer needs to be
    /// set.
    pub(crate) fn initiate_nat_traversal_round(
        &mut self,
        ipv6: bool,
        now: Instant,
    ) -> Result<(PendingReachOutFrames, Vec<SocketAddr>), Error> {
        if self.local_addresses.is_empty() {
            return Err(Error::NotEnoughAddresses);
        }
        if !self.pacer.admit(self.limits.round_interval, ROUND_BURST, now) {
            return Err(Error::TooSoon);
        }

        self.round = self.round.saturating_add(1u8);
        self.attempt = 0;
        self.sent_challenges.clear();
        self.pending_probes.clear();

        // Enqueue the NAT probes to known remote addresses.
        self.remote_addresses
            .values_mut()
            .for_each(|(ip_port, state)| {
                if let Some(ip_port) = ip_port.as_local_socket_family(ipv6) {
                    self.pending_probes.insert(ip_port);
                    *state = ProbeState::Active(MAX_NAT_PROBE_ATTEMPTS - 1);
                } else {
                    trace!(%ip_port, "not using IPv6 NAT candidate for IPv4 socket");
                    *state = ProbeState::Active(0);
                }
            });
        let probed_addrs: Vec<SocketAddr> = self
            .pending_probes
            .iter()
            .copied()
            .map(Into::into)
            .collect();

        // Build the REACH_OUT frames.
        let reach_out_frames: PendingReachOutFrames = self
            .local_addresses
            .iter()
            .map(|ip_port| ReachOut {
                round: self.round,
                ip: ip_port.ip(),
                port: ip_port.port(),
            })
            .collect();

        trace!(
            round = %self.round,
            reach_out = %reach_out_frames.len(),
            to_probe = %self.pending_probes.len(),
            "initiating NAT traversal round",
        );
        Ok((reach_out_frames, probed_addrs))
    }

    /// Re-queues probes that have not yet succeeded or reached 0 remaining retries.
    ///
    /// Returns whether any probes are now queued to send. In this case the
    /// `NatTraversalProbeRetry` timer needs to be reset.
    ///
    /// `ipv6` as for [`Self::initiate_nat_traversal_round`].
    pub(crate) fn queue_retries(&mut self, ipv6: bool) {
        self.attempt += 1;
        self.remote_addresses
            .values_mut()
            .for_each(|(ip_port, state)| match state {
                ProbeState::Active(remaining) if *remaining > 0 => {
                    *remaining -= 1;
                    if let Some(ip_port) = ip_port.as_local_socket_family(ipv6) {
                        self.pending_probes.insert(ip_port);
                    } else {
                        trace!(%ip_port, "skipping IPv6 NAT candidate for IPv4 socket");
                        *remaining = 0;
                    }
                }
                ProbeState::Active(_) | ProbeState::Succeeded => {}
            });
    }

    /// Returns the next ready probe's address.
    ///
    /// If this is actually sent you must call [`Self::mark_probe_sent`].
    fn next_probe_addr(&self) -> Option<IpPort> {
        self.pending_probes.iter().next().copied()
    }

    /// Marks a probe as sent to the address with the challenge.
    fn mark_probe_sent(&mut self, remote: IpPort, challenge: u64) {
        self.pending_probes.remove(&remote);
        self.sent_challenges.insert(challenge, remote);
    }

    /// Adds an address to the remote set.
    ///
    /// On success returns the address if it was new to the set. It will error when the set
    /// has no capacity for the address.
    ///
    /// If this is called while a round is in progress this will effectively add the address
    /// to the current round. There is no guarantee however that the current round is still
    /// in progress however, if the last [`Self::queue_retries`] call returned `false` the
    /// round has stopped.
    // TODO(flub): probably should add an event to signal that the round is finished, so
    //    that the application knows to start a new round.
    pub(crate) fn add_remote_address(
        &mut self,
        add_addr: AddAddress,
    ) -> Result<Option<SocketAddr>, Error> {
        let AddAddress { seq_no, ip, port } = add_addr;
        let address = CanonicalIpPort::from((ip, port));
        if !self.limits.allows(address) {
            // A refused address replaces any held under its id: it is never probed.
            trace!(%address, "NAT candidate refused by the address filter");
            self.remote_addresses.remove(&seq_no);
            return Ok(None);
        }
        // With a round interval, an address joins the next round, not the current one, so
        // a server cannot re-arm probes at the rate of its own frames.
        let attempts = match self.limits.round_interval {
            Some(_) => 0,
            None => MAX_NAT_PROBE_ATTEMPTS,
        };
        let allow_new = self.remote_addresses.len() < self.max_remote_addresses;
        match self.remote_addresses.entry(seq_no) {
            Entry::Occupied(mut occupied_entry) => {
                let is_update = occupied_entry.get().0 != address;
                if is_update {
                    occupied_entry.insert((address, ProbeState::Active(attempts)));
                }
                // The value might be different. This should not happen, but we assume that the new
                // address is more recent than the previous, and thus worth updating
                Ok(is_update.then_some(address.as_canonical_addr()))
            }
            Entry::Vacant(vacant_entry) if allow_new => {
                vacant_entry.insert((address, ProbeState::Active(attempts)));
                Ok(Some(address.as_canonical_addr()))
            }
            _ => Err(Error::TooManyAddresses),
        }
    }

    /// Removes an address from the remote set.
    ///
    /// Returns whether the address was present.
    pub(crate) fn remove_remote_address(
        &mut self,
        remove_addr: RemoveAddress,
    ) -> Option<SocketAddr> {
        self.remote_addresses
            .remove(&remove_addr.seq_no)
            .map(|(address, _)| address.as_canonical_addr())
    }

    /// Checks that a received remote address is valid.
    ///
    /// An address is valid as long as it does not change the value of a known address id.
    pub(crate) fn check_remote_address(&self, add_addr: &AddAddress) -> bool {
        match self.remote_addresses.get(&add_addr.seq_no) {
            None => true,
            Some((existing, _)) => *existing == CanonicalIpPort::from(add_addr.ip_port()),
        }
    }

    pub(crate) fn get_remote_nat_traversal_addresses(&self) -> Vec<SocketAddr> {
        self.remote_addresses
            .values()
            .map(|(address, _)| (*address).as_canonical_addr())
            .collect()
    }

    /// Marks a remote as successful if the response matches a sent probe.
    ///
    /// Returns `true` if it was a response to one of the NAT traversal probes. In that case
    /// [`Self::pop_pending_path_open`] should be called to open the next path.
    fn handle_path_response(&mut self, network_path: FourTuple, challenge: u64) -> bool {
        if let Entry::Occupied(entry) = self.sent_challenges.entry(challenge) {
            let remote = (network_path.remote().ip(), network_path.remote().port());
            if *entry.get() == remote {
                entry.remove();
                trace!(
                    ?network_path,
                    challenge = %display(format_args!("0x{challenge:x}")),
                    "Received valid NAT traversal probe response",
                );
                self.paths_to_be_opened.push(network_path);

                // TODO: linear search is sad.
                let remote = CanonicalIpPort::from(remote);
                if let Some(seq) = self
                    .remote_addresses
                    .iter()
                    .filter_map(
                        |(seq, (addr, _))| {
                            if *addr == remote { Some(*seq) } else { None }
                        },
                    )
                    .next()
                {
                    // Stop probing this remote address.
                    self.remote_addresses
                        .insert(seq, (remote, ProbeState::Succeeded));
                } else {
                    // Nothing to stop probing, the remote was only challenged because a
                    // PATH_RESPONSE was being sent to it. These are not retried locally
                    // since the peer is responsible for retrying the challenges until it
                    // receives a response, at which time the local challenge is delivered.
                    trace!("probe opened un-advertised address, peer likely behind DEDN");
                }
                return true;
            } else {
                debug!(
                    ?network_path.remote,
                    expected_remote = ?entry.get(),
                    challenge = %display(format_args!("0x{challenge:x}")),
                    "PATH_RESPONSE matched a NAT traversal probe but mismatching addr",
                )
            }
        }
        false
    }

    /// Returns a path that was NAT traversed and needs to be opened.
    pub(crate) fn pop_pending_path_open(&mut self) -> Option<FourTuple> {
        self.paths_to_be_opened.pop()
    }

    /// Put back a path that needs to be opened, e.g. for a temporary failure.
    pub(crate) fn push_pending_path_open(&mut self, network_path: FourTuple) {
        self.paths_to_be_opened.push(network_path)
    }
}

/// State of an off-path NAT traversal probe to a remote address.
#[derive(Debug)]
enum ProbeState {
    /// The remote still needs to be probed in this round.
    ///
    /// The remaining number of retries are stored in the `u8`.
    Active(u8),
    /// We received a probe response for this remote.
    Succeeded,
}

impl ProbeState {
    /// Returns the remaining number of probes to try for this remote.
    fn remaining(&self) -> u8 {
        match self {
            Self::Active(remaining) => *remaining,
            Self::Succeeded => 0,
        }
    }
}

#[derive(Debug)]
pub(crate) struct ServerState {
    /// Max number of remote addresses we allow.
    ///
    /// This is set by the local endpoint.
    max_remote_addresses: usize,
    /// Max number of local addresses allowed.
    ///
    /// This is set by the remote endpoint.
    max_local_addresses: usize,
    /// Candidate addresses the server reports as potentially reachable, to use for nat
    /// traversal attempts.
    ///
    /// They are stored in **canonical form**, not in socket-native form as usual. We may
    /// nave a reflexive address that is IPv6 even if our local socket can only handle IPv4.
    local_addresses: FxHashMap<CanonicalIpPort, VarInt>,
    /// The next id to use for local addresses sent to the client.
    next_local_addr_id: VarInt,
    /// Current nat traversal round
    ///
    /// Servers keep track of the client's most recent round and cancel probing related to previous
    /// rounds.
    round: VarInt,
    /// The probing attempt in the round.
    ///
    /// Probes are sent to all remotes at the same time in a round, at intervals from
    /// [`State::retry_delay`]. This is the number of times probes have been sent.
    attempt: u8,
    /// The remote addresses participating in this round.
    ///
    /// The set is cleared when a new round starts.
    ///
    /// These are stored in the usual local-socket native form.
    remotes: FxHashMap<IpPort, ProbeState>,
    /// The data of PATH_CHALLENGE frames sent in probes.
    ///
    /// These are cleared when a new round starts, so any late-arriving PATH_RESPONSEs will
    /// have no effect.
    sent_challenges: FxHashMap<u64, IpPort>,
    /// Queued probes to be sent in the next [`poll_transmit`] call.
    ///
    /// At the beginning of a round this is populated from REACH_OUT frames and at every
    /// retry this is populated from [`Self::remotes`].
    ///
    /// [`poll_transmit`]: crate::connection::Connection::poll_transmit
    pending_probes: FxHashSet<IpPort>,
    /// The local screen of REACH_OUT addresses and the round interval.
    limits: Limits,
    /// Paces the rounds the client may start here.
    pacer: RoundPacer,
}

impl ServerState {
    fn new(max_remote_addresses: usize, max_local_addresses: usize, limits: Limits) -> Self {
        Self {
            max_remote_addresses,
            max_local_addresses,
            local_addresses: Default::default(),
            next_local_addr_id: Default::default(),
            round: Default::default(),
            attempt: 0,
            remotes: Default::default(),
            sent_challenges: Default::default(),
            pending_probes: Default::default(),
            limits,
            pacer: Default::default(),
        }
    }

    fn add_local_address(&mut self, address: SocketAddr) -> Result<Option<AddAddress>, Error> {
        let address = CanonicalIpPort::from(address);
        let allow_new = self.local_addresses.len() < self.max_local_addresses;
        match self.local_addresses.entry(address) {
            Entry::Occupied(_) => Ok(None),
            Entry::Vacant(vacant_entry) if allow_new => {
                let id = self.next_local_addr_id;
                self.next_local_addr_id = self.next_local_addr_id.saturating_add(1u8);
                vacant_entry.insert(id);
                Ok(Some(AddAddress::new((address.ip(), address.port()), id)))
            }
            _ => Err(Error::TooManyAddresses),
        }
    }

    fn remove_local_address(&mut self, address: &IpPort) -> Option<RemoveAddress> {
        let address = CanonicalIpPort::from(*address);
        self.local_addresses
            .remove(&address)
            .map(RemoveAddress::new)
    }

    /// Returns the current NAT traversal round number.
    pub(crate) fn current_round(&self) -> VarInt {
        self.round
    }

    /// Handles a received REACH_OUT frame.
    ///
    /// This might ignore the reach out frame if it belongs to an older round or if the
    /// frame contains an IPv6 address while the local socket is IPv4-only.
    ///
    /// It also ignores round zero, an address the address filter refuses, and a frame that
    /// would start a new round sooner than the round interval allows. Round zero is never a
    /// round: a client's first round is 1, and the current round is zero only before any
    /// round started, so a frame for round zero would queue probes that no round admitted.
    ///
    /// If a new round was started, the `NatTraversalProbeRetry` timer needs to be reset.
    pub(crate) fn handle_reach_out(
        &mut self,
        reach_out: ReachOut,
        ipv6: bool,
        now: Instant,
    ) -> Result<(), Error> {
        let ReachOut { round, ip, port } = reach_out;

        if round == VarInt::from_u32(0) {
            trace!("ignoring REACH_OUT for round zero");
            return Ok(());
        }
        if round < self.round {
            trace!(current_round=%self.round, "ignoring REACH_OUT for previous round");
            return Ok(());
        }
        let address = CanonicalIpPort::from((ip, port));
        if !self.limits.allows(address) {
            trace!(%address, "ignoring REACH_OUT refused by the address filter");
            return Ok(());
        }
        let Some(ip) = map_to_local_socket_family(ip, ipv6) else {
            trace!("Ignoring IPv6 REACH_OUT frame due to not supporting IPv6 locally");
            return Ok(());
        };

        if round > self.round {
            if !self.pacer.admit(self.limits.round_interval, SERVER_ROUND_BURST, now) {
                trace!(%round, "ignoring REACH_OUT: a round started too recently");
                return Ok(());
            }
            self.round = round;
            self.attempt = 0;
            self.remotes.clear();
            self.sent_challenges.clear();
            self.pending_probes.clear();
        } else if self.remotes.contains_key(&(ip, port)) {
            // Retransmitted frame.
            return Ok(());
        } else if self.remotes.len() >= self.max_remote_addresses {
            return Err(Error::TooManyAddresses);
        }
        self.remotes
            .entry((ip, port))
            .or_insert(ProbeState::Active(MAX_NAT_PROBE_ATTEMPTS - 1));
        self.pending_probes.insert((ip, port));
        Ok(())
    }

    /// Re-queues probes that have not yet succeeded or reached [`MAX_NAT_PROBE_ATTEMPTS`].
    ///
    /// Returns whether any probes are now queued to send. In this case the
    /// `NatTraversalProbeRetry` timer needs to be reset.
    pub(crate) fn queue_retries(&mut self) {
        self.attempt += 1;
        self.remotes
            .iter_mut()
            .for_each(|(remote, state)| match state {
                ProbeState::Active(remaining) if *remaining > 0 => {
                    *remaining -= 1;
                    self.pending_probes.insert(*remote);
                }
                ProbeState::Active(_) | ProbeState::Succeeded => (),
            });
    }

    /// Returns the next ready probe's address.
    ///
    /// If this is actually sent you must call [`Self::mark_probe_sent`].
    fn next_probe_addr(&self) -> Option<IpPort> {
        self.pending_probes.iter().next().cloned()
    }

    /// Marks a probe as sent to the address with the challenge.
    fn mark_probe_sent(&mut self, remote: IpPort, challenge: u64) {
        self.pending_probes.remove(&remote);
        self.sent_challenges.insert(challenge, remote);
    }

    /// Marks a remote as successful if the response matches a sent probe.
    ///
    /// Returns `true` if it was a response to one of the NAT traversal probes.
    fn handle_path_response(&mut self, src: FourTuple, challenge: u64) -> bool {
        if let Entry::Occupied(entry) = self.sent_challenges.entry(challenge) {
            let remote = (src.remote().ip(), src.remote().port());
            if *entry.get() == remote {
                entry.remove();
                self.remotes.insert(remote, ProbeState::Succeeded);
                return true;
            } else {
                debug!(
                    ?challenge,
                    ?src.remote,
                    "PATH_RESPONSE matched a NAT traversal probe but mismatching addr",
                )
            }
        }
        false
    }
}

/// Returns the given address as canonicalized IP address.
///
/// This checks that the address family is supported by our local socket.
/// If it is supported, then the address is mapped to the respective IP address.
/// If the given address is an IPv6 address, but our local socket doesn't support
/// IPv6, then this returns `None`.
pub(crate) fn map_to_local_socket_family(address: IpAddr, ipv6: bool) -> Option<IpAddr> {
    let ip = match address {
        IpAddr::V4(addr) if ipv6 => IpAddr::V6(addr.to_ipv6_mapped()),
        IpAddr::V4(_) => address,
        IpAddr::V6(_) if ipv6 => address,
        IpAddr::V6(addr) => IpAddr::V4(addr.to_ipv4_mapped()?),
    };
    Some(ip)
}

#[cfg(test)]
mod tests {
    use std::{dbg, vec};

    use testresult::TestResult;

    use super::*;

    #[test]
    fn test_basic_server_state() {
        let mut state = ServerState::new(2, 2, Limits::default());

        state
            .handle_reach_out(
                ReachOut {
                    round: 1u32.into(),
                    ip: core::net::Ipv4Addr::LOCALHOST.into(),
                    port: 1,
                },
                true,
                Instant::now(),
            )
            .unwrap();

        state
            .handle_reach_out(
                ReachOut {
                    round: 1u32.into(),
                    ip: "1.1.1.1".parse().unwrap(), //core::net::Ipv4Addr::LOCALHOST.into(),
                    port: 2,
                },
                true,
                Instant::now(),
            )
            .unwrap();

        dbg!(&state);
        assert_eq!(state.pending_probes.len(), 2);

        // Helper: send next ready probe
        let mut challenge = 0;
        let mut send_probe = |state: &mut ServerState| {
            let remote = state.next_probe_addr().unwrap();
            challenge += 1;
            state.mark_probe_sent(remote, challenge);
        };

        send_probe(&mut state);
        send_probe(&mut state);

        // After sending both probes, no ready probes remain but they're still tracked.
        assert!(state.next_probe_addr().is_none());

        // After queuing retries, probes become available again
        state.queue_retries();
        send_probe(&mut state);
        send_probe(&mut state);

        // After 2 attempts each, retries still available (max is 10)
        state.queue_retries();
        send_probe(&mut state);
        send_probe(&mut state);

        // Exhaust remaining attempts
        for _ in 3..MAX_NAT_PROBE_ATTEMPTS {
            state.queue_retries();
            send_probe(&mut state);
            send_probe(&mut state);
        }

        // After max attempts, probes are removed
        state.queue_retries();
        assert!(state.next_probe_addr().is_none());
    }

    #[test]
    fn test_map_to_local_socket() {
        assert_eq!(
            map_to_local_socket_family("1.1.1.1".parse().unwrap(), false),
            Some("1.1.1.1".parse().unwrap())
        );
        assert_eq!(
            map_to_local_socket_family("1.1.1.1".parse().unwrap(), true),
            Some("::ffff:1.1.1.1".parse().unwrap())
        );
        assert_eq!(
            map_to_local_socket_family("::1".parse().unwrap(), true),
            Some("::1".parse().unwrap())
        );
        assert_eq!(
            map_to_local_socket_family("::1".parse().unwrap(), false),
            None
        );
        assert_eq!(
            map_to_local_socket_family("::ffff:1.1.1.1".parse().unwrap(), false),
            Some("1.1.1.1".parse().unwrap())
        )
    }

    #[test]
    fn test_retry_delay_server_ipv6() -> TestResult {
        let initial_rtt = Duration::from_millis(333);
        let ipv6 = true;
        let remote = SocketAddr::from(("::2".parse::<IpAddr>()?, 2));
        let remote_ipp = (remote.ip(), remote.port());

        let mut nat = State::new(8, 8, Side::Server, Limits::default());

        nat.server_side_mut()?.handle_reach_out(
            ReachOut {
                round: 1u8.into(),
                ip: remote.ip(),
                port: remote.port(),
            },
            ipv6,
            Instant::now(),
        )?;

        let challenges = [1u64, 2, 3, 4, 5, 6, 7];
        let delays = [
            33_300u64, 66_600, 133_200, 266_400, 532_800, 1_065_600, 2_000_000,
        ];
        for (challenge, delay) in challenges.into_iter().zip(delays) {
            nat.queue_retries(ipv6);
            assert_eq!(nat.next_probe_addr(), Some(remote_ipp));
            nat.mark_probe_sent(remote_ipp, challenge);
            assert_eq!(
                nat.retry_delay(initial_rtt),
                Some(Duration::from_micros(delay)),
                "challenge: {challenge}"
            );
        }

        assert!(nat.handle_path_response(
            FourTuple {
                remote,
                local_ip: Some("::3".parse::<IpAddr>()?),
            },
            challenges[6]
        ));
        assert_eq!(nat.retry_delay(initial_rtt), None);

        Ok(())
    }

    #[test]
    fn test_retry_delay_client_ipv6() -> TestResult {
        let initial_rtt = Duration::from_millis(333);
        let ipv6 = true;
        let remote = SocketAddr::from(("::2".parse::<IpAddr>()?, 2));
        let remote_ipp = (remote.ip(), remote.port());
        let local_addr = SocketAddr::from(("::3".parse::<IpAddr>()?, 3));

        let mut nat = State::new(8, 8, Side::Client, Limits::default());
        nat.add_local_address(local_addr)?;
        nat.client_side_mut()?.add_remote_address(AddAddress {
            seq_no: 1u8.into(),
            ip: remote.ip(),
            port: remote.port(),
        })?;
        nat.client_side_mut()?.initiate_nat_traversal_round(ipv6, Instant::now())?;

        let challenges = [1u64, 2, 3, 4, 5, 6, 7];
        let delays = [
            33_300u64, 66_600, 133_200, 266_400, 532_800, 1_065_600, 2_000_000,
        ];
        for (challenge, delay) in challenges.into_iter().zip(delays) {
            nat.queue_retries(ipv6);
            assert_eq!(nat.next_probe_addr(), Some(remote_ipp));
            nat.mark_probe_sent(remote_ipp, challenge);
            assert_eq!(
                nat.retry_delay(initial_rtt),
                Some(Duration::from_micros(delay)),
                "challenge: {challenge}"
            );
        }

        assert!(nat.handle_path_response(
            FourTuple {
                remote,
                local_ip: Some(local_addr.ip()),
            },
            challenges[6]
        ));
        assert_eq!(nat.retry_delay(initial_rtt), None);

        Ok(())
    }

    /// Limits that refuse loopback and private IPv4 addresses, with a 5 s round interval.
    fn screened() -> Limits {
        let filter: AddressFilter = Arc::new(|addr: SocketAddr| match addr.ip() {
            IpAddr::V4(v4) => !v4.is_loopback() && !v4.is_private() && !v4.is_link_local(),
            IpAddr::V6(v6) => !v6.is_loopback(),
        });
        Limits {
            filter: Some(filter),
            round_interval: Some(Duration::from_secs(5)),
        }
    }

    fn reach_out(round: u32, ip: &str, port: u16) -> ReachOut {
        ReachOut {
            round: round.into(),
            ip: ip.parse().unwrap(),
            port,
        }
    }

    #[test]
    fn test_server_ignores_refused_reach_out() {
        let mut state = ServerState::new(8, 8, screened());
        let now = Instant::now();
        for ip in ["127.0.0.1", "10.0.0.1", "169.254.169.254", "::ffff:192.168.1.1", "::1"] {
            state.handle_reach_out(reach_out(1, ip, 9), true, now).unwrap();
        }
        assert!(state.next_probe_addr().is_none());
        assert_eq!(state.current_round(), VarInt::from(0u8));
        state.handle_reach_out(reach_out(1, "1.1.1.1", 9), true, now).unwrap();
        assert!(state.next_probe_addr().is_some());
        assert_eq!(state.current_round(), VarInt::from(1u8));
    }

    #[test]
    fn test_server_paces_rounds() {
        let mut state = ServerState::new(8, 8, screened());
        let start = Instant::now();
        // Round zero starts nothing and queues nothing, so it cannot add to the burst.
        state.handle_reach_out(reach_out(0, "1.1.1.1", 9), true, start).unwrap();
        assert!(state.next_probe_addr().is_none());
        assert_eq!(state.current_round(), VarInt::from(0u8));
        let mut started = 0;
        for round in 1..=100u32 {
            let before = state.current_round();
            state.handle_reach_out(reach_out(round, "1.1.1.1", 9), true, start).unwrap();
            started += u32::from(state.current_round() > before);
        }
        assert_eq!(started, SERVER_ROUND_BURST, "a burst, then nothing until the interval");
        // A frame of the current round adds an address, up to the limit, without a round.
        state.handle_reach_out(reach_out(3, "1.1.1.2", 9), true, start).unwrap();
        assert_eq!(state.current_round(), VarInt::from(3u8));
        let later = start + Duration::from_secs(5);
        state.handle_reach_out(reach_out(101, "1.1.1.1", 9), true, later).unwrap();
        assert_eq!(state.current_round(), VarInt::from(101u8));
        state.handle_reach_out(reach_out(102, "1.1.1.1", 9), true, later).unwrap();
        assert_eq!(state.current_round(), VarInt::from(101u8));
    }

    /// A client pacing itself like the server (two rounds at once, then one per 5 s) whose
    /// first two REACH_OUT frames arrive 300 ms late, as after a retransmission, while its
    /// third arrives on time: the server's extra burst round takes it.
    #[test]
    fn test_server_takes_a_late_honest_round() {
        let mut state = ServerState::new(8, 8, screened());
        let sent = Instant::now();
        let late = sent + Duration::from_millis(300);
        reach(&mut state, 1, "1.1.1.1", late);
        reach(&mut state, 2, "1.1.1.1", late);
        reach(&mut state, 3, "1.1.1.1", sent + Duration::from_secs(5));
        assert_eq!(state.current_round(), VarInt::from(3u8));
        reach(&mut state, 4, "1.1.1.1", sent + Duration::from_secs(10));
        assert_eq!(state.current_round(), VarInt::from(4u8));
    }

    #[test]
    fn test_pacer_refuses_an_interval_that_overflows() {
        let mut pacer = RoundPacer::default();
        assert!(!pacer.admit(Some(Duration::MAX), ROUND_BURST, Instant::now()));
        assert!(pacer.next.is_none());
    }

    /// The addresses queued to probe, sorted.
    fn queued(state: &ServerState) -> Vec<IpPort> {
        let mut queued: Vec<IpPort> = state.pending_probes.iter().copied().collect();
        queued.sort();
        queued
    }

    /// `ip` on port 9 as a dual-stack server holds it (IPv4 as IPv4-mapped IPv6).
    fn ip_port(ip: &str) -> IpPort {
        (map_to_local_socket_family(ip.parse().unwrap(), true).unwrap(), 9)
    }

    fn reach(state: &mut ServerState, round: u32, ip: &str, now: Instant) {
        state.handle_reach_out(reach_out(round, ip, 9), true, now).unwrap();
    }

    #[test]
    fn test_server_screens_every_frame_of_successive_rounds() {
        let mut state = ServerState::new(8, 8, screened());
        let start = Instant::now();
        // Round 1, permitted and refused mixed: a refused first frame starts no round, and a
        // refused frame in the active round is never queued.
        reach(&mut state, 1, "10.0.0.1", start);
        assert_eq!(state.current_round(), VarInt::from(0u8));
        reach(&mut state, 1, "1.1.1.1", start);
        reach(&mut state, 1, "127.0.0.1", start);
        reach(&mut state, 1, "1.1.1.2", start);
        reach(&mut state, 1, "169.254.169.254", start);
        assert_eq!(state.current_round(), VarInt::from(1u8));
        assert_eq!(queued(&state), vec![ip_port("1.1.1.1"), ip_port("1.1.1.2")]);
        // A refused higher round keeps the current queue.
        reach(&mut state, 2, "192.168.1.1", start);
        assert_eq!(state.current_round(), VarInt::from(1u8));
        assert_eq!(queued(&state), vec![ip_port("1.1.1.1"), ip_port("1.1.1.2")]);
        // An admitted higher round clears it.
        reach(&mut state, 2, "1.1.1.3", start);
        assert_eq!(state.current_round(), VarInt::from(2u8));
        assert_eq!(queued(&state), vec![ip_port("1.1.1.3")]);
        // The burst's last round; then a paced-out higher round keeps the queue, and the
        // active round still screens every frame.
        reach(&mut state, 3, "1.1.1.4", start);
        assert_eq!(queued(&state), vec![ip_port("1.1.1.4")]);
        reach(&mut state, 4, "1.1.1.7", start);
        assert_eq!(state.current_round(), VarInt::from(3u8));
        reach(&mut state, 3, "10.0.0.2", start);
        reach(&mut state, 3, "1.1.1.5", start);
        assert_eq!(queued(&state), vec![ip_port("1.1.1.4"), ip_port("1.1.1.5")]);
        // After the interval, a refused first frame still keeps the queue; a permitted one
        // starts the round and clears it, and the round goes on screening.
        let later = start + Duration::from_secs(5);
        reach(&mut state, 4, "127.0.0.1", later);
        assert_eq!(queued(&state), vec![ip_port("1.1.1.4"), ip_port("1.1.1.5")]);
        reach(&mut state, 4, "1.1.1.6", later);
        reach(&mut state, 4, "10.0.0.3", later);
        assert_eq!(state.current_round(), VarInt::from(4u8));
        assert_eq!(queued(&state), vec![ip_port("1.1.1.6")]);
        assert!(state.remotes.keys().all(|remote| *remote == ip_port("1.1.1.6")));
    }

    /// Limits like a private opt-in: private IPv4 allowed, loopback refused, and every IPv6
    /// address refused, so an IPv4-mapped address passes only if the filter sees it as IPv4.
    fn private_opt_in() -> Limits {
        let filter: AddressFilter = Arc::new(|addr: SocketAddr| match addr.ip() {
            IpAddr::V4(v4) => !v4.is_loopback(),
            IpAddr::V6(_) => false,
        });
        Limits {
            filter: Some(filter),
            round_interval: Some(Duration::from_secs(5)),
        }
    }

    fn canonical(addr: SocketAddr) -> SocketAddr {
        SocketAddr::new(addr.ip().to_canonical(), addr.port())
    }

    #[test]
    fn test_mapped_addresses_reach_the_filter_as_ipv4() -> TestResult {
        let now = Instant::now();
        let mut server = ServerState::new(8, 8, private_opt_in());
        reach(&mut server, 1, "::ffff:192.168.1.1", now);
        reach(&mut server, 1, "::ffff:127.0.0.1", now);
        assert_eq!(server.current_round(), VarInt::from(1u8));
        let queued: Vec<SocketAddr> = queued(&server).into_iter().map(SocketAddr::from).collect();
        assert_eq!(queued.len(), 1);
        assert_eq!(canonical(queued[0]), "192.168.1.1:9".parse()?);

        let mut client = ClientState::new(8, 8, private_opt_in());
        client.add_local_address("1.1.1.9:9".parse()?)?;
        let private = AddAddress::new(("::ffff:10.0.0.1".parse()?, 9), 1u8.into());
        assert!(client.add_remote_address(private)?.is_some());
        let loopback = AddAddress::new(("::ffff:127.0.0.1".parse()?, 9), 2u8.into());
        assert_eq!(client.add_remote_address(loopback)?, None);
        let (_, probed) = client.initiate_nat_traversal_round(false, now)?;
        assert_eq!(probed.len(), 1);
        assert_eq!(canonical(probed[0]), "10.0.0.1:9".parse()?);
        Ok(())
    }

    #[test]
    fn test_client_screens_and_paces() -> TestResult {
        let mut state = ClientState::new(8, 8, screened());
        state.add_local_address("1.1.1.9:9".parse()?)?;
        let refused = AddAddress::new(("10.0.0.1".parse()?, 9), 1u8.into());
        assert_eq!(state.add_remote_address(refused)?, None);
        let allowed = AddAddress::new(("1.1.1.1".parse()?, 9), 2u8.into());
        assert!(state.add_remote_address(allowed)?.is_some());
        // A refused address replaces the one held under its id.
        let replaced = AddAddress::new(("127.0.0.1".parse()?, 9), 2u8.into());
        assert_eq!(state.add_remote_address(replaced)?, None);
        assert!(state.get_remote_nat_traversal_addresses().is_empty());
        let allowed = AddAddress::new(("1.1.1.1".parse()?, 9), 3u8.into());
        state.add_remote_address(allowed)?;
        let now = Instant::now();
        let (_, probed) = state.initiate_nat_traversal_round(false, now)?;
        assert_eq!(probed, vec!["1.1.1.1:9".parse::<SocketAddr>()?]);
        state.initiate_nat_traversal_round(false, now)?;
        assert!(matches!(
            state.initiate_nat_traversal_round(false, now),
            Err(Error::TooSoon)
        ));
        // An address added mid-round waits for the next round.
        let mid = AddAddress::new(("1.1.1.2".parse()?, 9), 4u8.into());
        state.add_remote_address(mid)?;
        while state.next_probe_addr().is_some() {
            let addr = state.next_probe_addr().unwrap();
            state.mark_probe_sent(addr, 1);
        }
        state.queue_retries(false);
        assert!(!state.pending_probes.contains(&("1.1.1.2".parse()?, 9)));
        assert!(state.pending_probes.contains(&("1.1.1.1".parse()?, 9)));
        let later = now + Duration::from_secs(10);
        let (_, probed) = state.initiate_nat_traversal_round(false, later)?;
        assert_eq!(probed.len(), 2);
        Ok(())
    }
}
