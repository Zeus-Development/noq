//! The clock jumps ahead on a live connection, as when a machine wakes from sleep, a frozen
//! process goes on or a virtual machine is resumed.
//!
//! Each row runs under a limit: the fault these are for is a call that never returns.

use alloc::vec::Vec;
use core::time::Duration;
use std::{sync::mpsc, thread};

use super::util::{ConnPair, TestEndpoint};
use crate::{
    Dir, Event, FourTuple, Instant, PathAbandonReason, PathEvent, PathId, PathStatus, Side,
    Side::*,
    connection::timer::{PathTimer, Timer},
};

const HOUR: Duration = Duration::from_secs(3600);

/// Runs `row` in a thread of its own, for at most 20 seconds.
fn within_limit(row: impl FnOnce() + Send + 'static) {
    let (done, ended) = mpsc::channel();
    let running = thread::spawn(move || {
        row();
        let _ = done.send(());
    });
    match ended.recv_timeout(Duration::from_secs(20)) {
        Err(mpsc::RecvTimeoutError::Timeout) => panic!("a call never returned"),
        // Done, or it panicked: joining tells which.
        _ => running.join().unwrap(),
    }
}

/// Gives `endpoint`'s connection the packets that wait before its timers fire, the order the
/// `noq` driver keeps. A packet resets the idle timer, so that one does not end the connection.
fn wake(endpoint: &mut TestEndpoint, now: Instant) {
    let mut held = Vec::new();
    while let Some((_, packet)) = endpoint.inbound.pop_first() {
        held.push(packet);
    }
    for packet in held {
        endpoint.inbound.push(now, packet);
    }
    endpoint.drive_incoming(now);
    for (ch, events) in endpoint.conn_events.drain() {
        let conn = endpoint.connections.get_mut(&ch).unwrap();
        for event in events {
            conn.handle_event(event);
        }
    }
}

/// A client whose 1000 bytes were lost, while a packet of the server waits for it.
fn with_lost_data(multipath: bool) -> (ConnPair, crate::StreamId) {
    let builder = ConnPair::builder();
    let mut pair = match multipath {
        true => builder.enable_multipath(),
        false => builder,
    }
    .connect();
    let lost = pair.streams(Client).open(Dir::Uni).unwrap();
    pair.send_stream(Client, lost).write(&[7; 1000]).unwrap();
    pair.drive_client();
    pair.server.inbound.clear();
    pair.ping(Server);
    pair.drive_server();
    (pair, lost)
}

fn received(pair: &mut ConnPair, side: Side, stream: crate::StreamId) -> usize {
    let mut recv = pair.recv_stream(side, stream);
    let Ok(mut chunks) = recv.read(true) else {
        return 0;
    };
    let mut bytes = 0;
    while let Ok(Some(chunk)) = chunks.next(usize::MAX) {
        bytes += chunk.bytes.len();
    }
    let _ = chunks.finalize();
    bytes
}

/// The connection goes on after the jump, and the data lost before it arrives.
#[test]
fn a_connection_goes_on_after_a_clock_jump() {
    for multipath in [false, true] {
        for jump in [HOUR, 25 * HOUR, 30 * 24 * HOUR] {
            within_limit(move || {
                let (mut pair, lost) = with_lost_data(multipath);
                pair.time += jump;
                let now = pair.time;

                wake(&mut pair.client, now);
                pair.drive_client();

                let next = pair.poll_timeout(Client).unwrap();
                assert!(next > now, "nothing is due once the probes are out");
                wake(&mut pair.server, now);
                pair.drive();
                assert_eq!(received(&mut pair, Server, lost), 1000);
                assert!(!pair.conn(Client).is_closed() && !pair.conn(Server).is_closed());
            });
        }
    }
}

/// While the probes cannot go out, each call fires the loss detection timer once and
/// returns. Once they can, the next deadline is ahead again.
#[test]
fn a_probe_that_cannot_go_out_holds_no_call() {
    within_limit(|| {
        let (mut pair, _) = with_lost_data(false);
        pair.time += 25 * HOUR;
        let now = pair.time;
        wake(&mut pair.client, now);

        for _ in 0..1000 {
            pair.conn_mut(Client).handle_timeout(now);
            assert!(
                pair.poll_timeout(Client).unwrap() <= now,
                "due again at once"
            );
        }
        pair.drive_client();

        assert!(pair.poll_timeout(Client).unwrap() > now);
        assert!(!pair.conn(Client).is_closed());
    });
}

/// A path that heard nothing past its idle limit is given up, though its loss detection
/// timer is due too and comes first.
#[test]
fn an_idle_path_is_given_up_after_a_clock_jump() {
    within_limit(|| {
        let mut builder = ConnPair::builder().enable_multipath();
        let idle = Some(Duration::from_secs(25));
        builder
            .client_transport_cfg
            .default_path_max_idle_timeout(idle);
        let mut pair = builder.connect();
        let remote = FourTuple::from_remote(pair.routes.public_server_addr());
        let second = pair
            .open_path(Client, remote, PathStatus::Available)
            .unwrap();
        pair.drive();
        while pair.poll(Client).is_some() {}

        pair.ping_path(Client, PathId::ZERO).unwrap();
        pair.drive_client();
        pair.server.inbound.clear();
        pair.ping_path(Server, second).unwrap();
        pair.drive_server();
        pair.time += 25 * HOUR;
        let now = pair.time;
        wake(&mut pair.client, now);
        for timer in [PathTimer::LossDetection, PathTimer::PathIdle] {
            let timer = Timer::PerPath(PathId::ZERO, timer);
            assert!(pair.conn(Client).timer_pending(timer).unwrap() <= now);
        }

        pair.conn_mut(Client).handle_timeout(now);

        let mut abandoned = Vec::new();
        while let Some(event) = pair.poll(Client) {
            if let Event::Path(PathEvent::Abandoned { id, reason, .. }) = event {
                abandoned.push((id, reason));
            }
        }
        assert_eq!(abandoned, [(PathId::ZERO, PathAbandonReason::TimedOut)]);
        assert!(!pair.conn(Client).is_closed());
    });
}
