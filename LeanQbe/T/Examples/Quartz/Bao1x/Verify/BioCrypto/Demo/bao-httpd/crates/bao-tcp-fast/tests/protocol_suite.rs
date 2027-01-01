use std::collections::VecDeque;
use std::sync::atomic::{AtomicU32, Ordering};

use bao_tcp_fast::{
    ARP_FRAME_LEN, AlignedTxBuf, BufferingHandler, ConfigError, ConnHashTable, DEFAULT_MSS,
    ETH_HDR_LEN, ETH_TYPE_ARP, ETH_TYPE_IPV4, FastTcpConfig, FastTcpHandler, FastTcpPool, FrameTx,
    HygieneConfig, IP_PROTO_ICMP, IP_PROTO_TCP, IPV4_MIN_HDR_LEN, IsnGenerator, ParsedFrame,
    RxOutcome, RxReject, TCP_ACK, TCP_FIN, TCP_PSH, TCP_RST, TCP_SYN, TcpState, TcpTxHeader,
    build_tcp_frame_parts, hash_peer, ipv4_header_checksum, ipv4_to_u32, parse_rx_frame,
    rfc1071_fold16, rfc1071_sum_safe, tcp_checksum,
};

const SERVER_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
const SERVER_IP: [u8; 4] = [10, 0, 0, 2];
const SERVER_PORT: u16 = 443;

const CLIENT_MAC: [u8; 6] = [0x02, 0x00, 0x00, 0x00, 0x00, 0x99];
const CLIENT_IP: [u8; 4] = [10, 0, 0, 99];

#[derive(Default)]
struct CaptureTx {
    frames: VecDeque<Vec<u8>>,
    fail_next: bool,
}

impl FrameTx for CaptureTx {
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
        if self.fail_next {
            self.fail_next = false;
            return Err(());
        }
        self.frames.push_back(frame.to_vec());
        Ok(())
    }
}

fn make_client_tcp_frame(
    src_ip: [u8; 4],
    src_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    mss: Option<u16>,
    payload: &[u8],
) -> Vec<u8> {
    let mut buf = AlignedTxBuf::new();
    let hdr = TcpTxHeader {
        dst_mac: SERVER_MAC,
        dst_ip: ipv4_to_u32(SERVER_IP),
        dst_port: SERVER_PORT,
        seq,
        ack,
        flags,
        window,
        mss_opt: mss,
        ip_id: 42,
    };
    let len = build_tcp_frame_parts(
        &mut buf,
        CLIENT_MAC,
        ipv4_to_u32(src_ip),
        src_port,
        &hdr,
        payload,
        &[],
        rfc1071_sum_safe,
    );
    buf.frame(len).to_vec()
}

fn parse_server_tx<'a>(frame: &'a [u8], client_ip: [u8; 4], client_port: u16) -> ParsedFrame<'a> {
    parse_rx_frame(
        frame,
        ipv4_to_u32(client_ip),
        24,
        client_port,
        true,
        rfc1071_sum_safe,
    )
}

fn pop_synack_seq(tx: &mut CaptureTx, client_ip: [u8; 4], client_port: u16) -> u32 {
    let raw = tx.frames.pop_front().expect("SYN-ACK frame");
    let ParsedFrame::Tcp(sa) = parse_server_tx(&raw, client_ip, client_port) else {
        panic!("invalid SYN-ACK");
    };
    assert_eq!(sa.flags, TCP_SYN | TCP_ACK);
    sa.seq
}

fn make_pool(num_sockets: usize, tx_buf_size: usize) -> FastTcpPool {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = num_sockets;
    cfg.rx_buf_size = 2048;
    cfg.tx_buf_size = tx_buf_size;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0xDEAD_BEEF_CAFE_BABEu64;
    FastTcpPool::new(cfg).expect("non-zero seed")
}

fn ref_rfc1071_sum(data: &[u8]) -> u32 {
    let mut sum: u32 = 0;
    let mut i = 0;
    while i + 1 < data.len() {
        sum += u16::from_be_bytes([data[i], data[i + 1]]) as u32;
        i += 2;
    }
    if i < data.len() {
        sum += (data[i] as u32) << 8;
    }
    rfc1071_fold16(sum) as u32
}

#[test]
fn checksum_equivalence_all_alignments_and_lengths() {
    let mut backing = vec![0u8; 2100];
    let mut state = 0x1234_5678u32;
    for b in &mut backing {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        *b = (state >> 24) as u8;
    }

    let lengths: Vec<usize> = (0..=140)
        .chain([255, 256, 257, 511, 512, 1459, 1460, 1461, 1500, 1536])
        .collect();
    for align in 0..4 {
        for &len in &lengths {
            let slice = &backing[align..align + len];
            let expected = ref_rfc1071_sum(slice);
            assert_eq!(
                rfc1071_sum_safe(slice),
                expected,
                "safe mismatch align={align} len={len}"
            );
            #[cfg(feature = "sram-hot")]
            assert_eq!(
                bao_tcp_fast::rfc1071_sum_fast(slice),
                expected,
                "fast mismatch align={align} len={len}"
            );
        }
    }

    // Extreme all-0xFF and all-0x00 patterns.
    let ones = vec![0xFFu8; 1536];
    let zeros = vec![0x00u8; 1536];
    for align in 0..4 {
        for len in [0, 1, 2, 3, 4, 15, 16, 17, 63, 64, 65, 1460] {
            let s1 = &ones[align..align + len];
            let s0 = &zeros[align..align + len];
            assert_eq!(rfc1071_sum_safe(s1), ref_rfc1071_sum(s1));
            assert_eq!(rfc1071_sum_safe(s0), ref_rfc1071_sum(s0));
            #[cfg(feature = "sram-hot")]
            {
                assert_eq!(bao_tcp_fast::rfc1071_sum_fast(s1), ref_rfc1071_sum(s1));
                assert_eq!(bao_tcp_fast::rfc1071_sum_fast(s0), ref_rfc1071_sum(s0));
            }
        }
    }
}

#[test]
fn arp_request_reply_and_icmp_echo() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 1. Valid ARP request for SERVER_IP.
    let mut arp_req = [0u8; ARP_FRAME_LEN];
    arp_req[0..6].copy_from_slice(&[0xff; 6]);
    arp_req[6..12].copy_from_slice(&CLIENT_MAC);
    arp_req[12..14].copy_from_slice(&ETH_TYPE_ARP.to_be_bytes());
    let a = &mut arp_req[ETH_HDR_LEN..];
    a[0..2].copy_from_slice(&1u16.to_be_bytes());
    a[2..4].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
    a[4] = 6;
    a[5] = 4;
    a[6..8].copy_from_slice(&1u16.to_be_bytes()); // Request
    a[8..14].copy_from_slice(&CLIENT_MAC);
    a[14..18].copy_from_slice(&CLIENT_IP);
    a[24..28].copy_from_slice(&SERVER_IP);

    assert_eq!(
        pool.on_rx_frame(&arp_req, 10, &mut tx, &mut h),
        RxOutcome::ArpReplied
    );
    let reply = tx.frames.pop_front().expect("ARP reply emitted");
    assert_eq!(reply.len(), ARP_FRAME_LEN);
    assert_eq!(&reply[0..6], &CLIENT_MAC);
    assert_eq!(&reply[6..12], &SERVER_MAC);
    assert_eq!(u16::from_be_bytes([reply[20], reply[21]]), 2); // Reply
    assert_eq!(&reply[22..28], &SERVER_MAC);
    assert_eq!(&reply[28..32], &SERVER_IP);
    assert_eq!(&reply[38..42], &CLIENT_IP);

    // 2. ARP request for a different IP is ignored.
    arp_req[38..42].copy_from_slice(&[10, 0, 0, 55]);
    assert_eq!(
        pool.on_rx_frame(&arp_req, 11, &mut tx, &mut h),
        RxOutcome::Ignored(RxReject::NotForUs)
    );
    assert!(tx.frames.is_empty());

    // 3. Valid ICMP Echo Request.
    let icmp_body = b"\x08\x00\x00\x00\x12\x34\x00\x01hello-bao-ping";
    let mut icmp = icmp_body.to_vec();
    let icmp_ck = (!rfc1071_fold16(rfc1071_sum_safe(&icmp))).to_be_bytes();
    icmp[2] = icmp_ck[0];
    icmp[3] = icmp_ck[1];

    let total_ip = (IPV4_MIN_HDR_LEN + icmp.len()) as u16;
    let mut frame = vec![0u8; ETH_HDR_LEN + total_ip as usize];
    frame[0..6].copy_from_slice(&SERVER_MAC);
    frame[6..12].copy_from_slice(&CLIENT_MAC);
    frame[12..14].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
    let ip = &mut frame[ETH_HDR_LEN..ETH_HDR_LEN + IPV4_MIN_HDR_LEN];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&total_ip.to_be_bytes());
    ip[8] = 64;
    ip[9] = IP_PROTO_ICMP;
    ip[12..16].copy_from_slice(&CLIENT_IP);
    ip[16..20].copy_from_slice(&SERVER_IP);
    let ip_ck = ipv4_header_checksum(ip, rfc1071_sum_safe).to_be_bytes();
    ip[10] = ip_ck[0];
    ip[11] = ip_ck[1];
    frame[ETH_HDR_LEN + IPV4_MIN_HDR_LEN..].copy_from_slice(&icmp);

    assert_eq!(
        pool.on_rx_frame(&frame, 20, &mut tx, &mut h),
        RxOutcome::IcmpReplied
    );
    let pong = tx.frames.pop_front().expect("ICMP reply emitted");
    assert_eq!(pong[ETH_HDR_LEN + IPV4_MIN_HDR_LEN], 0); // Echo Reply
    assert_eq!(
        &pong[ETH_HDR_LEN + IPV4_MIN_HDR_LEN + 8..],
        b"hello-bao-ping"
    );
    assert_eq!(
        rfc1071_fold16(rfc1071_sum_safe(&pong[ETH_HDR_LEN + IPV4_MIN_HDR_LEN..])),
        0xffff
    );
}

#[derive(Default)]
struct ZeroCopyTestHandler {
    accepted: Vec<usize>,
    closed: Vec<usize>,
    peer_fins: Vec<usize>,
    rx_chunks: Vec<(usize, Vec<u8>)>,
    /// If `Some(n)`, only consume `n` bytes per callback to test partial tail buffering.
    consume_limit: Option<usize>,
}

impl FastTcpHandler for ZeroCopyTestHandler {
    fn on_accept(&mut self, slot_idx: usize, _now_ms: u64) {
        self.accepted.push(slot_idx);
    }

    fn on_rx_data(&mut self, slot_idx: usize, payload: &[u8], _now_ms: u64) -> usize {
        let take = self
            .consume_limit
            .map(|m| m.min(payload.len()))
            .unwrap_or(payload.len());
        self.rx_chunks.push((slot_idx, payload[..take].to_vec()));
        take
    }

    fn on_peer_fin(&mut self, slot_idx: usize, _now_ms: u64) {
        self.peer_fins.push(slot_idx);
    }

    fn on_closed(&mut self, slot_idx: usize, _now_ms: u64) {
        self.closed.push(slot_idx);
    }
}

#[test]
fn full_3whs_zero_copy_rx_keepalive_piggyback_and_teardown() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    let client_port = 50001;
    let mut c_seq = 0x1000_0000u32;

    // 1. SYN -> SYN|ACK
    let syn = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        0,
        TCP_SYN,
        16384,
        Some(DEFAULT_MSS),
        &[],
    );
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 100, &mut tx, &mut h) else {
        panic!("expected TcpSlot on SYN");
    };
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::SynRcvd);
    assert_eq!(pool.syn_rcvd_count(), 1);

    let synack_frame = tx.frames.pop_front().expect("SYN-ACK");
    let ParsedFrame::Tcp(sa) = parse_server_tx(&synack_frame, CLIENT_IP, client_port) else {
        panic!("invalid SYN-ACK");
    };
    assert_eq!(sa.flags, TCP_SYN | TCP_ACK);
    assert_eq!(sa.ack, c_seq + 1);
    assert_eq!(sa.mss, Some(DEFAULT_MSS));
    let mut s_nxt = sa.seq.wrapping_add(1);
    c_seq = c_seq.wrapping_add(1);

    // 2. ACK -> Established
    let ack = make_client_tcp_frame(CLIENT_IP, client_port, c_seq, s_nxt, TCP_ACK, 16384, None, &[]);
    assert_eq!(
        pool.on_rx_frame(&ack, 101, &mut tx, &mut h),
        RxOutcome::TcpSlot(slot)
    );
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    assert_eq!(h.accepted, vec![slot]);
    assert_eq!(pool.syn_rcvd_count(), 0);

    // 3. Zero-copy RX + immediate piggybacked keep-alive response (1 TX frame!).
    let req1 = b"GET / HTTP/1.1\r\nHost: bao\r\n\r\n";
    let f1 = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        s_nxt,
        TCP_ACK | TCP_PSH,
        16384,
        None,
        req1,
    );
    pool.on_rx_frame(&f1, 105, &mut tx, &mut h);
    c_seq = c_seq.wrapping_add(req1.len() as u32);
    assert_eq!(h.rx_chunks.len(), 1);
    assert_eq!(h.rx_chunks[0].1, req1);
    assert_eq!(pool.slot(slot).unwrap().rx_buffered(), 0);
    assert_eq!(pool.counters().rx_zero_copy_deliveries, 1);
    assert!(tx.frames.is_empty(), "ACK should defer for piggybacking");

    let resp1 = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nOK";
    assert_eq!(pool.send_slot_direct(slot, resp1, 105, &mut tx), resp1.len());
    assert_eq!(
        tx.frames.len(),
        1,
        "response should piggyback ACK in a single Ethernet frame"
    );
    let r1_frame = tx.frames.pop_front().unwrap();
    let ParsedFrame::Tcp(r1) = parse_server_tx(&r1_frame, CLIENT_IP, client_port) else {
        panic!("invalid resp1");
    };
    assert_eq!(r1.flags, TCP_ACK | TCP_PSH);
    assert_eq!(r1.seq, s_nxt);
    assert_eq!(r1.ack, c_seq);
    assert_eq!(r1.payload, resp1);
    s_nxt = s_nxt.wrapping_add(resp1.len() as u32);

    // 4. Partial zero-copy consumption: consume 5 bytes in callback, tail saved in rx_ring!
    h.consume_limit = Some(5);
    let req2 = b"GET /status HTTP/1.1\r\n\r\n";
    let f2 = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        s_nxt,
        TCP_ACK | TCP_PSH,
        16384,
        None,
        req2,
    );
    pool.on_rx_frame(&f2, 110, &mut tx, &mut h);
    c_seq = c_seq.wrapping_add(req2.len() as u32);
    assert_eq!(h.rx_chunks[1].1, &req2[..5]);
    assert_eq!(pool.slot(slot).unwrap().rx_buffered(), req2.len() - 5);
    let mut tail_out = [0u8; 64];
    let n = pool.recv_slot(slot, &mut tail_out, 110);
    assert_eq!(&tail_out[..n], &req2[5..]);
    assert_eq!(pool.slot(slot).unwrap().rx_buffered(), 0);

    // 5. Passive close: peer sends FIN -> CloseWait -> server sends final data + close -> FIN piggybacked!
    let fin = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        s_nxt,
        TCP_FIN | TCP_ACK,
        16384,
        None,
        &[],
    );
    pool.on_rx_frame(&fin, 120, &mut tx, &mut h);
    c_seq = c_seq.wrapping_add(1);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::CloseWait);
    assert_eq!(h.peer_fins, vec![slot]);

    let bye = b"BYE";
    assert_eq!(pool.send_slot(slot, bye, 121), bye.len());
    pool.close_slot_at(slot, 121);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::LastAck);
    assert_eq!(pool.poll_tx(121, &mut tx, &mut h, 8), 1);

    let fin_frame = tx.frames.pop_front().unwrap();
    let ParsedFrame::Tcp(ff) = parse_server_tx(&fin_frame, CLIENT_IP, client_port) else {
        panic!("invalid FIN frame");
    };
    assert_eq!(ff.flags, TCP_ACK | TCP_PSH | TCP_FIN);
    assert_eq!(ff.payload, bye);
    s_nxt = s_nxt.wrapping_add(bye.len() as u32 + 1);

    // Final ACK from client transitions LastAck -> Closed!
    let final_ack = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        s_nxt,
        TCP_ACK,
        16384,
        None,
        &[],
    );
    pool.on_rx_frame(&final_ack, 122, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.active_conns(), 0);
    assert_eq!(h.closed, vec![slot]);
}

#[test]
fn active_close_fin_wait1_fin_wait2_and_simultaneous_close() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    // Helper to open a connection.
    let open = |pool: &mut FastTcpPool, tx: &mut CaptureTx, h: &mut ZeroCopyTestHandler, port: u16| {
        let syn = make_client_tcp_frame(CLIENT_IP, port, 500, 0, TCP_SYN, 8192, Some(1460), &[]);
        let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 10, tx, h) else {
            panic!("SYN failed");
        };
        let sa = tx.frames.pop_front().unwrap();
        let ParsedFrame::Tcp(sa) = parse_server_tx(&sa, CLIENT_IP, port) else {
            panic!();
        };
        let s_nxt = sa.seq.wrapping_add(1);
        let ack = make_client_tcp_frame(CLIENT_IP, port, 501, s_nxt, TCP_ACK, 8192, None, &[]);
        pool.on_rx_frame(&ack, 11, tx, h);
        (slot, 501u32, s_nxt)
    };

    // Case A: Active close FinWait1 -> FinWait2 -> Closed.
    let (s1, c_seq, s_nxt) = open(&mut pool, &mut tx, &mut h, 40001);
    pool.close_slot_at(s1, 20);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::FinWait1);
    assert_eq!(pool.poll_tx(20, &mut tx, &mut h, 4), 1);
    let f = tx.frames.pop_front().unwrap();
    let ParsedFrame::Tcp(fin) = parse_server_tx(&f, CLIENT_IP, 40001) else {
        panic!();
    };
    assert_eq!(fin.flags, TCP_FIN | TCP_ACK);

    // Peer ACKs our FIN -> FinWait2.
    let ack_fin =
        make_client_tcp_frame(CLIENT_IP, 40001, c_seq, s_nxt + 1, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack_fin, 25, &mut tx, &mut h);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::FinWait2);

    // Peer sends FIN -> final ACK emitted & Closed!
    let peer_fin = make_client_tcp_frame(
        CLIENT_IP,
        40001,
        c_seq,
        s_nxt + 1,
        TCP_FIN | TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&peer_fin, 30, &mut tx, &mut h);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed);
    let last_ack = tx.frames.pop_front().expect("final ACK emitted");
    let ParsedFrame::Tcp(la) = parse_server_tx(&last_ack, CLIENT_IP, 40001) else {
        panic!();
    };
    assert_eq!(la.ack, c_seq + 1);

    // Case B: Simultaneous close FinWait1 -> Closing -> Closed.
    let (s2, c2, s2_nxt) = open(&mut pool, &mut tx, &mut h, 40002);
    pool.close_slot_at(s2, 40);
    pool.poll_tx(40, &mut tx, &mut h, 4);
    let _ = tx.frames.pop_front();
    // Peer sends FIN without ACKing our FIN yet.
    let sim_fin =
        make_client_tcp_frame(CLIENT_IP, 40002, c2, s2_nxt, TCP_FIN | TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&sim_fin, 45, &mut tx, &mut h);
    assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Closing);
    // Peer now ACKs our FIN -> Closed!
    let ack2 = make_client_tcp_frame(CLIENT_IP, 40002, c2 + 1, s2_nxt + 1, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack2, 50, &mut tx, &mut h);
    assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Closed);
}

#[test]
fn fast_retransmit_rto_backoff_and_abort() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.rx_buf_size = 2048;
    cfg.tx_buf_size = 14600;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.hygiene.active_stall_timeout_ms = 20_000;
    let mut pool = FastTcpPool::new_for_test(cfg);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let port = 51000;
    let syn = make_client_tcp_frame(CLIENT_IP, port, 1000, 0, TCP_SYN, 16384, Some(1000), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let s_base = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    let ack = make_client_tcp_frame(CLIENT_IP, port, 1001, s_base, TCP_ACK, 16384, None, &[]);
    pool.on_rx_frame(&ack, 1, &mut tx, &mut h);
    pool.mark_handshake_done(slot, false, 1);

    // Send 4000 bytes (4 segments of 1000 B each).
    let data: Vec<u8> = (0..4000).map(|i| (i % 251) as u8).collect();
    assert_eq!(pool.send_slot_direct(slot, &data, 10, &mut tx), 4000);
    assert_eq!(tx.frames.len(), 4);
    tx.frames.clear();

    // Simulate segment 0 dropped; client sends 3 duplicate ACKs for `s_base`.
    for i in 0..3 {
        let dup = make_client_tcp_frame(CLIENT_IP, port, 1001, s_base, TCP_ACK, 16384, None, &[]);
        pool.on_rx_frame(&dup, 20 + i, &mut tx, &mut h);
    }
    assert_eq!(pool.counters().fast_retransmits, 1);
    let fast_retx = tx.frames.pop_front().expect("fast retransmit emitted");
    let ParsedFrame::Tcp(fr) = parse_server_tx(&fast_retx, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(fr.seq, s_base);
    assert_eq!(fr.payload, &data[..1000]);

    // Now simulate complete blackout -> verify exponential RTO backoff + abort after max_retransmits (5).
    // RTO deadline was re-armed at t=22 + 200 = 222.
    let mut now = 222u64;
    let mut expected_rto = 200u64;
    for attempt in 1..=5 {
        let sweep = pool.poll_hygiene(now, &mut tx, &mut h);
        assert_eq!(sweep.rto_retransmits, 1, "attempt {attempt} at t={now}");
        assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
        let retx = tx.frames.pop_front().expect("RTO segment");
        let ParsedFrame::Tcp(r) = parse_server_tx(&retx, CLIENT_IP, port) else {
            panic!();
        };
        assert_eq!(r.seq, s_base);
        expected_rto = (expected_rto * 2).min(3000);
        now += expected_rto;
    }
    // 6th timeout exceeds `max_retransmits == 5` -> sends RST and closes slot!
    let abort_sweep = pool.poll_hygiene(now, &mut tx, &mut h);
    assert_eq!(abort_sweep.rto_aborts, 1);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Closed);
    let rst = tx.frames.pop_front().expect("RST emitted on RTO abort");
    let ParsedFrame::Tcp(r) = parse_server_tx(&rst, CLIENT_IP, port) else {
        panic!();
    };
    assert_ne!(r.flags & TCP_RST, 0);
}

#[test]
fn sequence_number_wraparound_across_u32_max() {
    static FIXED_ISN: AtomicU32 = AtomicU32::new(0xFFFF_FFD0);
    fn fixed_isn() -> u32 {
        FIXED_ISN.load(Ordering::Relaxed)
    }

    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.rx_buf_size = 4096;
    cfg.tx_buf_size = 8192;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.isn_fn = Some(fixed_isn);

    let mut pool = FastTcpPool::new_for_test(cfg);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    let port = 52000;
    let mut c_seq = 0xFFFF_FFE0u32;

    let syn = make_client_tcp_frame(CLIENT_IP, port, c_seq, 0, TCP_SYN, 8192, Some(1000), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let sa_seq = pop_synack_seq(&mut tx, CLIENT_IP, port);
    assert_eq!(sa_seq, 0xFFFF_FFD0);
    let mut s_nxt = sa_seq.wrapping_add(1);
    c_seq = c_seq.wrapping_add(1);

    let ack = make_client_tcp_frame(CLIENT_IP, port, c_seq, s_nxt, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack, 1, &mut tx, &mut h);

    // Send 8 KiB client -> server and 8 KiB server -> client right across 0xFFFF_FFFF -> 0!
    let client_payload: Vec<u8> = (0..8192).map(|i| ((i * 7 + 3) & 0xff) as u8).collect();
    let server_payload: Vec<u8> = (0..8192).map(|i| ((i * 13 + 5) & 0xff) as u8).collect();

    let mut s_received = Vec::new();
    let mut c_received = Vec::new();
    let mut c_off = 0usize;
    let mut s_off = 0usize;
    let mut now = 10u64;

    while c_off < client_payload.len() || c_received.len() < server_payload.len() {
        if c_off < client_payload.len() {
            let chunk = &client_payload[c_off..(c_off + 500).min(client_payload.len())];
            let f = make_client_tcp_frame(
                CLIENT_IP,
                port,
                c_seq,
                s_nxt,
                TCP_ACK | TCP_PSH,
                8192,
                None,
                chunk,
            );
            pool.on_rx_frame(&f, now, &mut tx, &mut h);
            c_seq = c_seq.wrapping_add(chunk.len() as u32);
            c_off += chunk.len();
        }
        for (_, bytes) in h.rx_chunks.drain(..) {
            s_received.extend_from_slice(&bytes);
        }
        if s_off < server_payload.len() {
            let sent = pool.send_slot(slot, &server_payload[s_off..], now);
            s_off += sent;
        }
        pool.poll_tx(now, &mut tx, &mut h, 16);
        while let Some(frame) = tx.frames.pop_front() {
            let ParsedFrame::Tcp(seg) = parse_server_tx(&frame, CLIENT_IP, port) else {
                panic!();
            };
            if !seg.payload.is_empty() {
                assert_eq!(seg.seq, s_nxt, "wraparound seq mismatch");
                c_received.extend_from_slice(seg.payload);
                s_nxt = s_nxt.wrapping_add(seg.payload.len() as u32);
            }
        }
        // ACK server's latest `s_nxt`.
        let ack_f = make_client_tcp_frame(CLIENT_IP, port, c_seq, s_nxt, TCP_ACK, 8192, None, &[]);
        pool.on_rx_frame(&ack_f, now + 1, &mut tx, &mut h);
        now += 5;
    }

    assert_eq!(s_received, client_payload);
    assert_eq!(c_received, server_payload);
    // Confirm both sequence numbers actually wrapped past 0!
    assert!(c_seq < 0x10000);
    assert!(s_nxt < 0x10000);
}

#[test]
fn zero_window_probe_and_resume_both_modes() {
    for accept_probe_byte in [false, true] {
        let mut pool = make_pool(8, 4096);
        let mut tx = CaptureTx::default();
        let mut h = BufferingHandler;

        let port = 53000 + u16::from(accept_probe_byte);
        let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 0, Some(1000), &[]);
        let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
            panic!();
        };
        let mut s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);

        // Client completes 3WHS with window = 0!
        let ack0 = make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 0, None, &[]);
        pool.on_rx_frame(&ack0, 1, &mut tx, &mut h);

        let payload: Vec<u8> = (0..2500).map(|i| (i % 239) as u8).collect();
        assert_eq!(pool.send_slot_direct(slot, &payload, 10, &mut tx), 2500);
        // Zero window -> nothing transmitted yet!
        assert!(tx.frames.is_empty());

        // Advance past persist_probe_ms (200 ms) -> server emits 1-byte zero-window probe!
        let sweep = pool.poll_hygiene(220, &mut tx, &mut h);
        assert_eq!(sweep.zero_wnd_probes, 1);
        let probe_frame = tx.frames.pop_front().expect("1-byte probe emitted");
        let ParsedFrame::Tcp(probe) = parse_server_tx(&probe_frame, CLIENT_IP, port) else {
            panic!();
        };
        assert_eq!(probe.seq, s_nxt);
        assert_eq!(probe.payload, &payload[..1]);

        let mut received = Vec::new();
        if accept_probe_byte {
            // Mode B: client accepts the 1 probe byte and reopens window!
            received.extend_from_slice(probe.payload);
            s_nxt = s_nxt.wrapping_add(1);
            let win_open =
                make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 4096, None, &[]);
            pool.on_rx_frame(&win_open, 230, &mut tx, &mut h);
        } else {
            // Mode A: client rejected probe while wnd==0, then reopens window with ACK=s_nxt!
            let still_zero =
                make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 0, None, &[]);
            pool.on_rx_frame(&still_zero, 225, &mut tx, &mut h);
            let win_open =
                make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 4096, None, &[]);
            pool.on_rx_frame(&win_open, 230, &mut tx, &mut h);
        }

        // Flush remaining stream and verify byte-for-byte integrity!
        pool.poll_tx(230, &mut tx, &mut h, 16);
        while let Some(f) = tx.frames.pop_front() {
            let ParsedFrame::Tcp(seg) = parse_server_tx(&f, CLIENT_IP, port) else {
                panic!();
            };
            assert_eq!(seg.seq, s_nxt);
            received.extend_from_slice(seg.payload);
            s_nxt = s_nxt.wrapping_add(seg.payload.len() as u32);
        }
        assert_eq!(received, payload);
    }
}

#[test]
fn bulk_1mib_transfer_over_lossy_reordering_loopback() {
    const TOTAL_BYTES: usize = 1024 * 1024; // 1 MiB
    let source: Vec<u8> = (0..TOTAL_BYTES)
        .map(|i| ((i.wrapping_mul(31) ^ (i >> 7)) & 0xff) as u8)
        .collect();

    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 16;
    cfg.rx_buf_size = 2048;
    cfg.tx_buf_size = 14600; // 10 MSS bulk window
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.initial_rto_ms = 50;
    cfg.max_retransmits = 10;
    cfg.hygiene.active_stall_timeout_ms = 30_000;
    cfg.hygiene.max_active_request_ms = 0;

    let mut pool = FastTcpPool::new_for_test(cfg);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let client_port = 54000;
    let c_seq = 0x2000_0001u32;

    // 3WHS
    let syn = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq - 1,
        0,
        TCP_SYN,
        32768,
        Some(DEFAULT_MSS),
        &[],
    );
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let mut client_rcv_nxt = pop_synack_seq(&mut tx, CLIENT_IP, client_port).wrapping_add(1);
    let ack = make_client_tcp_frame(
        CLIENT_IP,
        client_port,
        c_seq,
        client_rcv_nxt,
        TCP_ACK,
        32768,
        None,
        &[],
    );
    pool.on_rx_frame(&ack, 1, &mut tx, &mut h);
    pool.mark_handshake_done(slot, false, 1);

    let mut sent_off = 0usize;
    let mut received = Vec::with_capacity(TOTAL_BYTES);
    let mut client_done = false;
    let mut now = 10u64;
    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_rand = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    let mut wire_packets: Vec<Vec<u8>> = Vec::new();
    let mut dropped_pkts = 0usize;
    let mut reordered_pairs = 0usize;

    for _tick in 0..200_000 {
        // Feed server TX ring from 1 MiB source.
        if sent_off < source.len() {
            let n = pool.send_slot(slot, &source[sent_off..], now);
            sent_off += n;
            if sent_off == source.len() {
                pool.close_slot_at(slot, now);
            }
        }

        // Server TX + hygiene (handles RTO & fast retransmit).
        pool.poll_tx(now, &mut tx, &mut h, 16);
        pool.poll_hygiene(now, &mut tx, &mut h);

        while let Some(f) = tx.frames.pop_front() {
            // ~3% random packet drop on the wire!
            if (next_rand() % 100) < 3 {
                dropped_pkts += 1;
                continue;
            }
            wire_packets.push(f);
        }

        // ~4% chance to swap adjacent in-flight packets (reordering!).
        if wire_packets.len() >= 2 && (next_rand() % 100) < 4 {
            let last = wire_packets.len() - 1;
            wire_packets.swap(last - 1, last);
            reordered_pairs += 1;
        }

        // Client receives frames in wire order and replies with strict cumulative ACKs.
        for frame in wire_packets.drain(..) {
            let ParsedFrame::Tcp(seg) = parse_server_tx(&frame, CLIENT_IP, client_port) else {
                panic!("corrupt server frame in 1 MiB transfer");
            };
            assert_eq!(seg.flags & TCP_RST, 0, "unexpected RST during 1 MiB transfer");

            if seg.seq == client_rcv_nxt {
                if !seg.payload.is_empty() {
                    received.extend_from_slice(seg.payload);
                    client_rcv_nxt = client_rcv_nxt.wrapping_add(seg.payload.len() as u32);
                }
                if (seg.flags & TCP_FIN) != 0 {
                    client_rcv_nxt = client_rcv_nxt.wrapping_add(1);
                    client_done = true;
                }
            } else if bao_tcp_fast::seq_lt(seg.seq, client_rcv_nxt) {
                let overlap = client_rcv_nxt.wrapping_sub(seg.seq) as usize;
                if overlap < seg.payload.len() {
                    let fresh = &seg.payload[overlap..];
                    received.extend_from_slice(fresh);
                    client_rcv_nxt = client_rcv_nxt.wrapping_add(fresh.len() as u32);
                }
                if overlap <= seg.payload.len() && (seg.flags & TCP_FIN) != 0 {
                    client_rcv_nxt = client_rcv_nxt.wrapping_add(1);
                    client_done = true;
                }
            }
            // Reply with cumulative ACK (triggers dup-ACKs on drops/reordering!).
            let ack_flags = if client_done {
                TCP_FIN | TCP_ACK
            } else {
                TCP_ACK
            };
            let c_ack = make_client_tcp_frame(
                CLIENT_IP,
                client_port,
                c_seq,
                client_rcv_nxt,
                ack_flags,
                32768,
                None,
                &[],
            );
            pool.on_rx_frame(&c_ack, now + 1, &mut tx, &mut h);
        }

        if client_done && pool.active_conns() == 0 {
            break;
        }
        now += 5;
    }

    assert_eq!(received.len(), TOTAL_BYTES, "did not receive full 1 MiB");
    assert_eq!(received, source, "1 MiB payload mismatch!");
    assert_eq!(pool.active_conns(), 0, "slot should cleanly close");
    assert!(dropped_pkts > 10, "expected real drops ({dropped_pkts})");
    assert!(reordered_pairs > 0, "expected reorderings");
    let c = pool.counters();
    assert!(
        c.fast_retransmits + c.rto_retransmits > 0,
        "expected retransmits to recover loss"
    );
}

#[test]
fn security_rfc5961_and_adversarial_packet_rejection() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let port = 55000;
    let c_seq = 10_000u32;

    // 1. Open a legitimate connection.
    let syn = make_client_tcp_frame(CLIENT_IP, port, c_seq, 0, TCP_SYN, 8192, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 100, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    let ack = make_client_tcp_frame(CLIENT_IP, port, c_seq + 1, s_nxt, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack, 101, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);

    // 2. RFC 5961 Blind RST Injection:
    // 2a. Out-of-window RST -> silently rejected!
    let bad_rst_oow =
        make_client_tcp_frame(CLIENT_IP, port, c_seq + 99_999, s_nxt, TCP_RST, 0, None, &[]);
    pool.on_rx_frame(&bad_rst_oow, 110, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    assert!(tx.frames.is_empty());

    // 2b. In-window non-exact RST -> rejected + Challenge ACK emitted (rate-limited)!
    let bad_rst_inw =
        make_client_tcp_frame(CLIENT_IP, port, c_seq + 50, s_nxt, TCP_RST, 0, None, &[]);
    pool.on_rx_frame(&bad_rst_inw, 120, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    assert_eq!(tx.frames.len(), 1);
    tx.frames.clear();

    // Second in-window RST within 200 ms cooldown -> suppressed (no amplification!).
    pool.on_rx_frame(&bad_rst_inw, 150, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    assert!(tx.frames.is_empty());

    // 2c. In-window SYN on Established -> Challenge ACK after cooldown, connection survives!
    let inw_syn =
        make_client_tcp_frame(CLIENT_IP, port, c_seq + 10, 0, TCP_SYN, 8192, None, &[]);
    pool.on_rx_frame(&inw_syn, 400, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 2);
    tx.frames.clear();

    // 2d. Exact `seq == rcv_nxt` RST -> accepted and tears down slot!
    let exact_rst =
        make_client_tcp_frame(CLIENT_IP, port, c_seq + 1, s_nxt, TCP_RST, 0, None, &[]);
    pool.on_rx_frame(&exact_rst, 410, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Closed);

    // 3. Adversarial malformed packets: bad checksums, fragments, bad source IPs, bad flags.
    let valid_syn = make_client_tcp_frame(CLIENT_IP, 55001, 1, 0, TCP_SYN, 4096, Some(1460), &[]);

    // Bad TCP checksum
    let mut bad_tcp_ck = valid_syn.clone();
    let last = bad_tcp_ck.len() - 1;
    bad_tcp_ck[last] ^= 0x01;
    assert_eq!(
        pool.on_rx_frame(&bad_tcp_ck, 500, &mut tx, &mut h),
        RxOutcome::Ignored(RxReject::BadTcpChecksum)
    );

    // Bad IPv4 checksum
    let mut bad_ip_ck = valid_syn.clone();
    bad_ip_ck[24] ^= 0x80;
    assert_eq!(
        pool.on_rx_frame(&bad_ip_ck, 500, &mut tx, &mut h),
        RxOutcome::Ignored(RxReject::BadIpv4Checksum)
    );

    // IPv4 Fragment (MF=1)
    let mut frag_mf = valid_syn.clone();
    frag_mf[20] = 0x20; // MF=1
    assert_eq!(
        pool.on_rx_frame(&frag_mf, 500, &mut tx, &mut h),
        RxOutcome::Ignored(RxReject::Ipv4Fragment)
    );

    // IPv4 Fragment (non-zero offset)
    let mut frag_off = valid_syn.clone();
    frag_off[21] = 0x08;
    assert_eq!(
        pool.on_rx_frame(&frag_off, 500, &mut tx, &mut h),
        RxOutcome::Ignored(RxReject::Ipv4Fragment)
    );

    // Spoofed / LAND / broadcast / multicast source IPs
    for bad_ip in [
        [0, 0, 0, 0],
        [255, 255, 255, 255],
        [10, 0, 0, 255], // directed subnet broadcast
        [224, 0, 0, 1],  // multicast
        SERVER_IP,       // LAND attack
    ] {
        let f = make_client_tcp_frame(bad_ip, 55002, 1, 0, TCP_SYN, 4096, None, &[]);
        assert_eq!(
            pool.on_rx_frame(&f, 500, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadSourceIp),
            "expected BadSourceIp for {bad_ip:?}"
        );
    }

    // Invalid flag combos: SYN|FIN, SYN|RST, NULL
    for bad_flags in [TCP_SYN | TCP_FIN, TCP_SYN | TCP_RST, 0] {
        let f = make_client_tcp_frame(CLIENT_IP, 55003, 1, 0, bad_flags, 4096, None, &[]);
        assert_eq!(
            pool.on_rx_frame(&f, 500, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadTcpHeader)
        );
    }

    // Truncated frames 0..=53 bytes must never panic.
    for len in 0..valid_syn.len() {
        let _ = pool.on_rx_frame(&valid_syn[..len], 500, &mut tx, &mut h);
    }
}

#[test]
fn syn_flood_gate_slowloris_and_lru_eviction() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 16;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.hygiene = HygieneConfig {
        max_syn_received: 4,
        syn_rcvd_timeout_ms: 1500,
        syn_rcvd_timeout_high_ms: 350,
        pre_clienthello_timeout_ms: 750,
        handshake_timeout_ms: 3000,
        keepalive_idle_low_ms: 8000,
        keepalive_idle_high_ms: 1500,
        lru_evict_pct: 75, // evict down to 12/16
        ..HygieneConfig::default()
    };

    let mut pool = FastTcpPool::new_for_test(cfg);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 1. SYN flood past `max_syn_received == 4`: first 4 accepted, next 10 dropped silently!
    for i in 0..14u16 {
        let syn = make_client_tcp_frame(CLIENT_IP, 60000 + i, 100 + i as u32, 0, TCP_SYN, 4096, Some(1460), &[]);
        let out = pool.on_rx_frame(&syn, 100, &mut tx, &mut h);
        if i < 4 {
            assert!(matches!(out, RxOutcome::TcpSlot(_)));
        } else {
            assert_eq!(out, RxOutcome::SynDroppedOverload);
        }
    }
    assert_eq!(pool.syn_rcvd_count(), 4);
    assert_eq!(pool.counters().syn_dropped_overload, 10);

    // TCP-03: With 4/4 SYN_RCVD slots full (100% SYN pressure), adaptive timeout tightens to 350 ms!
    let sweep = pool.poll_hygiene(450, &mut tx, &mut h);
    assert_eq!(sweep.reaped_syn_rcvd, 4);
    assert_eq!(pool.syn_rcvd_count(), 0);
    assert_eq!(pool.active_conns(), 0);

    // 2. Fill 15 of 16 slots as KeepAliveIdle at staggered timestamps, verify LRU evicts oldest 3!
    tx.frames.clear();
    let mut slots = Vec::new();
    for i in 0..15u16 {
        let t = 2000 + i as u64 * 10;
        let port = 61000 + i;
        let syn = make_client_tcp_frame(CLIENT_IP, port, 10, 0, TCP_SYN, 8192, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, t, &mut tx, &mut h) else {
            panic!();
        };
        let sa_seq = pop_synack_seq(&mut tx, CLIENT_IP, port);
        let ack = make_client_tcp_frame(
            CLIENT_IP,
            port,
            11,
            sa_seq.wrapping_add(1),
            TCP_ACK,
            8192,
            None,
            &[],
        );
        pool.on_rx_frame(&ack, t + 1, &mut tx, &mut h);
        pool.mark_handshake_done(s, false, t + 1);
        pool.mark_keepalive_idle(s, t + 1);
        slots.push(s);
    }
    assert_eq!(pool.active_conns(), 15);
    let sweep2 = pool.poll_hygiene(2200, &mut tx, &mut h);
    assert_eq!(sweep2.lru_evictions, 3);
    assert_eq!(pool.active_conns(), 12);
    // Verify the 3 oldest slots (0, 1, 2) were evicted while newer slots survived!
    for &old_s in &slots[..3] {
        assert_eq!(pool.slot(old_s).unwrap().state(), TcpState::Closed);
    }
    for &new_s in &slots[3..] {
        assert_eq!(pool.slot(new_s).unwrap().state(), TcpState::Established);
    }
}

#[test]
fn hash_table_churn_and_random_packet_fuzz_zero_panics() {
    // 1. Hash table heavy churn verifying backward-shift deletion never loses keys.
    let mut tbl = ConnHashTable::new(128, 0x1122_3344_5566_7788);
    let mut keys: Vec<Option<(u32, u16)>> = vec![None; 128];
    let mut rng = 0xCAFE_BABE_1234_5678u64;
    let mut next = || {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        rng
    };

    for step in 0..10_000u32 {
        let slot = (next() as usize) % 128;
        if let Some((ip, port)) = keys[slot].take() {
            let removed = tbl.remove(ip, port, slot, |s| keys[s].unwrap());
            assert!(removed, "failed to remove slot {slot} at step {step}");
        } else {
            let ip = 0x0A00_0000 | ((step & 0xFFFF) + 1);
            let port = ((step.wrapping_mul(37) % 60000) + 1024) as u16;
            // Ensure unique key across active slots.
            if keys.iter().all(|k| *k != Some((ip, port))) {
                assert!(tbl.insert(ip, port, slot));
                keys[slot] = Some((ip, port));
            }
        }
        // Spot-check lookups every 200 steps.
        if step % 200 == 0 {
            for (s, k) in keys.iter().enumerate() {
                if let Some((ip, port)) = *k {
                    let found = tbl.lookup(ip, port, |cand| keys[cand] == Some((ip, port)));
                    assert_eq!(found, Some(s));
                }
            }
        }
    }

    // 2. Random mutated packet fuzzing (20,000 frames) -> ZERO panics!
    let mut pool = make_pool(32, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let mut buf = [0u8; 256];
    for iter in 0..20_000u64 {
        let len = (next() as usize) % buf.len();
        for b in &mut buf[..len] {
            *b = (next() >> 32) as u8;
        }
        // Half the time, bias towards IPv4/TCP EtherType & valid checksums to reach deeper branches!
        if iter % 2 == 0 && len >= 54 {
            buf[12] = 0x08;
            buf[13] = 0x00;
            buf[14] = 0x45;
            let ip_len = (len - 14) as u16;
            buf[16..18].copy_from_slice(&ip_len.to_be_bytes());
            buf[20] = 0x40;
            buf[21] = 0x00;
            buf[23] = IP_PROTO_TCP;
            buf[26..30].copy_from_slice(&CLIENT_IP);
            buf[30..34].copy_from_slice(&SERVER_IP);
            buf[24] = 0;
            buf[25] = 0;
            let ip_ck = ipv4_header_checksum(&buf[14..34], rfc1071_sum_safe).to_be_bytes();
            buf[24] = ip_ck[0];
            buf[25] = ip_ck[1];
            buf[36..38].copy_from_slice(&SERVER_PORT.to_be_bytes());
            buf[50] = 0;
            buf[51] = 0;
            let tcp_ck = tcp_checksum(
                ipv4_to_u32(CLIENT_IP),
                ipv4_to_u32(SERVER_IP),
                &buf[34..len],
                rfc1071_sum_safe,
            )
            .to_be_bytes();
            buf[50] = tcp_ck[0];
            buf[51] = tcp_ck[1];
        }
        let _ = pool.on_rx_frame(&buf[..len], iter, &mut tx, &mut h);
        tx.frames.clear();
        if iter % 500 == 0 {
            let _ = pool.poll_hygiene(iter, &mut tx, &mut h);
            tx.frames.clear();
        }
    }
    let mem = pool.memory_breakdown();
    assert_eq!(mem.num_sockets, 32);
    assert!(mem.slot_struct_bytes <= 128, "slot struct should stay compact: {} B", mem.slot_struct_bytes);
}

#[test]
fn ooo_rx_partial_overlap_and_tx_full_backpressure() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    let port = 56000;
    let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 8192, Some(1000), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    let ack = make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack, 1, &mut tx, &mut h);
    pool.mark_handshake_done(slot, false, 1);

    // 1. Out-of-order future segment (`seq = 111 > rcv_nxt = 101`) -> immediate dup-ACK for 101!
    let ooo = make_client_tcp_frame(CLIENT_IP, port, 111, s_nxt, TCP_ACK, 8192, None, b"FUTURE");
    pool.on_rx_frame(&ooo, 5, &mut tx, &mut h);
    assert!(h.rx_chunks.is_empty());
    let dup_ack_raw = tx.frames.pop_front().expect("immediate dup-ACK on OOO");
    let ParsedFrame::Tcp(da) = parse_server_tx(&dup_ack_raw, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(da.ack, 101);

    // 2. First 10 bytes arrive in order (`101..111`).
    let first = make_client_tcp_frame(
        CLIENT_IP,
        port,
        101,
        s_nxt,
        TCP_ACK | TCP_PSH,
        8192,
        None,
        b"0123456789",
    );
    pool.on_rx_frame(&first, 6, &mut tx, &mut h);
    assert_eq!(h.rx_chunks.last().unwrap().1, b"0123456789");

    // 3. Partially overlapping retransmit (`106..117` = `"56789ABCDEF"`):
    //    must deliver ONLY the fresh suffix `"ABCDEF"`!
    let overlap = make_client_tcp_frame(
        CLIENT_IP,
        port,
        106,
        s_nxt,
        TCP_ACK | TCP_PSH,
        8192,
        None,
        b"56789ABCDEF",
    );
    pool.on_rx_frame(&overlap, 7, &mut tx, &mut h);
    assert_eq!(h.rx_chunks.last().unwrap().1, b"ABCDEF");
    assert_eq!(pool.slot(slot).unwrap().rcv_nxt(), 117);

    // 4. TxFull backpressure: NIC rejects first attempt, pool retains unsent data & succeeds on retry!
    assert_eq!(pool.send_slot(slot, b"HELLO-RETRY", 10), 11);
    tx.fail_next = true;
    assert_eq!(pool.poll_tx(10, &mut tx, &mut h, 4), 0);
    assert_eq!(pool.counters().tx_full_drops, 1);
    assert_eq!(pool.slot(slot).unwrap().tx_unsent(), 11);
    assert_eq!(pool.slot(slot).unwrap().tx_inflight(), 0);

    // Next poll succeeds without losing a single byte!
    assert_eq!(pool.poll_tx(11, &mut tx, &mut h, 4), 1);
    let sent = tx.frames.pop_front().expect("retried frame");
    let ParsedFrame::Tcp(seg) = parse_server_tx(&sent, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(seg.payload, b"HELLO-RETRY");
    assert_eq!(seg.ack, 117);
}

#[test]
fn slowloris_pre_ch_active_stall_and_abort_for_rst() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.hygiene.pre_clienthello_timeout_ms = 500;
    cfg.hygiene.handshake_timeout_ms = 2000;
    cfg.hygiene.active_stall_timeout_ms = 1000;
    cfg.hygiene.max_active_request_ms = 3000;

    let mut pool = FastTcpPool::new_for_test(cfg);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    let open = |pool: &mut FastTcpPool, tx: &mut CaptureTx, h: &mut ZeroCopyTestHandler, port: u16, t: u64| {
        let syn = make_client_tcp_frame(CLIENT_IP, port, 1, 0, TCP_SYN, 4096, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, t, tx, h) else {
            panic!();
        };
        let sa = pop_synack_seq(tx, CLIENT_IP, port);
        let ack = make_client_tcp_frame(CLIENT_IP, port, 2, sa.wrapping_add(1), TCP_ACK, 4096, None, &[]);
        pool.on_rx_frame(&ack, t, tx, h);
        s
    };

    // Slot A: pre-ClientHello slowloris (never starts handshake) -> reaped at 500 ms.
    let s_pre = open(&mut pool, &mut tx, &mut h, 57001, 100);
    // Slot B: handshake started -> survives 500 ms, reaped at 2000 ms.
    let s_hs = open(&mut pool, &mut tx, &mut h, 57002, 100);
    pool.mark_handshake_started(s_hs);
    // Slot C: Active but stalls -> reaped at 1000 ms.
    let s_stall = open(&mut pool, &mut tx, &mut h, 57003, 100);
    pool.mark_handshake_done(s_stall, false, 100);
    // Slot D: Explicitly aborted via `abort_for_rst_at`.
    let s_rst = open(&mut pool, &mut tx, &mut h, 57004, 100);
    pool.abort_for_rst_at(s_rst, 100);
    assert_eq!(pool.poll_tx(100, &mut tx, &mut h, 8), 1);
    assert_eq!(pool.slot(s_rst).unwrap().state(), TcpState::Closed);
    let rst_f = tx.frames.pop_front().expect("RST from abort_for_rst_at");
    let ParsedFrame::Tcp(rf) = parse_server_tx(&rst_f, CLIENT_IP, 57004) else {
        panic!();
    };
    assert_ne!(rf.flags & TCP_RST, 0);

    // At t=600 (500 ms elapsed): Slot A reaped; B and C still open!
    let sw1 = pool.poll_hygiene(600, &mut tx, &mut h);
    assert_eq!(sw1.reaped_handshakes, 1);
    assert_eq!(pool.slot(s_pre).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.slot(s_hs).unwrap().state(), TcpState::Established);
    assert_eq!(pool.slot(s_stall).unwrap().state(), TcpState::Established);

    // At t=1100 (1000 ms elapsed): Slot C stalled -> reaped; B still open!
    let sw2 = pool.poll_hygiene(1100, &mut tx, &mut h);
    assert_eq!(sw2.reaped_stalled, 1);
    assert_eq!(pool.slot(s_stall).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.slot(s_hs).unwrap().state(), TcpState::Established);

    // At t=2100 (2000 ms elapsed): Slot B handshake timeout -> reaped!
    let sw3 = pool.poll_hygiene(2100, &mut tx, &mut h);
    assert_eq!(sw3.reaped_handshakes, 1);
    assert_eq!(pool.slot(s_hs).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.active_conns(), 0);
}

#[test]
fn memory_breakdown_128_slots_budget() {
    let pool = make_pool(128, 4096);
    let m = pool.memory_breakdown();
    let overhead = m.slots_total_bytes + m.hash_table_bytes + m.tx_scratch_bytes;
    println!(
        "FastTcpPool(128 slots, rx=2048, tx=4096): slot={} B, slots={} B, hash_tbl={} B, tx_scratch={} B, metadata_overhead={} B, total={} B",
        m.slot_struct_bytes,
        m.slots_total_bytes,
        m.hash_table_bytes,
        m.tx_scratch_bytes,
        overhead,
        m.total_bytes
    );
    assert_eq!(m.num_sockets, 128);
    assert_eq!(m.hash_table_bytes, 512);
    assert!(overhead < 18 * 1024, "metadata overhead too high: {overhead} B");
}

// ============================================================================
// Helium #49 Audit Hardening Regression Tests (TCP-01 .. TCP-12)
// ============================================================================

fn make_client_tcp_frame_with_mac(
    src_mac: [u8; 6],
    src_ip: [u8; 4],
    src_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    mss: Option<u16>,
    payload: &[u8],
) -> Vec<u8> {
    let mut buf = AlignedTxBuf::new();
    let hdr = TcpTxHeader {
        dst_mac: SERVER_MAC,
        dst_ip: ipv4_to_u32(SERVER_IP),
        dst_port: SERVER_PORT,
        seq,
        ack,
        flags,
        window,
        mss_opt: mss,
        ip_id: 77,
    };
    let len = build_tcp_frame_parts(
        &mut buf,
        src_mac,
        ipv4_to_u32(src_ip),
        src_port,
        &hdr,
        payload,
        &[],
        rfc1071_sum_safe,
    );
    buf.frame(len).to_vec()
}

#[test]
fn tcp_01_off_path_mac_hijack_rejected_until_validated() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let attacker_mac = [0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x66];
    let new_gw_mac = [0x02, 0x00, 0x00, 0x00, 0xAA, 0xBB];
    let port = 58001;

    // 1. SYN pins CLIENT_MAC.
    let syn = make_client_tcp_frame(CLIENT_IP, port, 1000, 0, TCP_SYN, 8192, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), CLIENT_MAC);

    // 2. Spoofed bad-ACK in SynRcvd from attacker MAC must NOT overwrite peer_mac!
    let spoof_syn = make_client_tcp_frame_with_mac(
        attacker_mac,
        CLIENT_IP,
        port,
        1001,
        s_nxt.wrapping_add(999),
        TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&spoof_syn, 11, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), CLIENT_MAC);
    // RST reply must go to pinned CLIENT_MAC, NOT attacker_mac!
    let rst = tx.frames.pop_front().unwrap();
    assert_eq!(&rst[0..6], &CLIENT_MAC);

    // 3. Legitimate 3WHS ACK establishes connection.
    let ack = make_client_tcp_frame(CLIENT_IP, port, 1001, s_nxt, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&ack, 12, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);

    // 4. Spoofed packets from attacker_mac (out-of-window ACK, in-window bad RST, unsent ACK)
    //    must NEVER overwrite peer_mac!
    let spoof_oow = make_client_tcp_frame_with_mac(
        attacker_mac,
        CLIENT_IP,
        port,
        1001 + 50_000,
        s_nxt,
        TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&spoof_oow, 20, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), CLIENT_MAC);

    let spoof_rst = make_client_tcp_frame_with_mac(
        attacker_mac,
        CLIENT_IP,
        port,
        1001 + 10,
        s_nxt,
        TCP_RST,
        0,
        None,
        &[],
    );
    pool.on_rx_frame(&spoof_rst, 300, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), CLIENT_MAC);

    let spoof_bad_ack = make_client_tcp_frame_with_mac(
        attacker_mac,
        CLIENT_IP,
        port,
        1001,
        s_nxt.wrapping_add(500),
        TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&spoof_bad_ack, 600, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), CLIENT_MAC);

    // 5. Valid in-window + valid-ACK segment from a legitimately rotated gateway MAC DOES update peer_mac.
    let legit_gw = make_client_tcp_frame_with_mac(
        new_gw_mac,
        CLIENT_IP,
        port,
        1001,
        s_nxt,
        TCP_ACK,
        8192,
        None,
        b"hi",
    );
    pool.on_rx_frame(&legit_gw, 700, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().peer_mac(), new_gw_mac);
}

#[test]
fn tcp_02_rfc9293_seq_acceptability_and_syn_rcvd_seq() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let port = 58002;

    // 1. SynRcvd: ACK with exact `seg.ack == snd_nxt` but wrong `seg.seq != rcv_nxt` MUST be rejected!
    let syn = make_client_tcp_frame(CLIENT_IP, port, 5000, 0, TCP_SYN, 8192, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);

    let bad_seq_ack =
        make_client_tcp_frame(CLIENT_IP, port, 5000 + 42, s_nxt, TCP_ACK, 0, None, &[]);
    pool.on_rx_frame(&bad_seq_ack, 15, &mut tx, &mut h);
    assert_eq!(
        pool.slot(slot).unwrap().state(),
        TcpState::SynRcvd,
        "must not complete 3WHS with wrong seg.seq"
    );
    assert_eq!(pool.slot(slot).unwrap().snd_wnd(), 8192, "must not latch bogus window");
    assert_eq!(pool.counters().rx_dropped_unacceptable_seq, 1);
    assert_eq!(tx.frames.len(), 1, "rate-limited ACK emitted");
    tx.frames.clear();

    // Legitimate 3WHS completes cleanly.
    let good_ack = make_client_tcp_frame(CLIENT_IP, port, 5001, s_nxt, TCP_ACK, 8192, None, &[]);
    pool.on_rx_frame(&good_ack, 20, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);

    // Send 100 bytes so `snd_una < snd_nxt`.
    assert_eq!(pool.send_slot_direct(slot, &[0xAB; 100], 25, &mut tx), 100);
    tx.frames.clear();

    // 2. Established: out-of-window ACK carrying `ack = s_nxt + 100` and `window = 0` MUST be rejected
    //    by RFC 9293 §3.10.7.4 Step 1 BEFORE `process_ack()`!
    let blind_ack = make_client_tcp_frame(
        CLIENT_IP,
        port,
        5001 + 10_000,
        s_nxt.wrapping_add(100),
        TCP_ACK,
        0,
        None,
        &[],
    );
    pool.on_rx_frame(&blind_ack, 300, &mut tx, &mut h);
    assert_eq!(
        pool.slot(slot).unwrap().snd_una(),
        s_nxt,
        "out-of-window segment must NOT advance SND.UNA"
    );
    assert_eq!(
        pool.slot(slot).unwrap().snd_wnd(),
        8192,
        "out-of-window segment must NOT shrink SND.WND to 0"
    );
    assert_eq!(pool.counters().rx_dropped_unacceptable_seq, 2);
}

#[test]
fn tcp_03_idle_syn_flood_tightens_syn_timeout_immediately() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 128; // max_syn_received auto = 32
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x1111_2222_3333_4444;
    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 24 SYNs out of 32 max_syn (syn_pressure_pct = 75%), while overall pool util is only 24/128 = 18%!
    for i in 0..24u16 {
        let syn = make_client_tcp_frame(CLIENT_IP, 41000 + i, 100 + i as u32, 0, TCP_SYN, 4096, Some(1460), &[]);
        assert!(matches!(
            pool.on_rx_frame(&syn, 1000, &mut tx, &mut h),
            RxOutcome::TcpSlot(_)
        ));
    }
    assert_eq!(pool.utilization_pct(), 18);
    assert_eq!(pool.syn_rcvd_count(), 24);

    // At t = 1350 ms (350 ms elapsed < normal 1500 ms), syn_pressure_pct (75%) MUST tighten timeout to 350 ms!
    let sweep = pool.poll_hygiene(1350, &mut tx, &mut h);
    assert_eq!(sweep.reaped_syn_rcvd, 24);
    assert_eq!(pool.syn_rcvd_count(), 0);
}

#[test]
fn tcp_04_zero_random_seed_rejected_fail_closed() {
    let cfg = FastTcpConfig::default();
    assert_eq!(cfg.random_seed, 0);
    assert!(matches!(
        FastTcpPool::new(cfg),
        Err(ConfigError::ZeroRandomSeed)
    ));
    let pool = FastTcpPool::new_for_test(cfg);
    assert_eq!(pool.num_sockets(), 128);
}

#[test]
fn tcp_05_halfsiphash_hash_peer_keyed_and_avalanche() {
    let h1 = hash_peer(0x1111_2222, 0x3333_4444, 0x0A00_0001, 443);
    let h2 = hash_peer(0x1111_2223, 0x3333_4444, 0x0A00_0001, 443);
    let h3 = hash_peer(0x1111_2222, 0x3333_4444, 0x0A00_0002, 443);
    let h4 = hash_peer(0x1111_2222, 0x3333_4444, 0x0A00_0001, 444);
    assert_ne!(h1, h2);
    assert_ne!(h1, h3);
    assert_ne!(h1, h4);
    // Verify non-linear avalanche: flipping 1 bit changes many bits in output.
    assert!(((h1 ^ h3) as u32).count_ones() >= 6);
    assert!(((h1 ^ h4) as u32).count_ones() >= 6);
}

#[test]
fn tcp_06_pre_clienthello_cap_enforced_and_non_zero_default() {
    assert_eq!(HygieneConfig::default().pre_clienthello_timeout_ms, 1_000);

    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 16;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x5555_6666_7777_8888;
    cfg.hygiene.max_pre_ch_slots = 2;

    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let do_3whs = |pool: &mut FastTcpPool, tx: &mut CaptureTx, h: &mut BufferingHandler, port: u16| {
        let syn = make_client_tcp_frame(CLIENT_IP, port, 10, 0, TCP_SYN, 4096, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, 100, tx, h) else {
            panic!();
        };
        let sa = pop_synack_seq(tx, CLIENT_IP, port);
        let ack = make_client_tcp_frame(CLIENT_IP, port, 11, sa.wrapping_add(1), TCP_ACK, 4096, None, &[]);
        pool.on_rx_frame(&ack, 101, tx, h);
        s
    };

    let s1 = do_3whs(&mut pool, &mut tx, &mut h, 59001);
    let s2 = do_3whs(&mut pool, &mut tx, &mut h, 59002);
    assert_eq!(pool.pre_ch_count(), 2);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Established);
    assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Established);

    // 3rd connection completing 3WHS hits `max_pre_ch_slots == 2` -> immediately RST & shed!
    let s3 = do_3whs(&mut pool, &mut tx, &mut h, 59003);
    assert_eq!(pool.slot(s3).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.pre_ch_count(), 2);
    assert_eq!(pool.counters().pre_ch_dropped_overload, 1);
    let rst = tx.frames.pop_front().expect("RST sent on pre-CH overload");
    let ParsedFrame::Tcp(r) = parse_server_tx(&rst, CLIENT_IP, 59003) else {
        panic!();
    };
    assert_ne!(r.flags & TCP_RST, 0);

    // Starting TLS handshake on s1 frees a pre-CH slot so the next 3WHS succeeds!
    pool.mark_handshake_started(s1);
    assert_eq!(pool.pre_ch_count(), 1);
    let s4 = do_3whs(&mut pool, &mut tx, &mut h, 59004);
    assert_eq!(pool.slot(s4).unwrap().state(), TcpState::Established);
    assert_eq!(pool.pre_ch_count(), 2);
}

#[test]
fn tcp_07_rfc6528_isn_monotonic_same_4tuple_and_keyed() {
    let mut g1 = IsnGenerator::new(0xAAAA_BBBB_CCCC_DDDD);
    let mut g2 = IsnGenerator::new(0x1111_2222_3333_4444);
    let lip = ipv4_to_u32(SERVER_IP);
    let rip = ipv4_to_u32(CLIENT_IP);

    // Same 4-tuple at same timestamp: `F(secret, 4-tuple)` is constant, so ISN advances by exact `+64`!
    let a = g1.generate(lip, 443, rip, 50000, 1000);
    let b = g1.generate(lip, 443, rip, 50000, 1000);
    assert_eq!(b.wrapping_sub(a), 64);

    // Same 4-tuple +10 ms later: advances by `10 * 250 + 64 = 2564`!
    let c = g1.generate(lip, 443, rip, 50000, 1010);
    assert_eq!(c.wrapping_sub(b), 10 * 250 + 64);

    // Different seed or different 4-tuple produces completely unrelated PRF offset!
    let d = g2.generate(lip, 443, rip, 50000, 1000);
    let e = g1.generate(lip, 443, rip, 50001, 1000);
    assert_ne!(a, d);
    assert_ne!(a.wrapping_sub(e), 64);
}

#[test]
fn tcp_08_fin_wait2_tx_full_defers_release_and_dup_fin_reacked() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    // Case A: FinWait2 receives peer FIN while NIC is TxFull -> must NOT release until final ACK sends!
    let p1 = 58101;
    let syn = make_client_tcp_frame(CLIENT_IP, p1, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s1) = pool.on_rx_frame(&syn, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s1_nxt = pop_synack_seq(&mut tx, CLIENT_IP, p1).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p1, 101, s1_nxt, TCP_ACK, 4096, None, &[]),
        11,
        &mut tx,
        &mut h,
    );
    pool.close_slot_at(s1, 12);
    pool.poll_tx(12, &mut tx, &mut h, 4);
    tx.frames.clear();
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p1, 101, s1_nxt + 1, TCP_ACK, 4096, None, &[]),
        15,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::FinWait2);

    // NIC rejects final ACK on FIN receipt -> slot stays alive with pending ACK!
    tx.fail_next = true;
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p1, 101, s1_nxt + 1, TCP_FIN | TCP_ACK, 4096, None, &[]),
        20,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::FinWait2);
    assert!(h.closed.is_empty());

    // Next poll_tx transmits the final ACK and ONLY THEN releases the slot!
    assert_eq!(pool.poll_tx(21, &mut tx, &mut h, 4), 1);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed);
    assert_eq!(h.closed, vec![s1]);
    let ack_f = tx.frames.pop_front().expect("deferred final ACK");
    let ParsedFrame::Tcp(af) = parse_server_tx(&ack_f, CLIENT_IP, p1) else {
        panic!();
    };
    assert_eq!(af.ack, 102);

    // Case B: Duplicate retransmitted peer FIN in CloseWait & LastAck is always re-ACKed!
    let p2 = 58102;
    let syn2 = make_client_tcp_frame(CLIENT_IP, p2, 200, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s2) = pool.on_rx_frame(&syn2, 30, &mut tx, &mut h) else {
        panic!();
    };
    let s2_nxt = pop_synack_seq(&mut tx, CLIENT_IP, p2).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p2, 201, s2_nxt, TCP_ACK, 4096, None, &[]),
        31,
        &mut tx,
        &mut h,
    );
    let peer_fin =
        make_client_tcp_frame(CLIENT_IP, p2, 201, s2_nxt, TCP_FIN | TCP_ACK, 4096, None, &[]);
    pool.on_rx_frame(&peer_fin, 32, &mut tx, &mut h);
    assert_eq!(pool.slot(s2).unwrap().state(), TcpState::CloseWait);
    pool.poll_tx(32, &mut tx, &mut h, 4);
    tx.frames.clear();

    // Peer retransmits FIN in CloseWait -> must get an ACK for 202!
    pool.on_rx_frame(&peer_fin, 33, &mut tx, &mut h);
    let reack1 = tx.frames.pop_front().expect("re-ACK for dup FIN in CloseWait");
    let ParsedFrame::Tcp(ra1) = parse_server_tx(&reack1, CLIENT_IP, p2) else {
        panic!();
    };
    assert_eq!(ra1.ack, 202);

    // Move to LastAck and retransmit FIN within 50 ms cooldown -> suppressed (`LOW-03`)!
    pool.close_slot_at(s2, 34);
    pool.poll_tx(34, &mut tx, &mut h, 4);
    tx.frames.clear();
    pool.on_rx_frame(&peer_fin, 35, &mut tx, &mut h);
    assert!(tx.frames.is_empty(), "dup FIN within 50 ms cooldown must be rate-limited");

    // Once 50 ms cooldown expires (t=90), dup FIN in LastAck MUST get an ACK for 202!
    pool.on_rx_frame(&peer_fin, 90, &mut tx, &mut h);
    let reack2 = tx.frames.pop_front().expect("re-ACK for dup FIN in LastAck");
    let ParsedFrame::Tcp(ra2) = parse_server_tx(&reack2, CLIENT_IP, p2) else {
        panic!();
    };
    assert_eq!(ra2.ack, 202);
}

#[test]
fn tcp_10_challenge_ack_rate_limited_at_t0() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let port = 58200;

    let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(_) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 4096, None, &[]),
        0,
        &mut tx,
        &mut h,
    );

    let bad_rst = make_client_tcp_frame(CLIENT_IP, port, 110, s_nxt, TCP_RST, 0, None, &[]);
    // 1st at t=0 -> emitted!
    pool.on_rx_frame(&bad_rst, 0, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    tx.frames.clear();

    // 2nd at t=0 and 3rd at t=100 -> rate-limited!
    pool.on_rx_frame(&bad_rst, 0, &mut tx, &mut h);
    pool.on_rx_frame(&bad_rst, 100, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    assert!(tx.frames.is_empty());

    // 4th at t=200 -> cooldown expired, emitted!
    pool.on_rx_frame(&bad_rst, 200, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 2);
}

#[test]
fn tcp_11_extra_src_ip_and_tcp_flag_validation() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 0.0.0.0/8 and 127.0.0.0/8 rejected when local IP is 10.0.0.2.
    for bad_ip in [[0, 1, 2, 3], [0, 255, 255, 254], [127, 0, 0, 1], [127, 1, 2, 3]] {
        let f = make_client_tcp_frame(bad_ip, 58300, 1, 0, TCP_SYN, 4096, None, &[]);
        assert_eq!(
            pool.on_rx_frame(&f, 10, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadSourceIp),
            "expected BadSourceIp for {bad_ip:?}"
        );
    }

    // ECN/CWR-only flags (`0x40`, `0x80`, `0xC0`) -> `base_flags == 0` rejected; `FIN|RST` rejected.
    for bad_flags in [0x40u8, 0x80, 0xC0, TCP_FIN | TCP_RST] {
        let f = make_client_tcp_frame(CLIENT_IP, 58301, 1, 0, bad_flags, 4096, None, &[]);
        assert_eq!(
            pool.on_rx_frame(&f, 10, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadTcpHeader),
            "expected BadTcpHeader for flags=0x{bad_flags:02x}"
        );
    }
}

#[test]
fn tcp_12_rto_tx_full_does_not_burn_retrans_count() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x9999_AAAA_BBBB_CCCC;
    cfg.max_retransmits = 2;
    cfg.hygiene.active_stall_timeout_ms = 20_000;

    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let port = 58400;

    let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 8192, Some(1000), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let s_base = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 101, s_base, TCP_ACK, 8192, None, &[]),
        1,
        &mut tx,
        &mut h,
    );
    pool.mark_handshake_done(slot, false, 1);

    assert_eq!(pool.send_slot_direct(slot, b"PAYLOAD", 10, &mut tx), 7);
    tx.frames.clear();

    // Simulate 5 consecutive polls where NIC is TxFull during RTO -> must NOT burn `max_retransmits == 2`!
    for i in 0..5u64 {
        tx.fail_next = true;
        let sw = pool.poll_hygiene(250 + i * 10, &mut tx, &mut h);
        assert_eq!(sw.rto_retransmits, 0);
        assert_eq!(sw.rto_aborts, 0);
        assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    }

    // Once NIC unblocks, the 1st RTO retransmit succeeds cleanly!
    let sw = pool.poll_hygiene(300, &mut tx, &mut h);
    assert_eq!(sw.rto_retransmits, 1);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Established);
    let retx = tx.frames.pop_front().expect("RTO segment emitted once TX unblocks");
    let ParsedFrame::Tcp(r) = parse_server_tx(&retx, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(r.seq, s_base);
    assert_eq!(r.payload, b"PAYLOAD");
}

// ============================================================================
// Wave 10A Hardening Regression Tests (TCP-15-01 .. TCP-15-10, LOW-01..08,
// Tiered 12-MSS Fast TX Slots, SYN Gate & bao-server Ergonomics)
// ============================================================================

#[test]
fn tcp_15_01_pre_ch_pressure_tightens_timeout_at_low_pool_util() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 128; // auto max_pre_ch_slots = 32
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x1501_1501_1501_1501;
    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 24 pre-CH slots out of 32 max_pre_ch => 75% pre-CH pressure while pool util is only 18%!
    for i in 0..24u16 {
        let port = 42000 + i;
        let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
        assert!(matches!(
            pool.on_rx_frame(&syn, 1000, &mut tx, &mut h),
            RxOutcome::TcpSlot(_)
        ));
        let sa = pop_synack_seq(&mut tx, CLIENT_IP, port);
        let ack = make_client_tcp_frame(CLIENT_IP, port, 101, sa.wrapping_add(1), TCP_ACK, 4096, None, &[]);
        pool.on_rx_frame(&ack, 1000, &mut tx, &mut h);
    }
    assert_eq!(pool.utilization_pct(), 18);
    assert_eq!(pool.pre_ch_count(), 24);

    // At t = 1400 ms (+400 ms == pre_clienthello_timeout_high_ms < 1000 ms normal):
    // pre_ch_pressure_pct (75%) MUST tighten pre-CH timeout and reap all 24 slots!
    let sweep = pool.poll_hygiene(1400, &mut tx, &mut h);
    assert_eq!(sweep.reaped_handshakes, 24);
    assert_eq!(pool.pre_ch_count(), 0);
    assert_eq!(pool.active_conns(), 0);
}

#[test]
fn tcp_15_02_stale_dup_ack_cannot_poison_snd_wnd_or_snd_wl1() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let port = 42100;

    let syn = make_client_tcp_frame(CLIENT_IP, port, 1000, 0, TCP_SYN, 8192, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s_base = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 1001, s_base, TCP_ACK, 8192, None, &[]),
        11,
        &mut tx,
        &mut h,
    );
    pool.mark_handshake_done(slot, false, 11);

    // Send 200 bytes and have peer ACK all 200 bytes -> snd_una = s_base + 200.
    assert_eq!(pool.send_slot_direct(slot, &[0x55; 200], 20, &mut tx), 200);
    tx.frames.clear();
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 1001, s_base.wrapping_add(200), TCP_ACK, 8192, None, &[]),
        25,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.slot(slot).unwrap().snd_una(), s_base.wrapping_add(200));
    assert_eq!(pool.slot(slot).unwrap().snd_wnd(), 8192);

    // Stale duplicate ACK (`seg.ack = s_base + 100 < snd_una`) with higher in-window `seg.seq`
    // and `window = 0` MUST NOT poison `snd_wnd` or `snd_wl1`!
    let stale = make_client_tcp_frame(
        CLIENT_IP,
        port,
        1001 + 50,
        s_base.wrapping_add(100),
        TCP_ACK,
        0,
        None,
        &[],
    );
    pool.on_rx_frame(&stale, 30, &mut tx, &mut h);
    assert_eq!(
        pool.slot(slot).unwrap().snd_wnd(),
        8192,
        "stale ACK must not poison snd_wnd to 0"
    );

    // Subsequent legitimate window update at `seg.seq == 1001` (`< 1051`) MUST still take effect,
    // proving `snd_wl1` was NOT poisoned to 1051 by the stale ACK!
    let legit = make_client_tcp_frame(
        CLIENT_IP,
        port,
        1001,
        s_base.wrapping_add(200),
        TCP_ACK,
        4096,
        None,
        &[],
    );
    pool.on_rx_frame(&legit, 35, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().snd_wnd(), 4096);
}

#[test]
fn tcp_15_03_window_oscillation_cannot_defeat_idle_or_stall_timeouts() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x1503_1503_1503_1503;
    cfg.hygiene.keepalive_idle_low_ms = 2_000;
    cfg.hygiene.active_stall_timeout_ms = 1_500;
    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let open = |pool: &mut FastTcpPool, tx: &mut CaptureTx, h: &mut BufferingHandler, port: u16| {
        let syn = make_client_tcp_frame(CLIENT_IP, port, 500, 0, TCP_SYN, 8192, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, 100, tx, h) else {
            panic!();
        };
        let sa = pop_synack_seq(tx, CLIENT_IP, port).wrapping_add(1);
        pool.on_rx_frame(
            &make_client_tcp_frame(CLIENT_IP, port, 501, sa, TCP_ACK, 8192, None, &[]),
            100,
            tx,
            h,
        );
        pool.mark_handshake_done(s, false, 100);
        (s, sa)
    };

    let (s_idle, sa_idle) = open(&mut pool, &mut tx, &mut h, 42201);
    pool.mark_keepalive_idle(s_idle, 100);
    let (s_active, sa_active) = open(&mut pool, &mut tx, &mut h, 42202);

    // Oscillate bare-ACK window values every 400 ms on both slots.
    for step in 1..=5u64 {
        let t = 100 + step * 400;
        let wnd = if step % 2 == 0 { 8192 } else { 4096 };
        pool.on_rx_frame(
            &make_client_tcp_frame(CLIENT_IP, 42201, 501, sa_idle, TCP_ACK, wnd, None, &[]),
            t,
            &mut tx,
            &mut h,
        );
        pool.on_rx_frame(
            &make_client_tcp_frame(CLIENT_IP, 42202, 501, sa_active, TCP_ACK, wnd, None, &[]),
            t,
            &mut tx,
            &mut h,
        );
    }

    // At t = 2100 (2000 ms since last real activity at t=100):
    // Active slot exceeded 1500 ms stall timeout AND KeepAliveIdle exceeded 2000 ms idle timeout!
    let sw = pool.poll_hygiene(2100, &mut tx, &mut h);
    assert_eq!(sw.reaped_stalled, 1);
    assert_eq!(sw.reaped_idle, 1);
    assert_eq!(pool.slot(s_active).unwrap().state(), TcpState::Closed);
    assert_eq!(pool.slot(s_idle).unwrap().state(), TcpState::FinWait1);
}

#[test]
fn tcp_15_04_zero_window_fin_gating_and_rto_to_persist_transition() {
    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 8;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x1504_1504_1504_1504;
    cfg.hygiene.active_stall_timeout_ms = 20_000;
    cfg.hygiene.closing_timeout_ms = 20_000;
    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // Case A: 1-byte TX + close_slot_at while peer window == 0 -> probe must NOT trigger premature FIN,
    // and reopening window must roll back probe and transmit data + FIN cleanly!
    let p1 = 42301;
    let syn = make_client_tcp_frame(CLIENT_IP, p1, 100, 0, TCP_SYN, 0, Some(1000), &[]);
    let RxOutcome::TcpSlot(s1) = pool.on_rx_frame(&syn, 0, &mut tx, &mut h) else {
        panic!();
    };
    let s1_base = pop_synack_seq(&mut tx, CLIENT_IP, p1).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p1, 101, s1_base, TCP_ACK, 0, None, &[]),
        1,
        &mut tx,
        &mut h,
    );
    pool.mark_handshake_done(s1, false, 1);
    assert_eq!(pool.send_slot(s1, b"X", 10), 1);
    pool.close_slot_at(s1, 10);
    assert_eq!(pool.poll_tx(10, &mut tx, &mut h, 8), 0);

    // Trigger 1-byte zero-window probe (`inflight == 1`, `unsent == 0`, `FLAG_ZERO_WND_PROBING == true`).
    let sw_probe = pool.poll_hygiene(220, &mut tx, &mut h);
    assert_eq!(sw_probe.zero_wnd_probes, 1);
    let p_frame = tx.frames.pop_front().expect("1-byte probe");
    let ParsedFrame::Tcp(pf) = parse_server_tx(&p_frame, CLIENT_IP, p1) else {
        panic!();
    };
    assert_eq!(pf.payload, b"X");
    assert_eq!(pf.flags & TCP_FIN, 0, "probe must not carry FIN");

    // Calling poll_tx while still zero-window probing MUST NOT emit a standalone FIN!
    assert_eq!(pool.poll_tx(225, &mut tx, &mut h, 8), 0);
    assert!(tx.frames.is_empty());

    // Peer rejects probe and reopens window -> probe rolls back, then full payload + FIN transmits!
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p1, 101, s1_base, TCP_ACK, 4096, None, &[]),
        230,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.poll_tx(230, &mut tx, &mut h, 8), 1);
    let final_f = tx.frames.pop_front().expect("data + FIN after window open");
    let ParsedFrame::Tcp(ff) = parse_server_tx(&final_f, CLIENT_IP, p1) else {
        panic!();
    };
    assert_eq!(ff.seq, s1_base);
    assert_eq!(ff.payload, b"X");
    assert_ne!(ff.flags & TCP_FIN, 0, "FIN must piggyback once window reopens");
    // Cleanly abort s1 before Case B so poll_hygiene counts reflect only s2.
    pool.abort_slot(s1, 231, &mut h);
    tx.frames.clear();

    // Case B: Data sent with open window, peer shrinks window to 0 while data is in flight,
    // then RTO fires -> must cleanly transition to zero-window persist probing!
    let p2 = 42302;
    let syn2 = make_client_tcp_frame(CLIENT_IP, p2, 200, 0, TCP_SYN, 8192, Some(1000), &[]);
    let RxOutcome::TcpSlot(s2) = pool.on_rx_frame(&syn2, 1000, &mut tx, &mut h) else {
        panic!();
    };
    let s2_base = pop_synack_seq(&mut tx, CLIENT_IP, p2).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p2, 201, s2_base, TCP_ACK, 8192, None, &[]),
        1001,
        &mut tx,
        &mut h,
    );
    pool.mark_handshake_done(s2, false, 1001);
    assert_eq!(pool.send_slot_direct(s2, b"INFLIGHT", 1010, &mut tx), 8);
    tx.frames.clear();

    // Peer shrinks window to 0 without ACKing the in-flight segment.
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p2, 201, s2_base, TCP_ACK, 0, None, &[]),
        1020,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.slot(s2).unwrap().snd_wnd(), 0);

    // At t=1220 RTO expires: rolls back inflight -> unsent and transitions to zero-window probing!
    let sw_rto = pool.poll_hygiene(1220, &mut tx, &mut h);
    assert_eq!(sw_rto.rto_retransmits, 0);
    assert_eq!(sw_rto.rto_aborts, 0);
    assert_eq!(pool.slot(s2).unwrap().tx_inflight(), 0);
    assert_eq!(pool.slot(s2).unwrap().tx_unsent(), 8);

    // After persist_probe_ms (200 ms -> t=1420), emits 1-byte zero-window probe cleanly!
    let sw_p2 = pool.poll_hygiene(1420, &mut tx, &mut h);
    assert_eq!(sw_p2.zero_wnd_probes, 1);
    let pf2 = tx.frames.pop_front().expect("probe after RTO->persist transition");
    let ParsedFrame::Tcp(pr2) = parse_server_tx(&pf2, CLIENT_IP, p2) else {
        panic!();
    };
    assert_eq!(pr2.seq, s2_base);
    assert_eq!(pr2.payload, b"I");
}

#[test]
fn tcp_15_05_syn_rcvd_seq_before_ack_in_window_synack_and_dup_syn_cooldown() {
    let mut pool = make_pool(16, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();
    let port = 42400;

    let syn = make_client_tcp_frame(CLIENT_IP, port, 1000, 0, TCP_SYN, 8192, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 100, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);

    // 1. LOW-08: Dup-SYN within 200 ms cooldown is suppressed; at +200 ms it retransmits SYN|ACK.
    pool.on_rx_frame(&syn, 150, &mut tx, &mut h);
    assert!(tx.frames.is_empty(), "dup-SYN within 200 ms must be suppressed");
    pool.on_rx_frame(&syn, 300, &mut tx, &mut h);
    assert_eq!(tx.frames.len(), 1);
    let _ = pop_synack_seq(&mut tx, CLIENT_IP, port);

    // 2. TCP-15-05 / LOW-01: Wrong `seg.seq` AND wrong `seg.ack` in SynRcvd MUST emit Challenge ACK (NOT RST!).
    let bad_both = make_client_tcp_frame(
        CLIENT_IP,
        port,
        9999,
        s_nxt.wrapping_add(777),
        TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&bad_both, 350, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::SynRcvd);
    assert_eq!(pool.counters().rx_dropped_unacceptable_seq, 1);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    let ch1 = tx.frames.pop_front().expect("Challenge ACK");
    let ParsedFrame::Tcp(c1) = parse_server_tx(&ch1, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(c1.flags, TCP_ACK, "must be Challenge ACK, not RST");

    // 3. TCP-15-05 / LOW-02: In-window `SYN|ACK` with valid seq & ack MUST NOT complete 3WHS!
    let syn_ack_inw = make_client_tcp_frame(
        CLIENT_IP,
        port,
        1001,
        s_nxt,
        TCP_SYN | TCP_ACK,
        8192,
        None,
        &[],
    );
    pool.on_rx_frame(&syn_ack_inw, 600, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::SynRcvd);
    assert!(h.accepted.is_empty());
    assert_eq!(pool.counters().rfc5961_challenge_acks, 2);
    let ch2 = tx.frames.pop_front().expect("Challenge ACK for in-window SYN|ACK");
    let ParsedFrame::Tcp(c2) = parse_server_tx(&ch2, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(c2.flags, TCP_ACK);
}

#[test]
fn tcp_15_06_fin_wait2_close_after_ack_dup_fin_and_no_rx_after_fin() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();
    let port = 42500;

    let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(slot) = pool.on_rx_frame(&syn, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s_nxt = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt, TCP_ACK, 4096, None, &[]),
        11,
        &mut tx,
        &mut h,
    );
    pool.close_slot_at(slot, 12);
    pool.poll_tx(12, &mut tx, &mut h, 4);
    tx.frames.clear();
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, port, 101, s_nxt + 1, TCP_ACK, 4096, None, &[]),
        15,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::FinWait2);

    // Peer FIN hits TxFull -> sets FLAG_CLOSE_AFTER_ACK, rcv_nxt advances to 102.
    tx.fail_next = true;
    let peer_fin = make_client_tcp_frame(
        CLIENT_IP,
        port,
        101,
        s_nxt + 1,
        TCP_FIN | TCP_ACK,
        4096,
        None,
        &[],
    );
    pool.on_rx_frame(&peer_fin, 20, &mut tx, &mut h);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::FinWait2);

    // Retransmitted peer FIN while awaiting deferred final ACK -> handled as `is_dup_fin` (NOT Challenge ACK)!
    pool.on_rx_frame(&peer_fin, 25, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
    let reack = tx.frames.pop_front().expect("dup FIN re-ACK in FinWait2 CLOSE_AFTER_ACK");
    let ParsedFrame::Tcp(ra) = parse_server_tx(&reack, CLIENT_IP, port) else {
        panic!();
    };
    assert_eq!(ra.ack, 102);

    // Stray payload arriving at seq=102 after FIN MUST NOT be delivered to handler!
    let stray_data = make_client_tcp_frame(
        CLIENT_IP,
        port,
        102,
        s_nxt + 1,
        TCP_ACK | TCP_PSH,
        4096,
        None,
        b"AFTER_FIN",
    );
    pool.on_rx_frame(&stray_data, 26, &mut tx, &mut h);
    assert!(h.rx_chunks.is_empty(), "must not deliver RX data after FIN");
    assert_eq!(pool.rx_available(slot), 0);

    // poll_tx finishes flushing final ACK and closes slot cleanly.
    assert_eq!(pool.poll_tx(30, &mut tx, &mut h, 4), 1);
    assert_eq!(pool.slot(slot).unwrap().state(), TcpState::Closed);
}

#[test]
fn tcp_15_07_reject_multicast_broadcast_and_zero_src_mac() {
    assert!(!bao_tcp_fast::is_valid_unicast_mac([0, 0, 0, 0, 0, 0]));
    assert!(!bao_tcp_fast::is_valid_unicast_mac([0xff; 6]));
    assert!(!bao_tcp_fast::is_valid_unicast_mac([0x01, 0x00, 0x5e, 0x00, 0x00, 0x01]));
    assert!(!bao_tcp_fast::is_valid_unicast_mac([0x33, 0x33, 0x00, 0x00, 0x00, 0x01]));
    assert!(bao_tcp_fast::is_valid_unicast_mac(CLIENT_MAC));

    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    for bad_mac in [
        [0, 0, 0, 0, 0, 0],
        [0xff; 6],
        [0x01, 0x00, 0x5e, 0x00, 0x00, 0x01],
    ] {
        // TCP frame with invalid source MAC -> BadSourceMac
        let syn = make_client_tcp_frame_with_mac(
            bad_mac, CLIENT_IP, 42600, 1, 0, TCP_SYN, 4096, Some(1460), &[],
        );
        assert_eq!(
            pool.on_rx_frame(&syn, 10, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadSourceMac)
        );

        // ARP frame with invalid Ethernet src MAC -> BadSourceMac
        let mut arp_eth_bad = [0u8; ARP_FRAME_LEN];
        arp_eth_bad[0..6].copy_from_slice(&[0xff; 6]);
        arp_eth_bad[6..12].copy_from_slice(&bad_mac);
        arp_eth_bad[12..14].copy_from_slice(&ETH_TYPE_ARP.to_be_bytes());
        let a = &mut arp_eth_bad[ETH_HDR_LEN..];
        a[0..2].copy_from_slice(&1u16.to_be_bytes());
        a[2..4].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
        a[4] = 6;
        a[5] = 4;
        a[6..8].copy_from_slice(&1u16.to_be_bytes());
        a[8..14].copy_from_slice(&CLIENT_MAC);
        a[14..18].copy_from_slice(&CLIENT_IP);
        a[24..28].copy_from_slice(&SERVER_IP);
        assert_eq!(
            pool.on_rx_frame(&arp_eth_bad, 11, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadSourceMac)
        );

        // ARP frame with valid Ethernet src MAC but invalid ARP SHA -> BadSourceMac
        let mut arp_sha_bad = arp_eth_bad;
        arp_sha_bad[6..12].copy_from_slice(&CLIENT_MAC);
        arp_sha_bad[ETH_HDR_LEN + 8..ETH_HDR_LEN + 14].copy_from_slice(&bad_mac);
        assert_eq!(
            pool.on_rx_frame(&arp_sha_bad, 12, &mut tx, &mut h),
            RxOutcome::Ignored(RxReject::BadSourceMac)
        );
    }
    assert!(tx.frames.is_empty());
}

#[test]
fn tcp_15_08_adaptive_syn_rcvd_zero_high_guard() {
    let hyg = HygieneConfig {
        syn_rcvd_timeout_ms: 1_500,
        syn_rcvd_timeout_high_ms: 0,
        ..HygieneConfig::default()
    };
    assert_eq!(hyg.adaptive_syn_rcvd_timeout_ms(0), 1_500);
    assert_eq!(hyg.adaptive_syn_rcvd_timeout_ms(100), 1_500);
}

#[test]
fn tcp_15_09_rst_pending_short_circuits_rx_callbacks() {
    let mut pool = make_pool(8, 4096);
    let mut tx = CaptureTx::default();
    let mut h = ZeroCopyTestHandler::default();

    // Case A: SynRcvd marked FLAG_RST_PENDING receives 3WHS ACK -> must NOT call on_accept/on_rx_data!
    let p1 = 42701;
    let syn1 = make_client_tcp_frame(CLIENT_IP, p1, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s1) = pool.on_rx_frame(&syn1, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s1_nxt = pop_synack_seq(&mut tx, CLIENT_IP, p1).wrapping_add(1);
    pool.abort_for_rst_at(s1, 11);

    let ack1 = make_client_tcp_frame(CLIENT_IP, p1, 101, s1_nxt, TCP_ACK | TCP_PSH, 4096, None, b"HELLO");
    pool.on_rx_frame(&ack1, 12, &mut tx, &mut h);
    assert!(h.accepted.is_empty(), "must never invoke on_accept on FLAG_RST_PENDING");
    assert!(h.rx_chunks.is_empty(), "must never invoke on_rx_data on FLAG_RST_PENDING");
    assert_eq!(h.closed, vec![s1]);
    assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed);
    let rst1 = tx.frames.pop_front().expect("RST emitted on short-circuit");
    let ParsedFrame::Tcp(r1) = parse_server_tx(&rst1, CLIENT_IP, p1) else {
        panic!();
    };
    assert_ne!(r1.flags & TCP_RST, 0);

    // Case B: Established slot marked FLAG_RST_PENDING under TxFull still suppresses on_rx_data!
    let p2 = 42702;
    let syn2 = make_client_tcp_frame(CLIENT_IP, p2, 200, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s2) = pool.on_rx_frame(&syn2, 20, &mut tx, &mut h) else {
        panic!();
    };
    let s2_nxt = pop_synack_seq(&mut tx, CLIENT_IP, p2).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p2, 201, s2_nxt, TCP_ACK, 4096, None, &[]),
        21,
        &mut tx,
        &mut h,
    );
    pool.abort_for_rst_at(s2, 22);
    tx.fail_next = true;
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p2, 201, s2_nxt, TCP_ACK | TCP_PSH, 4096, None, b"DROPME"),
        23,
        &mut tx,
        &mut h,
    );
    assert!(h.rx_chunks.is_empty());
    assert_eq!(pool.rx_available(s2), 0);
    // Next poll_tx flushes RST and closes.
    assert_eq!(pool.poll_tx(24, &mut tx, &mut h, 4), 1);
    assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Closed);
}

#[test]
fn low_04_06_mac_gating_and_global_challenge_rst_caps() {
    let mut pool = make_pool(128, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;
    let attacker_mac = [0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x77];

    // 1. LOW-04: Out-of-order in-window segment does NOT overwrite peer_mac.
    let p0 = 42800;
    let syn0 = make_client_tcp_frame(CLIENT_IP, p0, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s0) = pool.on_rx_frame(&syn0, 10, &mut tx, &mut h) else {
        panic!();
    };
    let s0_nxt = pop_synack_seq(&mut tx, CLIENT_IP, p0).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, p0, 101, s0_nxt, TCP_ACK, 4096, None, &[]),
        11,
        &mut tx,
        &mut h,
    );
    let ooo_spoof = make_client_tcp_frame_with_mac(
        attacker_mac, CLIENT_IP, p0, 111, s0_nxt, TCP_ACK, 4096, None, b"OOO",
    );
    pool.on_rx_frame(&ooo_spoof, 12, &mut tx, &mut h);
    assert_eq!(pool.slot(s0).unwrap().peer_mac(), CLIENT_MAC);
    tx.frames.clear();

    // 2. LOW-06: Failed Challenge ACK (TxFull) must NOT consume cooldown!
    let bad_rst = make_client_tcp_frame(CLIENT_IP, p0, 110, s0_nxt, TCP_RST, 0, None, &[]);
    tx.fail_next = true;
    pool.on_rx_frame(&bad_rst, 100, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
    // Retry 1 ms later succeeds immediately because cooldown was NOT latched on TxFull!
    pool.on_rx_frame(&bad_rst, 101, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks, 1);
    tx.frames.clear();

    // 3. LOW-06: Global stateless-RST cap (200/s) caps stray ACKs and resets after 1000 ms.
    let mut sent_rst = 0usize;
    for i in 0..250u16 {
        let stray = make_client_tcp_frame(CLIENT_IP, 50000 + i, 1, 1, TCP_ACK, 4096, None, &[]);
        if pool.on_rx_frame(&stray, 2000, &mut tx, &mut h) == RxOutcome::StatelessRstSent {
            sent_rst += 1;
        }
    }
    assert_eq!(sent_rst, 200, "global stateless RST cap must enforce 200/s");
    assert_eq!(tx.frames.len(), 200);
    tx.frames.clear();

    // Next 1000 ms window (t=3000) allows stateless RST again!
    let stray_next = make_client_tcp_frame(CLIENT_IP, 51000, 1, 1, TCP_ACK, 4096, None, &[]);
    assert_eq!(
        pool.on_rx_frame(&stray_next, 3000, &mut tx, &mut h),
        RxOutcome::StatelessRstSent
    );
    tx.frames.clear();

    // 4. LOW-06: Global Challenge-ACK cap (100/s) across many slots.
    let mut established = Vec::new();
    for i in 0..115u16 {
        let port = 43000 + i;
        let syn = make_client_tcp_frame(CLIENT_IP, port, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, 4000, &mut tx, &mut h) else {
            panic!();
        };
        let sa = pop_synack_seq(&mut tx, CLIENT_IP, port).wrapping_add(1);
        pool.on_rx_frame(
            &make_client_tcp_frame(CLIENT_IP, port, 101, sa, TCP_ACK, 4096, None, &[]),
            4000,
            &mut tx,
            &mut h,
        );
        pool.mark_handshake_done(s, false, 4000);
        established.push((port, sa));
    }
    tx.frames.clear();
    let before = pool.counters().rfc5961_challenge_acks;
    for &(port, sa) in &established {
        let inw_rst = make_client_tcp_frame(CLIENT_IP, port, 110, sa, TCP_RST, 0, None, &[]);
        pool.on_rx_frame(&inw_rst, 5000, &mut tx, &mut h);
    }
    assert_eq!(
        pool.counters().rfc5961_challenge_acks - before,
        100,
        "global Challenge-ACK cap must enforce 100/s"
    );
    // After 1000 ms (t=6000), budget resets!
    let (p_last, sa_last) = established[114];
    let inw_rst = make_client_tcp_frame(CLIENT_IP, p_last, 110, sa_last, TCP_RST, 0, None, &[]);
    pool.on_rx_frame(&inw_rst, 6000, &mut tx, &mut h);
    assert_eq!(pool.counters().rfc5961_challenge_acks - before, 101);
}

#[test]
fn tcp_15_10_overflow_guards_and_ring_clamping() {
    // 1. ConnHashTable::new(usize::MAX, 1) must not panic and clamps to 32768.
    let tbl = ConnHashTable::new(usize::MAX, 1);
    assert_eq!(tbl.capacity(), 32768);

    // 2. HygieneConfig::adaptive_keepalive_timeout_ms with huge values must not overflow.
    let hyg = HygieneConfig {
        keepalive_idle_low_ms: u64::MAX,
        keepalive_idle_high_ms: 1_000,
        tighten_start_pct: 50,
        tighten_full_pct: 75,
        ..HygieneConfig::default()
    };
    let mid = hyg.adaptive_keepalive_timeout_ms(62);
    assert!(mid > 1_000 && mid < u64::MAX);

    // 3. tcp_checksum / verify_tcp_checksum with unfolded high u32 sum_fn must not overflow.
    fn unfolded_sum(_: &[u8]) -> u32 {
        0xFFFF_FFF0
    }
    let _ = tcp_checksum(0xFFFF_FFFF, 0xFFFF_FFFF, &[0u8; 20], unfolded_sum);
    let _ = bao_tcp_fast::verify_tcp_checksum(0xFFFF_FFFF, 0xFFFF_FFFF, &[0u8; 20], unfolded_sum);

    // 4. RxRingState & TxRingState clamp oversized >65535 B buffers cleanly with zero panics.
    let mut big = vec![0u8; 70_000];
    let mut rx = bao_tcp_fast::ring::RxRingState::default();
    let payload = vec![0xA5u8; 66_000];
    assert_eq!(rx.write(&mut big, &payload), u16::MAX as usize);
    assert_eq!(rx.free(big.len()), 0);
    let mut out = vec![0u8; 66_000];
    assert_eq!(rx.read(&big, &mut out), u16::MAX as usize);
    assert!(rx.is_empty());

    let mut txr = bao_tcp_fast::ring::TxRingState::default();
    assert_eq!(txr.push(&mut big, &payload), u16::MAX as usize);
    assert_eq!(txr.free(big.len()), 0);
    txr.ack(big.len(), u16::MAX as usize);
    assert!(txr.is_empty());
}

#[test]
fn tiered_12_mss_fast_tx_slots_and_bao_server_ergonomics() {
    const FAST_TX: usize = 12 * 1460; // 17,520 B (12 MSS)
    const BASE_TX: usize = 5 * 1460;  //  7,300 B (5 MSS)

    let mut cfg = FastTcpConfig::default();
    cfg.num_sockets = 16;
    cfg.rx_buf_size = 2048;
    cfg.tx_buf_size = BASE_TX;
    cfg.tx_buf_fast_size = FAST_TX;
    cfg.fast_tx_slots = 4;
    cfg.local_ip = SERVER_IP;
    cfg.mac_addr = SERVER_MAC;
    cfg.listen_port = SERVER_PORT;
    cfg.random_seed = 0x1234_5678_9ABC_DEF0;

    let mut pool = FastTcpPool::new(cfg).unwrap();
    let mem = pool.memory_breakdown();
    assert_eq!(mem.tx_slab_bytes, 4 * FAST_TX + 12 * BASE_TX);

    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    let open = |pool: &mut FastTcpPool, tx: &mut CaptureTx, h: &mut BufferingHandler, port: u16| {
        let syn = make_client_tcp_frame(CLIENT_IP, port, 1000, 0, TCP_SYN, 65535, Some(1460), &[]);
        let RxOutcome::TcpSlot(s) = pool.on_rx_frame(&syn, 10, tx, h) else {
            panic!();
        };
        let sa = pop_synack_seq(tx, CLIENT_IP, port).wrapping_add(1);
        pool.on_rx_frame(
            &make_client_tcp_frame(CLIENT_IP, port, 1001, sa, TCP_ACK, 65535, None, &[]),
            11,
            tx,
            h,
        );
        pool.mark_handshake_done(s, false, 11);
        (s, sa)
    };

    // First 4 slots MUST land on indices 0..4 with 12-MSS (17,520 B) TX capacity!
    let mut opened = Vec::new();
    for i in 0..6u16 {
        let (s, sa) = open(&mut pool, &mut tx, &mut h, 44000 + i);
        assert_eq!(s, i as usize);
        let expected_cap = if i < 4 { FAST_TX } else { BASE_TX };
        assert_eq!(pool.slot_tx_capacity(s), expected_cap);
        assert_eq!(pool.tx_free_space(s), expected_cap);
        opened.push((s, sa));
    }

    // Closing slot 1 frees a fast slot -> next connection MUST prefer slot 1 (lowest free index)!
    pool.abort_slot(1, 20, &mut h);
    let (reused, _) = open(&mut pool, &mut tx, &mut h, 44100);
    assert_eq!(reused, 1);
    assert_eq!(pool.slot_tx_capacity(reused), FAST_TX);

    // Verify `tx_send_slice` queues full 12 MSS (17,520 B) on slot 0 and bursts IW10 immediately,
    // then streams remaining 2 MSS after peer ACKs!
    let bulk = vec![0x42u8; FAST_TX];
    assert_eq!(pool.tx_send_slice(0, &bulk, 30, &mut tx), FAST_TX);
    assert_eq!(pool.tx_free_space(0), 0);
    assert_eq!(tx.frames.len(), 10, "IW10 initial burst on 12-MSS slot");
    let mut s0_rcv = opened[0].1;
    let mut got = Vec::new();
    while let Some(f) = tx.frames.pop_front() {
        let ParsedFrame::Tcp(seg) = parse_server_tx(&f, CLIENT_IP, 44000) else {
            panic!();
        };
        assert_eq!(seg.seq, s0_rcv);
        got.extend_from_slice(seg.payload);
        s0_rcv = s0_rcv.wrapping_add(seg.payload.len() as u32);
    }
    assert_eq!(got.len(), 10 * 1460);

    // Peer ACKs 10 MSS -> Slow Start opens cwnd to 12 MSS and sends remaining 2 MSS!
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, 44000, 1001, s0_rcv, TCP_ACK, 65535, None, &[]),
        35,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.poll_tx(35, &mut tx, &mut h, 16), 2);
    while let Some(f) = tx.frames.pop_front() {
        let ParsedFrame::Tcp(seg) = parse_server_tx(&f, CLIENT_IP, 44000) else {
            panic!();
        };
        assert_eq!(seg.seq, s0_rcv);
        got.extend_from_slice(seg.payload);
        s0_rcv = s0_rcv.wrapping_add(seg.payload.len() as u32);
    }
    assert_eq!(got, bulk);

    // Verify `rx_available`, `rx_peek_slice`, and `rx_read_into` ergonomics on slot 4!
    let msg = b"GET /bao HTTP/1.1\r\n\r\n";
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, 44004, 1001, opened[4].1, TCP_ACK | TCP_PSH, 8192, None, msg),
        40,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.rx_available(4), msg.len());
    assert_eq!(pool.rx_peek_slice(4), msg);
    let mut dst = [0u8; 64];
    let n = pool.rx_read_into(4, &mut dst);
    assert_eq!(&dst[..n], msg);
    assert_eq!(pool.rx_available(4), 0);
    assert!(pool.rx_peek_slice(4).is_empty());
}

#[test]
fn syn_gate_active_drops_new_syns_preserves_existing_and_tightens_syn_reap() {
    let mut pool = make_pool(32, 4096);
    let mut tx = CaptureTx::default();
    let mut h = BufferingHandler;

    // 1. Open one Established slot and one SynRcvd slot before activating SYN gate.
    let syn_est = make_client_tcp_frame(CLIENT_IP, 45001, 100, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s_est) = pool.on_rx_frame(&syn_est, 1000, &mut tx, &mut h) else {
        panic!();
    };
    let est_sa = pop_synack_seq(&mut tx, CLIENT_IP, 45001).wrapping_add(1);
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, 45001, 101, est_sa, TCP_ACK, 4096, None, &[]),
        1001,
        &mut tx,
        &mut h,
    );
    pool.mark_handshake_done(s_est, false, 1001);

    let syn_half = make_client_tcp_frame(CLIENT_IP, 45002, 200, 0, TCP_SYN, 4096, Some(1460), &[]);
    let RxOutcome::TcpSlot(s_half) = pool.on_rx_frame(&syn_half, 1000, &mut tx, &mut h) else {
        panic!();
    };
    tx.frames.clear();

    // 2. Activate L2 SYN gate!
    assert!(!pool.syn_gate_active());
    pool.set_syn_gate_active(true);
    assert!(pool.syn_gate_active());

    // New pure SYNs are dropped silently (zero TX frames, zero slot allocations)!
    for i in 0..10u16 {
        let syn_new = make_client_tcp_frame(CLIENT_IP, 46000 + i, 1, 0, TCP_SYN, 4096, Some(1460), &[]);
        assert_eq!(
            pool.on_rx_frame(&syn_new, 1010, &mut tx, &mut h),
            RxOutcome::SynDroppedOverload
        );
    }
    assert!(tx.frames.is_empty(), "SYN gate must emit zero frames");
    assert_eq!(pool.counters().syn_dropped_overload, 10);
    assert_eq!(pool.active_conns(), 2);

    // Existing established connection continues RX/TX seamlessly!
    pool.on_rx_frame(
        &make_client_tcp_frame(CLIENT_IP, 45001, 101, est_sa, TCP_ACK | TCP_PSH, 4096, None, b"PING"),
        1020,
        &mut tx,
        &mut h,
    );
    assert_eq!(pool.rx_peek_slice(s_est), b"PING");
    assert_eq!(pool.tx_send_slice(s_est, b"PONG", 1020, &mut tx), 4);
    assert_eq!(tx.frames.len(), 1);
    tx.frames.clear();

    // Existing SynRcvd slot is reaped at tightened 350 ms timeout while syn_gate_active == true!
    let sw = pool.poll_hygiene(1350, &mut tx, &mut h);
    assert_eq!(sw.reaped_syn_rcvd, 1);
    assert_eq!(pool.slot(s_half).unwrap().state(), TcpState::Closed);
    tx.frames.clear();

    // 3. Deactivate SYN gate -> new SYNs accepted again!
    pool.set_syn_gate_active(false);
    let syn_ok = make_client_tcp_frame(CLIENT_IP, 46999, 1, 0, TCP_SYN, 4096, Some(1460), &[]);
    assert!(matches!(
        pool.on_rx_frame(&syn_ok, 1400, &mut tx, &mut h),
        RxOutcome::TcpSlot(_)
    ));
    assert_eq!(tx.frames.len(), 1);
}
