//! `bao-tcp-fast`: Ultra-lean `#![no_std]` bare-metal zero-copy IPv4/TCP fast-path engine
//! for Baochip-1x Port 443.
//!
//! # Architecture Highlights
//! - **O(1) Connection Lookup:** Open-addressed power-of-2 hash table keyed with a per-boot
//!   random seed (DoS-resistant) and tombstone-free backward-shift deletion.
//! - **Zero-Copy In-Order RX:** Delivers in-order payloads straight from the L2 Ethernet RX
//!   frame slice to [`FastTcpHandler::on_rx_data`] without copying into an RX ring buffer.
//! - **4-Byte-Aligned Single-Pass TX:** Builds Ethernet + IPv4 + TCP headers into a statically
//!   4-byte-aligned scratch buffer with piggybacked ACKs, Nagle disabled (`TCP_NODELAY`),
//!   IW10 bursting, RFC 5681 fast retransmit, RTO backoff, and RFC 9293 zero-window probing.
//! - **Security & Overload Hygiene:** Strict IPv4/TCP checksum verification, fragment rejection,
//!   bad-source-IP filtering, RFC 6528 SipHash-2-4 cryptographic ISNs, RFC 5961 blind-RST /
//!   in-window-SYN defenses, pre-allocation SYN-gate, adaptive slowloris/idle/closing timeouts,
//!   and >85% LRU keep-alive eviction.
//! - **Safety:** Default build enforces `#![forbid(unsafe_code)]`; optional `sram-hot` feature
//!   places hot RX/TX/checksum loops in `.sram_hot.dp` on `riscv32` and enables 4x-`lw` aligned
//!   RFC 1071 checksumming.

#![no_std]
#![cfg_attr(not(feature = "sram-hot"), forbid(unsafe_code))]

extern crate alloc;

pub mod checksum;
pub mod config;
pub mod demux;
pub mod hash_table;
pub mod pool;
pub mod ring;
pub mod wire;

#[cfg(feature = "sram-hot")]
pub use checksum::{copy_and_rfc1071_sum, rfc1071_sum_fast};
pub use checksum::{
    default_rfc1071_sum, ipv4_header_checksum, rfc1071_fold16, rfc1071_sum, rfc1071_sum_safe,
    tcp_checksum, tcp_pseudo_sum, verify_icmp_checksum, verify_ipv4_checksum, verify_tcp_checksum,
};
pub use config::{
    ConfigError, FastTcpConfig, FastTcpCounters, HygieneConfig, HygieneSweepResult,
    PoolMemoryBreakdown, SlotPhase, TcpState,
};
pub use demux::{ActiveOutboundTcp, L2Route, classify_l2_frame};
pub use hash_table::{ConnHashTable, IsnGenerator, hash_peer};
pub use pool::{
    BufferingHandler, FastTcpHandler, FastTcpPool, FastTcpSlot, FrameTx, MAX_SLOTS, RxOutcome,
    seq_ge, seq_gt, seq_le, seq_lt,
};
pub use wire::{
    ARP_FRAME_LEN, AlignedTxBuf, DEFAULT_MSS, DirectTcpHeader, ETH_HDR_LEN, ETH_TYPE_ARP,
    ETH_TYPE_IPV4, IP_PROTO_ICMP, IP_PROTO_TCP, IPV4_MIN_HDR_LEN, MAX_FRAME_LEN, MIN_MSS,
    ParsedFrame, ParsedTcp, RxReject, TCP_ACK, TCP_FIN, TCP_MIN_HDR_LEN, TCP_PSH, TCP_RST,
    TCP_SYN, TCP_URG, TcpTxHeader, build_arp_reply, build_icmp_echo_reply,
    build_tcp_direct_header, build_tcp_frame_parts, ipv4_to_u32, is_valid_peer_ip,
    is_valid_unicast_mac, parse_rx_frame, u32_to_ipv4,
};
