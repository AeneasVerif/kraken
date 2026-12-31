//! Zero-copy, zero-panic L2/L3/L4 packet parsing and 4-byte-aligned TX serialization.
//!
//! All RX functions strictly validate packet bounds, checksums, IPv4 fragment flags,
//! header lengths, and source IP sanity without panicking on arbitrary untrusted bytes.

#[cfg(feature = "sram-hot")]
use crate::checksum::copy_and_rfc1071_sum;
use crate::checksum::{rfc1071_fold16, rfc1071_sum};

pub const ETH_HDR_LEN: usize = 14;
pub const IPV4_MIN_HDR_LEN: usize = 20;
pub const TCP_MIN_HDR_LEN: usize = 20;
pub const TCP_SYNACK_HDR_LEN: usize = 24;
pub const ARP_FRAME_LEN: usize = 42;
pub const MAX_FRAME_LEN: usize = 1536;
pub const DEFAULT_MSS: u16 = 1460;
pub const MIN_MSS: u16 = 536;

pub const ETH_TYPE_IPV4: u16 = 0x0800;
pub const ETH_TYPE_ARP: u16 = 0x0806;

pub const IP_PROTO_ICMP: u8 = 1;
pub const IP_PROTO_TCP: u8 = 6;

pub const TCP_FIN: u8 = 0x01;
pub const TCP_SYN: u8 = 0x02;
pub const TCP_RST: u8 = 0x04;
pub const TCP_PSH: u8 = 0x08;
pub const TCP_ACK: u8 = 0x10;
pub const TCP_URG: u8 = 0x20;

const TX_PAD: usize = 2;

/// 4-byte-aligned TX frame scratch buffer.
///
/// The Ethernet frame begins at byte offset `2`, so IPv4 (`+14 -> +16`) and
/// standard 20-byte TCP (`+34 -> +36`) are always 4-byte aligned for fast
/// word-burst RFC 1071 checksums.
#[repr(C, align(4))]
pub struct AlignedTxBuf {
    _pad: [u8; TX_PAD],
    frame: [u8; MAX_FRAME_LEN],
}

impl AlignedTxBuf {
    pub const fn new() -> Self {
        Self {
            _pad: [0u8; TX_PAD],
            frame: [0u8; MAX_FRAME_LEN],
        }
    }

    #[inline(always)]
    pub fn frame_mut(&mut self) -> &mut [u8] {
        &mut self.frame[..]
    }

    #[inline(always)]
    pub fn frame(&self, len: usize) -> &[u8] {
        let clamped = len.min(MAX_FRAME_LEN);
        &self.frame[..clamped]
    }
}

impl Default for AlignedTxBuf {
    fn default() -> Self {
        Self::new()
    }
}

/// Convert a 4-byte IPv4 address into host-order `u32` (big-endian wire interpretation).
#[inline(always)]
pub const fn ipv4_to_u32(ip: [u8; 4]) -> u32 {
    u32::from_be_bytes(ip)
}

/// Convert a `u32` IPv4 address back into 4 big-endian octets.
#[inline(always)]
pub const fn u32_to_ipv4(ip: u32) -> [u8; 4] {
    ip.to_be_bytes()
}

/// Reject all-zero, broadcast (`FF:FF:FF:FF:FF:FF`), and multicast (`(mac[0] & 1) != 0`)
/// Ethernet source MAC addresses (`TCP-15-07` / `MED-02`).
#[inline(always)]
pub const fn is_valid_unicast_mac(mac: [u8; 6]) -> bool {
    if (mac[0] & 1) != 0 {
        return false;
    }
    (mac[0] | mac[1] | mac[2] | mac[3] | mac[4] | mac[5]) != 0
}

/// Reject obviously spoofed, unroutable, broadcast, multicast, loopback, or LAND source IPs (`TCP-11`).
#[inline(always)]
pub const fn is_valid_peer_ip(src_ip: u32, local_ip: u32, prefix_len: u8) -> bool {
    let first_octet = (src_ip >> 24) as u8;
    // Reject `0.0.0.0/8` ("this network"), limited broadcast `255.255.255.255`, and LAND (`src == local`).
    if first_octet == 0 || src_ip == u32::MAX || src_ip == local_ip {
        return false;
    }
    // Reject `127.0.0.0/8` loopback unless `local_ip` itself is loopback.
    if first_octet == 127 && ((local_ip >> 24) as u8) != 127 {
        return false;
    }
    // Reject multicast (224.0.0.0/4) and reserved/experimental (240.0.0.0/4).
    if (src_ip >> 28) >= 0xE {
        return false;
    }
    // Reject directed subnet broadcast on our local subnet when prefix_len in 1..=30.
    if prefix_len >= 1 && prefix_len <= 30 {
        let mask = !0u32 << (32 - prefix_len);
        let host_mask = !mask;
        if (src_ip & mask) == (local_ip & mask) && (src_ip & host_mask) == host_mask {
            return false;
        }
    }
    true
}

/// Zero-copy parsed TCP segment referencing the caller's RX Ethernet frame directly.
#[derive(Debug, Clone, Copy)]
pub struct ParsedTcp<'a> {
    pub src_mac: [u8; 6],
    pub src_ip: u32,
    pub dst_ip: u32,
    pub src_port: u16,
    pub dst_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub mss: Option<u16>,
    pub payload: &'a [u8],
}

/// Reason an incoming Ethernet frame was rejected or classified.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RxReject {
    TooShort,
    UnknownEtherType,
    NotForUs,
    BadSourceMac,
    BadSourceIp,
    BadIpv4Header,
    Ipv4Fragment,
    BadIpv4Checksum,
    BadTcpHeader,
    BadTcpChecksum,
    WrongPort,
    BadIcmp,
}

/// Classification result of an incoming L2 Ethernet frame.
#[derive(Debug)]
pub enum ParsedFrame<'a> {
    Tcp(ParsedTcp<'a>),
    ArpRequest {
        src_mac: [u8; 6],
        src_ip: u32,
    },
    IcmpEchoRequest {
        src_mac: [u8; 6],
        src_ip: u32,
        icmp_payload: &'a [u8],
    },
    Ignored(RxReject),
}

/// Strictly parse and checksum-verify an incoming L2 Ethernet frame.
#[inline]
pub fn parse_rx_frame<'a>(
    frame: &'a [u8],
    local_ip: u32,
    prefix_len: u8,
    listen_port: u16,
    enable_icmp_echo: bool,
    sum_fn: fn(&[u8]) -> u32,
) -> ParsedFrame<'a> {
    parse_rx_frame_with(
        frame,
        local_ip,
        prefix_len,
        listen_port,
        enable_icmp_echo,
        sum_fn,
    )
}

/// Hot-path L2 Ethernet frame parser calling [`rfc1071_sum`] directly (zero indirect `jalr`).
#[cfg(test)]
#[inline(always)]
pub(crate) fn parse_rx_frame_direct<'a>(
    frame: &'a [u8],
    local_ip: u32,
    prefix_len: u8,
    listen_port: u16,
    enable_icmp_echo: bool,
) -> ParsedFrame<'a> {
    parse_rx_frame_with(
        frame,
        local_ip,
        prefix_len,
        listen_port,
        enable_icmp_echo,
        rfc1071_sum,
    )
}

#[inline(always)]
fn parse_rx_frame_with<'a, F: Fn(&[u8]) -> u32>(
    frame: &'a [u8],
    local_ip: u32,
    prefix_len: u8,
    listen_port: u16,
    enable_icmp_echo: bool,
    sum_fn: F,
) -> ParsedFrame<'a> {
    if frame.len() < ETH_HDR_LEN {
        return ParsedFrame::Ignored(RxReject::TooShort);
    }
    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    match ethertype {
        ETH_TYPE_IPV4 => parse_ipv4_frame(
            frame,
            local_ip,
            prefix_len,
            listen_port,
            enable_icmp_echo,
            sum_fn,
        ),
        ETH_TYPE_ARP => parse_arp_frame(frame, local_ip, prefix_len),
        _ => ParsedFrame::Ignored(RxReject::UnknownEtherType),
    }
}

#[inline(always)]
fn parse_ipv4_frame<'a, F: Fn(&[u8]) -> u32>(
    frame: &'a [u8],
    local_ip: u32,
    prefix_len: u8,
    listen_port: u16,
    enable_icmp_echo: bool,
    sum_fn: F,
) -> ParsedFrame<'a> {
    if frame.len() < ETH_HDR_LEN + IPV4_MIN_HDR_LEN {
        return ParsedFrame::Ignored(RxReject::TooShort);
    }
    let ver_ihl = frame[14];
    if (ver_ihl >> 4) != 4 {
        return ParsedFrame::Ignored(RxReject::BadIpv4Header);
    }
    let ihl_bytes = ((ver_ihl & 0x0f) as usize) * 4;
    if ihl_bytes < IPV4_MIN_HDR_LEN {
        return ParsedFrame::Ignored(RxReject::BadIpv4Header);
    }
    let total_len = u16::from_be_bytes([frame[16], frame[17]]) as usize;
    if total_len < ihl_bytes || ETH_HDR_LEN + total_len > frame.len() {
        return ParsedFrame::Ignored(RxReject::BadIpv4Header);
    }
    // Reject all IPv4 fragments (MF=1 or non-zero fragment offset).
    let flags_frag = u16::from_be_bytes([frame[20], frame[21]]);
    if (flags_frag & 0x3FFF) != 0 {
        return ParsedFrame::Ignored(RxReject::Ipv4Fragment);
    }
    let src_ip = u32::from_be_bytes([frame[26], frame[27], frame[28], frame[29]]);
    let dst_ip = u32::from_be_bytes([frame[30], frame[31], frame[32], frame[33]]);
    if dst_ip != local_ip {
        return ParsedFrame::Ignored(RxReject::NotForUs);
    }
    if !is_valid_peer_ip(src_ip, local_ip, prefix_len) {
        return ParsedFrame::Ignored(RxReject::BadSourceIp);
    }
    let ip_addrs_sum = (src_ip >> 16) + (src_ip & 0xffff) + (dst_ip >> 16) + (dst_ip & 0xffff);
    let ip_ok = if ihl_bytes == IPV4_MIN_HDR_LEN {
        // Inline 20-byte IPv4 header checksum using already-loaded fields (zero indirect call).
        let ip_sum = u16::from_be_bytes([frame[14], frame[15]]) as u32
            + (total_len as u32)
            + u16::from_be_bytes([frame[18], frame[19]]) as u32
            + (flags_frag as u32)
            + u16::from_be_bytes([frame[22], frame[23]]) as u32
            + u16::from_be_bytes([frame[24], frame[25]]) as u32
            + ip_addrs_sum;
        rfc1071_fold16(ip_sum) == 0xffff
    } else {
        rfc1071_fold16(sum_fn(&frame[ETH_HDR_LEN..ETH_HDR_LEN + ihl_bytes])) == 0xffff
    };
    if !ip_ok {
        return ParsedFrame::Ignored(RxReject::BadIpv4Checksum);
    }

    let proto = frame[23];
    let Some(l4) = frame.get(ETH_HDR_LEN + ihl_bytes..ETH_HDR_LEN + total_len) else {
        return ParsedFrame::Ignored(RxReject::BadIpv4Header);
    };
    let src_mac = [frame[6], frame[7], frame[8], frame[9], frame[10], frame[11]];
    if !is_valid_unicast_mac(src_mac) {
        return ParsedFrame::Ignored(RxReject::BadSourceMac);
    }

    if proto == IP_PROTO_TCP {
        if l4.len() < TCP_MIN_HDR_LEN {
            return ParsedFrame::Ignored(RxReject::BadTcpHeader);
        }
        let src_port = u16::from_be_bytes([l4[0], l4[1]]);
        let dst_port = u16::from_be_bytes([l4[2], l4[3]]);
        if dst_port != listen_port {
            return ParsedFrame::Ignored(RxReject::WrongPort);
        }
        if src_port == 0 {
            return ParsedFrame::Ignored(RxReject::BadTcpHeader);
        }
        let data_off_byte = l4[12];
        let data_off = ((data_off_byte >> 4) as usize) * 4;
        if data_off < TCP_MIN_HDR_LEN || data_off > l4.len() {
            return ParsedFrame::Ignored(RxReject::BadTcpHeader);
        }
        let seq = u32::from_be_bytes([l4[4], l4[5], l4[6], l4[7]]);
        let ack = u32::from_be_bytes([l4[8], l4[9], l4[10], l4[11]]);
        let flags = l4[13];
        let window = u16::from_be_bytes([l4[14], l4[15]]);
        let tcp_pseudo = ip_addrs_sum + (IP_PROTO_TCP as u32) + (l4.len() as u32);
        let tcp_cksum_ok = if l4.len() == TCP_MIN_HDR_LEN {
            // Fast-path bare 20-byte TCP header (ACK/FIN/RST): sum all 10 halfwords inline
            // in registers, reusing `ip_addrs_sum` and already-loaded header fields.
            let sum = tcp_pseudo
                + (src_port as u32)
                + (dst_port as u32)
                + (seq >> 16)
                + (seq & 0xffff)
                + (ack >> 16)
                + (ack & 0xffff)
                + ((data_off_byte as u32) << 8)
                + (flags as u32)
                + (window as u32)
                + u16::from_be_bytes([l4[16], l4[17]]) as u32
                + u16::from_be_bytes([l4[18], l4[19]]) as u32;
            rfc1071_fold16(sum) == 0xffff
        } else {
            let tcp_body = rfc1071_fold16(sum_fn(l4)) as u32;
            rfc1071_fold16(tcp_pseudo + tcp_body) == 0xffff
        };
        if !tcp_cksum_ok {
            return ParsedFrame::Ignored(RxReject::BadTcpChecksum);
        }
        let mss = if (flags & TCP_SYN) != 0 && data_off > TCP_MIN_HDR_LEN {
            l4.get(TCP_MIN_HDR_LEN..data_off)
                .and_then(parse_tcp_mss_option)
        } else {
            None
        };
        let Some(payload) = l4.get(data_off..) else {
            return ParsedFrame::Ignored(RxReject::BadTcpHeader);
        };
        return ParsedFrame::Tcp(ParsedTcp {
            src_mac,
            src_ip,
            dst_ip,
            src_port,
            dst_port,
            seq,
            ack,
            flags,
            window,
            mss,
            payload,
        });
    }

    if enable_icmp_echo && proto == IP_PROTO_ICMP {
        if l4.len() < 8 || ETH_HDR_LEN + IPV4_MIN_HDR_LEN + l4.len() > MAX_FRAME_LEN {
            return ParsedFrame::Ignored(RxReject::BadIcmp);
        }
        // ICMP Echo Request: type == 8, code == 0.
        if l4[0] != 8 || l4[1] != 0 {
            return ParsedFrame::Ignored(RxReject::BadIcmp);
        }
        if rfc1071_fold16(sum_fn(l4)) != 0xffff {
            return ParsedFrame::Ignored(RxReject::BadIcmp);
        }
        return ParsedFrame::IcmpEchoRequest {
            src_mac,
            src_ip,
            icmp_payload: l4,
        };
    }

    ParsedFrame::Ignored(RxReject::NotForUs)
}

#[cold]
#[inline(never)]
pub(crate) fn parse_arp_frame(frame: &[u8], local_ip: u32, prefix_len: u8) -> ParsedFrame<'_> {
    if frame.len() < ARP_FRAME_LEN {
        return ParsedFrame::Ignored(RxReject::TooShort);
    }
    let eth_src_mac = [frame[6], frame[7], frame[8], frame[9], frame[10], frame[11]];
    if !is_valid_unicast_mac(eth_src_mac) {
        return ParsedFrame::Ignored(RxReject::BadSourceMac);
    }
    let arp = &frame[ETH_HDR_LEN..ARP_FRAME_LEN];
    let htype = u16::from_be_bytes([arp[0], arp[1]]);
    let ptype = u16::from_be_bytes([arp[2], arp[3]]);
    let hlen = arp[4];
    let plen = arp[5];
    let oper = u16::from_be_bytes([arp[6], arp[7]]);
    if htype != 1 || ptype != ETH_TYPE_IPV4 || hlen != 6 || plen != 4 || oper != 1 {
        return ParsedFrame::Ignored(RxReject::NotForUs);
    }
    let tpa = u32::from_be_bytes([arp[24], arp[25], arp[26], arp[27]]);
    if tpa != local_ip {
        return ParsedFrame::Ignored(RxReject::NotForUs);
    }
    let spa = u32::from_be_bytes([arp[14], arp[15], arp[16], arp[17]]);
    // Reject spoofed LAND/broadcast/multicast/0.0.0.0/8, accept normal peer IPs.
    if !is_valid_peer_ip(spa, local_ip, prefix_len) {
        return ParsedFrame::Ignored(RxReject::BadSourceIp);
    }
    let src_mac = [arp[8], arp[9], arp[10], arp[11], arp[12], arp[13]];
    if !is_valid_unicast_mac(src_mac) {
        return ParsedFrame::Ignored(RxReject::BadSourceMac);
    }
    ParsedFrame::ArpRequest {
        src_mac,
        src_ip: spa,
    }
}

/// Parse TCP MSS option (kind=2, len=4) from TCP option bytes with strict bounds checking.
#[cold]
#[inline(never)]
pub(crate) fn parse_tcp_mss_option(opts: &[u8]) -> Option<u16> {
    let mut i = 0usize;
    while i < opts.len() {
        match opts[i] {
            0 => break,      // End of Option List
            1 => i += 1,     // NOP
            kind => {
                if i + 1 >= opts.len() {
                    break;
                }
                let opt_len = opts[i + 1] as usize;
                if opt_len < 2 || i + opt_len > opts.len() {
                    break;
                }
                if kind == 2 && opt_len == 4 {
                    return Some(u16::from_be_bytes([opts[i + 2], opts[i + 3]]));
                }
                i += opt_len;
            }
        }
    }
    None
}

/// Build a 42-byte Ethernet ARP Reply directly into `tx_buf`.
#[cold]
#[inline(never)]
pub fn build_arp_reply(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    dst_mac: [u8; 6],
    dst_ip: u32,
) -> usize {
    let frame = tx_buf.frame_mut();
    frame[0..6].copy_from_slice(&dst_mac);
    frame[6..12].copy_from_slice(&local_mac);
    frame[12] = 0x08;
    frame[13] = 0x06;

    let arp = &mut frame[ETH_HDR_LEN..ARP_FRAME_LEN];
    arp[0..2].copy_from_slice(&1u16.to_be_bytes()); // HTYPE = Ethernet
    arp[2..4].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes()); // PTYPE = IPv4
    arp[4] = 6; // HLEN
    arp[5] = 4; // PLEN
    arp[6..8].copy_from_slice(&2u16.to_be_bytes()); // OPER = Reply
    arp[8..14].copy_from_slice(&local_mac);
    arp[14..18].copy_from_slice(&local_ip.to_be_bytes());
    arp[18..24].copy_from_slice(&dst_mac);
    arp[24..28].copy_from_slice(&dst_ip.to_be_bytes());
    ARP_FRAME_LEN
}

/// Build an Ethernet + IPv4 + ICMPv4 Echo Reply directly into `tx_buf`.
pub fn build_icmp_echo_reply(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    dst_mac: [u8; 6],
    dst_ip: u32,
    ip_id: u16,
    req_icmp: &[u8],
    sum_fn: fn(&[u8]) -> u32,
) -> usize {
    build_icmp_echo_reply_with(
        tx_buf, local_mac, local_ip, dst_mac, dst_ip, ip_id, req_icmp, sum_fn,
    )
}

/// Hot-path ICMPv4 Echo Reply builder calling [`rfc1071_sum`] directly (zero indirect `jalr`).
#[cold]
#[inline(never)]
pub(crate) fn build_icmp_echo_reply_direct(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    dst_mac: [u8; 6],
    dst_ip: u32,
    ip_id: u16,
    req_icmp: &[u8],
) -> usize {
    build_icmp_echo_reply_with(
        tx_buf,
        local_mac,
        local_ip,
        dst_mac,
        dst_ip,
        ip_id,
        req_icmp,
        rfc1071_sum,
    )
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn build_icmp_echo_reply_with<F: Fn(&[u8]) -> u32>(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    dst_mac: [u8; 6],
    dst_ip: u32,
    ip_id: u16,
    req_icmp: &[u8],
    sum_fn: F,
) -> usize {
    let icmp_len = req_icmp.len();
    let total_ip_len = IPV4_MIN_HDR_LEN.saturating_add(icmp_len);
    let total_frame_len = ETH_HDR_LEN.saturating_add(total_ip_len);
    if icmp_len < 8 || total_frame_len > MAX_FRAME_LEN {
        return 0;
    }

    let Some((eth, after_eth)) = tx_buf.frame.split_first_chunk_mut::<ETH_HDR_LEN>() else {
        return 0;
    };
    eth[0] = dst_mac[0];
    eth[1] = dst_mac[1];
    eth[2] = dst_mac[2];
    eth[3] = dst_mac[3];
    eth[4] = dst_mac[4];
    eth[5] = dst_mac[5];
    eth[6] = local_mac[0];
    eth[7] = local_mac[1];
    eth[8] = local_mac[2];
    eth[9] = local_mac[3];
    eth[10] = local_mac[4];
    eth[11] = local_mac[5];
    eth[12] = 0x08;
    eth[13] = 0x00;

    let Some((ip, after_ip)) = after_eth.split_first_chunk_mut::<IPV4_MIN_HDR_LEN>() else {
        return 0;
    };
    let _ = write_ipv4_header(
        ip,
        total_ip_len as u16,
        ip_id,
        IP_PROTO_ICMP,
        local_ip,
        dst_ip,
    );

    let Some(icmp) = after_ip.get_mut(..icmp_len) else {
        return 0;
    };
    icmp.copy_from_slice(req_icmp);
    icmp[0] = 0; // Echo Reply
    icmp[1] = 0;
    icmp[2] = 0;
    icmp[3] = 0;
    let cksum = !rfc1071_fold16(sum_fn(icmp));
    let ck = cksum.to_be_bytes();
    icmp[2] = ck[0];
    icmp[3] = ck[1];

    total_frame_len
}

/// Parameters for serializing an outgoing IPv4/TCP Ethernet frame.
#[derive(Debug, Clone, Copy)]
pub struct TcpTxHeader {
    pub dst_mac: [u8; 6],
    pub dst_ip: u32,
    pub dst_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub mss_opt: Option<u16>,
    pub ip_id: u16,
}

/// Build an outgoing Ethernet + IPv4 + TCP frame directly into 4-byte-aligned `tx_buf`,
/// copying up to two payload slices `(p1, p2)` in a single pass and computing both IPv4
/// and TCP RFC 1071 checksums.
#[inline]
pub fn build_tcp_frame_parts(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    local_port: u16,
    hdr: &TcpTxHeader,
    p1: &[u8],
    p2: &[u8],
    sum_fn: fn(&[u8]) -> u32,
) -> usize {
    build_tcp_frame_parts_with(
        tx_buf,
        local_mac,
        local_ip,
        local_port,
        hdr,
        p1,
        p2,
        |dst, src| {
            dst.copy_from_slice(src);
            rfc1071_fold16(sum_fn(dst)) as u32
        },
    )
}

/// Pre-packed little-endian 32-bit header words for zero-copy direct-to-DMA TX
/// (`14` words for 20 B TCP header, `15` words for 24 B SYN-ACK with MSS option).
///
/// Layout matches 4-byte-aligned `IFRAM1` NTB16 frame offsets:
/// - `hdr_words[0..12]`: Ethernet (14 B) + IPv4 (20 B) + TCP bytes `0..14`
/// - `hdr_words[12]`: `[wnd_hi, wnd_lo, 0, 0]` (patched with TCP checksum in one volatile `sw`)
/// - `hdr_words[13]`: `[0, 0, payload0, payload1]` (or `[0, 0, 2, 4]` when `mss_opt.is_some()`)
/// - `hdr_words[14]`: `[mss_hi, mss_lo, payload0, payload1]` (present iff `mss_opt.is_some()`)
///
/// Any remaining payload `(rem_p1, rem_p2)` starts at byte `56` (`60` with MSS), which is
/// both 4-byte aligned in DMA memory and an even byte offset inside the TCP segment.
#[derive(Debug, Clone, Copy)]
pub struct DirectTcpHeader<'a> {
    pub frame_len: usize,
    pub hdr_words: [u32; 15],
    pub hdr_word_count: usize,
    pub tcp_partial_sum: u32,
    pub rem_p1: &'a [u8],
    pub rem_p2: &'a [u8],
}

/// Build pre-packed 32-bit little-endian wire header words and RFC 1071 partial sum for
/// direct-to-IFRAM1 zero-copy TX, peeling the first `0..=2` payload bytes into the final
/// header word so `(rem_p1, rem_p2)` streams directly at 4-byte alignment.
#[inline(always)]
pub fn build_tcp_direct_header<'a>(
    local_mac: [u8; 6],
    local_ip: u32,
    local_port: u16,
    hdr: &TcpTxHeader,
    p1: &'a [u8],
    p2: &'a [u8],
) -> Option<DirectTcpHeader<'a>> {
    let tcp_hdr_len = if hdr.mss_opt.is_some() {
        TCP_SYNACK_HDR_LEN
    } else {
        TCP_MIN_HDR_LEN
    };
    let payload_len = p1.len().saturating_add(p2.len());
    let tcp_len = tcp_hdr_len.saturating_add(payload_len);
    let total_ip_len = IPV4_MIN_HDR_LEN.saturating_add(tcp_len);
    let total_frame_len = ETH_HDR_LEN.saturating_add(total_ip_len);
    if total_frame_len > MAX_FRAME_LEN {
        return None;
    }

    let ip_addrs_sum =
        (local_ip >> 16) + (local_ip & 0xffff) + (hdr.dst_ip >> 16) + (hdr.dst_ip & 0xffff);
    let ip_sum = 0x4500u32
        + (total_ip_len as u32)
        + (hdr.ip_id as u32)
        + 0x4000u32
        + ((64u32 << 8) | (IP_PROTO_TCP as u32))
        + ip_addrs_sum;
    let ip_ck = (!rfc1071_fold16(ip_sum)).to_be_bytes();

    let dm = hdr.dst_mac;
    let sm = local_mac;
    let tl = (total_ip_len as u16).to_be_bytes();
    let id = hdr.ip_id.to_be_bytes();
    let sip = local_ip.to_be_bytes();
    let dip = hdr.dst_ip.to_be_bytes();
    let sp = local_port.to_be_bytes();
    let dp = hdr.dst_port.to_be_bytes();
    let seq = hdr.seq.to_be_bytes();
    let ack = hdr.ack.to_be_bytes();
    let wnd = hdr.window.to_be_bytes();
    let data_off_byte = ((tcp_hdr_len / 4) as u8) << 4;

    // Peel the first 0..=2 payload bytes into the upper half of the last header word so
    // `(rem_p1, rem_p2)` always starts at a 4-byte-aligned IFRAM1 offset AND an even TCP offset.
    // Pattern matching eliminates all `.text` `RangeFrom::index` panicking bounds checks (`Neon #39 #1`).
    let (b0, b1, rem_p1, rem_p2) = match (p1, p2) {
        ([b0, b1, r1 @ ..], r2) => (*b0, *b1, r1, r2),
        ([b0], [b1, r2 @ ..]) => (*b0, *b1, r2, &[][..]),
        ([b0], []) => (*b0, 0u8, &[][..], &[][..]),
        ([], [b0, b1, r2 @ ..]) => (*b0, *b1, r2, &[][..]),
        ([], [b0]) => (*b0, 0u8, &[][..], &[][..]),
        ([], []) => (0u8, 0u8, &[][..], &[][..]),
    };

    let mut tcp_partial_sum = ip_addrs_sum
        + (IP_PROTO_TCP as u32)
        + (tcp_len as u32)
        + (local_port as u32)
        + (hdr.dst_port as u32)
        + (hdr.seq >> 16)
        + (hdr.seq & 0xffff)
        + (hdr.ack >> 16)
        + (hdr.ack & 0xffff)
        + ((data_off_byte as u32) << 8)
        + (hdr.flags as u32)
        + (hdr.window as u32)
        + ((b0 as u32) << 8)
        + (b1 as u32);

    let (w13, w14, hdr_word_count) = if let Some(mss) = hdr.mss_opt {
        let m = mss.to_be_bytes();
        tcp_partial_sum += 0x0204u32 + (mss as u32);
        (
            u32::from_le_bytes([0, 0, 2, 4]),
            u32::from_le_bytes([m[0], m[1], b0, b1]),
            15usize,
        )
    } else {
        (u32::from_le_bytes([0, 0, b0, b1]), 0u32, 14usize)
    };

    let hdr_words = [
        u32::from_le_bytes([dm[0], dm[1], dm[2], dm[3]]),
        u32::from_le_bytes([dm[4], dm[5], sm[0], sm[1]]),
        u32::from_le_bytes([sm[2], sm[3], sm[4], sm[5]]),
        u32::from_le_bytes([0x08, 0x00, 0x45, 0x00]),
        u32::from_le_bytes([tl[0], tl[1], id[0], id[1]]),
        u32::from_le_bytes([0x40, 0x00, 64, IP_PROTO_TCP]),
        u32::from_le_bytes([ip_ck[0], ip_ck[1], sip[0], sip[1]]),
        u32::from_le_bytes([sip[2], sip[3], dip[0], dip[1]]),
        u32::from_le_bytes([dip[2], dip[3], sp[0], sp[1]]),
        u32::from_le_bytes([dp[0], dp[1], seq[0], seq[1]]),
        u32::from_le_bytes([seq[2], seq[3], ack[0], ack[1]]),
        u32::from_le_bytes([ack[2], ack[3], data_off_byte, hdr.flags]),
        u32::from_le_bytes([wnd[0], wnd[1], 0, 0]),
        w13,
        w14,
    ];

    Some(DirectTcpHeader {
        frame_len: total_frame_len,
        hdr_words,
        hdr_word_count,
        tcp_partial_sum,
        rem_p1,
        rem_p2,
    })
}

/// Fallback outgoing TCP frame builder calling [`rfc1071_sum`] directly
/// (kept `#[cold]` out of `.sram_hot` now that direct-to-IFRAM1 TX is active).
#[cold]
#[inline(never)]
pub(crate) fn build_tcp_frame_parts_direct(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    local_port: u16,
    hdr: &TcpTxHeader,
    p1: &[u8],
    p2: &[u8],
) -> usize {
    #[cfg(feature = "sram-hot")]
    {
        build_tcp_frame_parts_with(
            tx_buf,
            local_mac,
            local_ip,
            local_port,
            hdr,
            p1,
            p2,
            copy_and_rfc1071_sum,
        )
    }
    #[cfg(not(feature = "sram-hot"))]
    {
        build_tcp_frame_parts_with(
            tx_buf,
            local_mac,
            local_ip,
            local_port,
            hdr,
            p1,
            p2,
            |dst, src| {
                dst.copy_from_slice(src);
                rfc1071_sum(dst)
            },
        )
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn build_tcp_frame_parts_with<C: Fn(&mut [u8], &[u8]) -> u32>(
    tx_buf: &mut AlignedTxBuf,
    local_mac: [u8; 6],
    local_ip: u32,
    local_port: u16,
    hdr: &TcpTxHeader,
    p1: &[u8],
    p2: &[u8],
    copy_and_sum: C,
) -> usize {
    const BASE_HDR_LEN: usize = ETH_HDR_LEN + IPV4_MIN_HDR_LEN + TCP_MIN_HDR_LEN;
    let tcp_hdr_len = if hdr.mss_opt.is_some() {
        TCP_SYNACK_HDR_LEN
    } else {
        TCP_MIN_HDR_LEN
    };
    let payload_len = p1.len().saturating_add(p2.len());
    let tcp_len = tcp_hdr_len.saturating_add(payload_len);
    let total_ip_len = IPV4_MIN_HDR_LEN.saturating_add(tcp_len);
    let total_frame_len = ETH_HDR_LEN.saturating_add(total_ip_len);
    if total_frame_len > MAX_FRAME_LEN {
        return 0;
    }

    // Slice once into fixed-size 54-byte `[Eth(14) | IPv4(20) | TCP(20)]` + tail so LLVM
    // eliminates ALL `Range::index_mut` and `copy_from_slice` RRAM `jalr` calls (`Neon #33 #1`).
    let Some((hdr54, tail)) = tx_buf.frame.split_first_chunk_mut::<BASE_HDR_LEN>() else {
        return 0;
    };
    let Some((eth, ip_and_tcp)) = hdr54.split_first_chunk_mut::<ETH_HDR_LEN>() else {
        return 0;
    };
    let Some((ip, tcp)) = ip_and_tcp.split_first_chunk_mut::<IPV4_MIN_HDR_LEN>() else {
        return 0;
    };
    let Some((tcp, _)) = tcp.split_first_chunk_mut::<TCP_MIN_HDR_LEN>() else {
        return 0;
    };

    // Ethernet header (14 B)
    eth[0] = hdr.dst_mac[0];
    eth[1] = hdr.dst_mac[1];
    eth[2] = hdr.dst_mac[2];
    eth[3] = hdr.dst_mac[3];
    eth[4] = hdr.dst_mac[4];
    eth[5] = hdr.dst_mac[5];
    eth[6] = local_mac[0];
    eth[7] = local_mac[1];
    eth[8] = local_mac[2];
    eth[9] = local_mac[3];
    eth[10] = local_mac[4];
    eth[11] = local_mac[5];
    eth[12] = 0x08;
    eth[13] = 0x00;

    // IPv4 header (20 B, 4-byte aligned at raw[16..36]), returning shared `ip_addrs_sum`.
    let ip_addrs_sum = write_ipv4_header(
        ip,
        total_ip_len as u16,
        hdr.ip_id,
        IP_PROTO_TCP,
        local_ip,
        hdr.dst_ip,
    );

    // TCP header (20 B, 4-byte aligned at raw[36..56]).
    let data_off_byte = ((tcp_hdr_len / 4) as u8) << 4;
    let sp = local_port.to_be_bytes();
    let dp = hdr.dst_port.to_be_bytes();
    let seq = hdr.seq.to_be_bytes();
    let ack = hdr.ack.to_be_bytes();
    let wnd = hdr.window.to_be_bytes();
    tcp[0] = sp[0];
    tcp[1] = sp[1];
    tcp[2] = dp[0];
    tcp[3] = dp[1];
    tcp[4] = seq[0];
    tcp[5] = seq[1];
    tcp[6] = seq[2];
    tcp[7] = seq[3];
    tcp[8] = ack[0];
    tcp[9] = ack[1];
    tcp[10] = ack[2];
    tcp[11] = ack[3];
    tcp[12] = data_off_byte;
    tcp[13] = hdr.flags;
    tcp[14] = wnd[0];
    tcp[15] = wnd[1];
    tcp[18] = 0;
    tcp[19] = 0;

    // Compute TCP pseudo-header + 20/24-byte TCP header checksum directly in registers.
    let mut tcp_sum = ip_addrs_sum
        + (IP_PROTO_TCP as u32)
        + (tcp_len as u32)
        + (local_port as u32)
        + (hdr.dst_port as u32)
        + (hdr.seq >> 16)
        + (hdr.seq & 0xffff)
        + (hdr.ack >> 16)
        + (hdr.ack & 0xffff)
        + ((data_off_byte as u32) << 8)
        + (hdr.flags as u32)
        + (hdr.window as u32);

    let payload_dst = if let Some(mss) = hdr.mss_opt {
        let m = mss.to_be_bytes();
        let Some((opt4, rest)) = tail.split_first_chunk_mut::<4>() else {
            return 0;
        };
        opt4[0] = 2; // MSS option kind
        opt4[1] = 4; // MSS option length
        opt4[2] = m[0];
        opt4[3] = m[1];
        tcp_sum += 0x0204u32 + (mss as u32);
        rest
    } else {
        tail
    };

    // Single-pass payload copy + checksum; skipped completely for control segments (ACK/SYN-ACK/FIN/RST).
    if !p1.is_empty() {
        if let Some(d1) = payload_dst.get_mut(..p1.len()) {
            tcp_sum += copy_and_sum(d1, p1);
        }
    }
    if !p2.is_empty() {
        if let Some(d2) = payload_dst.get_mut(p1.len()..payload_len) {
            let s2 = copy_and_sum(d2, p2);
            tcp_sum += if (p1.len() & 1) != 0 {
                (s2 as u16).swap_bytes() as u32
            } else {
                s2
            };
        }
    }

    let cksum = !rfc1071_fold16(tcp_sum);
    let ck = cksum.to_be_bytes();
    tcp[16] = ck[0];
    tcp[17] = ck[1];

    total_frame_len
}

#[inline(always)]
fn write_ipv4_header(
    ip: &mut [u8; IPV4_MIN_HDR_LEN],
    total_len: u16,
    ip_id: u16,
    proto: u8,
    src_ip: u32,
    dst_ip: u32,
) -> u32 {
    let tl = total_len.to_be_bytes();
    let id = ip_id.to_be_bytes();
    let src = src_ip.to_be_bytes();
    let dst = dst_ip.to_be_bytes();
    ip[0] = 0x45; // IPv4, IHL=5 (20 B)
    ip[1] = 0x00; // DSCP/ECN
    ip[2] = tl[0];
    ip[3] = tl[1];
    ip[4] = id[0];
    ip[5] = id[1];
    ip[6] = 0x40; // DF=1
    ip[7] = 0x00; // frag offset = 0
    ip[8] = 64; // TTL = 64
    ip[9] = proto;
    ip[12] = src[0];
    ip[13] = src[1];
    ip[14] = src[2];
    ip[15] = src[3];
    ip[16] = dst[0];
    ip[17] = dst[1];
    ip[18] = dst[2];
    ip[19] = dst[3];
    // Compute exact 20-byte IPv4 header checksum directly in registers (zero indirect call).
    let ip_addrs_sum = (src_ip >> 16) + (src_ip & 0xffff) + (dst_ip >> 16) + (dst_ip & 0xffff);
    let ip_sum = 0x4500u32
        + (total_len as u32)
        + (ip_id as u32)
        + 0x4000u32
        + ((64u32 << 8) | (proto as u32))
        + ip_addrs_sum;
    let cksum = !rfc1071_fold16(ip_sum);
    let ck = cksum.to_be_bytes();
    ip[10] = ck[0];
    ip[11] = ck[1];
    ip_addrs_sum
}
