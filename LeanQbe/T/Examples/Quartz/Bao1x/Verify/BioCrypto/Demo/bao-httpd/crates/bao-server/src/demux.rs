//! Zero-allocation L2 Ethernet frame queue and packet classification helpers
//! for [`crate::BaoWebServer`] and `bao1x-acme-net`.

use alloc::boxed::Box;
use alloc::vec::Vec;

/// Maximum L2 Ethernet frame bytes handled by the demuxer.
pub const MAX_FRAME_LEN: usize = 1536;
/// Pre-allocated frames per port RX queue.
pub const DEMUX_QUEUE_FRAMES: usize = 32;

const ETH_TYPE_IPV4: u16 = 0x0800;
const ETH_TYPE_ARP: u16 = 0x0806;
const IP_PROTO_TCP: u8 = 6;

struct FrameSlot {
    len: u16,
    data: [u8; MAX_FRAME_LEN],
}

impl FrameSlot {
    fn empty() -> Self {
        Self {
            len: 0,
            data: [0u8; MAX_FRAME_LEN],
        }
    }
}

/// Fixed-capacity ring buffer of pre-allocated L2 Ethernet frames (zero runtime alloc).
pub struct FrameQueue {
    slots: Box<[FrameSlot]>,
    head: usize,
    tail: usize,
    count: usize,
}

impl FrameQueue {
    pub fn new(capacity: usize) -> Self {
        let cap = capacity.max(2);
        let mut v = Vec::with_capacity(cap);
        for _ in 0..cap {
            v.push(FrameSlot::empty());
        }
        Self {
            slots: v.into_boxed_slice(),
            head: 0,
            tail: 0,
            count: 0,
        }
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.count == self.slots.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub fn push(&mut self, frame: &[u8]) -> bool {
        if frame.is_empty() || frame.len() > MAX_FRAME_LEN || self.is_full() {
            return false;
        }
        let slot = &mut self.slots[self.tail];
        slot.len = frame.len() as u16;
        slot.data[..frame.len()].copy_from_slice(frame);
        let next = self.tail + 1;
        self.tail = if next == self.slots.len() { 0 } else { next };
        self.count += 1;
        true
    }

    #[inline]
    pub fn pop(&mut self, out: &mut [u8]) -> Option<usize> {
        if self.count == 0 {
            return None;
        }
        let slot = &self.slots[self.head];
        let len = slot.len as usize;
        let next = self.head + 1;
        self.head = if next == self.slots.len() { 0 } else { next };
        self.count -= 1;
        if len > out.len() {
            return None;
        }
        out[..len].copy_from_slice(&slot.data[..len]);
        Some(len)
    }
}

/// Demux classification for an incoming L2 Ethernet frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameRoute {
    HttpsOnly,
    HttpOnly,
    Both,
}

/// Zero-panic L2/L3/L4 frame classifier.
pub fn classify_frame(frame: &[u8], http_port: u16, http_enabled: bool) -> FrameRoute {
    if !http_enabled || frame.len() < 14 {
        return FrameRoute::HttpsOnly;
    }
    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    match ethertype {
        ETH_TYPE_ARP => FrameRoute::Both,
        ETH_TYPE_IPV4 => {
            if frame.len() < 14 + 20 {
                return FrameRoute::HttpsOnly;
            }
            let version = frame[14] >> 4;
            let ihl = ((frame[14] & 0x0f) as usize) * 4;
            if version != 4 || ihl < 20 {
                return FrameRoute::HttpsOnly;
            }
            // S-06: Non-initial IPv4 fragments do not carry a TCP header; route to HttpsOnly.
            if ((frame[20] & 0x1f) | frame[21]) != 0 {
                return FrameRoute::HttpsOnly;
            }
            let proto = frame[14 + 9];
            if proto != IP_PROTO_TCP {
                return FrameRoute::HttpsOnly;
            }
            let tcp_off = 14 + ihl;
            if frame.len() < tcp_off + 4 {
                return FrameRoute::HttpsOnly;
            }
            let dst_port = u16::from_be_bytes([frame[tcp_off + 2], frame[tcp_off + 3]]);
            if dst_port == http_port {
                FrameRoute::HttpOnly
            } else {
                FrameRoute::HttpsOnly
            }
        }
        _ => FrameRoute::HttpsOnly,
    }
}

/// Zero-panic L2/L3/L4 check for an IPv4 TCP pure `SYN` packet (`SYN=1, ACK=0`) addressed
/// to `dst_port` (`OPT-2B` L2 silent-SYN overload gate).
#[inline]
pub fn is_pure_tcp_syn(frame: &[u8], dst_port: u16) -> bool {
    if frame.len() < 14 + 20 + 20 {
        return false;
    }
    let ver_ihl = frame[14];
    // Fast path for standard 20-byte IPv4 header (99.99% of frames): check TCP flags first so
    // established ACK/data/FIN/RST frames reject in 3 instructions under overload!
    if ver_ihl == 0x45 {
        if (frame[47] & 0x12) != 0x02 {
            return false;
        }
        if frame[23] != IP_PROTO_TCP || frame[12] != 0x08 || frame[13] != 0x00 {
            return false;
        }
        if u16::from_be_bytes([frame[36], frame[37]]) != dst_port {
            return false;
        }
        if ((frame[20] & 0x1f) | frame[21]) != 0 {
            return false;
        }
        let ip_total_len = u16::from_be_bytes([frame[16], frame[17]]) as usize;
        return ip_total_len >= 20 + 14 && frame.len() >= 14 + ip_total_len;
    }
    if frame[12] != 0x08 || frame[13] != 0x00 || (ver_ihl >> 4) != 4 {
        return false;
    }
    let ihl = ((ver_ihl & 0x0f) as usize) * 4;
    if ihl < 20 {
        return false;
    }
    let ip_total_len = u16::from_be_bytes([frame[14 + 2], frame[14 + 3]]) as usize;
    if ip_total_len < ihl + 14 || frame.len() < 14 + ip_total_len {
        return false;
    }
    // Non-initial IPv4 fragments do not carry a TCP header.
    if ((frame[14 + 6] & 0x1f) | frame[14 + 7]) != 0 {
        return false;
    }
    if frame[14 + 9] != IP_PROTO_TCP {
        return false;
    }
    let tcp_off = 14 + ihl;
    if frame.len() < tcp_off + 14 {
        return false;
    }
    let pkt_dst_port = u16::from_be_bytes([frame[tcp_off + 2], frame[tcp_off + 3]]);
    if pkt_dst_port != dst_port {
        return false;
    }
    let tcp_flags = frame[tcp_off + 13];
    // Pure SYN: SYN (0x02) set, ACK (0x10) clear.
    (tcp_flags & 0x12) == 0x02
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_ipv4_tcp_frame(dst_port: u16, tcp_flags: u8, payload: &[u8]) -> Vec<u8> {
        let mut frame = Vec::with_capacity(54 + payload.len());
        frame.extend_from_slice(&[0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]);
        frame.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x99]);
        frame.extend_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
        let total_len = (20 + 20 + payload.len()) as u16;
        let mut ip = [0u8; 20];
        ip[0] = 0x45;
        ip[2..4].copy_from_slice(&total_len.to_be_bytes());
        ip[8] = 64;
        ip[9] = IP_PROTO_TCP;
        ip[12..16].copy_from_slice(&[10, 77, 0, 1]);
        ip[16..20].copy_from_slice(&[10, 77, 0, 2]);
        frame.extend_from_slice(&ip);
        let mut tcp = [0u8; 20];
        tcp[0..2].copy_from_slice(&40_000u16.to_be_bytes());
        tcp[2..4].copy_from_slice(&dst_port.to_be_bytes());
        tcp[12] = 5 << 4;
        tcp[13] = tcp_flags;
        frame.extend_from_slice(&tcp);
        frame.extend_from_slice(payload);
        frame
    }

    #[test]
    fn opt2b_l2_silent_syn_gate_detects_pure_syn() {
        let syn_443 = build_ipv4_tcp_frame(443, 0x02, &[]);
        let ack_data_443 = build_ipv4_tcp_frame(443, 0x18, b"GET / HTTP/1.1");
        let syn_ack_443 = build_ipv4_tcp_frame(443, 0x12, &[]);
        let fin_ack_443 = build_ipv4_tcp_frame(443, 0x11, &[]);
        let syn_80 = build_ipv4_tcp_frame(80, 0x02, &[]);

        assert!(is_pure_tcp_syn(&syn_443, 443));
        assert!(!is_pure_tcp_syn(&ack_data_443, 443));
        assert!(!is_pure_tcp_syn(&syn_ack_443, 443));
        assert!(!is_pure_tcp_syn(&fin_ack_443, 443));
        assert!(!is_pure_tcp_syn(&syn_80, 443));
        assert!(!is_pure_tcp_syn(&[], 443));
        assert!(!is_pure_tcp_syn(&[0u8; 13], 443));
        assert!(!is_pure_tcp_syn(&[0u8; 53], 443));
    }

    #[test]
    fn s06_classify_frame_routes_ipv4_non_initial_fragments_to_https_only() {
        let mut http_pkt = build_ipv4_tcp_frame(80, 0x18, b"GET / HTTP/1.1");
        assert_eq!(classify_frame(&http_pkt, 80, true), FrameRoute::HttpOnly);

        http_pkt[21] = 0x01;
        assert_eq!(classify_frame(&http_pkt, 80, true), FrameRoute::HttpsOnly);

        http_pkt[21] = 0x00;
        http_pkt[20] = 0x01;
        assert_eq!(classify_frame(&http_pkt, 80, true), FrameRoute::HttpsOnly);

        http_pkt[20] = 0x20;
        assert_eq!(classify_frame(&http_pkt, 80, true), FrameRoute::HttpOnly);
    }
}
