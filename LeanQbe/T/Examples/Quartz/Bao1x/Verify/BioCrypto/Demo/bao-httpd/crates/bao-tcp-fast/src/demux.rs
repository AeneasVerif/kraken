//! Compact zero-allocation L2 Ethernet frame classifier for front-end RX demux.
//!
//! Drops mDNS (UDP/5353), non-local multicast/broadcast noise, IPv4 fragments, and
//! truncated/malformed frames before they reach TCP pools or outbound client stacks.

#![forbid(unsafe_code)]

use crate::wire::{
    ARP_FRAME_LEN, ETH_HDR_LEN, ETH_TYPE_ARP, ETH_TYPE_IPV4, IP_PROTO_TCP, IPV4_MIN_HDR_LEN,
    TCP_MIN_HDR_LEN,
};

const IP_PROTO_UDP: u8 = 17;
const UDP_HDR_LEN: usize = 8;
const PORT_SNTP: u16 = 123;
const PORT_MDNS: u16 = 5353;

/// Active outbound TCP 4-tuple (combined with `local_ip`) expected on the RX path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ActiveOutboundTcp {
    pub local_port: u16,
    pub remote_ip: [u8; 4],
    pub remote_port: u16,
}

/// Destination route selected by [`classify_l2_frame`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum L2Route {
    /// Valid ARP frame (to be handled by server/outbound ARP responder).
    Arp,
    /// Unicast IPv4 TCP segment targeting the primary HTTPS listener port.
    ServerHttps,
    /// Unicast IPv4 TCP segment targeting the optional SSH listener port.
    Ssh,
    /// Matching active outbound TCP 4-tuple or active SNTP (UDP/123) reply.
    Outbound,
    /// Noise, multicast/broadcast, unknown port/protocol, or malformed/truncated frame.
    Drop,
}

/// Classify a raw L2 Ethernet frame with zero heap allocations and zero panics.
#[inline]
pub fn classify_l2_frame(
    frame: &[u8],
    local_ip: [u8; 4],
    https_port: u16,
    ssh_port: Option<u16>,
    outbound_tcp: Option<ActiveOutboundTcp>,
    active_sntp_ip: Option<[u8; 4]>,
) -> L2Route {
    if frame.len() < ETH_HDR_LEN {
        return L2Route::Drop;
    }

    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    if ethertype == ETH_TYPE_ARP {
        return if frame.len() >= ARP_FRAME_LEN {
            L2Route::Arp
        } else {
            L2Route::Drop
        };
    }

    if ethertype != ETH_TYPE_IPV4 {
        return L2Route::Drop;
    }

    // Drop L2 multicast and broadcast noise early (bit 0 of dst MAC octet 0 is I/G bit).
    if (frame[0] & 1) != 0 {
        return L2Route::Drop;
    }

    let ip = &frame[ETH_HDR_LEN..];
    if ip.len() < IPV4_MIN_HDR_LEN {
        return L2Route::Drop;
    }

    // Require IPv4 (version == 4), valid IHL >= 20, and non-truncated total length.
    if (ip[0] >> 4) != 4 {
        return L2Route::Drop;
    }
    let ihl = ((ip[0] & 0x0f) as usize) * 4;
    if ihl < IPV4_MIN_HDR_LEN || ip.len() < ihl {
        return L2Route::Drop;
    }
    let total_len = u16::from_be_bytes([ip[2], ip[3]]) as usize;
    if total_len < ihl || total_len > ip.len() {
        return L2Route::Drop;
    }

    // Drop IPv4 fragments (MF bit or non-zero fragment offset).
    let flags_frag = u16::from_be_bytes([ip[6], ip[7]]);
    if (flags_frag & 0x3fff) != 0 {
        return L2Route::Drop;
    }

    // Require destination IP == local_ip (drops IPv4 multicast/broadcast/foreign unicast).
    if ip[16..20] != local_ip {
        return L2Route::Drop;
    }

    let src_ip = [ip[12], ip[13], ip[14], ip[15]];
    let proto = ip[9];
    let l4 = &ip[ihl..total_len];

    match proto {
        IP_PROTO_TCP => {
            if l4.len() < TCP_MIN_HDR_LEN {
                return L2Route::Drop;
            }
            let src_port = u16::from_be_bytes([l4[0], l4[1]]);
            let dst_port = u16::from_be_bytes([l4[2], l4[3]]);

            if dst_port == https_port {
                return L2Route::ServerHttps;
            }
            if ssh_port == Some(dst_port) {
                return L2Route::Ssh;
            }
            if let Some(out) = outbound_tcp
                && dst_port == out.local_port
                && src_ip == out.remote_ip
                && src_port == out.remote_port
            {
                return L2Route::Outbound;
            }
            L2Route::Drop
        }
        IP_PROTO_UDP => {
            if l4.len() < UDP_HDR_LEN {
                return L2Route::Drop;
            }
            let udp_len = u16::from_be_bytes([l4[4], l4[5]]) as usize;
            if udp_len < UDP_HDR_LEN || udp_len > l4.len() {
                return L2Route::Drop;
            }
            let src_port = u16::from_be_bytes([l4[0], l4[1]]);
            let dst_port = u16::from_be_bytes([l4[2], l4[3]]);

            if src_port == PORT_MDNS || dst_port == PORT_MDNS {
                return L2Route::Drop;
            }
            if let Some(sntp_ip) = active_sntp_ip
                && src_ip == sntp_ip
                && src_port == PORT_SNTP
            {
                return L2Route::Outbound;
            }
            L2Route::Drop
        }
        _ => L2Route::Drop,
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use super::*;

    const LOCAL_MAC: [u8; 6] = [0x02, 0xba, 0x01, 0x00, 0x00, 0x01];
    const PEER_MAC: [u8; 6] = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];
    const LOCAL_IP: [u8; 4] = [10, 0, 0, 2];
    const PEER_IP: [u8; 4] = [10, 0, 0, 1];
    const REMOTE_IP: [u8; 4] = [198, 51, 100, 10];
    const SNTP_IP: [u8; 4] = [203, 0, 113, 123];

    fn make_ipv4_l4(
        dst_mac: [u8; 6],
        src_ip: [u8; 4],
        dst_ip: [u8; 4],
        proto: u8,
        l4: &[u8],
    ) -> Vec<u8> {
        let total_len = (IPV4_MIN_HDR_LEN + l4.len()) as u16;
        let mut frame = Vec::with_capacity(ETH_HDR_LEN + total_len as usize);
        frame.extend_from_slice(&dst_mac);
        frame.extend_from_slice(&PEER_MAC);
        frame.extend_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
        let mut ip = [0u8; IPV4_MIN_HDR_LEN];
        ip[0] = 0x45; // IPv4, IHL=5 (20 bytes)
        ip[2..4].copy_from_slice(&total_len.to_be_bytes());
        ip[8] = 64;
        ip[9] = proto;
        ip[12..16].copy_from_slice(&src_ip);
        ip[16..20].copy_from_slice(&dst_ip);
        frame.extend_from_slice(&ip);
        frame.extend_from_slice(l4);
        frame
    }

    fn make_tcp_frame(
        dst_mac: [u8; 6],
        src_ip: [u8; 4],
        dst_ip: [u8; 4],
        src_port: u16,
        dst_port: u16,
    ) -> Vec<u8> {
        let mut tcp = [0u8; TCP_MIN_HDR_LEN];
        tcp[0..2].copy_from_slice(&src_port.to_be_bytes());
        tcp[2..4].copy_from_slice(&dst_port.to_be_bytes());
        tcp[12] = 0x50; // data offset = 5 (20 bytes)
        make_ipv4_l4(dst_mac, src_ip, dst_ip, IP_PROTO_TCP, &tcp)
    }

    fn make_udp_frame(
        dst_mac: [u8; 6],
        src_ip: [u8; 4],
        dst_ip: [u8; 4],
        src_port: u16,
        dst_port: u16,
    ) -> Vec<u8> {
        let mut udp = [0u8; UDP_HDR_LEN];
        udp[0..2].copy_from_slice(&src_port.to_be_bytes());
        udp[2..4].copy_from_slice(&dst_port.to_be_bytes());
        udp[4..6].copy_from_slice(&(UDP_HDR_LEN as u16).to_be_bytes());
        make_ipv4_l4(dst_mac, src_ip, dst_ip, IP_PROTO_UDP, &udp)
    }

    #[test]
    fn routes_arp_broadcast_and_unicast() {
        let mut arp = vec![0u8; ARP_FRAME_LEN];
        arp[0..6].copy_from_slice(&[0xff; 6]);
        arp[6..12].copy_from_slice(&PEER_MAC);
        arp[12..14].copy_from_slice(&ETH_TYPE_ARP.to_be_bytes());
        assert_eq!(
            classify_l2_frame(&arp, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Arp
        );

        // Truncated ARP frame must be dropped.
        assert_eq!(
            classify_l2_frame(&arp[..ARP_FRAME_LEN - 1], LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );
    }

    #[test]
    fn routes_https_and_ssh() {
        let https = make_tcp_frame(LOCAL_MAC, PEER_IP, LOCAL_IP, 54321, 443);
        assert_eq!(
            classify_l2_frame(&https, LOCAL_IP, 443, Some(22), None, None),
            L2Route::ServerHttps
        );

        let ssh = make_tcp_frame(LOCAL_MAC, PEER_IP, LOCAL_IP, 54322, 22);
        assert_eq!(
            classify_l2_frame(&ssh, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Ssh
        );
        // When SSH listener is disabled, port 22 is dropped.
        assert_eq!(
            classify_l2_frame(&ssh, LOCAL_IP, 443, None, None, None),
            L2Route::Drop
        );
    }

    #[test]
    fn routes_outbound_tcp_exact_4tuple_only() {
        let active = ActiveOutboundTcp {
            local_port: 49152,
            remote_ip: REMOTE_IP,
            remote_port: 443,
        };

        // Exact 4-tuple match -> Outbound.
        let ok = make_tcp_frame(LOCAL_MAC, REMOTE_IP, LOCAL_IP, 443, 49152);
        assert_eq!(
            classify_l2_frame(&ok, LOCAL_IP, 443, Some(22), Some(active), None),
            L2Route::Outbound
        );

        // Mismatched remote IP -> Drop.
        let bad_ip = make_tcp_frame(LOCAL_MAC, PEER_IP, LOCAL_IP, 443, 49152);
        assert_eq!(
            classify_l2_frame(&bad_ip, LOCAL_IP, 443, Some(22), Some(active), None),
            L2Route::Drop
        );

        // Mismatched remote port -> Drop.
        let bad_rport = make_tcp_frame(LOCAL_MAC, REMOTE_IP, LOCAL_IP, 8443, 49152);
        assert_eq!(
            classify_l2_frame(&bad_rport, LOCAL_IP, 443, Some(22), Some(active), None),
            L2Route::Drop
        );

        // Mismatched local port -> Drop.
        let bad_lport = make_tcp_frame(LOCAL_MAC, REMOTE_IP, LOCAL_IP, 443, 49153);
        assert_eq!(
            classify_l2_frame(&bad_lport, LOCAL_IP, 443, Some(22), Some(active), None),
            L2Route::Drop
        );

        // No active outbound TCP -> Drop.
        assert_eq!(
            classify_l2_frame(&ok, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );
    }

    #[test]
    fn routes_sntp_reply_and_drops_mdns_and_noise() {
        let sntp = make_udp_frame(LOCAL_MAC, SNTP_IP, LOCAL_IP, 123, 50123);
        assert_eq!(
            classify_l2_frame(&sntp, LOCAL_IP, 443, Some(22), None, Some(SNTP_IP)),
            L2Route::Outbound
        );
        // Wrong SNTP server IP -> Drop.
        assert_eq!(
            classify_l2_frame(&sntp, LOCAL_IP, 443, Some(22), None, Some(PEER_IP)),
            L2Route::Drop
        );
        // No active SNTP -> Drop.
        assert_eq!(
            classify_l2_frame(&sntp, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // mDNS UDP/5353 multicast and unicast -> Drop.
        let mdns_mcast = make_udp_frame(
            [0x01, 0x00, 0x5e, 0x00, 0x00, 0xfb],
            PEER_IP,
            [224, 0, 0, 251],
            5353,
            5353,
        );
        assert_eq!(
            classify_l2_frame(&mdns_mcast, LOCAL_IP, 443, Some(22), None, Some(PEER_IP)),
            L2Route::Drop
        );
        let mdns_ucast = make_udp_frame(LOCAL_MAC, PEER_IP, LOCAL_IP, 5353, 5353);
        assert_eq!(
            classify_l2_frame(&mdns_ucast, LOCAL_IP, 443, Some(22), None, Some(PEER_IP)),
            L2Route::Drop
        );

        // Broadcast MAC even with valid TCP dst port -> Drop.
        let bcast_tcp = make_tcp_frame([0xff; 6], PEER_IP, LOCAL_IP, 12345, 443);
        assert_eq!(
            classify_l2_frame(&bcast_tcp, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Foreign destination IP -> Drop.
        let foreign_ip = make_tcp_frame(LOCAL_MAC, PEER_IP, [10, 0, 0, 99], 12345, 443);
        assert_eq!(
            classify_l2_frame(&foreign_ip, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );
    }

    #[test]
    fn drops_truncated_and_malformed_frames() {
        // Empty and short Ethernet frames.
        assert_eq!(
            classify_l2_frame(&[], LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );
        assert_eq!(
            classify_l2_frame(&[0u8; 13], LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Unknown EtherType (IPv6 0x86DD).
        let mut ipv6 = vec![0u8; 64];
        ipv6[0..6].copy_from_slice(&LOCAL_MAC);
        ipv6[12..14].copy_from_slice(&0x86ddu16.to_be_bytes());
        assert_eq!(
            classify_l2_frame(&ipv6, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Truncated IPv4 header.
        let https = make_tcp_frame(LOCAL_MAC, PEER_IP, LOCAL_IP, 54321, 443);
        assert_eq!(
            classify_l2_frame(&https[..ETH_HDR_LEN + 19], LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Truncated TCP header.
        assert_eq!(
            classify_l2_frame(&https[..https.len() - 1], LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Bad IPv4 version (version=6).
        let mut bad_ver = https.clone();
        bad_ver[ETH_HDR_LEN] = 0x65;
        assert_eq!(
            classify_l2_frame(&bad_ver, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Bad IHL (< 5).
        let mut bad_ihl = https.clone();
        bad_ihl[ETH_HDR_LEN] = 0x44;
        assert_eq!(
            classify_l2_frame(&bad_ihl, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // IPv4 total_len larger than frame.
        let mut bad_len = https.clone();
        bad_len[ETH_HDR_LEN + 2..ETH_HDR_LEN + 4].copy_from_slice(&200u16.to_be_bytes());
        assert_eq!(
            classify_l2_frame(&bad_len, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Fragmented IPv4 packet (MF flag set).
        let mut frag = https.clone();
        frag[ETH_HDR_LEN + 6] = 0x20;
        assert_eq!(
            classify_l2_frame(&frag, LOCAL_IP, 443, Some(22), None, None),
            L2Route::Drop
        );

        // Truncated UDP header.
        let sntp = make_udp_frame(LOCAL_MAC, SNTP_IP, LOCAL_IP, 123, 50123);
        assert_eq!(
            classify_l2_frame(&sntp[..sntp.len() - 1], LOCAL_IP, 443, Some(22), None, Some(SNTP_IP)),
            L2Route::Drop
        );
    }

    #[test]
    fn drops_sntp_with_invalid_udp_length() {
        let valid_sntp = make_udp_frame(LOCAL_MAC, SNTP_IP, LOCAL_IP, 123, 50123);
        assert_eq!(
            classify_l2_frame(&valid_sntp, LOCAL_IP, 443, Some(22), None, Some(SNTP_IP)),
            L2Route::Outbound
        );

        let udp_len_off = ETH_HDR_LEN + IPV4_MIN_HDR_LEN + 4;

        // Truncated UDP length field (udp_len < UDP_HDR_LEN: 0 and 7) -> Drop.
        for bad_len in [0u16, 7u16] {
            let mut truncated = valid_sntp.clone();
            truncated[udp_len_off..udp_len_off + 2].copy_from_slice(&bad_len.to_be_bytes());
            assert_eq!(
                classify_l2_frame(&truncated, LOCAL_IP, 443, Some(22), None, Some(SNTP_IP)),
                L2Route::Drop
            );
        }

        // Oversized UDP length field (udp_len > l4.len(): 9 when l4.len() == 8) -> Drop.
        let mut oversized = valid_sntp;
        oversized[udp_len_off..udp_len_off + 2].copy_from_slice(&9u16.to_be_bytes());
        assert_eq!(
            classify_l2_frame(&oversized, LOCAL_IP, 443, Some(22), None, Some(SNTP_IP)),
            L2Route::Drop
        );
    }
}
