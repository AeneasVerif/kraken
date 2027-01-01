//! RFC 1071 ones'-complement internet checksum routines.
//!
//! - Default build (`#![forbid(unsafe_code)]`): [`rfc1071_sum_safe`] provides a
//!   zero-panic, pure-safe unrolled implementation.
//! - With `--features sram-hot`: [`rfc1071_sum_fast`] enables a 4x-unrolled
//!   aligned 32-bit `lw` burst loop placed in `.sram_hot.dp` on `riscv32`, bit-for-bit
//!   identical to [`rfc1071_sum_safe`].
//! - Hot-path packet parsing and serialization call [`rfc1071_sum`] directly
//!   (zero indirect `jalr` function-pointer dispatch).

/// Fold a 32-bit ones'-complement accumulator into a 16-bit RFC 1071 sum (`0..=0xFFFF`).
#[inline(always)]
pub const fn rfc1071_fold16(sum: u32) -> u16 {
    let s = (sum & 0xffff) + (sum >> 16);
    ((s & 0xffff) + (s >> 16)) as u16
}

/// Pure safe, zero-panic RFC 1071 ones'-complement data sum.
///
/// Returns the folded 16-bit big-endian RFC 1071 sum (`0..=0xFFFF`) widened to `u32`
/// (without final bitwise complement).
pub fn rfc1071_sum_safe(data: &[u8]) -> u32 {
    let mut sum: u32 = 0;
    let chunks = data.chunks_exact(8);
    let rem = chunks.remainder();
    for c in chunks {
        sum += u16::from_be_bytes([c[0], c[1]]) as u32;
        sum += u16::from_be_bytes([c[2], c[3]]) as u32;
        sum += u16::from_be_bytes([c[4], c[5]]) as u32;
        sum += u16::from_be_bytes([c[6], c[7]]) as u32;
        // Prevent 32-bit overflow only on very large slices (> 128 KiB):
        // since MTU is <= 1536 B, max sum is 768 * 0xFFFF < 2^26, well under u32::MAX.
        // Still fold periodically if callers pass > 64 KiB slices in tests.
        if sum >= 0x8000_0000 {
            sum = (sum & 0xffff) + (sum >> 16);
        }
    }
    let pairs = rem.chunks_exact(2);
    let tail = pairs.remainder();
    for p in pairs {
        sum += u16::from_be_bytes([p[0], p[1]]) as u32;
    }
    if let Some(&last) = tail.first() {
        sum += (last as u32) << 8;
    }
    rfc1071_fold16(sum) as u32
}

/// Fast 4x-unrolled aligned 32-bit (`lw`) RFC 1071 ones'-complement data sum.
///
/// Bit-for-bit identical to [`rfc1071_sum_safe`] for all slice lengths and alignments.
#[cfg(feature = "sram-hot")]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
#[inline(never)]
pub fn rfc1071_sum_fast(data: &[u8]) -> u32 {
    let mut ptr = data.as_ptr();
    let mut len = data.len();
    let misalign = (ptr as usize) & 3;
    let mut prefix_sum: u32 = 0;
    let mut odd_prefix = false;

    if misalign != 0 {
        let prefix_len = 4 - misalign; // 1, 2, or 3
        if len <= prefix_len {
            return rfc1071_sum_safe(data);
        }
        // SAFETY: `len > prefix_len` (`prefix_len` in 1..=3), so offsets `0..prefix_len` are in bounds.
        prefix_sum = match prefix_len {
            1 => (unsafe { *ptr } as u32) << 8,
            2 => u16::from_be_bytes(unsafe { [*ptr, *ptr.add(1)] }) as u32,
            _ => {
                u16::from_be_bytes(unsafe { [*ptr, *ptr.add(1)] }) as u32
                    + ((unsafe { *ptr.add(2) } as u32) << 8)
            }
        };
        odd_prefix = (prefix_len & 1) != 0;
        // SAFETY: `prefix_len < len` and `(ptr as usize + prefix_len) & 3 == 0`.
        ptr = unsafe { ptr.add(prefix_len) };
        len -= prefix_len;
    }

    // `ptr` is now guaranteed 4-byte aligned.
    let mut lo: u32 = 0;
    let mut hi: u32 = 0;

    // 4x-unrolled 16-byte word-burst loop (`4x lw` on RV32IMAC).
    // SAFETY: `ptr` is 4-byte aligned, `len & !15 <= len`, each iteration reads 16 in-bounds bytes.
    let end16 = unsafe { ptr.add(len & !15) };
    while ptr < end16 {
        let wp = ptr.cast::<u32>();
        let w0 = unsafe { wp.read() };
        let w1 = unsafe { wp.add(1).read() };
        let w2 = unsafe { wp.add(2).read() };
        let w3 = unsafe { wp.add(3).read() };
        let (s0, c0) = lo.overflowing_add(w0);
        let (s1, c1) = s0.overflowing_add(w1);
        let (s2, c2) = s1.overflowing_add(w2);
        let (s3, c3) = s2.overflowing_add(w3);
        lo = s3;
        hi = hi
            .wrapping_add(c0 as u32)
            .wrapping_add(c1 as u32)
            .wrapping_add(c2 as u32)
            .wrapping_add(c3 as u32);
        ptr = unsafe { ptr.add(16) };
    }

    // Remaining whole 4-byte words (0..=3).
    // SAFETY: `ptr` remains 4-byte aligned and `len & 12` stays in bounds.
    let end4 = unsafe { ptr.add(len & 12) };
    while ptr < end4 {
        let w = unsafe { ptr.cast::<u32>().read() };
        let (s, c) = lo.overflowing_add(w);
        lo = s;
        hi = hi.wrapping_add(c as u32);
        ptr = unsafe { ptr.add(4) };
    }

    // Remaining 0..=3 trailing bytes in native word order.
    let rem = len & 3;
    if rem != 0 {
        let mut tail_bytes = [0u8; 4];
        // SAFETY: `rem <= 3` bytes remain in bounds at `ptr`.
        unsafe {
            tail_bytes[0] = *ptr;
            if rem >= 2 {
                tail_bytes[1] = *ptr.add(1);
            }
            if rem == 3 {
                tail_bytes[2] = *ptr.add(2);
            }
        }
        let w = u32::from_ne_bytes(tail_bytes);
        let (s, c) = lo.overflowing_add(w);
        lo = s;
        hi = hi.wrapping_add(c as u32);
    }

    // Fold 64-bit `(hi, lo)` accumulator into 16 bits in native byte order, then convert to BE.
    let (sum32, carry) = lo.overflowing_add(hi);
    let native16 = rfc1071_fold16(sum32.wrapping_add(carry as u32));
    let mut body_be = u16::from_be(native16);
    if odd_prefix {
        body_be = body_be.swap_bytes();
    }
    rfc1071_fold16(prefix_sum + body_be as u32) as u32
}

/// Copy `src` into `dst` and return its folded RFC 1071 ones'-complement sum.
///
/// Only used by the cold fallback path (`build_tcp_frame_parts_direct`); the hot
/// direct-to-IFRAM1 path streams payloads directly into DMA without copying through RAM.
#[cfg(feature = "sram-hot")]
#[inline]
pub fn copy_and_rfc1071_sum(dst: &mut [u8], src: &[u8]) -> u32 {
    dst.copy_from_slice(src);
    rfc1071_sum_fast(dst)
}

/// Direct RFC 1071 ones'-complement sum selected statically by crate features
/// (`rfc1071_sum_fast` under `sram-hot`, `rfc1071_sum_safe` otherwise).
#[inline(always)]
pub fn rfc1071_sum(data: &[u8]) -> u32 {
    #[cfg(feature = "sram-hot")]
    {
        rfc1071_sum_fast(data)
    }
    #[cfg(not(feature = "sram-hot"))]
    {
        rfc1071_sum_safe(data)
    }
}

/// Default RFC 1071 sum function selected by crate features (alias for [`rfc1071_sum`]).
#[inline(always)]
pub fn default_rfc1071_sum(data: &[u8]) -> u32 {
    rfc1071_sum(data)
}

/// Compute the 16-bit IPv4 header checksum (with the checksum field assumed zeroed).
#[inline]
pub fn ipv4_header_checksum(hdr: &[u8], sum_fn: fn(&[u8]) -> u32) -> u16 {
    !rfc1071_fold16(sum_fn(hdr))
}

/// Verify an IPv4 header checksum in place (returns `true` if valid).
#[inline]
pub fn verify_ipv4_checksum(hdr: &[u8], sum_fn: fn(&[u8]) -> u32) -> bool {
    rfc1071_fold16(sum_fn(hdr)) == 0xffff
}

/// Compute the IPv4 TCP pseudo-header 32-bit partial sum (host-order IPv4s, `proto = 6`).
#[inline(always)]
pub const fn tcp_pseudo_sum(src_ip: u32, dst_ip: u32, tcp_len: u16) -> u32 {
    (src_ip >> 16) + (src_ip & 0xffff) + (dst_ip >> 16) + (dst_ip & 0xffff) + 6 + (tcp_len as u32)
}

/// Compute the 16-bit TCP checksum (with the TCP checksum field assumed zeroed).
#[inline]
pub fn tcp_checksum(
    src_ip: u32,
    dst_ip: u32,
    tcp_segment: &[u8],
    sum_fn: fn(&[u8]) -> u32,
) -> u16 {
    let pseudo = tcp_pseudo_sum(src_ip, dst_ip, tcp_segment.len() as u16);
    let body = rfc1071_fold16(sum_fn(tcp_segment)) as u32;
    !rfc1071_fold16(pseudo + body)
}

/// Verify a TCP segment checksum (including IPv4 pseudo-header).
#[inline]
pub fn verify_tcp_checksum(
    src_ip: u32,
    dst_ip: u32,
    tcp_segment: &[u8],
    sum_fn: fn(&[u8]) -> u32,
) -> bool {
    let pseudo = tcp_pseudo_sum(src_ip, dst_ip, tcp_segment.len() as u16);
    let body = rfc1071_fold16(sum_fn(tcp_segment)) as u32;
    rfc1071_fold16(pseudo + body) == 0xffff
}

/// Verify an ICMPv4 packet checksum.
#[inline]
pub fn verify_icmp_checksum(icmp: &[u8], sum_fn: fn(&[u8]) -> u32) -> bool {
    rfc1071_fold16(sum_fn(icmp)) == 0xffff
}

#[cfg(test)]
mod wave13b_checksum_tests {
    use alloc::vec;

    use super::*;
    use crate::wire::{
        AlignedTxBuf, DEFAULT_MSS, ParsedFrame, RxReject, TCP_ACK, TCP_FIN, TCP_PSH, TCP_RST,
        TCP_SYN, TcpTxHeader, build_tcp_frame_parts_direct, ipv4_to_u32, parse_rx_frame_direct,
    };

    #[cfg(feature = "sram-hot")]
    #[test]
    fn copy_and_rfc1071_sum_matches_safe_all_alignments_and_lengths() {
        let mut src_buf = vec![0u8; 1600];
        let mut x: u32 = 0x1357_9BDF;
        for b in &mut src_buf {
            x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            *b = (x >> 24) as u8;
        }
        let mut dst_buf = vec![0xA5u8; 1600];

        // Test all (src_align, dst_align) in 0..4 across edge lengths and bulk MSS sizes.
        let lengths = [
            0usize, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 19, 20, 31, 32, 33, 63, 64, 65, 127, 128,
            535, 536, 537, 1459, 1460, 1461,
        ];
        for src_off in 0..4 {
            for dst_off in 0..4 {
                for &len in &lengths {
                    let src = &src_buf[src_off..src_off + len];
                    let dst = &mut dst_buf[dst_off..dst_off + len];
                    dst.fill(0x5A);
                    let got = copy_and_rfc1071_sum(dst, src);
                    let expected = rfc1071_sum_safe(src);
                    assert_eq!(dst, src, "copy mismatch src_off={src_off} dst_off={dst_off} len={len}");
                    assert_eq!(
                        got, expected,
                        "sum mismatch src_off={src_off} dst_off={dst_off} len={len}"
                    );
                }
            }
        }
    }

    #[test]
    fn tcp_frame_direct_odd_p1_split_and_bare_20b_rx_fast_path() {
        let cli_mac = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];
        let srv_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let cli_ip = ipv4_to_u32([10, 0, 0, 10]);
        let srv_ip = ipv4_to_u32([10, 0, 0, 2]);
        let mut payload = vec![0u8; 1460];
        for (i, b) in payload.iter_mut().enumerate() {
            *b = ((i * 73 + 19) & 0xff) as u8;
        }
        let mut tx_buf = AlignedTxBuf::new();

        // 1. Control frames with empty (p1, p2): bare ACK (20 B), SYN-ACK (24 B), FIN|ACK, RST|ACK.
        for &(flags, mss_opt) in &[
            (TCP_ACK, None),
            (TCP_SYN | TCP_ACK, Some(DEFAULT_MSS)),
            (TCP_FIN | TCP_ACK, None),
            (TCP_RST | TCP_ACK, None),
        ] {
            let hdr = TcpTxHeader {
                dst_mac: srv_mac,
                dst_ip: srv_ip,
                dst_port: 443,
                seq: 0xDEAD_BEEF,
                ack: 0xCAFE_BABE,
                flags,
                window: 32_768,
                mss_opt,
                ip_id: 0x1234,
            };
            let len = build_tcp_frame_parts_direct(&mut tx_buf, cli_mac, cli_ip, 50_000, &hdr, &[], &[]);
            assert_eq!(len, 14 + 20 + if mss_opt.is_some() { 24 } else { 20 });
            let frame = tx_buf.frame(len);
            assert!(verify_ipv4_checksum(&frame[14..34], rfc1071_sum_safe));
            assert!(verify_tcp_checksum(cli_ip, srv_ip, &frame[34..len], rfc1071_sum_safe));
            match parse_rx_frame_direct(frame, srv_ip, 24, 443, true) {
                ParsedFrame::Tcp(seg) => {
                    assert_eq!(seg.flags, flags);
                    assert_eq!(seg.seq, 0xDEAD_BEEF);
                    assert_eq!(seg.ack, 0xCAFE_BABE);
                    assert_eq!(seg.mss, mss_opt);
                    assert!(seg.payload.is_empty());
                }
                other => panic!("expected valid Tcp frame, got {other:?}"),
            }

            // Flip 1 bit in bare 20-byte TCP checksum -> MUST reject via fast path!
            if mss_opt.is_none() {
                let mut bad = frame.to_vec();
                bad[34 + 17] ^= 0x01;
                assert!(matches!(
                    parse_rx_frame_direct(&bad, srv_ip, 24, 443, true),
                    ParsedFrame::Ignored(RxReject::BadTcpChecksum)
                ));
            }
        }

        // 2. Split (p1, p2) across all odd & even split points and src alignments!
        for &total_len in &[1usize, 2, 3, 17, 64, 535, 1459, 1460] {
            for &split in &[0usize, 1, 2, 3, 4, 5, 15, 16, 17, total_len / 2, total_len] {
                if split > total_len {
                    continue;
                }
                let p1 = &payload[..split];
                let p2 = &payload[split..total_len];
                let hdr = TcpTxHeader {
                    dst_mac: srv_mac,
                    dst_ip: srv_ip,
                    dst_port: 443,
                    seq: 0x1122_3344,
                    ack: 0x5566_7788,
                    flags: TCP_ACK | TCP_PSH,
                    window: 65_535,
                    mss_opt: None,
                    ip_id: 7,
                };
                let len = build_tcp_frame_parts_direct(&mut tx_buf, cli_mac, cli_ip, 50_001, &hdr, p1, p2);
                assert_eq!(len, 54 + total_len);
                let frame = tx_buf.frame(len);
                assert!(
                    verify_tcp_checksum(cli_ip, srv_ip, &frame[34..len], rfc1071_sum_safe),
                    "TCP checksum mismatch total_len={total_len} split={split}"
                );
                assert_eq!(&frame[54..len], &payload[..total_len]);
                match parse_rx_frame_direct(frame, srv_ip, 24, 443, true) {
                    ParsedFrame::Tcp(seg) => assert_eq!(seg.payload, &payload[..total_len]),
                    other => panic!("expected Tcp total_len={total_len} split={split}, got {other:?}"),
                }
            }
        }
    }

    #[test]
    fn wave17b_build_tcp_direct_header_matches_reference_all_splits_and_synack() {
        use crate::wire::build_tcp_direct_header;

        let cli_mac = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];
        let srv_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let cli_ip = ipv4_to_u32([10, 0, 0, 10]);
        let srv_ip = ipv4_to_u32([10, 0, 0, 2]);
        let mut payload = vec![0u8; 1460];
        for (i, b) in payload.iter_mut().enumerate() {
            *b = ((i * 89 + 37) & 0xff) as u8;
        }
        let mut tx_buf = AlignedTxBuf::new();

        // Reconstruct a full frame from `DirectTcpHeader` exactly as `push_tcp_direct_ptr_aligned` does.
        let reconstruct = |d: &crate::wire::DirectTcpHeader<'_>| -> alloc::vec::Vec<u8> {
            let mut out = vec![0u8; (d.frame_len + 3) & !3];
            for i in 0..d.hdr_word_count {
                out[i * 4..i * 4 + 4].copy_from_slice(&d.hdr_words[i].to_le_bytes());
            }
            let off = d.hdr_word_count * 4;
            out[off..off + d.rem_p1.len()].copy_from_slice(d.rem_p1);
            out[off + d.rem_p1.len()..off + d.rem_p1.len() + d.rem_p2.len()]
                .copy_from_slice(d.rem_p2);
            let rem_sum = if off < d.frame_len {
                rfc1071_sum_safe(&out[off..d.frame_len])
            } else {
                0
            };
            let ck = !rfc1071_fold16(d.tcp_partial_sum + rem_sum);
            out[50..52].copy_from_slice(&ck.to_be_bytes());
            out.truncate(d.frame_len);
            out
        };

        for &(mss_opt, total_len) in &[
            (Some(DEFAULT_MSS), 0usize),
            (None, 0),
            (None, 1),
            (None, 2),
            (None, 3),
            (None, 4),
            (None, 19),
            (None, 535),
            (None, 1459),
            (None, 1460),
        ] {
            for &split in &[0usize, 1, 2, 3, total_len / 2, total_len] {
                if split > total_len {
                    continue;
                }
                let p1 = &payload[..split];
                let p2 = &payload[split..total_len];
                let hdr = TcpTxHeader {
                    dst_mac: srv_mac,
                    dst_ip: srv_ip,
                    dst_port: 443,
                    seq: 0x1357_2468,
                    ack: 0x9ACE_BDF0,
                    flags: if mss_opt.is_some() {
                        TCP_SYN | TCP_ACK
                    } else {
                        TCP_ACK | TCP_PSH
                    },
                    window: 40_960,
                    mss_opt,
                    ip_id: 0x2233,
                };
                let ref_len =
                    build_tcp_frame_parts_direct(&mut tx_buf, cli_mac, cli_ip, 51_234, &hdr, p1, p2);
                let direct =
                    build_tcp_direct_header(cli_mac, cli_ip, 51_234, &hdr, p1, p2).expect("direct");
                assert_eq!(direct.frame_len, ref_len);
                let got = reconstruct(&direct);
                assert_eq!(
                    got.as_slice(),
                    tx_buf.frame(ref_len),
                    "mismatch mss={mss_opt:?} total_len={total_len} split={split}"
                );
            }
        }
    }
}
