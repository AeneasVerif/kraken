use bao_traits::Clock;

use crate::der::unix_from_civil;

/// Exact byte length of an SNTP v4 UDP packet (RFC 4330).
pub const SNTP_PACKET_LEN: usize = 48;
/// Default NTP/SNTP UDP port.
pub const SNTP_PORT: u16 = 123;
/// Seconds between NTP epoch (1900-01-01) and Unix epoch (1970-01-01).
pub const NTP_UNIX_EPOCH_DELTA: u64 = 2_208_988_800;
/// Minimum accepted wall-clock timestamp when syncing a [`Clock`] (`2025-01-01T00:00:00Z`,
/// `PRO-17-04` / `XAUD-02-02`).
pub const MIN_SANE_UNIX_SECS: u64 = 1_735_689_600;
/// Maximum accepted wall-clock timestamp when syncing a [`Clock`] (`2038-01-01T00:00:00Z`,
/// strictly before `ISRG Root X2` expiry and Y2038, `XAUD-02-02`).
pub const MAX_SANE_UNIX_SECS: u64 = 2_145_916_800;
/// Maximum allowed backward clock correction from unauthenticated SNTP once synced (5 minutes).
pub const MAX_BACKWARD_STEP_SECS: u64 = 300;
/// Maximum allowed forward clock jump from unauthenticated SNTP once synced (24 hours,
/// `XAUD-02-02`). Prevents a spoofed UDP/123 reply from leaping ahead and wedging TLS/renewal.
pub const MAX_FORWARD_STEP_SECS: u64 = 86_400;

#[inline(never)]
fn ct_eq_8(a: &[u8], b: &[u8; 8]) -> bool {
    if a.len() != 8 {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..8 {
        diff |= core::hint::black_box(a[i] ^ b[i]);
    }
    core::hint::black_box(diff) == 0
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SntpError {
    PacketTooShort,
    Unsynchronized,
    InvalidVersion,
    InvalidMode,
    KissOfDeath,
    InvalidStratum,
    OriginMismatch,
    TimestampBeforeUnixEpoch,
    InvalidHttpDate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SntpTimestamp {
    pub unix_secs: u64,
    pub subsec_millis: u32,
    pub stratum: u8,
}

/// Build a 48-byte RFC 4330 SNTP v4 client request packet.
///
/// `tx_cookie` is placed in the Transmit Timestamp field (`[40..48]`) so the caller can
/// pass `Some(tx_cookie)` to [`parse_response`] to verify the server's Origin Timestamp.
pub fn build_request(tx_cookie: [u8; 8]) -> [u8; SNTP_PACKET_LEN] {
    let mut pkt = [0u8; SNTP_PACKET_LEN];
    // LI = 0 (no warning), VN = 4, Mode = 3 (client) => (0 << 6) | (4 << 3) | 3 = 0x23
    pkt[0] = 0x23;
    pkt[40..48].copy_from_slice(&tx_cookie);
    pkt
}

/// Parse and validate a unicast SNTP v3/v4 server response packet (RFC 4330 §5).
///
/// Security invariants (`F-08`, `PRO-17-03`, `PRO-17-04`, `PRO-17-08`):
/// - Strictly requires Mode 4 (Server); rejects Mode 5 (Broadcast) and all other modes.
/// - Fails closed (`Err(SntpError::OriginMismatch)`) when `expected_origin` is `None` or
///   `Some([0u8; 8])` to prevent off-path UDP/123 spoofing.
/// - Rejects all-zero 64-bit Transmit Timestamp (`Err(SntpError::Unsynchronized)`).
/// - Handles the Year-2036 NTP Era 0 -> Era 1 wraparound via RFC 4330 §3 MSB-pivot
///   (Era 0: 1968..2036 when MSB=1; Era 1: 2036..2104 when MSB=0).
pub fn parse_response(
    pkt: &[u8],
    expected_origin: Option<[u8; 8]>,
) -> Result<SntpTimestamp, SntpError> {
    if pkt.len() < SNTP_PACKET_LEN {
        return Err(SntpError::PacketTooShort);
    }

    let li = (pkt[0] >> 6) & 0x03;
    let vn = (pkt[0] >> 3) & 0x07;
    let mode = pkt[0] & 0x07;
    let stratum = pkt[1];

    if li == 3 {
        return Err(SntpError::Unsynchronized);
    }
    if vn != 3 && vn != 4 {
        return Err(SntpError::InvalidVersion);
    }
    // RFC 4330 §5 / F-08 / PRO-17-08: unicast SNTP client strictly accepts Mode 4 (Server)
    // and rejects Mode 5 (Broadcast).
    if mode != 4 {
        return Err(SntpError::InvalidMode);
    }
    if stratum == 0 {
        return Err(SntpError::KissOfDeath);
    }
    if stratum > 15 {
        return Err(SntpError::InvalidStratum);
    }

    // Fail closed if no non-zero Origin Timestamp cookie was supplied (F-08 / PRO-17-04).
    let expected = match expected_origin {
        Some(c) if c != [0u8; 8] => c,
        _ => return Err(SntpError::OriginMismatch),
    };
    if !ct_eq_8(&pkt[24..32], &expected) {
        return Err(SntpError::OriginMismatch);
    }

    // RFC 4330 §5: discard packet with zero Transmit Timestamp.
    if pkt[40..48] == [0u8; 8] {
        return Err(SntpError::Unsynchronized);
    }

    let ntp_secs = u32::from_be_bytes([pkt[40], pkt[41], pkt[42], pkt[43]]) as u64;
    let ntp_frac = u32::from_be_bytes([pkt[44], pkt[45], pkt[46], pkt[47]]) as u64;

    // RFC 4330 §3 MSB-pivot for NTP Era 0 / Era 1 (handles Y2036 wraparound, PRO-17-03).
    let unix_secs = if (ntp_secs & 0x8000_0000) == 0 {
        // NTP Era 1: 2036-02-07 06:28:16 UTC .. 2104-02-26
        ntp_secs + (1u64 << 32) - NTP_UNIX_EPOCH_DELTA
    } else {
        // NTP Era 0: 1968 .. 2036-02-07 06:28:15 UTC
        if ntp_secs < NTP_UNIX_EPOCH_DELTA {
            return Err(SntpError::TimestampBeforeUnixEpoch);
        }
        ntp_secs - NTP_UNIX_EPOCH_DELTA
    };
    // Convert 32-bit fractional seconds to milliseconds: (frac * 1000) >> 32
    let subsec_millis = ((ntp_frac * 1000) >> 32) as u32;

    Ok(SntpTimestamp {
        unix_secs,
        subsec_millis,
        stratum,
    })
}

/// Validate a candidate wall-clock Unix timestamp from an unauthenticated source (SNTP UDP/123
/// or plain HTTP `Date:`) against reasonable epoch bounds (`2025..2038`) and bounded backward /
/// forward step limits once synced (`XAUD-02-02`).
///
/// If the clock is unsynced (`None`) or was explicitly cleared to `0` (`< MIN_SANE_UNIX_SECS`,
/// e.g. after an outbound TLS certificate time error while `!clock_trusted_via_tls`,
/// `XAUD-02-R2-01`), step limits are bypassed so a fresh SNTP sync can establish wall-clock time.
pub fn validate_clock_update<C: Clock>(clock: &C, candidate_unix: u64) -> Result<(), SntpError> {
    if !(MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(&candidate_unix) {
        return Err(SntpError::TimestampBeforeUnixEpoch);
    }
    if let Some(cur) = clock.unix_time_secs() {
        if cur >= MIN_SANE_UNIX_SECS {
            if candidate_unix.saturating_add(MAX_BACKWARD_STEP_SECS) < cur {
                return Err(SntpError::TimestampBeforeUnixEpoch);
            }
            if candidate_unix > cur.saturating_add(MAX_FORWARD_STEP_SECS) {
                return Err(SntpError::TimestampBeforeUnixEpoch);
            }
        }
    }
    Ok(())
}

/// Validate a candidate SNTP timestamp during an explicit untrusted-clock resync
/// (triggered after outbound ACME TLS 1.3 fails with `Expired` / `NotValidYet` while
/// `!clock_trusted_via_tls`, `XAUD-02-R2-01`).
///
/// Bypasses the poisoned unauthenticated SNTP step lock while still enforcing
/// `[min_floor_unix.clamp(MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS), MAX_SANE_UNIX_SECS]`.
pub fn validate_clock_resync(candidate_unix: u64, min_floor_unix: u64) -> Result<(), SntpError> {
    let floor = min_floor_unix.clamp(MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS);
    if !(floor..=MAX_SANE_UNIX_SECS).contains(&candidate_unix) {
        return Err(SntpError::TimestampBeforeUnixEpoch);
    }
    Ok(())
}

/// Parse an SNTP response and update a [`Clock`]'s wall-clock Unix time after sanity-bound checks.
pub fn sync_clock_from_sntp<C: Clock>(
    clock: &mut C,
    pkt: &[u8],
    expected_origin: Option<[u8; 8]>,
) -> Result<SntpTimestamp, SntpError> {
    let ts = parse_response(pkt, expected_origin)?;
    validate_clock_update(clock, ts.unix_secs)?;
    clock.set_unix_time_secs(ts.unix_secs);
    Ok(ts)
}

/// Parse an SNTP response and overwrite an unauthenticated (potentially spoofed) wall clock
/// after an outbound TLS 1.3 certificate time error (`Expired` / `NotValidYet`, `XAUD-02-R2-01`).
///
/// Enforces `[min_floor_unix.clamp(MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS), MAX_SANE_UNIX_SECS]`
/// so the clock can step back out of a forward-jump poison without regressing below the
/// device's monotonically-advanced fallback floor.
pub fn sync_clock_from_sntp_after_tls_time_err<C: Clock>(
    clock: &mut C,
    pkt: &[u8],
    expected_origin: Option<[u8; 8]>,
    min_floor_unix: u64,
) -> Result<SntpTimestamp, SntpError> {
    let ts = parse_response(pkt, expected_origin)?;
    validate_clock_resync(ts.unix_secs, min_floor_unix)?;
    clock.set_unix_time_secs(ts.unix_secs);
    Ok(ts)
}

/// Parse an RFC 7231 IMF-fixdate HTTP `Date:` header value (e.g.
/// `"Sun, 06 Nov 1994 08:49:37 GMT"` or `"Sat, 26 Dec 2026 05:51:24 GMT"`) into Unix seconds.
///
/// Serves as a wall-clock bootstrap fallback when UDP port 123 (SNTP) is blocked by a firewall.
pub fn parse_http_date(header_val: &str) -> Result<u64, SntpError> {
    let s = header_val.trim();
    // IMF-fixdate: "Day, DD Mon YYYY HH:MM:SS GMT" (29 bytes)
    let (day_name, after_comma) = match s.split_once(',') {
        Some((d, rest)) => (d, rest.trim_start()),
        None => return Err(SntpError::InvalidHttpDate),
    };
    if !matches!(day_name, "Mon" | "Tue" | "Wed" | "Thu" | "Fri" | "Sat" | "Sun") {
        return Err(SntpError::InvalidHttpDate);
    }
    let mut parts = after_comma.split_ascii_whitespace();
    let day_str = parts.next().ok_or(SntpError::InvalidHttpDate)?;
    let mon_str = parts.next().ok_or(SntpError::InvalidHttpDate)?;
    let year_str = parts.next().ok_or(SntpError::InvalidHttpDate)?;
    let time_str = parts.next().ok_or(SntpError::InvalidHttpDate)?;
    let tz_str = parts.next().ok_or(SntpError::InvalidHttpDate)?;
    if parts.next().is_some() {
        return Err(SntpError::InvalidHttpDate);
    }

    if tz_str != "GMT" && tz_str != "UTC" {
        return Err(SntpError::InvalidHttpDate);
    }

    let day = parse_dec_exact(day_str, 2)? as u8;
    let month = b"JanFebMarAprMayJunJulAugSepOctNovDec"
        .chunks_exact(3)
        .position(|m| m == mon_str.as_bytes())
        .map(|i| (i + 1) as u8)
        .ok_or(SntpError::InvalidHttpDate)?;
    let year = parse_dec_exact(year_str, 4)? as i32;
    if time_str.len() != 8
        || time_str.as_bytes()[2] != b':'
        || time_str.as_bytes()[5] != b':'
    {
        return Err(SntpError::InvalidHttpDate);
    }
    let hour = parse_dec_exact(&time_str[0..2], 2)? as u8;
    let min = parse_dec_exact(&time_str[3..5], 2)? as u8;
    let sec = parse_dec_exact(&time_str[6..8], 2)? as u8;

    unix_from_civil(year, month, day, hour, min, sec).ok_or(SntpError::InvalidHttpDate)
}

/// Parse an HTTP `Date:` header and update `clock` if valid and within sane/step bounds.
pub fn sync_clock_from_http_date<C: Clock>(clock: &mut C, header_val: &str) -> Result<u64, SntpError> {
    let ts = parse_http_date(header_val)?;
    validate_clock_update(clock, ts)?;
    clock.set_unix_time_secs(ts);
    Ok(ts)
}

/// Parse an HTTP `Date:` header received over a TLS-authenticated HTTPS connection (e.g.
/// Let's Encrypt verified against pinned `ISRG Root X2`) and update `clock` while enforcing
/// `min_floor_unix` (`MED-1` / `XAUD-02-02`).
///
/// Unlike unauthenticated UDP/123 SNTP, a TLS-authenticated HTTPS `Date:` header is permitted
/// to override/correct unauthenticated SNTP drift (backward or forward) as long as the parsed
/// timestamp lies within `[min_floor_unix.clamp(MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS), MAX_SANE_UNIX_SECS]`.
pub fn sync_clock_from_trusted_http_date_with_floor<C: Clock>(
    clock: &mut C,
    header_val: &str,
    min_floor_unix: u64,
) -> Result<u64, SntpError> {
    let ts = parse_http_date(header_val)?;
    validate_clock_resync(ts, min_floor_unix)?;
    clock.set_unix_time_secs(ts);
    Ok(ts)
}

/// Parse an HTTP `Date:` header received over a TLS-authenticated HTTPS connection (e.g.
/// Let's Encrypt verified against pinned `ISRG Root X2`) and update `clock` (`XAUD-02-02`).
///
/// Convenience wrapper around [`sync_clock_from_trusted_http_date_with_floor`] using
/// [`MIN_SANE_UNIX_SECS`] as the floor.
pub fn sync_clock_from_trusted_http_date<C: Clock>(
    clock: &mut C,
    header_val: &str,
) -> Result<u64, SntpError> {
    sync_clock_from_trusted_http_date_with_floor(clock, header_val, MIN_SANE_UNIX_SECS)
}

fn parse_dec_exact(s: &str, len: usize) -> Result<u32, SntpError> {
    if s.len() != len || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(SntpError::InvalidHttpDate);
    }
    Ok(s.bytes().fold(0u32, |v, b| v * 10 + (b - b'0') as u32))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_and_parse_sntp_v4() {
        let cookie = [0x11, 0x22, 0x33, 0x44, 0xaa, 0xbb, 0xcc, 0xdd];
        let req = build_request(cookie);
        assert_eq!(req.len(), 48);
        assert_eq!(req[0], 0x23);
        assert_eq!(&req[40..48], &cookie);

        // Construct valid server reply for 2026-12-26T05:51:24.500Z (unix 1_798_264_284)
        let mut resp = [0u8; 48];
        resp[0] = (0 << 6) | (4 << 3) | 4; // LI=0, VN=4, Mode=4 (Server)
        resp[1] = 2; // Stratum 2
        resp[24..32].copy_from_slice(&cookie);
        let ntp_secs = (1_798_264_284u64 + NTP_UNIX_EPOCH_DELTA) as u32;
        resp[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
        resp[44..48].copy_from_slice(&0x8000_0000u32.to_be_bytes()); // 0.5 sec

        let parsed = parse_response(&resp, Some(cookie)).unwrap();
        assert_eq!(parsed.unix_secs, 1_798_264_284);
        assert_eq!(parsed.subsec_millis, 500);
        assert_eq!(parsed.stratum, 2);

        // Origin mismatch / None / zero cookie rejected (F-08 / PRO-17-04)
        assert_eq!(
            parse_response(&resp, Some([0u8; 8])),
            Err(SntpError::OriginMismatch)
        );
        assert_eq!(parse_response(&resp, None), Err(SntpError::OriginMismatch));

        // Mode 5 Broadcast rejected (F-08 / PRO-17-08)
        let mut bcast = resp;
        bcast[0] = (0 << 6) | (4 << 3) | 5;
        assert_eq!(parse_response(&bcast, Some(cookie)), Err(SntpError::InvalidMode));

        // Zero Transmit Timestamp rejected (RFC 4330 §5)
        let mut zero_tx = resp;
        zero_tx[40..48].fill(0);
        assert_eq!(
            parse_response(&zero_tx, Some(cookie)),
            Err(SntpError::Unsynchronized)
        );

        // Y2036 Era 1 wraparound (2036-02-07 06:28:17 UTC => ntp_secs = 1, MSB=0)
        let mut era1 = resp;
        era1[40..44].copy_from_slice(&1u32.to_be_bytes());
        era1[44..48].copy_from_slice(&0u32.to_be_bytes());
        let parsed_era1 = parse_response(&era1, Some(cookie)).unwrap();
        assert_eq!(parsed_era1.unix_secs, (1u64 << 32) - NTP_UNIX_EPOCH_DELTA + 1);

        // Kiss-o'-Death rejected
        resp[1] = 0;
        assert_eq!(parse_response(&resp, Some(cookie)), Err(SntpError::KissOfDeath));
    }

    #[test]
    fn parse_http_date_rfc7231() {
        assert_eq!(
            parse_http_date("Sun, 06 Nov 1994 08:49:37 GMT").unwrap(),
            784_111_777
        );
        assert_eq!(
            parse_http_date("Sat, 26 Dec 2026 05:51:24 GMT").unwrap(),
            1_798_264_284
        );
        assert!(parse_http_date("garbage").is_err());
        assert!(parse_http_date("Sat, 31 Feb 2026 00:00:00 GMT").is_err());
    }

    struct MockClock(Option<u64>);
    impl Clock for MockClock {
        fn now_ms(&self) -> u64 {
            0
        }
        fn unix_time_secs(&self) -> Option<u64> {
            self.0
        }
        fn set_unix_time_secs(&mut self, secs: u64) {
            self.0 = Some(secs);
        }
    }

    #[test]
    fn xaud02_02_clock_bounds_forward_step_and_trusted_http_date_override() {
        let mut clk = MockClock(None);
        // Reject out-of-epoch timestamps (< 2025 or > 2038).
        assert_eq!(
            validate_clock_update(&clk, 0),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(
            validate_clock_update(&clk, MIN_SANE_UNIX_SECS - 1),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(
            validate_clock_update(&clk, MAX_SANE_UNIX_SECS + 1),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );

        // Initial sync to 2026-12-26 succeeds.
        let t0 = 1_798_264_284u64;
        assert_eq!(validate_clock_update(&clk, t0), Ok(()));
        clk.set_unix_time_secs(t0);

        // Unauthenticated SNTP rejects backward rollback > 300 s AND forward jump > 86,400 s.
        assert_eq!(
            validate_clock_update(&clk, t0 - MAX_BACKWARD_STEP_SECS - 1),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(
            validate_clock_update(&clk, t0 + MAX_FORWARD_STEP_SECS + 1),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        // Small steps within bounds succeed.
        assert_eq!(validate_clock_update(&clk, t0 - 120), Ok(()));
        assert_eq!(validate_clock_update(&clk, t0 + 3600), Ok(()));

        // Simulate poisoned initial unauthenticated SNTP jumping to 2037-06-01 before HTTPS.
        clk.set_unix_time_secs(2_127_427_200);
        // Unauthenticated HTTP Date cannot pull it back, but TLS-authenticated HTTPS Date CAN!
        assert_eq!(
            sync_clock_from_http_date(&mut clk, "Sat, 26 Dec 2026 05:51:24 GMT"),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(
            sync_clock_from_trusted_http_date(&mut clk, "Sat, 26 Dec 2026 05:51:24 GMT"),
            Ok(t0)
        );
        assert_eq!(clk.unix_time_secs(), Some(t0));

        // Even trusted HTTPS Date rejects out-of-epoch (< 2025 or > 2038).
        assert_eq!(
            sync_clock_from_trusted_http_date(&mut clk, "Sun, 06 Nov 1994 08:49:37 GMT"),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(
            sync_clock_from_trusted_http_date(&mut clk, "Sat, 01 Jan 2039 00:00:00 GMT"),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
    }

    #[test]
    fn xaud02_r2_01_untrusted_clock_reset_and_resync_after_tls_time_err() {
        let cookie = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        let make_sntp = |unix_secs: u64| -> [u8; SNTP_PACKET_LEN] {
            let mut r = [0u8; SNTP_PACKET_LEN];
            r[0] = (4 << 3) | 4;
            r[1] = 2;
            r[24..32].copy_from_slice(&cookie);
            let ntp = unix_secs.wrapping_add(NTP_UNIX_EPOCH_DELTA) as u32;
            r[40..44].copy_from_slice(&ntp.to_be_bytes());
            r
        };

        let real_t = 1_798_274_000u64;
        let floor = 1_798_270_000u64;
        let poisoned_t = 2_127_427_200u64; // 2037-06-01

        let mut clk = MockClock(Some(poisoned_t));
        let real_pkt = make_sntp(real_t);

        // Normal unauthenticated SNTP is blocked by the poisoned 2037 rollback guard.
        assert_eq!(
            sync_clock_from_sntp(&mut clk, &real_pkt, Some(cookie)),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );

        // Explicit resync after TLS time error rejects timestamps below floor...
        let below_floor = make_sntp(floor - 1);
        assert_eq!(
            sync_clock_from_sntp_after_tls_time_err(&mut clk, &below_floor, Some(cookie), floor),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        // ...and accepts the genuine reply >= floor, unwinding the poison!
        let ts = sync_clock_from_sntp_after_tls_time_err(&mut clk, &real_pkt, Some(cookie), floor)
            .expect("resync must recover from poisoned untrusted clock");
        assert_eq!(ts.unix_secs, real_t);
        assert_eq!(clk.unix_time_secs(), Some(real_t));

        // Resetting clock to 0 also unlocks `validate_clock_update` for standard `sync_clock_from_sntp`.
        clk.set_unix_time_secs(poisoned_t);
        clk.set_unix_time_secs(0);
        assert_eq!(validate_clock_update(&clk, real_t), Ok(()));
        assert_eq!(
            sync_clock_from_sntp(&mut clk, &real_pkt, Some(cookie))
                .unwrap()
                .unix_secs,
            real_t
        );
    }

    #[test]
    fn med1_trusted_http_date_enforces_floor() {
        let floor = 1_798_270_000u64; // 2026-12-26T07:26:40Z
        let initial = 1_798_275_000u64;
        let mut clk = MockClock(Some(initial));

        // 2026-12-26 05:51:24 GMT = 1_798_264_284 < floor -> MUST be rejected without mutating clock!
        assert_eq!(
            sync_clock_from_trusted_http_date_with_floor(
                &mut clk,
                "Sat, 26 Dec 2026 05:51:24 GMT",
                floor
            ),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        assert_eq!(clk.unix_time_secs(), Some(initial));

        // 2026-12-26 12:00:00 GMT = 1_798_286_400 >= floor -> accepted!
        let got = sync_clock_from_trusted_http_date_with_floor(
            &mut clk,
            "Sat, 26 Dec 2026 12:00:00 GMT",
            floor,
        )
        .expect("Date >= floor must succeed");
        assert_eq!(got, 1_798_286_400);
        assert_eq!(clk.unix_time_secs(), Some(1_798_286_400));
    }
}
