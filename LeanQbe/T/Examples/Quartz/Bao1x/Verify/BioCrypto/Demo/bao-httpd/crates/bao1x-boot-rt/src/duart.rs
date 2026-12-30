//! Bounded polling debug UART (`DUART @ 0x4004_2000`) + lock-free, trap-safe
//! 2 KiB in-RAM `BOOT_LOG` ring buffer.
//!
//! - Uses a strict per-byte spin cap on `SFR_SR` so printing from a panic or trap
//!   handler can NEVER deadlock even if DUART is unconfigured or unclocked.
//! - Every byte written to `Duart` is automatically teed into `BOOT_LOG` via lock-free
//!   atomics (no `RefCell`, no spinlock — safe even if a machine trap interrupts mid-write!),
//!   making the exact same boot/runtime/crash log readable over USB `CDC-ACM` (`/dev/bao-log`)
//!   AND the on-chip SSH server (`log` / `dmesg`).
//! - **Security invariant:** `Duart` / `BOOT_LOG` MUST NEVER log secret key material; panic/trap
//!   handlers MUST invoke `panic_scrub_crypto_state()` strictly before formatting crash details.

use core::fmt;
use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering};

#[cfg(target_arch = "riscv32")]
use crate::regs::{DUART_SFR_CR, DUART_SFR_ETUC, DUART_SFR_SR, DUART_SFR_TXD, reg_read, reg_write};

/// Upper bound on status-register polls per byte before dropping the byte to prevent deadlock.
#[cfg(target_arch = "riscv32")]
const TX_SPIN_LIMIT: u32 = 200_000;

/// Capacity of the lock-free, trap-safe in-RAM `BOOT_LOG` ring buffer (2 KiB, power of two).
pub const BOOT_LOG_CAP: usize = 2048;
const BOOT_LOG_MASK: usize = BOOT_LOG_CAP - 1;

static BOOT_LOG_BUF: [AtomicU8; BOOT_LOG_CAP] = [const { AtomicU8::new(0) }; BOOT_LOG_CAP];
static BOOT_LOG_HEAD: AtomicUsize = AtomicUsize::new(0);

/// Append a single byte into the lock-free `BOOT_LOG` ring buffer (never blocks, trap-safe).
#[inline]
fn boot_log_push_byte(b: u8) {
    let idx = BOOT_LOG_HEAD.fetch_add(1, Ordering::Relaxed);
    BOOT_LOG_BUF[idx & BOOT_LOG_MASK].store(b, Ordering::Release);
}

/// Current monotonically increasing total byte count written to `BOOT_LOG`.
#[inline]
pub fn boot_log_cursor() -> usize {
    BOOT_LOG_HEAD.load(Ordering::Acquire)
}

/// Read newly logged bytes from `BOOT_LOG` starting at `*cursor` into `out`, advancing `*cursor`.
///
/// If `*cursor` fell more than [`BOOT_LOG_CAP`] bytes behind the write head (ring overflow),
/// `*cursor` is clamped forward to the oldest retained byte (`head - BOOT_LOG_CAP`) so callers
/// never stall or read corrupted wrapped indices. Returns the number of bytes written to `out`.
pub fn boot_log_read_from(cursor: &mut usize, out: &mut [u8]) -> usize {
    let head = BOOT_LOG_HEAD.load(Ordering::Acquire);
    let min_valid = head.saturating_sub(BOOT_LOG_CAP);
    if *cursor < min_valid {
        *cursor = min_valid;
    } else if *cursor > head {
        *cursor = head;
    }
    let avail = head.saturating_sub(*cursor);
    let count = avail.min(out.len());
    let start = *cursor;
    for (i, dst) in out.iter_mut().take(count).enumerate() {
        *dst = BOOT_LOG_BUF[start.wrapping_add(i) & BOOT_LOG_MASK].load(Ordering::Acquire);
    }
    *cursor = start.wrapping_add(count);
    count
}

/// Copy the newest retained bytes from `BOOT_LOG` (up to `out.len()` and [`BOOT_LOG_CAP`])
/// into `out` in chronological order, returning the number of bytes written.
pub fn boot_log_snapshot(out: &mut [u8]) -> usize {
    if out.is_empty() {
        return 0;
    }
    let head = BOOT_LOG_HEAD.load(Ordering::Acquire);
    let retained = head.min(BOOT_LOG_CAP);
    let count = retained.min(out.len());
    let mut cursor = head.saturating_sub(count);
    boot_log_read_from(&mut cursor, &mut out[..count])
}

/// Stateless handle to the Baochip-1x DUART (`0x4004_2000`).
pub struct Duart;

impl Duart {
    /// Enable DUART with the given ETUC divider (48 for 48 MHz XTAL -> 1 Mbps).
    pub fn init(etuc: u32) {
        #[cfg(target_arch = "riscv32")]
        unsafe {
            reg_write(DUART_SFR_CR, 0);
            reg_write(DUART_SFR_ETUC, etuc);
            reg_write(DUART_SFR_CR, 1);
        }
        #[cfg(not(target_arch = "riscv32"))]
        let _ = etuc;
    }

    /// Attempt to write a single byte to hardware DUART (with bounded wait on `SFR_SR == 0`,
    /// `BAORT-44-L4`) and unconditionally tee it into the lock-free `BOOT_LOG` ring buffer.
    ///
    /// Returns `true` if the hardware DUART write completed before `TX_SPIN_LIMIT`, or `false`
    /// if hardware DUART timed out so panic/trap paths can abort remaining hardware polls.
    #[inline]
    pub fn try_write_byte(b: u8) -> bool {
        boot_log_push_byte(b);
        #[cfg(target_arch = "riscv32")]
        unsafe {
            // Wait if TX is busy, bounded so we never hang in panic/trap context.
            let mut tries = 0u32;
            while (reg_read(DUART_SFR_SR) & 1) != 0 {
                tries += 1;
                if tries >= TX_SPIN_LIMIT {
                    return false;
                }
            }
            reg_write(DUART_SFR_TXD, b as u32);
            tries = 0;
            while (reg_read(DUART_SFR_SR) & 1) != 0 {
                tries += 1;
                if tries >= TX_SPIN_LIMIT {
                    return false;
                }
            }
            true
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            true
        }
    }

    /// Write a single byte with a bounded wait on `SFR_SR == 0`.
    #[inline]
    pub fn write_byte(b: u8) {
        let _ = Self::try_write_byte(b);
    }

    /// Write a byte slice to DUART (always capturing every byte in `BOOT_LOG`; aborts remaining
    /// hardware DUART polls and returns `false` on first hardware timeout).
    pub fn try_write_bytes(bytes: &[u8]) -> bool {
        let mut hw_ok = true;
        for &b in bytes {
            if hw_ok {
                if !Self::try_write_byte(b) {
                    hw_ok = false;
                }
            } else {
                boot_log_push_byte(b);
            }
        }
        hw_ok
    }

    /// Write a byte slice to DUART (aborts remaining hardware polls if DUART times out, while
    /// still capturing the full slice in `BOOT_LOG`).
    pub fn write_bytes(bytes: &[u8]) {
        let _ = Self::try_write_bytes(bytes);
    }

    /// Write a 32-bit value in lowercase `0x01234567` format, aborting hardware polls on timeout.
    pub fn try_write_hex_u32(val: u32) -> bool {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut buf = [0u8; 10];
        buf[0] = b'0';
        buf[1] = b'x';
        for i in 0..8 {
            let shift = (7 - i) * 4;
            buf[2 + i] = HEX[((val >> shift) & 0xF) as usize];
        }
        Self::try_write_bytes(&buf)
    }

    /// Write a 32-bit value in lowercase `0x01234567` format without pulling in `core::fmt`.
    pub fn write_hex_u32(val: u32) {
        let _ = Self::try_write_hex_u32(val);
    }
}

impl fmt::Write for Duart {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        Self::write_bytes(s.as_bytes());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::fmt::Write;

    #[test]
    fn boot_log_ring_captures_duart_and_handles_wrap_and_snapshot() {
        let start = boot_log_cursor();
        let mut d = Duart;
        let _ = write!(d, "hello ");
        Duart::write_hex_u32(0xDEAD_BEEF);
        let _ = writeln!(d, "!");

        let mut cursor = start;
        let mut out = [0u8; 64];
        let n = boot_log_read_from(&mut cursor, &mut out);
        assert_eq!(&out[..n], b"hello 0xdeadbeef!\n");
        assert_eq!(cursor, boot_log_cursor());
        assert_eq!(boot_log_read_from(&mut cursor, &mut out), 0);

        // Overflow past BOOT_LOG_CAP (2048 B) and verify oldest bytes are dropped cleanly.
        let before_wrap = boot_log_cursor();
        let chunk = [b'A'; 256];
        for _ in 0..9 {
            Duart::write_bytes(&chunk);
        }
        Duart::write_bytes(b"TAIL_MARKER");

        let mut stale = before_wrap;
        let mut full = [0u8; BOOT_LOG_CAP];
        let n_wrap = boot_log_read_from(&mut stale, &mut full);
        assert_eq!(n_wrap, BOOT_LOG_CAP);
        assert!(full.ends_with(b"TAIL_MARKER"));

        let mut tail = [0u8; 11];
        let n_snap = boot_log_snapshot(&mut tail);
        assert_eq!(n_snap, 11);
        assert_eq!(&tail, b"TAIL_MARKER");
    }
}
