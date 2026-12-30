//! O(1) open-addressed power-of-2 connection hash table & RFC 6528 SipHash-2-4 ISN generator.
//!
//! - Uses a per-boot random 64-bit seed (`seed0`, `seed1`) so an attacker cannot
//!   predict bucket collisions (DoS-resistant).
//! - Uses backward-shift deletion on removal so the table NEVER accumulates tombstones
//!   under millions of short-lived connections.
//! - Zero heap allocations after `ConnHashTable::new()`.

use alloc::boxed::Box;
use alloc::vec;

/// Sentinel value marking an empty hash-table bucket.
pub const EMPTY_BUCKET: u16 = u16::MAX;

/// HalfSipHash-1-3 ARX round on four 32-bit state words (fast, register-resident on RV32IMAC).
#[inline(always)]
const fn hsipround(v0: &mut u32, v1: &mut u32, v2: &mut u32, v3: &mut u32) {
    *v0 = v0.wrapping_add(*v1);
    *v1 = v1.rotate_left(5);
    *v1 ^= *v0;
    *v0 = v0.rotate_left(16);
    *v2 = v2.wrapping_add(*v3);
    *v3 = v3.rotate_left(8);
    *v3 ^= *v2;
    *v0 = v0.wrapping_add(*v3);
    *v3 = v3.rotate_left(7);
    *v3 ^= *v0;
    *v2 = v2.wrapping_add(*v1);
    *v1 = v1.rotate_left(13);
    *v1 ^= *v2;
    *v2 = v2.rotate_left(16);
}

/// Cryptographically keyed HalfSipHash-1-3 of `(peer_ip, peer_port)` (`TCP-05`).
///
/// Immune to hash-flooding DoS while staying 100% in 32-bit registers on RV32IMAC.
/// Kept `#[inline(never)]` (`Neon #33 #11`) to save `.sram_hot` and `.text` footprint
/// across `lookup`, `insert`, and `remove`.
#[inline(never)]
pub const fn hash_peer(seed0: u32, seed1: u32, peer_ip: u32, peer_port: u16) -> usize {
    let mut v0 = seed0;
    let mut v1 = seed1;
    let mut v2 = seed0 ^ 0x6c79_6765;
    let mut v3 = seed1 ^ 0x7465_6462;

    // Message word 0: 4-byte peer IPv4.
    v3 ^= peer_ip;
    hsipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= peer_ip;

    // Message word 1: length (6 bytes) in top byte + 2-byte peer port.
    let m1 = (6u32 << 24) | (peer_port as u32);
    v3 ^= m1;
    hsipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= m1;

    // Finalization (3 rounds).
    v2 ^= 0xff;
    hsipround(&mut v0, &mut v1, &mut v2, &mut v3);
    hsipround(&mut v0, &mut v1, &mut v2, &mut v3);
    hsipround(&mut v0, &mut v1, &mut v2, &mut v3);

    (v1 ^ v3) as usize
}

/// Compact power-of-2 open-addressed hash table mapping `(peer_ip, peer_port)` -> `slot_idx: u16`.
///
/// Capacity is always a power of 2 `>= max(256, num_slots * 2)` so load factor stays `<= 0.5`.
pub struct ConnHashTable {
    buckets: Box<[u16]>,
    seed0: u32,
    seed1: u32,
    len: usize,
}

impl ConnHashTable {
    /// Pre-allocate the hash table once at boot.
    pub fn new(num_slots: usize, random_seed: u64) -> Self {
        let min_cap = num_slots.saturating_mul(2).max(256);
        let cap = min_cap.min(32768).next_power_of_two();
        // Mix seed so even a low-entropy test seed (e.g. 0 or 1) has well-spread halves.
        let mixed = splitmix64(random_seed ^ 0xA5A5_5A5A_1234_5678);
        let seed0 = mixed as u32;
        let seed1 = (mixed >> 32) as u32;
        Self {
            buckets: vec![EMPTY_BUCKET; cap].into_boxed_slice(),
            seed0,
            seed1,
            len: 0,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.buckets.len()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Look up `(peer_ip, peer_port)` in O(1) expected time.
    ///
    /// `matches_slot(slot_idx)` verifies that the candidate slot is occupied by
    /// `(peer_ip, peer_port)`.
    #[inline]
    pub fn lookup<F>(&self, peer_ip: u32, peer_port: u16, mut matches_slot: F) -> Option<usize>
    where
        F: FnMut(usize) -> bool,
    {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut idx = hash_peer(self.seed0, self.seed1, peer_ip, peer_port) & mask;
        for _ in 0..self.buckets.len() {
            let entry = self.buckets[idx];
            if entry == EMPTY_BUCKET {
                return None;
            }
            let slot_idx = entry as usize;
            if matches_slot(slot_idx) {
                return Some(slot_idx);
            }
            idx = (idx + 1) & mask;
        }
        None
    }

    /// Insert `slot_idx` for `(peer_ip, peer_port)`.
    ///
    /// Returns `true` if inserted (or already present for the same slot), `false` if full.
    pub fn insert(&mut self, peer_ip: u32, peer_port: u16, slot_idx: usize) -> bool {
        if self.buckets.is_empty()
            || slot_idx >= EMPTY_BUCKET as usize
            || self.len >= self.buckets.len() - 1
        {
            return false;
        }
        let mask = self.buckets.len() - 1;
        let target = slot_idx as u16;
        let mut idx = hash_peer(self.seed0, self.seed1, peer_ip, peer_port) & mask;
        for _ in 0..self.buckets.len() {
            let entry = self.buckets[idx];
            if entry == EMPTY_BUCKET {
                self.buckets[idx] = target;
                self.len += 1;
                return true;
            }
            if entry == target {
                return true;
            }
            idx = (idx + 1) & mask;
        }
        false
    }

    /// Remove `slot_idx` keyed by `(peer_ip, peer_port)` using backward-shift deletion
    /// (zero tombstones).
    ///
    /// `slot_key(s)` must return the `(peer_ip, peer_port)` of any other currently-inserted slot.
    pub fn remove<F>(&mut self, peer_ip: u32, peer_port: u16, slot_idx: usize, mut slot_key: F) -> bool
    where
        F: FnMut(usize) -> (u32, u16),
    {
        if self.buckets.is_empty() {
            return false;
        }
        let mask = self.buckets.len() - 1;
        let target = slot_idx as u16;
        let mut pos = hash_peer(self.seed0, self.seed1, peer_ip, peer_port) & mask;
        let mut found = false;
        for _ in 0..self.buckets.len() {
            let entry = self.buckets[pos];
            if entry == EMPTY_BUCKET {
                return false;
            }
            if entry == target {
                found = true;
                break;
            }
            pos = (pos + 1) & mask;
        }
        if !found {
            return false;
        }

        self.buckets[pos] = EMPTY_BUCKET;
        self.len = self.len.saturating_sub(1);

        // Backward-shift subsequent entries in the probe cluster so lookups stay contiguous.
        let mut curr = (pos + 1) & mask;
        for _ in 0..self.buckets.len() {
            let entry = self.buckets[curr];
            if entry == EMPTY_BUCKET {
                break;
            }
            let (k_ip, k_port) = slot_key(entry as usize);
            let ideal = hash_peer(self.seed0, self.seed1, k_ip, k_port) & mask;
            let dist_pos = pos.wrapping_sub(ideal) & mask;
            let dist_curr = curr.wrapping_sub(ideal) & mask;
            if dist_pos < dist_curr {
                self.buckets[pos] = entry;
                self.buckets[curr] = EMPTY_BUCKET;
                pos = curr;
            }
            curr = (curr + 1) & mask;
        }
        true
    }
}

/// SplitMix64 mixer used solely to expand a 64-bit boot seed into independent 128-bit keys.
#[inline]
pub const fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// RFC 6528 SipHash-2-4 cryptographic Initial Sequence Number (ISN) generator.
///
/// Computes `ISN = M(now_ms, counter) + F(secret_key, local_ip, local_port, peer_ip, peer_port)`
/// where `M` ticks at 250 Hz/ms (equivalent to 4 us ticks) plus a monotonic tie-breaker,
/// and `F` is SipHash-2-4 keyed by the per-boot TRNG seed.
pub struct IsnGenerator {
    k0: u64,
    k1: u64,
    counter: u32,
}

impl IsnGenerator {
    pub const fn new(random_seed: u64) -> Self {
        let k0 = splitmix64(random_seed ^ 0x736F_6D65_7073_6575);
        let k1 = splitmix64(k0 ^ 0x646F_7261_6E64_6F6D);
        Self { k0, k1, counter: 0 }
    }

    /// Generate an unpredictable RFC 6528 TCP ISN for the 4-tuple (`TCP-07`).
    ///
    /// Computes `M(now_ms, counter) + F(secret_key, local_ip, local_port, peer_ip, peer_port)`
    /// where `F` depends strictly on the 4-tuple and secret key so rapid reconnects on the
    /// same 4-tuple advance monotonically with `M`.
    pub fn generate(
        &mut self,
        local_ip: u32,
        local_port: u16,
        peer_ip: u32,
        peer_port: u16,
        now_ms: u64,
    ) -> u32 {
        self.counter = self.counter.wrapping_add(1);
        let m0 = ((local_ip as u64) << 32) | (peer_ip as u64);
        let m1 = ((local_port as u64) << 48) | ((peer_port as u64) << 32);
        let prf = siphash24_2words(self.k0, self.k1, m0, m1) as u32;
        // 4 us clock approximation (`now_ms * 250`) plus monotonic tie-breaker.
        let clock = (now_ms as u32)
            .wrapping_mul(250)
            .wrapping_add(self.counter.wrapping_mul(64));
        clock.wrapping_add(prf)
    }
}

#[inline(never)]
fn sipround(v0: &mut u64, v1: &mut u64, v2: &mut u64, v3: &mut u64) {
    *v0 = v0.wrapping_add(*v1);
    *v1 = v1.rotate_left(13);
    *v1 ^= *v0;
    *v0 = v0.rotate_left(32);
    *v2 = v2.wrapping_add(*v3);
    *v3 = v3.rotate_left(16);
    *v3 ^= *v2;
    *v0 = v0.wrapping_add(*v3);
    *v3 = v3.rotate_left(21);
    *v3 ^= *v0;
    *v2 = v2.wrapping_add(*v1);
    *v1 = v1.rotate_left(17);
    *v1 ^= *v2;
    *v2 = v2.rotate_left(32);
}

/// SipHash-2-4 over two 64-bit message words (16-byte input).
fn siphash24_2words(k0: u64, k1: u64, m0: u64, m1: u64) -> u64 {
    let mut v0 = k0 ^ 0x736F_6D65_7073_6575;
    let mut v1 = k1 ^ 0x646F_7261_6E64_6F6D;
    let mut v2 = k0 ^ 0x6C79_6765_6E65_7261;
    let mut v3 = k1 ^ 0x7465_6462_7974_6573;

    v3 ^= m0;
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= m0;

    v3 ^= m1;
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= m1;

    // Final length block for 16-byte message: `(16 << 56)`.
    let b = 16u64 << 56;
    v3 ^= b;
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= b;

    v2 ^= 0xff;
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);

    v0 ^ v1 ^ v2 ^ v3
}
