//! Compact, rolled `#![forbid(unsafe_code)]` Keccak-f\[1600\] and streaming
//! SHAKE-128 / SHAKE-256 XOFs sized for RV32IMAC `opt-level = "z"`.

use zeroize::Zeroize;

/// SHAKE-128 rate in bytes (`1344 / 8`).
pub const SHAKE128_RATE: usize = 168;
/// SHAKE-256 rate in bytes (`1088 / 8`).
pub const SHAKE256_RATE: usize = 136;

/// Keccak `pi` permutation lane targets along the 24-lane cycle starting at lane 1.
const PI_LANE: [u8; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

/// Keccak `rho` rotation offsets matching `PI_LANE`.
const RHO_ROT: [u8; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

/// Rolled Keccak-f\[1600\] permutation with on-the-fly 8-bit LFSR round constants
/// (~600-700 B RV32IMAC `.text`, 48 B `.rodata`).
#[inline(never)]
pub fn keccak_f1600(st: &mut [u64; 25]) {
    let mut lfsr: u8 = 0x01;
    let mut c = [0u64; 5];
    let mut row = [0u64; 5];

    for _ in 0..24 {
        // Theta
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let prev = if x == 0 { 4 } else { x - 1 };
            let next = if x == 4 { 0 } else { x + 1 };
            let t = c[prev] ^ c[next].rotate_left(1);
            let mut y = 0;
            while y < 25 {
                st[x + y] ^= t;
                y += 5;
            }
        }

        // Rho + Pi along the single 24-cycle
        let mut cur = st[1];
        for i in 0..24 {
            let j = PI_LANE[i] as usize;
            let tmp = st[j];
            st[j] = cur.rotate_left(RHO_ROT[i] as u32);
            cur = tmp;
        }

        // Chi
        let mut y = 0;
        while y < 25 {
            for x in 0..5 {
                row[x] = st[y + x];
            }
            for x in 0..5 {
                let x1 = if x + 1 >= 5 { x - 4 } else { x + 1 };
                let x2 = if x + 2 >= 5 { x - 3 } else { x + 2 };
                st[y + x] = row[x] ^ ((!row[x1]) & row[x2]);
            }
            y += 5;
        }

        // Iota (8-bit LFSR polynomial x^8 + x^6 + x^5 + x^4 + 1 -> 0x71)
        let mut rc = 0u64;
        for j in 0..7u32 {
            let bit = lfsr & 1;
            let hi = lfsr & 0x80;
            lfsr = (lfsr << 1) ^ if hi != 0 { 0x71 } else { 0 };
            if bit != 0 {
                rc ^= 1u64 << ((1u32 << j) - 1);
            }
        }
        st[0] ^= rc;
    }
}

/// Shared non-generic sponge absorber (`rate = 168` for SHAKE-128, `136` for SHAKE-256)
/// so both XOFs share one copy of `absorb`, `finalize`, and `squeeze` in `.text`.
#[derive(Clone)]
pub struct Shake {
    state: [u64; 25],
    pos: u8,
    rate: u8,
}

/// Finalized FIPS 202 SHAKE XOF reader.
#[derive(Clone)]
pub struct ShakeReader(Shake);

impl Zeroize for Shake {
    fn zeroize(&mut self) {
        self.state.zeroize();
        self.pos.zeroize();
        // Intentionally preserve `self.rate` so a zeroized sponge remains invariant-safe.
    }
}

impl Zeroize for ShakeReader {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Drop for Shake {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Shake {
    #[inline]
    pub const fn shake128() -> Self {
        Self::new(SHAKE128_RATE as u8)
    }

    #[inline]
    pub const fn shake256() -> Self {
        Self::new(SHAKE256_RATE as u8)
    }

    #[inline]
    const fn new(rate: u8) -> Self {
        Self {
            state: [0u64; 25],
            pos: 0,
            rate,
        }
    }

    #[inline(never)]
    pub fn absorb(&mut self, data: &[u8]) {
        let rate = self.rate as usize;
        let mut pos = self.pos as usize;
        for &b in data {
            self.state[pos >> 3] ^= (b as u64) << ((pos & 7) << 3);
            pos += 1;
            if pos == rate {
                keccak_f1600(&mut self.state);
                pos = 0;
            }
        }
        self.pos = pos as u8;
    }

    #[inline(never)]
    pub fn finalize(mut self) -> ShakeReader {
        let rate = self.rate as usize;
        let pos = self.pos as usize;
        // SHAKE domain separator 0x1F and pad10*1 final bit 0x80
        self.state[pos >> 3] ^= 0x1Fu64 << ((pos & 7) << 3);
        let last = rate - 1;
        self.state[last >> 3] ^= 0x80u64 << ((last & 7) << 3);
        keccak_f1600(&mut self.state);
        self.pos = 0;
        ShakeReader(self)
    }
}

impl ShakeReader {
    #[inline(never)]
    pub fn squeeze(&mut self, out: &mut [u8]) {
        let rate = self.0.rate as usize;
        let mut pos = self.0.pos as usize;
        for slot in out.iter_mut() {
            if pos == rate {
                keccak_f1600(&mut self.0.state);
                pos = 0;
            }
            *slot = (self.0.state[pos >> 3] >> ((pos & 7) << 3)) as u8;
            pos += 1;
        }
        self.0.pos = pos as u8;
    }
}
