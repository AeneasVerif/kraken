//! FIPS 204 ML-DSA-44 modular arithmetic, NTT / INTT, and division-free
//! `Decompose` / `UseHint` primitives.

/// ML-DSA prime modulus `q = 2^23 - 2^13 + 1`.
pub const Q: i32 = 8_380_417;

/// Montgomery inverse `q^{-1} mod 2^32` (`Q * QINV ≡ 1 mod 2^32`).
pub const QINV: i32 = 58_728_449;

/// Inverse NTT scaling factor `256^{-1} * R^2 mod q` (`R = 2^32`).
const F: i32 = 41_978;

/// ML-DSA-44 `gamma2 = (q - 1) / 88`.
pub const GAMMA2: i32 = (Q - 1) / 88; // 95_232

/// `2 * gamma2 = 190_464`.
const TWO_GAMMA2: i32 = 2 * GAMMA2;

/// `ZETAS[k] = zeta^{BitRev_8(k)} * 2^32 mod± q` for `zeta = 1753`.
/// Exactly `1_024` bytes (1 KiB) in `.rodata`.
#[rustfmt::skip]
const ZETAS: [i32; 256] = [
           0,    25847, -2608894,  -518909,   237124,  -777960,  -876248,   466468,
     1826347,  2353451,  -359251, -2091905,  3119733, -2884855,  3111497,  2680103,
     2725464,  1024112, -1079900,  3585928,  -549488, -1119584,  2619752, -2108549,
    -2118186, -3859737, -1399561, -3277672,  1757237,   -19422,  4010497,   280005,
     2706023,    95776,  3077325,  3530437, -1661693, -3592148, -2537516,  3915439,
    -3861115, -3043716,  3574422, -2867647,  3539968,  -300467,  2348700,  -539299,
    -1699267, -1643818,  3505694, -3821735,  3507263, -2140649, -1600420,  3699596,
      811944,   531354,   954230,  3881043,  3900724, -2556880,  2071892, -2797779,
    -3930395, -1528703, -3677745, -3041255, -1452451,  3475950,  2176455, -1585221,
    -1257611,  1939314, -4083598, -1000202, -3190144, -3157330, -3632928,   126922,
     3412210,  -983419,  2147896,  2715295, -2967645, -3693493,  -411027, -2477047,
     -671102, -1228525,   -22981, -1308169,  -381987,  1349076,  1852771, -1430430,
    -3343383,   264944,   508951,  3097992,    44288, -1100098,   904516,  3958618,
    -3724342,    -8578,  1653064, -3249728,  2389356,  -210977,   759969, -1316856,
      189548, -3553272,  3159746, -1851402, -2409325,  -177440,  1315589,  1341330,
     1285669, -1584928,  -812732, -1439742, -3019102, -3881060, -3628969,  3839961,
     2091667,  3407706,  2316500,  3817976, -3342478,  2244091, -2446433, -3562462,
      266997,  2434439, -1235728,  3513181, -3520352, -3759364, -1197226, -3193378,
      900702,  1859098,   909542,   819034,   495491, -1613174,   -43260,  -522500,
     -655327, -3122442,  2031748,  3207046, -3556995,  -525098,  -768622, -3595838,
      342297,   286988, -2437823,  4108315,  3437287, -3342277,  1735879,   203044,
     2842341,  2691481, -2590150,  1265009,  4055324,  1247620,  2486353,  1595974,
    -3767016,  1250494,  2635921, -3548272, -2994039,  1869119,  1903435, -1050970,
    -1333058,  1237275, -3318210, -1430225,  -451100,  1312455,  3306115, -1962642,
    -1279661,  1917081, -2546312, -1374803,  1500165,   777191,  2235880,  3406031,
     -542412, -2831860, -1671176, -1846953, -2584293, -3724270,   594136, -3776993,
    -2013608,  2432395,  2454455,  -164721,  1957272,  3369112,   185531, -1207385,
    -3183426,   162844,  1616392,  3014001,   810149,  1652634, -3694233, -1799107,
    -3038916,  3523897,  3866901,   269760,  2213111,  -975884,  1717735,   472078,
     -426683,  1723600, -1803090,  1910376, -1667432, -1104333,  -260646, -3833893,
    -2939036, -2235985,  -420899, -2286327,   183443,  -976891,  1612842, -3545687,
     -554416,  3919660,   -48306, -1362209,  3937738,  1400424,  -846154,  1976782,
];

/// Montgomery reduction: for `|a| < 2^31 * Q`, returns `r ≡ a * 2^{-32} (mod q)`
/// with `|r| < Q`.
#[inline]
pub fn montgomery_reduce(a: i64) -> i32 {
    let t = (a as i32).wrapping_mul(QINV) as i64;
    ((a - t * (Q as i64)) >> 32) as i32
}

/// Montgomery product `a * b * 2^{-32} mod q`.
#[inline]
pub fn montgomery_mul(a: i32, b: i32) -> i32 {
    montgomery_reduce((a as i64) * (b as i64))
}

/// Centered modular reduction: for `a ∈ [-2^31 + 2^22, 2^31 - 1 - 2^22]`,
/// returns `r ≡ a (mod q)` with `|r| < 6_291_201 < Q`.
#[inline]
pub fn reduce32(a: i32) -> i32 {
    let t = (a + (1 << 22)) >> 23;
    a - t * Q
}

/// Maps `a ∈ (-Q, Q)` into `[0, Q)`.
#[inline]
pub fn caddq(a: i32) -> i32 {
    a + ((a >> 31) & Q)
}

/// In-place forward Cooley-Tukey NTT (FIPS 204 Algorithm 41).
///
/// Precondition: `|a[i]| <= Q`.
/// Postcondition: `|a[i]| < 9 * Q` (standard domain, no extra factor of `R`).
#[inline(never)]
pub fn ntt(a: &mut [i32; 256]) {
    let mut k = 0usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < 256 {
            k += 1;
            let zeta = ZETAS[k];
            for j in start..(start + len) {
                let t = montgomery_mul(zeta, a[j + len]);
                a[j + len] = a[j] - t;
                a[j] += t;
            }
            start += len << 1;
        }
        len >>= 1;
    }
}

/// In-place inverse Gentleman-Sande NTT scaled by `256^{-1} * R` (FIPS 204 Algorithm 42),
/// consuming one Montgomery factor `R^{-1}` from pointwise multiplication so the output
/// is in standard domain and reduced into canonical `[0, Q)`.
///
/// Precondition: `|a[i]| < 6_291_201` (i.e., `reduce32` applied before calling).
#[inline(never)]
pub fn intt_from_mont_and_freeze(a: &mut [i32; 256]) {
    let mut k = 256usize;
    let mut len = 1usize;
    while len < 256 {
        let mut start = 0usize;
        while start < 256 {
            k -= 1;
            let zeta = -ZETAS[k];
            for j in start..(start + len) {
                let t = a[j];
                a[j] = t + a[j + len];
                a[j + len] = montgomery_mul(zeta, t - a[j + len]);
            }
            start += len << 1;
        }
        len <<= 1;
    }
    for coeff in a.iter_mut() {
        *coeff = caddq(montgomery_mul(F, *coeff));
    }
}

/// Division-free FIPS 204 Algorithm 36 `Decompose(r)` for ML-DSA-44 (`gamma2 = (q-1)/88`).
///
/// Precondition: `r ∈ [0, Q)`.
/// Returns `(r1, r0)` with `r1 ∈ [0, 43]` and `r0 ∈ (-gamma2, gamma2]`
/// (or `r0 = -1..=-gamma2` in the `r - r0 == q - 1` wraparound case).
#[inline]
pub fn decompose(r: i32) -> (i32, i32) {
    let mut r1 = (r + 127) >> 7;
    r1 = (r1 * 11_275 + (1 << 23)) >> 24;
    // Map r1 == 44 to 0 branchlessly
    r1 ^= ((43 - r1) >> 31) & r1;
    let mut r0 = r - r1 * TWO_GAMMA2;
    r0 -= (((Q - 1) / 2 - r0) >> 31) & Q;
    (r1, r0)
}

/// FIPS 204 Algorithm 40 `UseHint(h, r)` for ML-DSA-44 (`m = 44`).
///
/// Precondition: `r ∈ [0, Q)`. Returns `w1 ∈ 0..=43`.
#[inline]
pub fn use_hint(hint: bool, r: i32) -> u8 {
    let (r1, r0) = decompose(r);
    if !hint {
        return r1 as u8;
    }
    if r0 > 0 {
        if r1 == 43 { 0 } else { (r1 + 1) as u8 }
    } else if r1 == 0 {
        43
    } else {
        (r1 - 1) as u8
    }
}
