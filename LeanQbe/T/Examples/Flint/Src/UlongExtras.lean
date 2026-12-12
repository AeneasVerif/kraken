/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `ulong_extras` Core in Extended C0 (`Flint/Src/UlongExtras.lean`)

High-fidelity port of upstream FLINT 3 `src/ulong_extras/`:
* `n_preinvert_limb_guess` & `n_preinvert_limb_prenorm` (exact Möller–Granlund 2-by-1 reciprocal)
* `flint_udiv_qrnnd_preinv` (Möller–Granlund Algorithm 4, division-free 128-by-64 division)
* `n_mod2_preinv_norm`, `n_ll_mod_preinv_norm`, `n_ll_mod_preinv`
* `n_mulmod2_preinv_norm`, `n_mulmod2_preinv`
* `n_mulmod_precomp_shoup_preinv`, `n_mulmod_precomp_shoup`, `n_mulmod_shoup`
* `n_powmod2_ui_preinv_norm`, `n_powmod2_ui_preinv`
* `n_gcd`, `n_gcdinv`

Strictly acyclic, `0` externs, `0` exits, `0` `malloc`, `<= 5` args/fn, UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.UlongExtras

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! ulongExtras "
#include \"flint_types.h\"

/* Fast 2-step Newton-like estimate for floor((2^128 - 1) / d) - 2^64 (d >= 2^63). */
// -- intentional deviation: table-free estimate refined by exact self-certifying loops in
// -- n_preinvert_limb_prenorm so WP proof avoids lookup tables and hits within {0, 1} steps.
ulong n_preinvert_limb_guess(ulong d) {
  ulong d1 = (d >> 32ULL) + 1ULL;
  if (d1 >= 0x100000000ULL) {
    return 0ULL - d;
  }
  ulong q0 = (0xFFFFFFFFFFFFFFFFULL / d1) - 0x100000000ULL;
  ulong v = q0 << 32ULL;
  ulong plo = 0ULL;
  ulong phi = 0ULL;
  C0_TIE2(plo, phi, c0_umul128(d, v));
  ulong shi = 0ULL;
  bool ov = false;
  C0_TIE2(shi, ov, c0_addc64(d, phi, false));
  if (!ov) {
    ulong rhi = ~shi;
    ulong rlo = ~plo;
    if (rhi < 0x400000000ULL) {
      ulong d30 = (d >> 34ULL) + 1ULL;
      ulong r_mid = (rhi << 30ULL) | (rlo >> 34ULL);
      ulong dv = r_mid / d30;
      if (v <= 0xFFFFFFFFFFFFFFFFULL - dv) {
        v = v + dv;
      }
    }
  }
  C0_TIE2(plo, phi, c0_umul128(d, v));
  C0_TIE2(shi, ov, c0_addc64(d, phi, false));
  if (!ov) {
    ulong rhi = ~shi;
    ulong rlo = ~plo;
    if (rhi < 0x100000000ULL) {
      ulong r_mid = (rhi << 32ULL) | (rlo >> 32ULL);
      ulong dv = r_mid / d1;
      if (v <= 0xFFFFFFFFFFFFFFFFULL - dv) {
        v = v + dv;
      }
    }
  }
  return v;
}

/* Upstream src/ulong_extras/preinvert_limb.c: exact Moller-Granlund reciprocal for d >= 2^63. */
ulong n_preinvert_limb_prenorm(ulong d) {
  ulong v = n_preinvert_limb_guess(d);
  while (true) {
    ulong plo = 0ULL;
    ulong phi = 0ULL;
    C0_TIE2(plo, phi, c0_umul128(d, v));
    ulong shi = 0ULL;
    bool ov = false;
    C0_TIE2(shi, ov, c0_addc64(d, phi, false));
    if (!ov) {
      break;
    }
    v = v - 1ULL;
  }
  while (true) {
    ulong plo = 0ULL;
    ulong phi = 0ULL;
    C0_TIE2(plo, phi, c0_umul128(d, v));
    ulong shi = 0ULL;
    bool ov = false;
    C0_TIE2(shi, ov, c0_addc64(d, phi, false));
    ulong rhi = ~shi;
    ulong rlo = ~plo;
    if (rhi == 0ULL && rlo < d) {
      break;
    }
    v = v + 1ULL;
  }
  return v;
}

/* Upstream FLINT/GMP udiv_qrnnd_preinv (Moller-Granlund Alg. 4): returns (q, r). */
flint_u64_u64 flint_udiv_qrnnd_preinv(ulong nh, ulong nl, ulong d, ulong di) {
  ulong q0 = 0ULL;
  ulong q1 = 0ULL;
  C0_TIE2(q0, q1, c0_umul128(di, nh));
  ulong s0 = 0ULL;
  bool c0 = false;
  C0_TIE2(s0, c0, c0_addc64(q0, nl, false));
  ulong q = q1 + nh + (c0 ? 1ULL : 0ULL) + 1ULL;
  ulong r = nl - q * d;
  if (r > s0) {
    q = q - 1ULL;
    r = r + d;
  }
  if (r >= d) {
    q = q + 1ULL;
    r = r - d;
  }
  return C0_TUP2(flint_u64_u64, q, r);
}

/* Pre-normalized single-limb reduction a % n (n >= 1, norm = clz(n), ninv = invert(n<<norm)). */
ulong n_mod2_preinv_norm(ulong a, ulong n, ulong ninv, ulong norm) {
  if (norm == 0ULL) {
    return (a >= n) ? (a - n) : a;
  }
  ulong d = n << norm;
  ulong hi = a >> (64ULL - norm);
  ulong lo = a << norm;
  ulong q = 0ULL;
  ulong r = 0ULL;
  C0_TIE2(q, r, flint_udiv_qrnnd_preinv(hi, lo, d, ninv));
  return r >> norm;
}

/* Pre-normalized 2-limb reduction (a_hi * 2^64 + a_lo) % n for a_hi < n. */
ulong n_ll_mod_preinv_norm(ulong a_hi, ulong a_lo, ulong n, ulong ninv, ulong norm) {
  if (norm == 0ULL) {
    ulong q = 0ULL;
    ulong r = 0ULL;
    C0_TIE2(q, r, flint_udiv_qrnnd_preinv(a_hi, a_lo, n, ninv));
    return r;
  }
  ulong d = n << norm;
  ulong hi = (a_hi << norm) | (a_lo >> (64ULL - norm));
  ulong lo = a_lo << norm;
  ulong q = 0ULL;
  ulong r = 0ULL;
  C0_TIE2(q, r, flint_udiv_qrnnd_preinv(hi, lo, d, ninv));
  return r >> norm;
}

/* Upstream src/ulong_extras/ll_mod_preinv.c: reduces arbitrary (a_hi, a_lo) mod n. */
ulong n_ll_mod_preinv(ulong a_hi, ulong a_lo, ulong n, ulong ninv) {
  ulong norm = c0_clz64(n);
  ulong hi_red = (a_hi >= n) ? n_mod2_preinv_norm(a_hi, n, ninv, norm) : a_hi;
  return n_ll_mod_preinv_norm(hi_red, a_lo, n, ninv, norm);
}

/* Pre-normalized (a * b) % n for a < n, b < n (FLINT NMOD_MUL_FULLWORD, 0 branches). */
ulong n_mulmod2_preinv_norm(ulong a, ulong b, ulong n, ulong ninv, ulong norm) {
  ulong d = n << norm;
  ulong a_norm = a << norm;
  ulong lo = 0ULL;
  ulong hi = 0ULL;
  C0_TIE2(lo, hi, c0_umul128(a_norm, b));
  ulong q = 0ULL;
  ulong r = 0ULL;
  C0_TIE2(q, r, flint_udiv_qrnnd_preinv(hi, lo, d, ninv));
  return r >> norm;
}

/* Upstream src/ulong_extras/mulmod2_preinv.c: (a * b) % n for a < n, b < n. */
ulong n_mulmod2_preinv(ulong a, ulong b, ulong n, ulong ninv) {
  ulong norm = c0_clz64(n);
  return n_mulmod2_preinv_norm(a, b, n, ninv, norm);
}

/* Pre-normalized Shoup precomputation floor((w * 2^64) / n) for w < n, n >= 1. */
ulong n_mulmod_precomp_shoup_preinv(ulong w, ulong n, ulong ninv, ulong norm) {
  ulong d = n << norm;
  ulong w_hi = w << norm;
  ulong q = 0ULL;
  ulong r = 0ULL;
  C0_TIE2(q, r, flint_udiv_qrnnd_preinv(w_hi, 0ULL, d, ninv));
  return q;
}

/* Upstream src/ulong_extras/mulmod_precomp_shoup.c: floor((w * 2^64) / n). */
ulong n_mulmod_precomp_shoup(ulong w, ulong n) {
  ulong norm = c0_clz64(n);
  ulong ninv = n_preinvert_limb_prenorm(n << norm);
  return n_mulmod_precomp_shoup_preinv(w, n, ninv, norm);
}

/* Upstream src/ulong_extras.h n_mulmod_shoup: exact (w * t) % n for n <= 2^63, w < n. */
ulong n_mulmod_shoup(ulong w, ulong t, ulong w_precomp, ulong n) {
  ulong lo = 0ULL;
  ulong q = 0ULL;
  C0_TIE2(lo, q, c0_umul128(w_precomp, t));
  ulong r = w * t - q * n;
  if (r >= n) {
    r = r - n;
  }
  return r;
}

/* Pre-normalized binary exponentiation a^exp % n for a < n, n >= 1. */
ulong n_powmod2_ui_preinv_norm(ulong a, ulong exp, ulong n, ulong ninv, ulong norm) {
  if (n == 1ULL) {
    return 0ULL;
  }
  ulong res = 1ULL;
  ulong base = a;
  ulong e = exp;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      res = n_mulmod2_preinv_norm(res, base, n, ninv, norm);
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      base = n_mulmod2_preinv_norm(base, base, n, ninv, norm);
    }
  }
  return res;
}

/* Upstream src/ulong_extras/powmod2_ui_preinv.c: a^exp % n for a < n, n >= 1. */
ulong n_powmod2_ui_preinv(ulong a, ulong exp, ulong n, ulong ninv) {
  ulong norm = c0_clz64(n);
  return n_powmod2_ui_preinv_norm(a, exp, n, ninv, norm);
}

/* Upstream src/ulong_extras/gcd.c: Euclidean GCD. */
ulong n_gcd(ulong x, ulong y) {
  while (y != 0ULL) {
    ulong t = x % y;
    x = y;
    y = t;
  }
  return x;
}

/* Upstream src/ulong_extras/gcdinv.c: returns g = gcd(x, y) and sets *s with s*x = g (mod y). */
// -- intentional deviation: uses parity-tracked unsigned Bezout recurrence (r0*t1 + r1*t0 = y)
// -- so every intermediate product fits strictly in u64 without signed overflow even at y = 2^64-1.
ulong n_gcdinv(ulong *s, ulong x, ulong y) {
  ulong r0 = y;
  ulong r1 = x;
  ulong t0 = 0ULL;
  ulong t1 = 1ULL;
  ulong parity = 0ULL;
  while (r1 != 0ULL) {
    ulong q = r0 / r1;
    ulong r2 = r0 - q * r1;
    ulong t2 = t0 + q * t1;
    r0 = r1;
    r1 = r2;
    t0 = t1;
    t1 = t2;
    parity = parity ^ 1ULL;
  }
  if (parity == 1ULL || t0 == 0ULL) {
    *s = t0;
  } else {
    *s = y - t0;
  }
  return r0;
}
"

end

end LeanQbe.T.Examples.Flint.Src.UlongExtras
