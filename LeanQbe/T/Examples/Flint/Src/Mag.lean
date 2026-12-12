/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Arb `mag` Unsigned Ball-Radius Arithmetic in Extended C0 (`Flint/Src/Mag.lean`)

High-fidelity port of upstream FLINT 3 / Arb `src/mag/` using 30-bit upward-rounded mantissas
(`man * 2^(exp - 30)` with `man ∈ [2^29, 2^30)`, `0` encoded as `man = 0`, `+inf` as
`man = MAG_INF_MAN`):
* Constructors & predicates: `mag_zero`, `mag_one`, `mag_inf`, `mag_is_zero`, `mag_is_inf`,
  `mag_is_finite`, `mag_set`, `mag_set_ui`, `mag_set_ui_2exp_si`, `mag_set_ui_lower`
* Ordering: `mag_cmp`, `mag_max`, `mag_min`
* Arithmetic & bounds: `mag_mul_2exp_si`, `mag_add`, `mag_add_ui_2exp_si`, `mag_sub_lower`,
  `mag_mul`, `mag_div`, `mag_sqrt`, `mag_pow_ui`, `mag_geom_series`.

Strictly acyclic, `0` externs, `0` exits, `0` `malloc`, `0` stack locals/arrays, `<= 5` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Mag

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! flintMag "
#include \"flint_arb_types.h\"

/* Upstream src/mag.h mag_zero: set x = 0. */
void mag_zero(mag_t *x) {
  x->man = 0ULL;
  x->exp = 0;
}

/* Upstream src/mag.h mag_one: set x = 1 = 2^29 * 2^(1 - 30). */
void mag_one(mag_t *x) {
  x->man = MAG_LIMB_MIN;
  x->exp = 1;
}

/* Upstream src/mag.h mag_inf: set x = +inf. */
void mag_inf(mag_t *x) {
  x->man = MAG_INF_MAN;
  x->exp = 0;
}

/* Upstream src/mag.h mag_is_zero. */
ulong mag_is_zero(const mag_t *x) {
  return (x->man == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/mag.h mag_is_inf. */
ulong mag_is_inf(const mag_t *x) {
  return (x->man == MAG_INF_MAN) ? 1ULL : 0ULL;
}

/* Upstream src/mag.h mag_is_finite. */
ulong mag_is_finite(const mag_t *x) {
  return (x->man != MAG_INF_MAN) ? 1ULL : 0ULL;
}

/* Upstream src/mag.h mag_set: aliasing-safe copy x to res. */
void mag_set(mag_t *res, const mag_t *x) {
  ulong xm = x->man;
  slong xe = x->exp;
  res->man = xm;
  res->exp = xe;
}

/* Normalize x * 2^exp_shift (|exp_shift| <= 2^60) into an upward-rounded mag_t. */
void mag_norm_u64_up(mag_t *res, ulong x, slong exp_shift) {
  if (x == 0ULL) {
    mag_zero(res);
    return;
  }
  ulong bits = 64ULL - c0_clz64(x);
  slong e = exp_shift + (slong)bits;
  ulong m = 0ULL;
  if (bits <= MAG_BITS) {
    m = x << (MAG_BITS - bits);
  } else {
    ulong sh = bits - MAG_BITS;
    m = x >> sh;
    ulong mask = (1ULL << sh) - 1ULL;
    if ((x & mask) != 0ULL) {
      m = m + 1ULL;
      if (m >= MAG_LIMB_TOP) {
        m = MAG_LIMB_MIN;
        e = e + 1;
      }
    }
  }
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e > emax) {
    mag_inf(res);
    return;
  }
  if (e < emin) {
    res->man = MAG_LIMB_MIN;
    res->exp = emin;
    return;
  }
  res->man = m;
  res->exp = e;
}

/* Normalize x * 2^exp_shift (|exp_shift| <= 2^60) into a downward-rounded mag_t. */
void mag_norm_u64_down(mag_t *res, ulong x, slong exp_shift) {
  if (x == 0ULL) {
    mag_zero(res);
    return;
  }
  ulong bits = 64ULL - c0_clz64(x);
  slong e = exp_shift + (slong)bits;
  ulong m = 0ULL;
  if (bits <= MAG_BITS) {
    m = x << (MAG_BITS - bits);
  } else {
    m = x >> (bits - MAG_BITS);
  }
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e < emin) {
    mag_zero(res);
    return;
  }
  if (e > emax) {
    res->man = MAG_LIMB_MAX;
    res->exp = emax;
    return;
  }
  res->man = m;
  res->exp = e;
}

/* Upstream src/mag/set_ui.c: set res >= x (upward-rounded 30-bit mantissa). */
void mag_set_ui(mag_t *res, ulong x) {
  mag_norm_u64_up(res, x, 0);
}

/* Upstream src/mag/set_ui_2exp_si.c: set res >= x * 2^e. */
void mag_set_ui_2exp_si(mag_t *res, ulong x, slong e) {
  if (x == 0ULL) {
    mag_zero(res);
    return;
  }
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e > emax) {
    mag_inf(res);
    return;
  }
  if (e < emin - 64) {
    res->man = MAG_LIMB_MIN;
    res->exp = emin;
    return;
  }
  mag_norm_u64_up(res, x, e);
}

/* Upstream src/mag/set_ui_lower.c: set res <= x (downward-rounded 30-bit mantissa). */
void mag_set_ui_lower(mag_t *res, ulong x) {
  mag_norm_u64_down(res, x, 0);
}

/* Upstream src/mag/cmp.c: exact total order on [0, +inf] (-1, 0, +1). */
i64 mag_cmp(const mag_t *x, const mag_t *y) {
  ulong xm = x->man;
  ulong ym = y->man;
  if (xm == MAG_INF_MAN) {
    return (ym == MAG_INF_MAN) ? 0 : 1;
  }
  if (ym == MAG_INF_MAN) {
    return -1;
  }
  if (xm == 0ULL) {
    return (ym == 0ULL) ? 0 : -1;
  }
  if (ym == 0ULL) {
    return 1;
  }
  if (x->exp < y->exp) {
    return -1;
  }
  if (x->exp > y->exp) {
    return 1;
  }
  if (xm < ym) {
    return -1;
  }
  if (xm > ym) {
    return 1;
  }
  return 0;
}

/* Upstream src/mag.h mag_max: z = max(x, y). */
void mag_max(mag_t *z, const mag_t *x, const mag_t *y) {
  if (mag_cmp(x, y) >= 0) {
    mag_set(z, x);
  } else {
    mag_set(z, y);
  }
}

/* Upstream src/mag.h mag_min: z = min(x, y). */
void mag_min(mag_t *z, const mag_t *x, const mag_t *y) {
  if (mag_cmp(x, y) <= 0) {
    mag_set(z, x);
  } else {
    mag_set(z, y);
  }
}

/* Upstream src/mag/mul_2exp_si.c: z >= x * 2^e (exact when in exponent range). */
void mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e) {
  ulong xm = x->man;
  slong xe = x->exp;
  if (xm == 0ULL) {
    mag_zero(z);
    return;
  }
  if (xm == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e > 0) {
    if (e > emax - xe) {
      mag_inf(z);
      return;
    }
    z->man = xm;
    z->exp = xe + e;
    return;
  }
  if (e < 0) {
    if (e < emin - xe) {
      z->man = MAG_LIMB_MIN;
      z->exp = emin;
      return;
    }
    z->man = xm;
    z->exp = xe + e;
    return;
  }
  z->man = xm;
  z->exp = xe;
}

/* Scalar-register upward-rounded addition z >= (xm, xe) + (ym, ye). */
void mag_add_raw(mag_t *z, ulong xm, slong xe, ulong ym, slong ye) {
  if (xm == MAG_INF_MAN || ym == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  if (xm == 0ULL) {
    z->man = ym;
    z->exp = ye;
    return;
  }
  if (ym == 0ULL) {
    z->man = xm;
    z->exp = xe;
    return;
  }
  if (xe < ye) {
    ulong tm = xm;
    slong te = xe;
    xm = ym;
    xe = ye;
    ym = tm;
    ye = te;
  }
  ulong diff = (ulong)(xe - ye);
  if (diff >= MAG_BITS) {
    ulong m = xm + 1ULL;
    slong e = xe;
    if (m >= MAG_LIMB_TOP) {
      m = MAG_LIMB_MIN;
      e = e + 1;
    }
    if (e > (slong)MAG_EXP_BOUND) {
      mag_inf(z);
      return;
    }
    z->man = m;
    z->exp = e;
    return;
  }
  ulong y_hi = ym >> diff;
  ulong y_rem = (diff == 0ULL) ? 0ULL : (ym & ((1ULL << diff) - 1ULL));
  ulong sum = xm + y_hi + ((y_rem != 0ULL) ? 1ULL : 0ULL);
  mag_norm_u64_up(z, sum, xe - 30);
}

/* Upstream src/mag/add.c: upward-rounded z >= x + y (aliasing-safe). */
void mag_add(mag_t *z, const mag_t *x, const mag_t *y) {
  mag_add_raw(z, x->man, x->exp, y->man, y->exp);
}

/* Upstream src/mag/add_ui_2exp_si.c: upward-rounded z >= x + c * 2^e (aliasing-safe). */
void mag_add_ui_2exp_si(mag_t *z, const mag_t *x, ulong c, slong e) {
  ulong xm = x->man;
  slong xe = x->exp;
  mag_set_ui_2exp_si(z, c, e);
  ulong ym = z->man;
  slong ye = z->exp;
  mag_add_raw(z, xm, xe, ym, ye);
}

/* Scalar-register downward-rounded subtraction z <= max((xm, xe) - (ym, ye), 0). */
void mag_sub_lower_raw(mag_t *z, ulong xm, slong xe, ulong ym, slong ye) {
  if (ym == MAG_INF_MAN) {
    mag_zero(z);
    return;
  }
  if (xm == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  if (ym == 0ULL) {
    z->man = xm;
    z->exp = xe;
    return;
  }
  if (xm == 0ULL) {
    mag_zero(z);
    return;
  }
  if (xe < ye || (xe == ye && xm <= ym)) {
    mag_zero(z);
    return;
  }
  ulong diff = (ulong)(xe - ye);
  if (diff >= MAG_BITS) {
    mag_norm_u64_down(z, xm - 1ULL, xe - 30);
    return;
  }
  ulong y_hi = ym >> diff;
  ulong y_rem = (diff == 0ULL) ? 0ULL : (ym & ((1ULL << diff) - 1ULL));
  ulong y_up = y_hi + ((y_rem != 0ULL) ? 1ULL : 0ULL);
  if (xm <= y_up) {
    mag_zero(z);
    return;
  }
  mag_norm_u64_down(z, xm - y_up, xe - 30);
}

/* Upstream src/mag/sub_lower.c: downward-rounded z <= max(x - y, 0) (aliasing-safe). */
void mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y) {
  mag_sub_lower_raw(z, x->man, x->exp, y->man, y->exp);
}

/* Scalar-register upward-rounded product z >= (xm, xe) * (ym, ye). */
void mag_mul_raw(mag_t *z, ulong xm, slong xe, ulong ym, slong ye) {
  if (xm == 0ULL || ym == 0ULL) {
    mag_zero(z);
    return;
  }
  if (xm == MAG_INF_MAN || ym == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  ulong prod = xm * ym;
  mag_norm_u64_up(z, prod, (xe + ye) - 60);
}

/* Upstream src/mag/mul.c: upward-rounded z >= x * y (30x30->60-bit exact u64 mul). */
void mag_mul(mag_t *z, const mag_t *x, const mag_t *y) {
  mag_mul_raw(z, x->man, x->exp, y->man, y->exp);
}

/* Scalar-register upward-rounded quotient z >= (xm, xe) / (ym, ye). */
void mag_div_raw(mag_t *z, ulong xm, slong xe, ulong ym, slong ye) {
  if (xm == MAG_INF_MAN || ym == 0ULL) {
    mag_inf(z);
    return;
  }
  if (xm == 0ULL || ym == MAG_INF_MAN) {
    mag_zero(z);
    return;
  }
  ulong num = xm << 31ULL;
  ulong q = num / ym;
  ulong r = num % ym;
  if (r != 0ULL) {
    q = q + 1ULL;
  }
  mag_norm_u64_up(z, q, (xe - ye) - 31);
}

/* Upstream src/mag/div.c: upward-rounded z >= x / y (+inf on zero divisor or inf num). */
void mag_div(mag_t *z, const mag_t *x, const mag_t *y) {
  mag_div_raw(z, x->man, x->exp, y->man, y->exp);
}

/* Exact ceiling integer square root ceil(sqrt(u)) for u in [2^59, 2^61). */
ulong mag_isqrt_ceil(ulong u) {
  ulong r = 1ULL << 31ULL;
  ulong nxt = (r + u / r) >> 1ULL;
  while (nxt < r) {
    r = nxt;
    nxt = (r + u / r) >> 1ULL;
  }
  while ((r + 1ULL) * (r + 1ULL) <= u) {
    r = r + 1ULL;
  }
  while (r * r > u) {
    r = r - 1ULL;
  }
  if (r * r < u) {
    r = r + 1ULL;
  }
  return r;
}

/* Upstream src/mag/sqrt.c: upward-rounded z >= sqrt(x). */
void mag_sqrt(mag_t *z, const mag_t *x) {
  ulong xm = x->man;
  slong xe = x->exp;
  if (xm == 0ULL) {
    mag_zero(z);
    return;
  }
  if (xm == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  slong e2 = xe - 30;
  ulong odd = ((ulong)e2) & 1ULL;
  ulong u = 0ULL;
  slong k = 0;
  if (odd == 0ULL) {
    k = e2 / 2;
    u = xm << 30ULL;
  } else {
    k = (e2 - 1) / 2;
    u = xm << 31ULL;
  }
  ulong s = mag_isqrt_ceil(u);
  mag_norm_u64_up(z, s, k - 15);
}

/* Scalar-register upward-rounded integer power z >= (xm, xe)^e. */
void mag_pow_ui_raw(mag_t *z, ulong xm, slong xe, ulong e) {
  if (e == 0ULL) {
    mag_one(z);
    return;
  }
  if (xm == 0ULL) {
    mag_zero(z);
    return;
  }
  if (xm == MAG_INF_MAN) {
    mag_inf(z);
    return;
  }
  ulong am = MAG_LIMB_MIN;
  slong ae = 1;
  ulong bm = xm;
  slong be = xe;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      mag_mul_raw(z, am, ae, bm, be);
      am = z->man;
      ae = z->exp;
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      mag_mul_raw(z, bm, be, bm, be);
      bm = z->man;
      be = z->exp;
    }
  }
  z->man = am;
  z->exp = ae;
}

/* Upstream src/mag/pow_ui.c: upward-rounded z >= x^e (aliasing-safe). */
void mag_pow_ui(mag_t *z, const mag_t *x, ulong e) {
  mag_pow_ui_raw(z, x->man, x->exp, e);
}

/* Upstream src/mag/geom_series.c: exact upper bound x^n / (1 - x) for x < 1, else +inf. */
void mag_geom_series(mag_t *res, const mag_t *x, ulong n) {
  ulong xm = x->man;
  slong xe = x->exp;
  if (xm == 0ULL) {
    if (n == 0ULL) {
      mag_one(res);
    } else {
      mag_zero(res);
    }
    return;
  }
  if (xm == MAG_INF_MAN || xe >= 1) {
    mag_inf(res);
    return;
  }
  mag_sub_lower_raw(res, MAG_LIMB_MIN, 1, xm, xe);
  ulong dm = res->man;
  slong de = res->exp;
  if (dm == 0ULL) {
    mag_inf(res);
    return;
  }
  mag_pow_ui_raw(res, xm, xe, n);
  ulong nm = res->man;
  slong ne = res->exp;
  mag_div_raw(res, nm, ne, dm, de);
}
"

/-- Self-contained `mag` QBE module (`0` externs, `0` exits, acyclic). -/
def flintMagMod : Module := ⟨flintMag_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Mag
