/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Std.BigNum.Src.BigInt

/-!
# FLINT / Arb Ball-Arithmetic Types Header (`Flint/Src/ArbHeader.lean`)

Registers `c0_header! "flint_arb_types.h"` (including `"flint_types.h"` and `#ifndef BI_ZERO`
guarded `"c0_std_bignum.h"`), mirroring upstream FLINT 3 / Arb `src/mag.h`, `src/arf_types.h`,
`src/arb_types.h`, and `src/acb_types.h`:
* `mag_t` (`16` B): 30-bit unsigned mantissa + `slong` exponent (`man * 2^(exp - 30)`)
* `arf_t` (`24` B): signed `BiPool` `BigInt` mantissa + `slong` exponent + special tag
* `arb_t` (`40` B): real ball `[mid - rad, mid + rad]`
* `acb_t` (`80` B): rectangular complex ball `real + i * imag`
* `ArbCtx` (`24` B): packed `BiPool *` + caller-supplied bump scratch buffer (`<= 5` args/fn).

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "flint_arb_types.h" "
#ifndef LEANQBE_FLINT_ARB_TYPES_H
#define LEANQBE_FLINT_ARB_TYPES_H

#include \"flint_types.h\"
#ifndef BI_ZERO
#include \"c0_std_bignum.h\"
#endif

/* MAG constants: 30-bit normalized mantissa in [2^29, 2^30), value = man * 2^(exp - 30). */
#define MAG_BITS        30ULL
#define MAG_LIMB_MIN    0x20000000ULL
#define MAG_LIMB_MAX    0x3FFFFFFFULL
#define MAG_LIMB_TOP    0x40000000ULL
#define MAG_INF_MAN     0xFFFFFFFFULL
#define MAG_EXP_BOUND   0x0400000000000000ULL

/* ARF special tags and directed rounding modes (upstream src/arf.h). */
#define ARF_SPECIAL_FINITE   0ULL
#define ARF_SPECIAL_POS_INF  1ULL
#define ARF_SPECIAL_NEG_INF  2ULL
#define ARF_SPECIAL_NAN      3ULL

#define ARF_RND_DOWN   0ULL
#define ARF_RND_UP     1ULL
#define ARF_RND_FLOOR  2ULL
#define ARF_RND_CEIL   3ULL
#define ARF_RND_NEAR   4ULL

#define ARF_EXP_BOUND  0x0400000000000000ULL
#define ARB_PREC_MAX   65536ULL

/* Upstream FLINT 3 / Arb src/mag.h mag_struct: 16-byte LP64 layout. */
// -- intentional deviation: slong exp saturated to +inf on overflow instead of fmpz promotion.
typedef struct {
  ulong man;
  slong exp;
} mag_t;

_Static_assert(sizeof(mag_t) == 16, \"mag_t must be 16 bytes\");
_Static_assert(offsetof(mag_t, man) == 0, \"mag_t.man offset\");
_Static_assert(offsetof(mag_t, exp) == 8, \"mag_t.exp offset\");

/* Upstream FLINT 3 / Arb src/arf_types.h arf_struct: 24-byte LP64 layout. */
// -- intentional deviation: mant stores a canonical BiPool BigInt u64 handle (value = mant * 2^exp)
// -- with explicit special tag (0 finite, 1 +inf, 2 -inf, 3 nan) and slong exp.
typedef struct {
  ulong mant;
  slong exp;
  ulong special;
} arf_t;

_Static_assert(sizeof(arf_t) == 24, \"arf_t must be 24 bytes\");
_Static_assert(offsetof(arf_t, mant) == 0, \"arf_t.mant offset\");
_Static_assert(offsetof(arf_t, exp) == 8, \"arf_t.exp offset\");
_Static_assert(offsetof(arf_t, special) == 16, \"arf_t.special offset\");

/* Upstream FLINT 3 / Arb src/arb_types.h arb_struct: 40-byte LP64 ball [mid - rad, mid + rad]. */
typedef struct {
  arf_t mid;
  mag_t rad;
} arb_t;

_Static_assert(sizeof(arb_t) == 40, \"arb_t must be 40 bytes\");
_Static_assert(offsetof(arb_t, mid) == 0, \"arb_t.mid offset\");
_Static_assert(offsetof(arb_t, rad) == 24, \"arb_t.rad offset\");

/* Upstream FLINT 3 / Arb src/acb_types.h acb_struct: 80-byte LP64 complex ball real + i*imag. */
typedef struct {
  arb_t real;
  arb_t imag;
} acb_t;

_Static_assert(sizeof(acb_t) == 80, \"acb_t must be 80 bytes\");
_Static_assert(offsetof(acb_t, real) == 0, \"acb_t.real offset\");
_Static_assert(offsetof(acb_t, imag) == 40, \"acb_t.imag offset\");

/* Packed BigInt pool + bump scratch workspace keeping all Arb/Acb signatures <= 6 GPR args. */
// -- intentional deviation: replaces flint_malloc and stack locals in zero-malloc verified C0.
typedef struct {
  BiPool *pool;
  u8 *scratch;
  u64 scratch_cap;
} ArbCtx;

_Static_assert(sizeof(ArbCtx) == 24, \"ArbCtx must be 24 bytes\");
_Static_assert(offsetof(ArbCtx, pool) == 0, \"ArbCtx.pool offset\");
_Static_assert(offsetof(ArbCtx, scratch) == 8, \"ArbCtx.scratch offset\");
_Static_assert(offsetof(ArbCtx, scratch_cap) == 16, \"ArbCtx.scratch_cap offset\");

#endif
"

end

end LeanQbe.T.Examples.Flint.Src
