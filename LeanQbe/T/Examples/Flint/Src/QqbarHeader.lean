/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt

/-!
# FLINT `qqbar` Exact Algebraic Number Header (`Flint/Src/QqbarHeader.lean`)

Registers `c0_header! "flint_qqbar_types.h"` (including `"flint_poly_types.h"` and
`"flint_arb_types.h"`), mirroring upstream FLINT 3 `src/qqbar.h`:
* `qqbar_t` (`104` B): primitive squarefree `fmpz_poly_t` + certified isolating `acb_t` enclosure
* `QqbarCtx` (`16` B): packed `FlintPolyCtx *` + `ArbCtx *` keeping all signatures `<= 6` args
* `QqbarIsoInterval` (`32` B): certified rational IVT sign-change isolating interval `(lo, hi)`.

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "flint_qqbar_types.h" "
#ifndef LEANQBE_FLINT_QQBAR_TYPES_H
#define LEANQBE_FLINT_QQBAR_TYPES_H

#include \"flint_poly_types.h\"
#include \"flint_arb_types.h\"

#define QQBAR_DEFAULT_PREC 128ULL
#define QQBAR_MAX_PREC     4096ULL
#define QQBAR_ERR_COUNT    0xFFFFFFFFFFFFFFFFULL

/* Upstream FLINT 3 src/qqbar.h qqbar_struct: exact 104-byte LP64 layout. */
// -- intentional deviation: combines primitive squarefree fmpz_poly_t (24 B) with
// -- certified isolating acb_t enclosure (80 B) using caller-supplied arena/pool handles.
typedef struct {
  fmpz_poly_t poly;
  acb_t enclosure;
} qqbar_t;

_Static_assert(sizeof(qqbar_t) == 104, \"qqbar_t must be 104 bytes\");
_Static_assert(offsetof(qqbar_t, poly) == 0, \"qqbar_t.poly offset\");
_Static_assert(offsetof(qqbar_t, enclosure) == 24, \"qqbar_t.enclosure offset\");

/* Packed allocator context keeping all qqbar signatures <= 6 GPR args. */
// -- intentional deviation: packs FlintPolyCtx* and ArbCtx* for zero-malloc verified C0.
typedef struct {
  FlintPolyCtx *poly;
  ArbCtx *arb;
} QqbarCtx;

_Static_assert(sizeof(QqbarCtx) == 16, \"QqbarCtx must be 16 bytes\");
_Static_assert(offsetof(QqbarCtx, poly) == 0, \"QqbarCtx.poly offset\");
_Static_assert(offsetof(QqbarCtx, arb) == 8, \"QqbarCtx.arb offset\");

/* Certified rational IVT sign-change isolating interval (lo, hi) for real roots. */
typedef struct {
  BigRat lo;
  BigRat hi;
} QqbarIsoInterval;

_Static_assert(sizeof(QqbarIsoInterval) == 32, \"QqbarIsoInterval must be 32 bytes\");
_Static_assert(offsetof(QqbarIsoInterval, lo) == 0, \"QqbarIsoInterval.lo offset\");
_Static_assert(offsetof(QqbarIsoInterval, hi) == 16, \"QqbarIsoInterval.hi offset\");

#endif
"

end

end LeanQbe.T.Examples.Flint.Src
