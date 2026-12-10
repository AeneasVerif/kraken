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
# FLINT Polynomial, Rational Matrix, & Sparse Multivariate Header (`Flint/Src/PolyHeader.lean`)

Registers `c0_header! "flint_poly_types.h"` (including `"flint_types.h"` and `"c0_std_bignum.h"`),
mirroring upstream FLINT 3 `fmpz_types.h`, `fmpq_types.h`, `fmpz_mpoly.h`, and `fmpz_mpoly_q.h`:
* `FlintArena` (`24` B): caller-supplied bump workspace replacing `flint_malloc`/`flint_free`
* `FlintPolyCtx` (`16` B): packs `BiPool *` + `FlintArena *` to satisfy C0's `<= 6` GPR ABI
* `fmpz_poly_t` (`24` B): dense univariate `Z[x]` over `BiPool` `BigInt` handles
* `fmpq_poly_t` (`32` B): canonical `P(x) / den` over `Q[x]` (`den > 0`, `gcd(content, den) = 1`)
* `fmpq_mat_t` (`24` B): dense row-major `r * c` `BigRat` matrix
* `fmpz_mpoly_term_t` (`16` B), `fmpz_mpoly_t` (`40` B), and `fmpz_mpoly_q_t` (`80` B): sparse
  lex-descending multivariate polynomials over `Z[x_0, ..., x_{n-1}]` and rational functions.

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "flint_poly_types.h" "
#ifndef LEANQBE_FLINT_POLY_TYPES_H
#define LEANQBE_FLINT_POLY_TYPES_H

#include \"flint_types.h\"
#ifndef BI_ZERO
#include \"c0_std_bignum.h\"
#endif

/* Caller-supplied bump workspace replacing flint_malloc/flint_free. */
// -- intentional deviation: verified C0 has zero dynamic malloc/syscalls; all polynomial,
// -- matrix, and multivariate buffers are allocated from a caller-supplied FlintArena.
typedef struct {
  u8 *buf;
  u64 top;
  u64 cap;
} FlintArena;

_Static_assert(sizeof(FlintArena) == 24, \"FlintArena must be 24 bytes\");
_Static_assert(offsetof(FlintArena, buf) == 0, \"FlintArena.buf offset\");
_Static_assert(offsetof(FlintArena, top) == 8, \"FlintArena.top offset\");
_Static_assert(offsetof(FlintArena, cap) == 16, \"FlintArena.cap offset\");

/* Packed allocator context keeping all FLINT poly/mat/mpoly signatures <= 6 GPR args. */
// -- intentional deviation: packs BiPool* and FlintArena* into 1 pointer argument for C0 ABI.
typedef struct {
  BiPool *pool;
  FlintArena *arena;
} FlintPolyCtx;

_Static_assert(sizeof(FlintPolyCtx) == 16, \"FlintPolyCtx must be 16 bytes\");
_Static_assert(offsetof(FlintPolyCtx, pool) == 0, \"FlintPolyCtx.pool offset\");
_Static_assert(offsetof(FlintPolyCtx, arena) == 8, \"FlintPolyCtx.arena offset\");

/* Upstream FLINT 3 src/fmpz_types.h fmpz_poly_struct: exact 24-byte LP64 layout. */
// -- intentional deviation: coeffs stores canonical BiPool BigInt u64 handles (BI_ZERO = 1),
// -- normalized so coeffs[length - 1] != BI_ZERO whenever length > 0.
typedef struct {
  u64 *coeffs;
  u64 length;
  u64 alloc;
} fmpz_poly_t;

_Static_assert(sizeof(fmpz_poly_t) == 24, \"fmpz_poly_t must be 24 bytes\");
_Static_assert(offsetof(fmpz_poly_t, coeffs) == 0, \"fmpz_poly_t.coeffs offset\");
_Static_assert(offsetof(fmpz_poly_t, length) == 8, \"fmpz_poly_t.length offset\");
_Static_assert(offsetof(fmpz_poly_t, alloc) == 16, \"fmpz_poly_t.alloc offset\");

/* Upstream FLINT 3 src/fmpq_types.h fmpq_poly_struct: exact 32-byte LP64 layout. */
// -- intentional deviation: coeffs and den store BiPool BigInt u64 handles;
// -- canonical: den > 0, gcd(content(coeffs), den) == 1, length == 0 => den == BI_ONE.
typedef struct {
  u64 *coeffs;
  u64 den;
  u64 length;
  u64 alloc;
} fmpq_poly_t;

_Static_assert(sizeof(fmpq_poly_t) == 32, \"fmpq_poly_t must be 32 bytes\");
_Static_assert(offsetof(fmpq_poly_t, coeffs) == 0, \"fmpq_poly_t.coeffs offset\");
_Static_assert(offsetof(fmpq_poly_t, den) == 8, \"fmpq_poly_t.den offset\");
_Static_assert(offsetof(fmpq_poly_t, length) == 16, \"fmpq_poly_t.length offset\");
_Static_assert(offsetof(fmpq_poly_t, alloc) == 24, \"fmpq_poly_t.alloc offset\");

/* Upstream FLINT 3 src/fmpq_types.h fmpq_mat_struct: dense row-major r * c BigRat matrix. */
// -- intentional deviation: flat row-major BigRat* without secondary row-pointer array.
typedef struct {
  BigRat *entries;
  u64 r;
  u64 c;
} fmpq_mat_t;

_Static_assert(sizeof(fmpq_mat_t) == 24, \"fmpq_mat_t must be 24 bytes\");
_Static_assert(offsetof(fmpq_mat_t, entries) == 0, \"fmpq_mat_t.entries offset\");
_Static_assert(offsetof(fmpq_mat_t, r) == 8, \"fmpq_mat_t.r offset\");
_Static_assert(offsetof(fmpq_mat_t, c) == 16, \"fmpq_mat_t.c offset\");

/* Indexed term view for sparse multivariate polynomials (16 bytes). */
typedef struct {
  u64 coeff;
  u64 exp_off;
} fmpz_mpoly_term_t;

_Static_assert(sizeof(fmpz_mpoly_term_t) == 16, \"fmpz_mpoly_term_t must be 16 bytes\");
_Static_assert(offsetof(fmpz_mpoly_term_t, coeff) == 0, \"fmpz_mpoly_term_t.coeff offset\");
_Static_assert(offsetof(fmpz_mpoly_term_t, exp_off) == 8, \"fmpz_mpoly_term_t.exp_off offset\");

/* Upstream FLINT 3 src/fmpz_mpoly.h fmpz_mpoly_struct: sparse coeffs + packed u32 exponents. */
// -- intentional deviation: stores flat u32 exps[length * nvars] in strictly descending lex
// -- order (variable 0 most significant) with explicit nvars field (40 bytes).
typedef struct {
  u64 *coeffs;
  u32 *exps;
  u64 length;
  u64 alloc;
  u64 nvars;
} fmpz_mpoly_t;

_Static_assert(sizeof(fmpz_mpoly_t) == 40, \"fmpz_mpoly_t must be 40 bytes\");
_Static_assert(offsetof(fmpz_mpoly_t, coeffs) == 0, \"fmpz_mpoly_t.coeffs offset\");
_Static_assert(offsetof(fmpz_mpoly_t, exps) == 8, \"fmpz_mpoly_t.exps offset\");
_Static_assert(offsetof(fmpz_mpoly_t, length) == 16, \"fmpz_mpoly_t.length offset\");
_Static_assert(offsetof(fmpz_mpoly_t, alloc) == 24, \"fmpz_mpoly_t.alloc offset\");
_Static_assert(offsetof(fmpz_mpoly_t, nvars) == 32, \"fmpz_mpoly_t.nvars offset\");

/* Upstream FLINT 3 / Calcium src/fmpz_mpoly_q.h fmpz_mpoly_q_struct: exact num/den pair. */
typedef struct {
  fmpz_mpoly_t num;
  fmpz_mpoly_t den;
} fmpz_mpoly_q_t;

_Static_assert(sizeof(fmpz_mpoly_q_t) == 80, \"fmpz_mpoly_q_t must be 80 bytes\");
_Static_assert(offsetof(fmpz_mpoly_q_t, num) == 0, \"fmpz_mpoly_q_t.num offset\");
_Static_assert(offsetof(fmpz_mpoly_q_t, den) == 40, \"fmpz_mpoly_q_t.den offset\");

#endif
"

end

end LeanQbe.T.Examples.Flint.Src
