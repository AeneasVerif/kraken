/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab

/-!
# FLINT Core Types & `nmod_t` Header (`Flint/Src/Header.lean`)

Mirrors upstream FLINT 3 `src/flint.h` and `src/nmod_types.h`:
* `ulong` (`u64`), `slong` (`i64`)
* `nmod_t { ulong n; ulong ninv; ulong norm; }` (`24` bytes on LP64, verified by `_Static_assert`)
* `FLINT_NMOD_OP_*` command tags for the `flint_nmod_exec` 6-arg `NativeProc` / `FastInterp` driver.

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "flint_types.h" "
#ifndef LEANQBE_FLINT_TYPES_H
#define LEANQBE_FLINT_TYPES_H

typedef u64 ulong;
typedef i64 slong;
typedef C0_RET2(ulong, ulong) flint_u64_u64;

/* Upstream FLINT 3 src/nmod_types.h: exact 24-byte LP64 layout. */
typedef struct {
  ulong n;
  ulong ninv;
  ulong norm;
} nmod_t;

_Static_assert(sizeof(nmod_t) == 24, \"nmod_t must be 24 bytes\");
_Static_assert(offsetof(nmod_t, n) == 0, \"nmod_t.n offset\");
_Static_assert(offsetof(nmod_t, ninv) == 8, \"nmod_t.ninv offset\");
_Static_assert(offsetof(nmod_t, norm) == 16, \"nmod_t.norm offset\");

#define FLINT_NMOD_OP_POW          0ULL
#define FLINT_NMOD_OP_GCDINV       1ULL
#define FLINT_NMOD_OP_VEC_DOT      2ULL
#define FLINT_NMOD_OP_VEC_ADD      3ULL
#define FLINT_NMOD_OP_VEC_SHOUP    4ULL

#endif
"

end

end LeanQbe.T.Examples.Flint.Src
