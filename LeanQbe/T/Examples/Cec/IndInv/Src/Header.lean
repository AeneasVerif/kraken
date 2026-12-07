/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header
import LeanQbe.T.Frontend.C0.Elab

/-!
# AIGER 1.9 Inductive-Invariant Checker C0 Header (`Cec/IndInv/Src/Header.lean`)

Defines `IndInvCtx` (`40` bytes, `_Static_assert`ed), `ii_u32_u32`, and protocol constants via
`c0_header! "cec_indinv_internal.h"`.

Strictly data-pure (`0` proof/spec/lemma/ISA/Kissat/Kitten dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 1. Protocol & Layout Constants -/

def indInvAccept : BitVec 64 := 20#64
def indInvReject : BitVec 64 := 0#64
def indInvCtxBytes : Nat := 40

/-! ## 2. Shared C0 Internal Header (`c0_header! "cec_indinv_internal.h"`) -/

c0_header! "cec_indinv_internal.h" "
#define INDINV_ACCEPT       20ULL
#define INDINV_REJECT       0ULL
#define INDINV_CTX_BYTES    40ULL
#define INDINV_MAGIC        0x31564E49u
#define INDINV_VERSION      1u
#define INDINV_MAX_NODES    0x04000000ULL
#define INDINV_MAX_OUT      1048576ULL
#define INDINV_CEC2_MAGIC   0x32434543u
#define INDINV_CEC2_VERSION 2u

typedef C0_RET2(u32, u32) ii_u32_u32;

typedef struct {
  u64 gate0;
  u64 out0;
  u32 prop;
  u32 n_clauses;
  u32 n_lits;
  u32 n_pi;
  u32 n_gates;
  u32 n_out;
} IndInvCtx;

_Static_assert(sizeof(IndInvCtx) == 40, \"IndInvCtx must be 40 bytes\");
_Static_assert(offsetof(IndInvCtx, gate0) == 0, \"IndInvCtx.gate0 offset\");
_Static_assert(offsetof(IndInvCtx, out0) == 8, \"IndInvCtx.out0 offset\");
_Static_assert(offsetof(IndInvCtx, prop) == 16, \"IndInvCtx.prop offset\");
_Static_assert(offsetof(IndInvCtx, n_clauses) == 20, \"IndInvCtx.n_clauses offset\");
_Static_assert(offsetof(IndInvCtx, n_lits) == 24, \"IndInvCtx.n_lits offset\");
_Static_assert(offsetof(IndInvCtx, n_pi) == 28, \"IndInvCtx.n_pi offset\");
_Static_assert(offsetof(IndInvCtx, n_gates) == 32, \"IndInvCtx.n_gates offset\");
_Static_assert(offsetof(IndInvCtx, n_out) == 36, \"IndInvCtx.n_out offset\");
"

end

end LeanQbe.T.Examples.Cec.IndInv.Src
