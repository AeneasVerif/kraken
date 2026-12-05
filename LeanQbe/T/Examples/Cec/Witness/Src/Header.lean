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
import LeanQbe.T.Frontend.C0.Elab

/-!
# HWMCC Safety-Witness Checker C0 Header (`Cec/Witness/Src/Header.lean`)

Defines `WitDesc` (`48` bytes, `_Static_assert`ed) and `WcCtx` (`168` bytes, `_Static_assert`ed)
via `c0_header! "cec_witness_internal.h"` plus protocol constants.

Strictly data-pure (`0` proof/spec/lemma/ISA/Kissat/Kitten dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 1. Protocol & Layout Constants -/

def wcAigerMaxM : Nat := 0x03FFFFFE
def wcSat : BitVec 64 := 10#64
def wcReject : BitVec 64 := 0#64
def wcDescBytes : Nat := 48
def wcCtxBytes : Nat := 168

/-! ## 2. Shared C0 Internal Header (`c0_header! "cec_witness_internal.h"`) -/

c0_header! "cec_witness_internal.h" "
#define WC_AIGER_MAX_M 0x03FFFFFEu
#define WC_SAT         10ULL
#define WC_REJECT      0ULL
#define WC_DESC_BYTES  48ULL
#define WC_CTX_BYTES   168ULL

typedef struct {
  u64 aig_ptr;
  u64 aig_len;
  u64 wit_ptr;
  u64 wit_len;
  u64 work_ptr;
  u64 work_cap;
} WitDesc;

_Static_assert(sizeof(WitDesc) == 48, \"WitDesc must be 48 bytes\");
_Static_assert(offsetof(WitDesc, aig_ptr) == 0, \"WitDesc.aig_ptr offset\");
_Static_assert(offsetof(WitDesc, aig_len) == 8, \"WitDesc.aig_len offset\");
_Static_assert(offsetof(WitDesc, wit_ptr) == 16, \"WitDesc.wit_ptr offset\");
_Static_assert(offsetof(WitDesc, wit_len) == 24, \"WitDesc.wit_len offset\");
_Static_assert(offsetof(WitDesc, work_ptr) == 32, \"WitDesc.work_ptr offset\");
_Static_assert(offsetof(WitDesc, work_cap) == 40, \"WitDesc.work_cap offset\");

typedef struct {
  u64 aig_ptr;
  u64 aig_len;
  u64 aig_pos;
  u64 wit_ptr;
  u64 wit_len;
  u64 wit_pos;
  u64 work_ptr;
  u64 work_cap;
  u64 lnxt;
  u64 lrst;
  u64 bad;
  u64 cons;
  u64 ands;
  u64 val;
  u64 state;
  u32 M;
  u32 I;
  u32 L;
  u32 O;
  u32 A;
  u32 B;
  u32 C;
  u32 J;
  u32 F;
  u32 n_bad;
  u32 prop;
  u32 _pad;
} WcCtx;

_Static_assert(sizeof(WcCtx) == 168, \"WcCtx must be 168 bytes\");
_Static_assert(offsetof(WcCtx, aig_ptr) == 0, \"WcCtx.aig_ptr offset\");
_Static_assert(offsetof(WcCtx, aig_len) == 8, \"WcCtx.aig_len offset\");
_Static_assert(offsetof(WcCtx, aig_pos) == 16, \"WcCtx.aig_pos offset\");
_Static_assert(offsetof(WcCtx, wit_ptr) == 24, \"WcCtx.wit_ptr offset\");
_Static_assert(offsetof(WcCtx, wit_len) == 32, \"WcCtx.wit_len offset\");
_Static_assert(offsetof(WcCtx, wit_pos) == 40, \"WcCtx.wit_pos offset\");
_Static_assert(offsetof(WcCtx, work_ptr) == 48, \"WcCtx.work_ptr offset\");
_Static_assert(offsetof(WcCtx, work_cap) == 56, \"WcCtx.work_cap offset\");
_Static_assert(offsetof(WcCtx, lnxt) == 64, \"WcCtx.lnxt offset\");
_Static_assert(offsetof(WcCtx, lrst) == 72, \"WcCtx.lrst offset\");
_Static_assert(offsetof(WcCtx, bad) == 80, \"WcCtx.bad offset\");
_Static_assert(offsetof(WcCtx, cons) == 88, \"WcCtx.cons offset\");
_Static_assert(offsetof(WcCtx, ands) == 96, \"WcCtx.ands offset\");
_Static_assert(offsetof(WcCtx, val) == 104, \"WcCtx.val offset\");
_Static_assert(offsetof(WcCtx, state) == 112, \"WcCtx.state offset\");
_Static_assert(offsetof(WcCtx, M) == 120, \"WcCtx.M offset\");
_Static_assert(offsetof(WcCtx, I) == 124, \"WcCtx.I offset\");
_Static_assert(offsetof(WcCtx, L) == 128, \"WcCtx.L offset\");
_Static_assert(offsetof(WcCtx, O) == 132, \"WcCtx.O offset\");
_Static_assert(offsetof(WcCtx, A) == 136, \"WcCtx.A offset\");
_Static_assert(offsetof(WcCtx, B) == 140, \"WcCtx.B offset\");
_Static_assert(offsetof(WcCtx, C) == 144, \"WcCtx.C offset\");
_Static_assert(offsetof(WcCtx, J) == 148, \"WcCtx.J offset\");
_Static_assert(offsetof(WcCtx, F) == 152, \"WcCtx.F offset\");
_Static_assert(offsetof(WcCtx, n_bad) == 156, \"WcCtx.n_bad offset\");
_Static_assert(offsetof(WcCtx, prop) == 160, \"WcCtx.prop offset\");
_Static_assert(offsetof(WcCtx, _pad) == 164, \"WcCtx._pad offset\");
"

end

end LeanQbe.T.Examples.Cec.Witness.Src
