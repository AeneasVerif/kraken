module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Port of `FrameCalcTest` (v1) 15 goals to v2

Source: `LeanQbeTest/T/FrameCalcTest.lean` (v1, frozen).
Outcomes: 15 PASS, 0 BRIDGE, 0 GAP.
-/

set_option autoImplicit false
set_option framecalc.check true

section

namespace FCV1GoalsTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## Bundles from v1 -/

def MiniFullMem (a b : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64) : Mem 64 → Prop :=
  array64 a xs ⋆ cell64 b v

def MiniFullHdr (hdr a b : BitVec 64) (xs : List (BitVec 64)) (v hval : BitVec 64) :
    Mem 64 → Prop :=
  cell64 (hdr - 2304) hval ⋆ MiniFullMem a b xs v

@[framecalc] theorem miniFullMem_def (a b : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64) :
    MiniFullMem a b xs v = (array64 a xs ⋆ cell64 b v) := rfl

@[framecalc] theorem miniFullHdr_def (hdr a b : BitVec 64) (xs : List (BitVec 64))
    (v hval : BitVec 64) :
    MiniFullHdr hdr a b xs v hval = (cell64 (hdr - 2304) hval ⋆ MiniFullMem a b xs v) := rfl

end FCV1GoalsTest

end

namespace FCV1GoalsTest

local syntax (name := repackSessionTestTac) "repack_session_test " term " using " ident : tactic

open Lean Meta Elab Tactic in
/-- Session-API helper for `test_eager_repack_bundle`: frames `tgt ⋆ ?F` from `hm`, then repacks. -/
@[local tactic repackSessionTestTac] meta def elabRepackSessionTest : Tactic := fun stx =>
  withMainContext do
    let `(tactic| repack_session_test $tgtStx using $hmId) := stx | throwUnsupportedSyntax
    let g ← getMainGoal
    let tgtFn ← Term.elabTerm tgtStx none
    let hm ← Term.elabTerm hmId none
    let residual ← FC.runSession g {} do
      let m ← FC.withCtx do
        let ty ← instantiateMVars (← g.getType)
        unless ty.isApp do throwError "repack_session_test: expected `P m` goal"
        pure ty.appArg!
      let RTy ← FC.withCtx do mkArrow (← inferType m) (mkSort .zero)
      let F ← FC.newUnknown RTy `F
      let subTy ← FC.withCtx do
        let sep ← mkAppM ``Std.ExtHashMap.sep #[tgtFn, F]
        pure (mkApp sep m)
      let sub ← FC.newUnknown subTy `h_sub (kind := .syntheticOpaque)
      let steps ← FC.frameTaskGoal sub.mvarId! (some hm)
      FC.repackIn steps sub
    replaceMainGoal residual

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Atom-opaque AC & Predicate Equality (`H = P`) -/

fc_budget 550 in
theorem test_pred_eq_ac (a b c : BitVec 64) (v1 v2 v3 : BitVec 64) :
    (cell64 a v1 ⋆ cell64 b v2 ⋆ cell64 c v3) = (cell64 c v3 ⋆ (cell64 a v1 ⋆ cell64 b v2)) := by
  framecalc

fc_budget 300 in
theorem test_cancel_sym_mode (a b : BitVec 64) (v1 v2 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a v1 ⋆ (cell64 b v2 ⋆ R)) m) :
    ∃ F, (cell64 b v2 ⋆ F) m := by
  sym => framecalc

/-! ## 2. C0 / Kissat Address Arithmetic & Record-Update Aliases -/

fc_budget 4000 in
theorem test_opscore0_narrow_addr (a : BitVec 64) (out rw j : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlt : (out + rw + j).toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (a + (out + rw + j).setWidth 64 * 4) xs[(out + rw + j).toNat] ⋆ F) m := by
  framecalc

fc_budget 1850 in
theorem test_lcnf_shift_addr (p : BitVec 64) (i : BitVec 64) (xs : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlt : i.toNat < xs.length)
    (hm : (array64 (p + 33608#64) xs ⋆ R) m) :
    ∃ v F, (cell64 (p + 33608 + (i <<< 3)) v ⋆ F) m := by
  framecalc

fc_budget 350 in
theorem test_kissat_neg_offset_and_alias (hdr s_m sCur_m : BitVec 64) (v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (halias : sCur_m = s_m)
    (hm : (cell64 (hdr - 2304) v ⋆ cell64 s_m v ⋆ R) m) :
    ∃ F, (cell64 (hdr - 2304#64) v ⋆ cell64 sCur_m v ⋆ F) m := by
  framecalc

/-! ## 3. Transitive Nested `@[framecalc]` Bundle Unfolding -/

fc_budget 2500 in
theorem test_transitive_nested_bundle (hdr a b : BitVec 64) (xs : List (BitVec 64))
    (v hval : BitVec 64) (i : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i < xs.length)
    (hm : (MiniFullHdr hdr a b xs v hval ⋆ R) m) :
    ∃ w F, (cell64 (a + BitVec.ofNat 64 (8 * i)) w ⋆ F) m := by
  framecalc

fc_budget 200 in
theorem test_bundle_pass3_refold (a b : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 b v ⋆ R ⋆ array64 a xs) m) :
    ∃ F, (MiniFullMem a b xs v ⋆ F) m := by
  framecalc

/-! ## 4. Bedrock2-Style Coupled Lengths, Deferred-Root CPS & Aliased Multi-Hyp `m =*> P` -/

fc_budget 400 in
theorem test_silly1_bytes_carve (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 64)
    (hm : (bytes a bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 14) sub ⋆ F) m ∧ sub.length = 4 := by
  framecalc

fc_budget 750 in
theorem test_bsearch_scaled_array_slice (left : BitVec 64) (xs : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 10 ≤ xs.length)
    (hm : (array64 left xs ⋆ R) m) :
    ∃ (sub : List (BitVec 64)) (F : Mem 64 → Prop),
      (array64 (left + 16) sub ⋆ F) m ∧ 8 * sub.length = 32 := by
  framecalc

fc_budget 400 in
theorem test_region_cps_carve (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a 64 ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 16) sub ⋆ F) m ∧ sub.length = 32 := by
  framecalc

fc_budget 150 in
theorem test_uint128_aliased_multi_hyp (x : BitVec 64) (xs : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 x xs ⋆ R) m) :
    (m =*> array64 x xs) ∧ (m =*> array64 x xs) ∧ (m =*> array64 x xs) := by
  framecalc

fc_budget 28000 in
theorem test_multi_hyp_consume (a b : BitVec 64) (va vb : BitVec 64) (m : Mem 64)
    (ha : m =*> cell64 a va) (hb : m =*> cell64 b vb) :
    (m =*> cell64 b vb) ∧ (m =*> cell64 a va) := by
  framecalc

/-! ## 5. Eager Trace-Based Repacking (Session API) -/

fc_budget 200 in
theorem test_eager_repack_bundle (hdr a b : BitVec 64) (xs : List (BitVec 64))
    (v hval : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (MiniFullHdr hdr a b xs v hval ⋆ R) m) :
    (MiniFullHdr hdr a b xs v hval ⋆ R) m := by
  repack_session_test (MiniFullMem a b xs v) using hm

/-! ## 6. Negative & Invariant Tests -/

fc_budget 200 in
theorem test_neg_no_cross_hyp_merge (a b va vb : BitVec 64) (m : Mem 64)
    (ha : m =*> cell64 a va) (hb : m =*> cell64 b vb) :
    True := by
  have _ : ¬ False := fun h => h
  have hcheck : True := by
    let _ := ha
    let _ := hb
    fail_if_success
      (have : ∃ F, (cell64 a va ⋆ cell64 b vb ⋆ F) m := by framecalc; exact this)
    trivial
  exact hcheck

fc_budget 700 in
theorem test_residual_length_bound (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 4) sub ⋆ F) m ∧ sub.length = 8 := by
  framecalc

/-! ## Axiom Audit -/

#eval Lean.collectAxioms ``test_pred_eq_ac
#eval Lean.collectAxioms ``test_cancel_sym_mode
#eval Lean.collectAxioms ``test_opscore0_narrow_addr
#eval Lean.collectAxioms ``test_lcnf_shift_addr
#eval Lean.collectAxioms ``test_kissat_neg_offset_and_alias
#eval Lean.collectAxioms ``test_transitive_nested_bundle
#eval Lean.collectAxioms ``test_bundle_pass3_refold
#eval Lean.collectAxioms ``test_silly1_bytes_carve
#eval Lean.collectAxioms ``test_bsearch_scaled_array_slice
#eval Lean.collectAxioms ``test_region_cps_carve
#eval Lean.collectAxioms ``test_uint128_aliased_multi_hyp
#eval Lean.collectAxioms ``test_multi_hyp_consume
#eval Lean.collectAxioms ``test_eager_repack_bundle
#eval Lean.collectAxioms ``test_neg_no_cross_hyp_merge
#eval Lean.collectAxioms ``test_residual_length_bound

end FCV1GoalsTest
