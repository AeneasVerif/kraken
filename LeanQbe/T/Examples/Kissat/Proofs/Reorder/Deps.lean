/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder_sift
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder_impl
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Local Callee Contracts & Extra-Frame Bridges for `Proofs.Reorder` (`Proofs.Reorder.Deps`)

Defines:
1. Canonical small-footprint local contract `rescaleScoresSpec` for `kissat_rescale_scores`.
2. Parametric extra-frame wrappers (`ReorderExtraFrame`, `reorderEmpFrame`,
   `rescaleScoresSpecWith`, `reorderSiftSpecWith`, `reorderImplSpecWith`, `reorderSpecWith`)
   with `sep_cast` / `ArrContractLemmas` (`0` `FrameCalc`, `0` `Proof.*` / `Src.*`, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-! ## 1. Extra-Frame Type & Canonical Local Contract for `kissat_rescale_scores` -/

/-- Extra heap frame parameterized by `(hp, h)` (instantiated to `emp` in `Proofs.Reorder` and to
the `27`-array `FullMem` hole in `Proof.Reorder.Shim`). -/
public abbrev ReorderExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Empty extra frame for pure canonical `Spec.Reorder` proofs. -/
@[expose] public def reorderEmpFrame : ReorderExtraFrame := fun _ _ => emp

/-- Canonical small-footprint local contract for `kissat_rescale_scores(h)`: mutates only
`h.scinc` and `score[0 ..< cur_vars)` while preserving `score.length`. -/
@[expose] public def rescaleScoresSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat ≤ sc.length ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' → Q () m'

public theorem rescaleScoresSpec_xfree : rescaleScoresSpec.XFree := by xfree

/-! ## 2. Frame-Parameterized Specs (`*With F`) -/

/-- Frame-parameterized contract for `kissat_rescale_scores(h)` over `ReorderMem ⋆ F hp h`. -/
@[expose] public def rescaleScoresSpecWith (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ReorderOk h vs ∧ L vs ∧
      (ReorderMem hp h vs ⋆ F hp h ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = vs.score.length →
        (ReorderMem hp (h.set_scinc scinc') { vs with score := sc' } ⋆
          F hp (h.set_scinc scinc') ⋆ R) m' → Q () m'

/-- Frame-parameterized contract for `kissat_reorder_sift(h, start, n)` over
`ReorderFlatMem ⋆ F hp h`. -/
@[expose] public def reorderSiftSpecWith (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True) : Spec [i64, i64, i64] [] :=
  fun (hp, _start, n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs0 : ArrVals)
      (ws qp qn qs : List (BitVec 32))
      (wl wr sc : List (BitVec 64)) (hpA psA : List (BitVec 32))
      (R : Mem 64 → Prop),
      SiftOk h ws wl qs ∧ WsortBounded ws n.toNat h.cur_vars.toNat ∧
      L (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) ∧
      (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
        ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        WsortBounded ws' n.toNat h.cur_vars.toNat →
        (∀ j, n.toNat ≤ j → ws'[j]? = ws[j]?) →
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws' qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m' →
        Q () m'

/-- Frame-parameterized contract for `kissat_move_to_front(h, v)` over `ReorderFlatMem ⋆ F hp h`. -/
@[expose] public def moveToFrontSpecWith (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs0 : ArrVals)
      (ws qp qn qs : List (BitVec 32))
      (wl wr sc : List (BitVec 64)) (hpA psA : List (BitVec 32))
      (R : Mem 64 → Prop),
      MoveToFrontOk h qp qn qs vs0.values ∧
      L (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) ∧
      (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
        ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m ∧
      ∀ (qp' qn' qs' : List (BitVec 32)) (qf' ql' qcs' qsi' qss' : BitVec 64) (m' : Mem 64),
        let h' := queueHdrSet h qf' ql' qcs' qsi' qss'
        qp'.length = qp.length → qn'.length = qn.length → qs'.length = qs.length →
        (ReorderFlatMem hp h' vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws qp' qn' qs' wl wr sc hpA psA ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Frame-parameterized contract for `kissat_reorder_impl(h)`. -/
@[expose] public def reorderImplSpecWith (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ReorderOk h vs ∧ L vs ∧ (ReorderMem hp h vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ReorderHdrPres h h' → ReorderArrsPres vs vs' →
        (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-- Frame-parameterized contract for `kissat_reorder(h, budget)`. -/
@[expose] public def reorderSpecWith (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True) : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ReorderOk h vs ∧ L vs ∧ (ReorderMem hp h vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ReorderHdrPres h h' → ReorderArrsPres vs vs' →
        (h.cur_level ≠ 0#64 → r = 0#64 ∧ h' = h ∧ vs' = vs) →
        (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-! ## 3. Specialization Bridges at `F = reorderEmpFrame` -/

public theorem rescaleScoresSpecWith_le_emp :
    (rescaleScoresSpecWith reorderEmpFrame).Le rescaleScoresSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, _, hm, hQ⟩
  have hm1 := ArrSet.carve_mem (by decide : [.score] ⊆ reorderArrs) reorderArrs_nodup (by decide)
    hp h vs (by
      dsimp only [ReorderMem, reorderEmpFrame] at hm
      simpa only [sep_emp, emp_sep, sep_assoc] using hm :
        (Eq (h.At hp) ⋆ ArrSet h reorderArrs vs ⋆ R) m)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  refine ⟨h, vs.score, ArrSet h (reorderArrs.filter (· ∉ [.score])) vs ⋆ R, hok.score_len, hm1,
    fun scinc' sc' m' hsc' hm' => ?_⟩
  let h' := h.set_scinc scinc'
  let vs' := vs.set .score sc'
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' [.score] vs' ⋆
      (ArrSet h (reorderArrs.filter (· ∉ [.score])) vs ⋆ R)) m' := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) (rfl : h'.CfgEq h)]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', sep_emp]
    exact hm'
  have hm_out := ArrSet.merge_eq_mem (by decide : [.score] ⊆ reorderArrs) reorderArrs_nodup
    (by decide) hp (rfl : h.CfgEq h')
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .score) (by decide) hn) hm_sub
  exact hQ scinc' sc' m' hsc' (by
    dsimp only [ReorderMem, reorderEmpFrame]
    simpa only [arrset_simp, sep_emp, emp_sep, sep_assoc] using hm_out)

public theorem reorderSiftSpecWith_le_emp :
    (reorderSiftSpecWith reorderEmpFrame).Le reorderSiftSpec := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X
    ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hok, hwb, _, hm, hQ⟩
  dsimp only [ReorderFlatMem, reorderEmpFrame] at hm
  refine ⟨h, ws, wl, qs,
    array (t := i8) h.values vs0.values ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_vec vs0.watch_vec ⋆
    array (t := i32) h.watch_stk vs0.watch_stk ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array64 h.tarjan_reach wr ⋆
    array64 h.score sc ⋆ array (t := i32) h.heap hpA ⋆ array (t := i32) h.pos psA ⋆ R,
    hok, hwb,
    by dsimp only [SiftMem]; exact sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl),
    fun ws' m' hlen hwb' hpres hm' => ?_⟩
  refine hQ ws' m' hlen hwb' hpres ?_
  dsimp only [SiftMem] at hm'
  dsimp only [ReorderFlatMem, reorderEmpFrame]
  exact sep_cast hm' (by simp only [sep_emp, sep_assoc]; ac_rfl)

public theorem moveToFrontSpecWith_le_emp :
    (moveToFrontSpecWith reorderEmpFrame).Le moveToFrontSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X
    ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hok, _, hm, hQ⟩
  dsimp only [ReorderFlatMem, reorderEmpFrame] at hm
  refine ⟨h, qp, qn, qs, vs0.values,
    array (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.arena vs0.arena ⋆
    array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.watch_stk vs0.watch_stk ⋆
    array (t := i32) h.wsort ws ⋆ array64 h.tarjan_mark wl ⋆ array64 h.tarjan_reach wr ⋆
    array64 h.score sc ⋆ array (t := i32) h.heap hpA ⋆ array (t := i32) h.pos psA ⋆ R,
    hok, sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl),
    fun qp' qn' qs' qf' ql' qcs' qsi' qss' m' hqp hqn hqs hm' => ?_⟩
  refine hQ qp' qn' qs' qf' ql' qcs' qsi' qss' m' hqp hqn hqs ?_
  dsimp only [ReorderFlatMem, reorderEmpFrame]
  let h' := queueHdrSet h qf' ql' qcs' qsi' qss'
  have hpt :
      h'.values = h.values ∧ h'.flags = h.flags ∧ h'.arena = h.arena ∧
      h'.watch_vec = h.watch_vec ∧ h'.watch_stk = h.watch_stk ∧ h'.wsort = h.wsort ∧
      h'.q_prev = h.q_prev ∧ h'.q_next = h.q_next ∧ h'.q_stamp = h.q_stamp ∧
      h'.tarjan_mark = h.tarjan_mark ∧ h'.tarjan_reach = h.tarjan_reach ∧
      h'.score = h.score ∧ h'.heap = h.heap ∧ h'.pos = h.pos := by
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change (Eq (h'.At hp) ⋆ array (t := i8) h'.values vs0.values ⋆
    array (t := i32) h'.flags vs0.flags ⋆
    array (t := i32) h'.arena vs0.arena ⋆ array (t := i32) h'.watch_vec vs0.watch_vec ⋆
    array (t := i32) h'.watch_stk vs0.watch_stk ⋆ array (t := i32) h'.wsort ws ⋆
    array (t := i32) h'.q_prev qp' ⋆ array (t := i32) h'.q_next qn' ⋆
    array (t := i32) h'.q_stamp qs' ⋆ array64 h'.tarjan_mark wl ⋆ array64 h'.tarjan_reach wr ⋆
    array64 h'.score sc ⋆ array (t := i32) h'.heap hpA ⋆ array (t := i32) h'.pos psA ⋆
    emp ⋆ R) m'
  rw [hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1,
    hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.1,
    hpt.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.1,
    hpt.2.2.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact sep_cast hm' (by simp only [sep_emp, sep_assoc]; ac_rfl)

public theorem reorderImplSpec_le_emp :
    reorderImplSpec.Le (reorderImplSpecWith reorderEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  refine ⟨h, vs, R, hok, trivial, by dsimp only [reorderEmpFrame]; rw [sep_emp]; exact hm,
    fun r h' vs' m' hhp hap hm' => ?_⟩
  dsimp only [reorderEmpFrame] at hm'
  rw [sep_emp] at hm'
  exact hQ r h' vs' m' hhp hap hm'

public theorem reorderImplSpecWith_emp_le :
    (reorderImplSpecWith reorderEmpFrame).Le reorderImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, _, hm, hQ⟩
  dsimp only [reorderEmpFrame] at hm
  rw [sep_emp] at hm
  refine ⟨h, vs, R, hok, hm, fun r h' vs' m' hhp hap hm' => ?_⟩
  exact hQ r h' vs' m' hhp hap (by dsimp only [reorderEmpFrame]; rw [sep_emp]; exact hm')

public theorem reorderSpec_le_emp :
    reorderSpec.Le (reorderSpecWith reorderEmpFrame) := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  refine ⟨h, vs, R, hok, trivial, by dsimp only [reorderEmpFrame]; rw [sep_emp]; exact hm,
    fun r h' vs' m' hhp hap hne hm' => ?_⟩
  dsimp only [reorderEmpFrame] at hm'
  rw [sep_emp] at hm'
  exact hQ r h' vs' m' hhp hap hne hm'

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
