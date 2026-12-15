/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Spec.Analyze
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Smoke Tests for `Spec.ArrSet` and `Proofs.Lib.ArrSetAuto`

Exercises:
1. `ArrayFieldTag.all` (`41`), `coreArrays` (`17`), `scratchArrays` (`24`), and `ArrVals.set`/`ext`.
2. `ArrSet.nil`, `ArrSet.cons`, `ArrSet.append`, `ArrSet.extract`/`insert`, `ArrSet.congr_hdr`,
   `ArrSet.congr_vals`, and `ArrSet.set_of_not_mem`.
3. `25`-array `ArrSet.carve` / `ArrSet.merge` roundtrip.
4. `framecalc` normalization on `ArrSet` atoms (`i8`, `i32`, `array64`).
5. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbeTest.T.KissatArrSetTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec

section

/-- Canonical 25-array subset used to exercise wide-footprint `ArrSet.carve` roundtrips. -/
private def sub25 : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .min_clr, .frame_trail, .frame_dec, .watch_vec, .repr, .min_stk, .arena, .watch_stk,
   .phases, .phases_target, .phases_best, .heap, .pos, .score, .q_prev, .q_stamp]

private theorem sub25_len : sub25.length = 25 := by decide

private theorem sub25_nodup : sub25.Nodup := by decide

private theorem sub25_subset_all : sub25 ⊆ ArrayFieldTag.all := by decide

private def rem16 : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ sub25)

private theorem rem16_len : rem16.length = 16 := by decide

theorem smoke_arrSet_counts :
    ArrayFieldTag.all.length = 41 ∧
      ArrayFieldTag.coreArrays.length = 17 ∧
      ArrayFieldTag.scratchArrays.length = 24 ∧
      sub25.length = 25 ∧
      rem16.length = 16 :=
  ⟨ArrayFieldTag.all_length, ArrayFieldTag.coreArrays_length,
   ArrayFieldTag.scratchArrays_length, sub25_len, rem16_len⟩

theorem smoke_arrSet_nil_cons_append (h : FullHdr) (vs : ArrVals) :
    ArrSet h [] vs = emp ∧
      ArrSet h [.values, .score] vs =
        (array (t := i8) h.values vs.values ⋆ array64 h.score vs.score ⋆ emp) ∧
      ArrSet h ArrayFieldTag.all vs =
        (ArrSet h ArrayFieldTag.coreArrays vs ⋆ ArrSet h ArrayFieldTag.scratchArrays vs) := by
  refine ⟨ArrSet.nil h vs, ?_, ArrSet.all_eq_core_sep_scratch h vs⟩
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, ← sep_assoc]

theorem smoke_arrSet_congr_hdr (h : FullHdr) (vs : ArrVals) (v₁ v₂ : BitVec 64) :
    let h' := (h.set_arena_len v₁).set_heap_len v₂
    ArrSet h sub25 vs = ArrSet h' sub25 vs := by
  intro h'
  have hcfg : h.CfgEq h' := rfl
  exact ArrSet.congr_hdr hcfg

theorem smoke_arrSet_extract_insert (h : FullHdr) (vs : ArrVals)
    (hp' : List (BitVec 32)) :
    let vs' := vs.set .heap hp'
    ArrSet h sub25 vs' =
      (array (t := i32) h.heap hp' ⋆ ArrSet h (sub25.erase .heap) vs) := by
  intro vs'
  have hmem : ArrayFieldTag.heap ∈ sub25 := by decide
  have hnin : ArrayFieldTag.heap ∉ sub25.erase .heap := by decide
  rw [ArrSet.extract hmem, ArrSet.set_of_not_mem hnin hp']
  dsimp only [vs', arrAtom, ArrVals.set]

theorem smoke_arrSet_insert_back (h : FullHdr) (vs : ArrVals) :
    (arrAtom h .heap vs ⋆ ArrSet h (sub25.erase .heap) vs) = ArrSet h sub25 vs :=
  ArrSet.insert (by decide : ArrayFieldTag.heap ∈ sub25)

theorem smoke_arrSet_carve_25_roundtrip (h : FullHdr) (vs : ArrVals)
    (v₁ v₂ : BitVec 64) (hp' : List (BitVec 32)) (sc' : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) :
    let h' := (h.set_arena_len v₁).set_tier1 v₂
    let vs' := (vs.set .heap hp').set .score sc'
    (ArrSet h' ArrayFieldTag.all vs' ⋆ R) m →
      (ArrSet h' sub25 vs' ⋆ ArrSet h rem16 vs ⋆ R) m := by
  intro h' vs' hm'
  have hcfg : h.CfgEq h' := rfl
  have hheap : ArrayFieldTag.heap ∉ rem16 := by decide
  have hscore : ArrayFieldTag.score ∉ rem16 := by decide
  have hrem_vals : ArrSet h' rem16 vs' = ArrSet h rem16 vs := by
    rw [ArrSet.set_of_not_mem hscore sc', ArrSet.set_of_not_mem hheap hp',
      ← ArrSet.congr_hdr hcfg]
  rw [ArrSet.carve sub25 sub25_subset_all ArrayFieldTag.all_nodup sub25_nodup] at hm'
  change ((ArrSet h' sub25 vs' ⋆ ArrSet h' rem16 vs') ⋆ R) m at hm'
  rwa [hrem_vals] at hm'

theorem smoke_arrSet_carve_merge_roundtrip (h : FullHdr) (vs : ArrVals) :
    (ArrSet h sub25 vs ⋆ ArrSet h (ArrayFieldTag.all.filter (· ∉ sub25)) vs) =
      ArrSet h ArrayFieldTag.all vs :=
  ArrSet.merge sub25 sub25_subset_all ArrayFieldTag.all_nodup sub25_nodup

end

/-! ## Single-line `#print axioms` (`<= std3`) -/


section AutomationTests

set_option framecalc.check true

open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Lib

fc_unfold AnalyzeReasonsMem
fc_unfold RestoreBumpMem

theorem test_fc_unfold_analyzeReasonsMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (mrk : List (BitVec 8))
    (lvl rsns tmp ar ws1 : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (AnalyzeReasonsMem hp h ext mrk lvl rsns tmp ar ws1 ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m := by
  open scoped LeanQbeTest.T.KissatArrSetTest in
  framecalc

theorem test_fc_unfold_restoreBumpMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (RestoreBumpMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h restoreBumpArrays vs ⋆ R) m := by
  open scoped LeanQbeTest.T.KissatArrSetTest in
  framecalc

theorem test_lazy_arrSetCarveProc_subset_congr (h : FullHdr) (vs : ArrVals)
    (v₁ v₂ : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) :
    let h' := (h.set_arena_len v₁).set_tier1 v₂
    let vs' := (vs.set .values (vs.values)).set .walk_vals vs.walk_vals
    (ArrSet h' ArrayFieldTag.all ((vs.set .walk_best vs.walk_best)) ⋆ R) m →
      ∃ F : Mem 64 → Prop, (ArrSet h sub25 vs' ⋆ F) m := by
  intro h' vs' hm'
  framecalc

theorem test_lazy_arrSetCarveProc_cfgEq_vals (h h' : FullHdr) (vs : ArrVals)
    (hc : h.CfgEq h') (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    let vs' : ArrVals :=
      { vs with phases := vs.phases, phases_target := vs.phases_target,
                heap := vs.heap, score := vs.score }
    (ArrSet h' sub25 vs' ⋆ ArrSet h rem16 vs ⋆ R) m := by
  intro vs'
  framecalc

theorem test_lazy_arrSetCarveProc_single_arrays (h h' : FullHdr) (vs : ArrVals)
    (hc : h.CfgEq h') (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (array (t := i32) h'.heap vs.heap ⋆ array64 h'.score vs.score ⋆ F) m := by
  framecalc

theorem test_fcarve_by_and_sym (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    (ArrSet h [.heap, .score] vs ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ [.heap, .score])) vs ⋆ R) m := by
  fcarve [.heap, .score] at hm
  framecalc

theorem test_fcarve_sym_for (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    (ArrSet h sub25 vs ⋆ ArrSet h rem16 vs ⋆ R) m := by
  sym =>
    fcarve for sub25 at hm
    framecalc

theorem test_arrSet_scoped_unfold (h : FullHdr) (vs : ArrVals) (m : Mem 64)
    (hm : ArrSet h [.values, .score] vs m) :
    (array (t := ArrayFieldTag.values.elemTy) (ArrayFieldTag.ptr h .values) (vs .values) ⋆
      array (t := ArrayFieldTag.score.elemTy) (ArrayFieldTag.ptr h .score) (vs .score)) m := by
  open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto in
  framecalc


opaque ExtraArrF : BitVec 64 → FullHdr → Mem 64 → Prop

def RestoreBumpWrapMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  RestoreBumpMem hp h ext vs

def RestoreBumpPreserveSpec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop),
    (RestoreBumpWrapMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
    ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' →
      (∀ t ∈ ArrayFieldTag.all.filter (· ∉ restoreBumpArrays), vs' t = vs t) →
      (RestoreBumpWrapMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

theorem test_fcall_v2_restoreBumpMem_preserve_merge (Γ : Env) (X : XPost)
    (hCall : Γ.Has "restore_bump" RestoreBumpPreserveSpec)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h ArrayFieldTag.all vs ⋆ ExtraArrF hp h ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ (h' : FullHdr) (vs' : ArrVals),
        h.CfgEq h' ∧
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h' ArrayFieldTag.all vs' ⋆ ExtraArrF hp h' ⋆ R) m') X
      (Expr.call (as := [i64]) (bs := []) "restore_bump"
        (Arg.var hp, ()) fun _ => Expr.ret (rs := []) ()) m := by
  open scoped LeanQbeTest.T.KissatArrSetTest in
  sym =>
    fcall!
    fsteps
    framecalc

def TwoArrMutMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h [.mark, .level] vs

def TwoArrMutSpec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
    (TwoArrMutMem hp h vs ⋆ R) m ∧
    ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' →
      (TwoArrMutMem hp h' vs' ⋆ R) m' → Q () m'

-- Unconstrained post-call `vs'` triggers `ArrVals.mk` merge + `let` extraction
-- + E-graph internalisation, threading both updated `.mark` and untouched `.heap`.
theorem test_fcall_v2_arrSet_merge_unconstrained_vs (Γ : Env) (X : XPost)
    (hCall : Γ.Has "mut_two" TwoArrMutSpec)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ (h' : FullHdr) (vs' vsM : ArrVals),
        h.CfgEq h' ∧ vsM .mark = vs' .mark ∧ vsM .heap = vs .heap ∧
        (Eq (h'.At hp) ⋆ ArrSet h' ArrayFieldTag.all vsM ⋆ R) m') X
      (Expr.call (as := [i64]) (bs := []) "mut_two"
        (Arg.var hp, ()) fun _ => Expr.ret (rs := []) ()) m := by
  sym =>
  fcall!
  fsteps
  framecalc

theorem test_arrVals_coe_eq_get_dsimp_simp_grind (vs : ArrVals)
    (r t : List (BitVec 32))
    (rVal : List (Val ArrayFieldTag.repr.elemTy))
    (tVal : List (Val ArrayFieldTag.tarjan_reach.elemTy))
    (f : (a : ArrayFieldTag) → List (Val a.elemTy))
    (a b : ArrayFieldTag) (hne : b ≠ a) (xs : List (Val a.elemTy)) :
    (vs .heap = vs.get .heap) ∧
    ((vs.set a xs) a = xs) ∧
    ((vs.set a xs) b = vs.get b) ∧
    (((vs.set .repr rVal).set .tarjan_reach tVal).get .repr = rVal) ∧
    (((vs.set .repr r).set .tarjan_reach t) .heap = vs .heap) ∧
    ((ArrVals.ofFn f).get .heap = f .heap) ∧
    ((ArrVals.ofFn f) .repr = f .repr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ArrVals.coe_eq_get]
  · simp
  · simp [hne]
  · simp (discharger := decide)
  · grind
  · simp
  · simp

theorem test_fcall_v2_repackPostHeap_hides_extracted_let (Γ : Env) (X : XPost)
    (hCall : Γ.Has "mut_two" TwoArrMutSpec)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h ArrayFieldTag.all vs ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ (h' : FullHdr) (vs' vsM : ArrVals),
        h.CfgEq h' ∧ vsM .mark = vs' .mark ∧ vsM .heap = vs .heap ∧
        (Eq (h'.At hp) ⋆ ArrSet h' ArrayFieldTag.all vsM ⋆ R) m') X
      (Expr.call (as := [i64]) (bs := []) "mut_two"
        (Arg.var hp, ()) fun _ => Expr.ret (rs := []) ()) m := by
  fcall!
  rename_i h' vs' m' hcfg
  sym =>
    fsteps
    framecalc


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``smoke_arrSet_counts, ``smoke_arrSet_nil_cons_append, ``smoke_arrSet_congr_hdr,
  ``smoke_arrSet_extract_insert, ``smoke_arrSet_insert_back, ``smoke_arrSet_carve_25_roundtrip,
  ``smoke_arrSet_carve_merge_roundtrip, ``test_fc_unfold_analyzeReasonsMem,
  ``test_fc_unfold_restoreBumpMem, ``test_lazy_arrSetCarveProc_subset_congr,
  ``test_lazy_arrSetCarveProc_cfgEq_vals, ``test_lazy_arrSetCarveProc_single_arrays,
  ``test_fcarve_by_and_sym, ``test_fcarve_sym_for, ``test_arrSet_scoped_unfold,
  ``test_fcall_v2_restoreBumpMem_preserve_merge, ``test_fcall_v2_arrSet_merge_unconstrained_vs,
  ``test_arrVals_coe_eq_get_dsimp_simp_grind,
  ``test_fcall_v2_repackPostHeap_hides_extracted_let]
end AutomationTests

end LeanQbeTest.T.KissatArrSetTest
