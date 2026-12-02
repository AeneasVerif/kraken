/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Smoke Tests for `Spec.ArrSet` and `Proof.Spec.LegacyBridgeArrSet`

Exercises:
1. `ArrayFieldTag.all` (`41`), `coreArrays` (`17`), `scratchArrays` (`24`), `ArrVals.set`/`ext`,
   and `ArrayField` ↔ `ArrayFieldTag` bijection.
2. `ArrSet.nil`, `ArrSet.cons`, `ArrSet.append`, `ArrSet.extract`/`insert`, `ArrSet.congr_hdr`,
   `ArrSet.congr_vals`, and `ArrSet.set_of_not_mem`.
3. `25`-array `ArrSet.carve` / `ArrSet.merge` roundtrip + `fullArrs_eq_arrSet` /
   `fullMem_carve_arrSet` / `hole_eq_arrSet` roundtrip.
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
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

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

private def sub25Fields : List ArrayField :=
  sub25.map ArrayFieldTag.toField

private theorem sub25Fields_nodup : sub25Fields.Nodup := by decide

theorem smoke_bijection_counts :
    ArrayFieldTag.all.length = 41 ∧
      ArrayFieldTag.coreArrays.length = 17 ∧
      ArrayFieldTag.scratchArrays.length = 24 ∧
      sub25.length = 25 ∧
      rem16.length = 16 ∧
      (∀ a : ArrayField, a.toTag.toField = a) ∧
      (∀ t : ArrayFieldTag, t.toField.toTag = t) :=
  ⟨ArrayFieldTag.all_length, ArrayFieldTag.coreArrays_length,
   ArrayFieldTag.scratchArrays_length, sub25_len, rem16_len,
   toField_toTag, toTag_toField⟩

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
  simp only [vs', arrAtom, ArrVals.set]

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

theorem smoke_fullArrs_carve_25_roundtrip (c : FullCfg) (s : FullState)
    (hp' : List (BitVec 32)) (sc' : List (BitVec 64)) :
    let s' := ArrayField.score.set (ArrayField.heap.set s hp') sc'
    let h := toFullHdr c s
    let vs := toArrVals s
    let vs' := (vs.set .heap hp').set .score sc'
    FullArrs c s = (ArrSet h sub25 vs ⋆ ArrSet h rem16 vs ⋆ c.pad) ∧
      FullArrs c s' = (ArrSet h sub25 vs' ⋆ ArrSet h rem16 vs ⋆ c.pad) ∧
      hole c s sub25Fields = (ArrSet h rem16 vs ⋆ c.pad) ∧
      FullMem c s' = (Eq (h.At c.hdr) ⋆ ArrSet h sub25 vs' ⋆ ArrSet h rem16 vs ⋆ c.pad) := by
  intro s' h vs vs'
  have hto_s' : toArrVals s' = vs' := rfl
  have hhdr_s' : toFullHdr c s' = h := rfl
  have hheap : ArrayFieldTag.heap ∉ rem16 := by decide
  have hscore : ArrayFieldTag.score ∉ rem16 := by decide
  have hrem_eq : ArrSet h rem16 vs' = ArrSet h rem16 vs := by
    rw [ArrSet.set_of_not_mem hscore sc', ArrSet.set_of_not_mem hheap hp']
  have hc0 : FullArrs c s = (ArrSet h sub25 vs ⋆ ArrSet h rem16 vs ⋆ c.pad) :=
    fullArrs_carve_arrSet c s sub25 sub25_nodup
  have hc1 : FullArrs c s' = (ArrSet h sub25 vs' ⋆ ArrSet h rem16 vs ⋆ c.pad) := by
    rw [fullArrs_carve_arrSet c s' sub25 sub25_nodup, hhdr_s', hto_s']
    change (ArrSet h sub25 vs' ⋆ ArrSet h rem16 vs' ⋆ c.pad) = _
    rw [hrem_eq]
  have hhole : hole c s sub25Fields = (ArrSet h rem16 vs ⋆ c.pad) := by
    rw [hole_eq_arrSet]
    have hmap : sub25Fields.map ArrayField.toTag = sub25 := by decide
    rw [hmap]
    rfl
  have hmem : FullMem c s' =
      (Eq (h.At c.hdr) ⋆ ArrSet h sub25 vs' ⋆ ArrSet h rem16 vs ⋆ c.pad) := by
    rw [fullMem_eq_hdr, hhdr_s', hc1, ← sep_assoc, ← sep_assoc]
  exact ⟨hc0, hc1, hhole, hmem⟩

theorem smoke_framecalc_arrSet_carve (c : FullCfg) (s : FullState)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (FullMem c s ⋆ R) m) :
    (array (t := i32) (toFullHdr c s).heap s.scratch.heap ⋆
      array64 (toFullHdr c s).score s.scratch.score ⋆
      Eq ((toFullHdr c s).At c.hdr) ⋆
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ [.heap, .score])) (toArrVals s) ⋆
      c.pad ⋆ R) m := by
  rw [fullMem_carve_arrSet c s [.heap, .score] (by decide)] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil] at hm
  dsimp only [arrAtom, toArrVals] at hm
  framecalc

end

/-! ## Single-line `#print axioms` (`<= std3`) -/

#print axioms smoke_bijection_counts
#print axioms smoke_arrSet_nil_cons_append
#print axioms smoke_arrSet_congr_hdr
#print axioms smoke_arrSet_extract_insert
#print axioms smoke_arrSet_insert_back
#print axioms smoke_arrSet_carve_25_roundtrip
#print axioms smoke_arrSet_carve_merge_roundtrip
#print axioms smoke_fullArrs_carve_25_roundtrip
#print axioms smoke_framecalc_arrSet_carve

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

#print axioms test_fc_unfold_analyzeReasonsMem
#print axioms test_fc_unfold_restoreBumpMem
#print axioms test_lazy_arrSetCarveProc_subset_congr
#print axioms test_lazy_arrSetCarveProc_cfgEq_vals
#print axioms test_lazy_arrSetCarveProc_single_arrays
#print axioms test_fcarve_by_and_sym
#print axioms test_fcarve_sym_for
#print axioms test_arrSet_scoped_unfold

opaque ExtraArrF : BitVec 64 → FullHdr → Mem 64 → Prop

def RestoreBumpPreserveSpec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop),
    (RestoreBumpMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
    ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' →
      (∀ t ∈ ArrayFieldTag.all.filter (· ∉ restoreBumpArrays), vs' t = vs t) →
      (RestoreBumpMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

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

#print axioms test_fcall_v2_restoreBumpMem_preserve_merge
#print axioms test_fcall_v2_arrSet_merge_unconstrained_vs

end AutomationTests

end LeanQbeTest.T.KissatArrSetTest
