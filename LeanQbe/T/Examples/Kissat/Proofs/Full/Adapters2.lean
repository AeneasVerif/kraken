/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2Part1
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_xor_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls

/-!
# Shard-2 `Spec.Le` Callee Adapters (`Proofs.Full.Adapters2`)

Weakens all `24` provable local callee contracts in `Forward`, `Eliminate`, `Sweep`,
`Definition`, and `Probe` to their canonical `Spec.<Callee>.<fn>Spec` counterparts.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
/-! ## 4. Definition Adapters (`Gates`, `Backtrack`, & `Kitten`) -/

private theorem def_bv32_bit0_cases (x : BitVec 32) :
    x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with h0 | h1
  · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  · right; exact BitVec.eq_of_toNat_eq (by simpa using h1)

private theorem defGate_carve {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defGateCallArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m := by
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs ⋆
      (Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m := by framecalc using hm
  have hm1 := arrSet_carve_wrap hsub Proofs.Definition.defGateCallArrs_nodup hnd hm0
  framecalc using hm1

private theorem defGate_merge {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defGateCallArrs) (hnd : sub.Nodup)
    (hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter (· ∉ sub), vs' a = vs a)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m') :
    (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs' ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs' ⋆ R) m' := by
  have hm0' : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        (Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R))) m' := by framecalc using hm'
  have hm0 := arrSet_merge_wrap (hp := hp) (h := h) (h' := h) rfl hsub
    Proofs.Definition.defGateCallArrs_nodup hnd hunw hm0'
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm0 ⊢
  framecalc using hm0

public theorem def_findEquivGateM7_le :
    (Proofs.Definition.findEquivGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findEquivGateFallbackSpec := by
  rintro ⟨hp, p1, p2, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hp1, hp2, hbin1, hbin2, hm, hQ⟩
  have hsub : ([.values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hvals : 2 * h.cur_vars.toNat ≤ vs.values.length := by omega
  have hlml : 2 * h.cur_vars.toNat ≤ vs.lit_mark.length := by omega
  have hscrl : 1058 ≤ vs.scratch_buf.length := Nat.le_trans (by decide) (hsl ▸ hcap)
  refine ⟨h, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    hvals, hlml, hlm, hscrl, hp1, hp2, hbin1, hbin2, by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  have hlm_eq : lm'.length = 2 * h.max_vars.toNat := by omega
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, _, h2, h3⟩
    exact (ArrVals.get_set_ne _ h3 _).trans (ArrVals.get_set_ne _ h2 _)
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) hunw hm_sub
  exact hQ ok lm' scr' m' hlm_eq hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findAndGateM7_le :
    (Proofs.Definition.findAndGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findAndGateFallbackSpec := by
  rintro ⟨hp, lit, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hlit, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hvals : 2 * h.cur_vars.toNat ≤ vs.values.length := by omega
  have hlml : 2 * h.cur_vars.toNat ≤ vs.lit_mark.length := by omega
  have hscrl : 1058 ≤ vs.scratch_buf.length := Nat.le_trans (by decide) (hsl ▸ hcap)
  have hge0' : ∀ i < n0.toNat, Spec.Gates.GateEntryOk vs.arena h.cur_vars.toNat
      (vs.scratch_buf[((lit &&& 1#32) <<< 9).toNat + i]?.getD 0#32) := by
    intro i hi
    have h0 := hge0 i hi
    rcases def_bv32_bit0_cases lit with hb0 | hb0 <;> simp [hb0] at h0 ⊢ <;> exact h0
  have hge1' : ∀ j < n1.toNat, Spec.Gates.GateEntryOk vs.arena h.cur_vars.toNat
      (vs.scratch_buf[(512#32 - (lit &&& 1#32) <<< 9).toNat + j]?.getD 0#32) := by
    intro j hj
    have h0 := hge1 j hj
    rcases def_bv32_bit0_cases lit with hb0 | hb0 <;> simp [hb0] at h0 ⊢ <;> exact h0
  refine ⟨h, vs.arena, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    hvals, hlml, hlm, hscrl, hn0, hn1, hge0', hge1', by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  have hlm_eq : lm'.length = 2 * h.max_vars.toNat := by omega
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, _, _, h3, h4⟩
    exact (ArrVals.get_set_ne _ h4 _).trans (ArrVals.get_set_ne _ h3 _)
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) hunw hm_sub
  exact hQ ok lm' scr' m' hlm_eq hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findIteGateM7_le :
    (Proofs.Definition.findIteGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findIfThenElseGateFallbackSpec := by
  rintro ⟨hp, v, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hv, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hvals : 2 * h.cur_vars.toNat ≤ vs.values.length := by omega
  have hscrl : 1066 ≤ vs.scratch_buf.length := Nat.le_trans (by decide) (hsl ▸ hcap)
  refine ⟨h, vs.arena, vs.values, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    hvals, hscrl, hn0, hn1, hge0, hge1, by framecalc using hm1, ?_⟩
  intro ok scr' m' hscr h1059 hm'
  let vs' := vs.set .scratch_buf scr'
  have hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, _, _, h3⟩
    dsimp only [vs']
    exact ArrVals.get_set_ne _ h3 _
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) hunw hm_sub
  exact hQ ok scr' m' hscr (fun _ => h1059)
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findXorGateM7_le :
    (Proofs.Definition.findXorGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findXorGateSpec := by
  rintro ⟨hp, v, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hv, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hvals : 2 * h.cur_vars.toNat ≤ vs.values.length := by omega
  have hlml : 2 * h.cur_vars.toNat ≤ vs.lit_mark.length := by omega
  have hscrl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, vs.arena, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    hvals, hlml, hlm, hscrl, hn0, hn1, hge0, hge1, by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  have hlm_eq : lm'.length = 2 * h.max_vars.toNat := by omega
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, _, _, h3, h4⟩
    exact (ArrVals.get_set_ne _ h4 _).trans (ArrVals.get_set_ne _ h3 _)
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) hunw hm_sub
  exact hQ ok lm' scr' m' hlm_eq hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

private theorem defAssign_arrSet_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defAssignArrs vs) =
      (Spec.Backtrack.AssignMem hp h vs.values vs.phases vs.flags vs.level
        vs.reason vs.trail vs.trail_pos ⋆
       Spec.Backtrack.AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp
        vs.heap vs.pos vs.score) := by
  simp only [Spec.Definition.defAssignArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, Spec.Backtrack.AssignMem,
    Spec.Backtrack.AssignDeactExtraMem, array64_eq_array]
  ac_rfl

private theorem defAssign_mem_post_eq (hp : BitVec 64) {h1 h2 : FullHdr} (heq : h1 = h2)
    (vs' : ArrVals) (R : Mem 64 → Prop) (m' : Mem 64)
    (hpost : (Spec.Backtrack.AssignMem hp h1 vs'.values vs'.phases vs'.flags vs'.level
        vs'.reason vs'.trail vs'.trail_pos ⋆
      Spec.Backtrack.AssignDeactExtraMem h1 vs'.q_prev vs'.q_next vs'.q_stamp
        vs'.heap vs'.pos vs'.score ⋆ (emp ⋆ R)) m') :
    (Eq (h2.At hp) ⋆ ArrSet h2 Spec.Definition.defAssignArrs vs' ⋆ emp ⋆ R) m' := by
  subst heq
  rw [defAssign_arrSet_eq]
  simpa only [sep_emp, emp_sep] using hpost

public theorem def_assignAtLevel0_le :
    Proofs.Definition.assignAtLevel0Spec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, lvl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlit, hte, hval, hlvl, hm, hQ⟩
  dsimp only [Spec.Backtrack.assignAtLevelSpec]
  have hcv_le := hb.cur_vars_le
  have hnot_early : ¬(h.cur_vars.toNat ≤ lit.toNat / 2 ∨
      h.max_vars.toNat ≤ h.trail_end.toNat ∨ vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨
      lvl ≠ 0#32) := by
    rintro (h1 | h1 | h1 | h1)
    · have : lit.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hlit
      exact Nat.not_le_of_lt this h1
    · exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le hte hcv_le) h1
    · exact h1 hval
    · exact h1 hlvl
  have hmv_lt : h.max_vars.toNat < 2 ^ 31 := by
    have := hb.max_vars_lt; unfold dimacsBound at this; omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hlen .phases (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htpos_len : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hqp_len : vs.q_prev.length = h.max_vars.toNat := hlen .q_prev (by decide)
  have hqn_len : vs.q_next.length = h.max_vars.toNat := hlen .q_next (by decide)
  have hqs_len : vs.q_stamp.length = h.max_vars.toNat := hlen .q_stamp (by decide)
  have hhp_len : vs.heap.length = h.max_vars.toNat := hlen .heap (by decide)
  have hps_len : vs.pos.length = h.max_vars.toNat := hlen .pos (by decide)
  have hsc_len : vs.score.length = h.max_vars.toNat := hlen .score (by decide)
  have h2cv_le : 2 * h.cur_vars.toNat ≤ vs.values.length :=
    hvals_len ▸ Nat.mul_le_mul_left 2 hcv_le
  have hok : Spec.Backtrack.AssignOk h vs.values vs.phases vs.flags vs.level
      vs.reason vs.trail vs.trail_pos :=
    ⟨hcv_le, hmv_lt, h2cv_le, hph_len ▸ hcv_le, hfl_len ▸ hcv_le, hlvl_len ▸ hcv_le,
      hrsn_len ▸ hcv_le, htpos_len ▸ hcv_le, htrl_len ▸ Nat.le_refl _⟩
  have hdeact : Spec.Backtrack.AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp
      vs.heap vs.pos vs.score :=
    ⟨hqp_len ▸ hcv_le, hqn_len ▸ hcv_le, hqs_len ▸ hcv_le, hhp_len ▸ hcv_le,
      hps_len ▸ hcv_le, hsc_len ▸ hcv_le⟩
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    Proofs.Definition.defUnitEmpFrame hp h ⋆ R, hok, ?_⟩
  simp only [hnot_early, ↓reduceIte]
  refine ⟨vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score, hdeact, ?_, ?_⟩
  · dsimp only [Proofs.Definition.defUnitEmpFrame] at hm ⊢
    rw [defAssign_arrSet_eq] at hm
    simpa only [sep_emp, emp_sep] using hm
  · intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
      hfl' hqp' hqn' hhp' hps' hpost
    dsimp only [Spec.Backtrack.assignPostLvl0Mem] at hpost
    let phases' :=
      if h.probing = 0#64 then
        vs.phases.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
      else vs.phases
    have hph' : phases'.length = h.max_vars.toNat := by
      by_cases hp0 : h.probing = 0#64 <;> simp [phases', hp0, hph_len]
    refine hQ fl' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
      (hfl'.trans hfl_len) (hqp'.trans hqp_len) (hqn'.trans hqn_len)
      (hhp'.trans hhp_len) (hps'.trans hps_len) hph' ?_
    have h_eq :
        Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' =
          (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
            (h.unflushed + 1#64)).set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
            qf').set_q_last ql').set_heap_len hl' := rfl
    exact defAssign_mem_post_eq hp h_eq _ R m' hpost

public theorem def_findEquivGateDirM8_le :
    (Proofs.Definition.findEquivGateDirM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findEquivalenceGateDirSpec := by
  rintro ⟨hp, np, nn, swap, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hnp, hnn, hbinp, hbinn, hm, hQ⟩
  have hsub : ([.values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hvals : 2 * h.cur_vars.toNat ≤ vs.values.length := by omega
  have hlml : 2 * h.cur_vars.toNat ≤ vs.lit_mark.length := by omega
  have hscrl : Spec.Gates.gatesM8.capMin ≤ vs.scratch_buf.length := hsl ▸ hcap
  refine ⟨h, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    hvals, hlml, hlm, hscrl, hnp, hnn, hbinp, hbinn, by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  have hlm_eq : lm'.length = 2 * h.max_vars.toNat := by omega
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, _, h2, h3⟩
    exact (ArrVals.get_set_ne _ h3 _).trans (ArrVals.get_set_ne _ h2 _)
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) hunw hm_sub
  exact hQ ok lm' scr' m' hlm_eq hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findAndGateM8Bve_le :
    (Proofs.Definition.findAndGateM8BveSpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findAndGateSpec := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hwsl, _hlit, hln, hon, hgl, hgo, hhp, hm, hQ⟩
  have hgm8 : Spec.Gates.gatesM8.capMin ≤ h.scratch_cap.toNat :=
    Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveGateM8Arrs vs := fun a ha => by
    rw [hlen a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hgm8, hlen', hlm, hwsl, hln, hon, hgl, hgo, hhp,
    by framecalc using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp' hm'
  have hdl' : Spec.Definition.DefArrLensOk h' Spec.Gates.bveGateM8Arrs vs' := fun a ha => by
    rw [har_len a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ ok h' vs' m' hrel hdl' hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp' ?_
  dsimp only [Proofs.Definition.defGatesEmpFrame]
  framecalc using hm'

public theorem def_findIteGateSideM8_le :
    (Proofs.Definition.findIteGateSideM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findIteGateSideSpec := by
  rintro ⟨hp, v, np, nn, neg, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hwsl, hv, hnp, hnn, hgp, hgn, hhp, hm, hQ⟩
  have hite : Spec.Gates.gatesM8Ite.capMin ≤ h.scratch_cap.toNat :=
    Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveElimClauseArrs vs := fun a ha => by
    rw [hlen a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  have hgp' : ∀ i < np.toNat,
      Spec.Gates.GateHdrEntryOk vs.arena (vs.scratch_buf[i]?.getD 0#32) := fun i hi h0 => by
    have hg := hgp i hi
    unfold Spec.Gates.GateEntryOk at hg
    simp only [h0] at hg
    have := hg.1
    omega
  have hgn' : ∀ j < nn.toNat,
      Spec.Gates.GateHdrEntryOk vs.arena
        (vs.scratch_buf[Spec.Gates.gatesM8Ite.half + j]?.getD 0#32) := fun j hj h0 => by
    have hg := hgn j hj
    unfold Spec.Gates.GateEntryOk at hg
    simp only [h0] at hg
    have := hg.1
    omega
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hite, hlen', hwsl, hv, hnp, hnn, hgp', hgn', hhp,
    by framecalc using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv' hwv hws hqs hsc hfl har hscr hhp' hm'
  have hdl' : Spec.Definition.DefArrLensOk h' Spec.Gates.bveElimClauseArrs vs' := fun a ha => by
    rw [har_len a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ ok h' vs' m' hrel hdl' hv' hwv hws hqs hsc hfl har hscr hhp' ?_
  dsimp only [Proofs.Definition.defGatesEmpFrame]
  framecalc using hm'

private theorem defUnitArrs_nodup : Spec.Definition.defUnitArrs.Nodup := by decide

private theorem defUnit_carve {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defUnitArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defUnitArrs vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m := by
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defUnitArrs vs ⋆
      (Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := arrSet_carve_wrap hsub defUnitArrs_nodup hnd hm0
  framecalc using hm1

private theorem defUnit_merge {hp : BitVec 64} {h h' : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg : h.CfgEq h') (hsub : sub ⊆ Spec.Definition.defUnitArrs) (hnd : sub.Nodup)
    (hunw : ∀ a ∈ Spec.Definition.defUnitArrs.filter (· ∉ sub), vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' Spec.Definition.defUnitArrs vs' ⋆
      Proofs.Definition.defUnitEmpFrame hp h' ⋆ R) m' := by
  have hm0' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        (Proofs.Definition.defUnitEmpFrame hp h ⋆ R))) m' := by framecalc using hm'
  have hm0 := arrSet_merge_wrap hcfg hsub defUnitArrs_nodup hnd hunw hm0'
  dsimp only [Proofs.Definition.defUnitEmpFrame] at hm0 ⊢
  framecalc using hm0

public theorem def_kitten_init_le :
    Proofs.Definition.kittenInitUnitSpec.Le Spec.Kitten.kittenInitFullSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hge, hnv, hhwm, hm, hQ⟩
  have hsub : ([.glue_used, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hgu : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hscr : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hgu, hscr, hb.scratch_cap_lt, hge, hnv, hhwm, by framecalc using hm1, ?_⟩
  intro gu' scr' m' hpost hm'
  let vs' := { vs with glue_used := gu', scratch_buf := scr' }
  have hunw : ∀ a ∈ Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf]),
      vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, h1, h2⟩
    cases a <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.glue_used, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs']
    framecalc using hm'
  exact hQ gu' scr' m' hpost.gu_len hpost.scr_len hpost.prefix_eq hpost.hwmClean hpost.inv
    hpost.sync hpost.lvl_eq hpost.nv_eq hpost.nassump_eq
    (hpost.gu_other 23 (by decide) (by decide) (by decide))
    (defUnit_merge rfl hsub (by decide) hunw hm_sub)

public theorem def_kitten_addClause_le :
    Proofs.Definition.kittenAddClauseUnitSpec.Le Spec.Kitten.kittenAddClauseFullSpec := by
  rintro ⟨hp, lp, sz, ⟨⟩⟩ m Q X
    ⟨h, P, vs, R, hb, hlen, hge, hlp, hinv, hsync, hlvl, hna, hhwm, hsz_le, hsz_lt, hxs, hent,
      hm, hQ⟩
  subst hlp
  have hsub : ([.glue_used, .scratch_buf, .tmp_lits] : List ArrayFieldTag) ⊆
      Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hgu : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hscr : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, P, vs.glue_used, vs.scratch_buf, vs.tmp_lits,
    ArrSet h (Spec.Definition.defUnitArrs.filter
        (· ∉ [.glue_used, .scratch_buf, .tmp_lits])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hge, hb.scratch_cap_lt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt, hxs, hent, hhwm,
    by framecalc using hm1, ?_⟩
  intro ok gu' scr' m' hpost hm'
  let vs' := { vs with glue_used := gu', scratch_buf := scr' }
  have hunw : ∀ a ∈ Spec.Definition.defUnitArrs.filter
      (· ∉ [.glue_used, .scratch_buf, .tmp_lits]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, decide_eq_true_eq] at ha
    rcases ha with ⟨_, h1, h2, h3⟩
    cases a <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.glue_used, .scratch_buf, .tmp_lits] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter
          (· ∉ [.glue_used, .scratch_buf, .tmp_lits])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs']
    framecalc using hm'
  exact hQ ok gu' scr' m' hpost.gu_len hpost.scr_len hpost.prefix_eq hpost.hwmClean hpost.inv
    hpost.sync hpost.lvl_zero hpost.nv_eq (hpost.nassump_eq.trans hna)
    (hpost.gu_other 23 (by decide) (by decide) (by decide))
    (defUnit_merge rfl hsub (by decide) hunw hm_sub)

public theorem def_kitten_solve_le :
    Proofs.Definition.kittenSolveUnitSpec.Le Spec.Kitten.kittenSolveFullSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, P, vs, R, hb, hlen, hge, hinv, hna, hm, hQ⟩
  have hsub : ([.scratch_buf] : List ArrayFieldTag) ⊆ Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hscr : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨P, h, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    ⟨hge, hb.scratch_cap_lt, hscr, hinv⟩, by framecalc using hm1, ?_⟩
  intro r fuel' scr' m' hpost hm'
  let h' := h.set_fuel fuel'
  let vs' := { vs with scratch_buf := scr' }
  have hcfg : h.CfgEq h' := rfl
  have hunw : ∀ a ∈ Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf]), vs' a = vs a := by
    intro a ha
    simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false, decide_eq_true_eq] at ha
    cases a <;> first | exact absurd rfl ha.2 | rfl
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' [.scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', h', FullHdr.set_fuel]
    framecalc using hm'
  refine hQ r fuel' scr' m' hpost.scr_len hpost.fuel_le hpost.prefix_eq (fun hr20 β hP => ?_)
    (defUnit_merge hcfg hsub (by decide) hunw hm_sub)
  apply hpost.unsat_ok hr20 β hP
  have hna' : (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 :=
    hpost.nassump_eq.trans hna
  have heq_nil : Spec.Kitten.kittenAssumpLits (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr') = [] := by
    unfold Spec.Kitten.kittenAssumpLits; rw [hna']; rfl
  rw [heq_nil]
  simp [unitsCnf]

/-! ## 5. Probe Adapters (`Internal`, `Congruence`, `Substitute`, `Backbone`, `Factor`) -/

public theorem probe_classify_le :
    (Proofs.Probe.classifySpecWith Proofs.Probe.probeEmpFrame).Le
      Spec.Internal.kissatClassifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hsp, hm, hQ⟩
  refine ⟨h, ext, ArrSet h Spec.Probe.probeArrs vs ⋆ Spec.swpSchedRegion h ⋆
      Proofs.Probe.probeEmpFrame hp h ⋆ R, hg,
    by dsimp only [Spec.Probe.ProbeMem] at hm; framecalc using hm, ?_⟩
  dsimp only
  intro ext' m' hext' hm'
  have hg' : M6Geom hp ext' := by
    rw [hext']; exact ⟨hg.cfg, by simp only [Spec.Float64.wm4Write]; split <;> simp [hg.len]⟩
  exact hQ h ext' vs m' hg' rfl hb hlen rfl hsp
    (by dsimp only [Spec.Probe.ProbeMem]; framecalc using hm')

private theorem probe_cw_merge {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hmem : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hc : Spec.Dense.CoreWitnessInv F0 F_cur h' vs') :
    Spec.Dense.CoreWitnessInv F0 F_cur h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  Proofs.Probe.coreWitnessInv_congr_vals
    (Proofs.Probe.mergeArrVals_mem (hmem .values (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .level (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .reason (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail_pos (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .frame_trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_vec (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .arena (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_stk (by decide))) hc

private theorem probe_l0_merge {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hmem : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hl0 : Spec.Dense.Level0WitnessInv F0 F_cur h' vs') :
    Spec.Dense.Level0WitnessInv F0 F_cur h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  Proofs.Probe.level0WitnessInv_congr_vals
    (Proofs.Probe.mergeArrVals_mem (hmem .values (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .level (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .reason (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail_pos (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_vec (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .arena (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_stk (by decide))) hl0

private theorem probe_dense_merge {sub : List ArrayFieldTag}
    (hsub : sub ⊆ Spec.Probe.probeArrs) (hnd : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h')
    {ext : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆
        Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆
        (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' := by framecalc using hm'
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  framecalc using hm1

private theorem probe_m6_merge {sub : List ArrayFieldTag}
    (hsub : sub ⊆ Spec.Probe.probeArrs) (hnd : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h')
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆
        Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext' (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆
        (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' := by framecalc using hm'
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  framecalc using hm1

public theorem probe_congruence_le :
    (Proofs.Probe.probeDenseCallSpec [i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Congruence.congDenseSpec := by
  rintro ⟨hp, lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hdn, hm, hQ⟩
  have hsub : Spec.Congruence.congAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Congruence.congAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hdn with ⟨F_cur, hw⟩
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Congruence.congAllArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    fun a ha => hlen a (hsub ha),
    ⟨hb.dense, ⟨hb.caps.scratch_cap_lt, hb.red_cap_lt⟩, hw.witness,
      hw.arena_nodup, hw.cur_level_zero, hw.dense_nz⟩,
    hw.marks_clear.2, by framecalc using hm1, ?_⟩
  intro r F_cur' h' vs' m'
  intro hcfg hlen' hcore hlm' hcv hfl harl htl hmcl hel hdl hd har hr hunsat hgu23 hm'
  let vs'' := Proofs.Probe.mergeArrVals Spec.Congruence.congAllArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdcap : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨hcore.bounds, ⟨hdcap ▸ hb.caps.delayed_cap_lt, hcore.caps.scratch_cap_lt⟩,
      htl ▸ hmax ▸ hb.tmp_len_le, hmcl ▸ hmax ▸ hb.min_clr_len_le,
      hxcap ▸ hb.extend_cap_lt, hcore.caps.red_cap_lt,
      hel ▸ hxcap ▸ hb.extend_len_le⟩
  have hmrk' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hnm : vs''.mark = vs.mark :=
      Proofs.Probe.mergeArrVals_not_mem (by decide : .mark ∉ Spec.Congruence.congAllArrs)
    rw [hnm, hmax]; exact hw.marks_clear.1
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Congruence.congAllArrs)
    rw [hm]; exact hlm'
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Congruence.congAllArrs)
  have hll_eq : vs''.last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem (by decide : .last_learned ∉ Spec.Congruence.congAllArrs)
  have hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    intro i hi
    rw [har_eq, hll_eq, har]
    exact hw.last_learned i hi
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Congruence.congAllArrs)
    rw [hm, hgu23, hmax]; exact hw.swp_sched_len_le
  have hdn' : Proofs.Probe.ProbeDenseInv F0 h' vs'' :=
    ⟨F_cur', {
      witness := probe_cw_merge (by decide) hcore.witness
      watch_ok := fun hdm => absurd hdm hcore.dense_nonzero
      cur_level_zero := hcore.cur_level_zero
      marks_clear := ⟨hmrk', hlm''⟩
      arena_nodup := har_eq ▸ hcore.nodup
      last_learned := hll'
      dense_nz := hcore.dense_nonzero
      swp_sched_len_le := hgu_le' }⟩
  exact hQ r h' vs'' m' hcfg hb'
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn'
    (by rw [hcv]; exact Nat.le_refl _) (by rw [hfl]; exact Nat.le_refl _)
    hr hunsat (probe_dense_merge hsub (by decide) hcfg hm')

public theorem probe_substitute_le :
    (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame false).Le
      Spec.Substitute.substituteSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hsp, hm, hQ⟩
  have hsub : Spec.Substitute.substArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Substitute.substArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hsp with ⟨F_cur, hw⟩
  refine ⟨F0, h, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Substitute.substArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, ⟨hb.dense, hb.caps, hb.tmp_len_le, hb.min_clr_len_le, hb.extend_cap_lt,
      hb.extend_len_le⟩,
    fun a ha => hlen a (hsub ha),
    ⟨F_cur, ⟨hw.witness, hw.marks_clear.2, hw.arena_nodup, hw.last_learned, hw.dense_zero⟩⟩,
    (fun h => h.elim hw.watch_ok (fun hne => absurd hw.cur_level_zero hne)),
    by dsimp only [Spec.Substitute.SubstM6Mem]; framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' hg' hw2a hfrm hb' hlen' hsp' hwok' hl0' hfl' hr hunsat hgu23 hm'
  rcases hsp' with ⟨F_cur', hsw'⟩
  let vs'' := Proofs.Probe.mergeArrVals Spec.Substitute.substArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrm.cfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfrm.cfg
  have hpb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨hb'.dense, hb'.caps, hb'.tmp_len_le, hb'.min_clr_len_le, hb'.extend_cap_lt,
      hrcap ▸ hb.red_cap_lt, hb'.extend_len_le⟩
  have hmrk' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hnm : vs''.mark = vs.mark :=
      Proofs.Probe.mergeArrVals_not_mem (by decide : .mark ∉ Spec.Substitute.substArrs)
    rw [hnm, hmax]; exact hw.marks_clear.1
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Substitute.substArrs)
    rw [hm]; exact hsw'.lit_mark_zero
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Substitute.substArrs)
  have hll_eq : vs''.last_learned = vs'.last_learned :=
    Proofs.Probe.mergeArrVals_mem (by decide : .last_learned ∈ Spec.Substitute.substArrs)
  have hwv_eq : vs''.watch_vec = vs'.watch_vec :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_vec ∈ Spec.Substitute.substArrs)
  have hws_eq : vs''.watch_stk = vs'.watch_stk :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_stk ∈ Spec.Substitute.substArrs)
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Substitute.substArrs)
    rw [hm, hgu23, hmax]; exact hw.swp_sched_len_le
  have hsp'' : r = 1#64 → Spec.Probe.ProbeSparseInv F0 h' vs'' := fun hr1 =>
    ⟨F_cur', {
      witness := probe_cw_merge (by decide) hsw'.witness
      watch_ok := fun hoom' => by
        have hw1 := hwok' hr1 hoom'
        unfold Spec.Dense.DenseWatchLargeOk at hw1 ⊢
        rwa [har_eq, hwv_eq, hws_eq]
      cur_level_zero := hl0'
      marks_clear := ⟨hmrk', hlm''⟩
      arena_nodup := har_eq ▸ hsw'.arena_nodup
      last_learned := har_eq ▸ hll_eq ▸ hsw'.last_learned
      dense_zero := hsw'.dense_zero
      swp_sched_len_le := hgu_le' }⟩
  dsimp only [Spec.Substitute.SubstM6Mem] at hm'
  exact hQ r h' ext' vs'' m' hg' hfrm.cfg hpb'
    (Proofs.Probe.arrLensOk_merge_sub hfrm.cfg hlen' hlen) hfl' hr hunsat hsp''
    (probe_m6_merge hsub (by decide) hfrm.cfg hm')

public theorem probe_backbone_le :
    (Proofs.Probe.probeSparseM6CallSpec [i64] Proofs.Probe.probeEmpFrame).Le
      Spec.Backbone.binaryClausesBackboneSpec := by
  rintro ⟨hp, lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hsp, hm, hQ⟩
  have hsub : Spec.Backbone.bbTopArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Backbone.bbTopArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hsp with ⟨F_cur, hw⟩
  refine ⟨h, F0, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Backbone.bbTopArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hg, hb.dense, hb.caps, fun a ha => hlen a (hsub ha), ⟨F_cur, hw.witness⟩,
      hw.watch_ok, hw.marks_clear.1, hw.arena_nodup, hw.last_learned, hw.dense_zero⟩,
    by framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  rcases hpst with ⟨tok, hfr, hext, hl0, hpr, hfl, hlm_eq, hgu_eq, hr, h20⟩
  rcases tok.witness with ⟨F_cur', hcw'⟩
  let vs'' := Proofs.Probe.mergeArrVals Spec.Backbone.bbTopArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr.cfg
  have hpb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨tok.bounds, tok.m6_caps,
      hfr.tmp_len ▸ hmax ▸ hb.tmp_len_le,
      hfr.min_clr_len ▸ hmax ▸ hb.min_clr_len_le,
      hxcap ▸ hb.extend_cap_lt,
      hrcap ▸ hb.red_cap_lt,
      hfr.extend_len ▸ hxcap ▸ hb.extend_len_le⟩
  have hmrk' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hm : vs''.mark = vs'.mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .mark ∈ Spec.Backbone.bbTopArrs)
    rw [hm]; exact tok.mrk_zero
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Backbone.bbTopArrs)
    rw [hm, hlm_eq, hmax]; exact hw.marks_clear.2
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Backbone.bbTopArrs)
  have hll_eq : vs''.last_learned = vs'.last_learned :=
    Proofs.Probe.mergeArrVals_mem (by decide : .last_learned ∈ Spec.Backbone.bbTopArrs)
  have hwv_eq : vs''.watch_vec = vs'.watch_vec :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_vec ∈ Spec.Backbone.bbTopArrs)
  have hws_eq : vs''.watch_stk = vs'.watch_stk :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_stk ∈ Spec.Backbone.bbTopArrs)
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Backbone.bbTopArrs)
    rw [hm, hgu_eq, hmax]; exact hw.swp_sched_len_le
  have hsp'' : Spec.Probe.ProbeSparseInv F0 h' vs'' :=
    ⟨F_cur', {
      witness := probe_cw_merge (by decide) hcw'
      watch_ok := fun hoom' => by
        have hw1 := tok.watch_ok hoom'
        unfold Spec.Dense.DenseWatchLargeOk at hw1 ⊢
        rwa [har_eq, hwv_eq, hws_eq]
      cur_level_zero := hl0
      marks_clear := ⟨hmrk', hlm''⟩
      arena_nodup := har_eq ▸ tok.arena_nodup
      last_learned := har_eq ▸ hll_eq ▸ tok.last_learned_wf
      dense_zero := tok.dense_zero
      swp_sched_len_le := hgu_le' }⟩
  exact hQ r h' ext' vs'' m' tok.m6_geom hfr.cfg hpb'
    (Proofs.Probe.arrLensOk_merge_sub hfr.cfg tok.arrs_ok hlen) hfl (Or.imp id Or.inr hr) h20
    hsp'' (probe_m6_merge hsub (by decide) hfr.cfg hm')

public theorem probe_vivify_le :
    Spec.Le (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame)
      Spec.Vivify.vivifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hsp, hm, hQ⟩
  have hsub : Spec.Vivify.vivFullArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Vivify.vivFullArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hsp with ⟨F_cur, hw⟩
  have hvcb : Spec.Vivify.VivCapBounds h :=
    ⟨hb.red_cap_lt, hb.caps.scratch_cap_lt, hb.caps.delayed_cap_lt⟩
  refine ⟨F0, F_cur, ext, h, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Vivify.vivFullArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, hb.dense, hvcb, fun a ha => hlen a (hsub ha), hw.witness, hw.arena_nodup, hw.watch_ok,
    hw.marks_clear.2, hw.marks_clear.1, hw.dense_zero, by framecalc using hm1, ?_⟩
  intro r ext' h' vs' m' hcfg hg' _hm6 hdb' hlen' hcore' hnd' hlm' hmrk' hdm' hcl' _hpr hfl'
    htl' hmcl' hext' har' hrefs' hdw' _hun hr h20 hgu23 hm'
  rcases hcore' with ⟨F_cur', hcw'⟩
  let vs'' := Proofs.Probe.mergeArrVals Spec.Vivify.vivFullArrs vs' vs
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdcap : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hscap : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hpb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨hdb', ⟨hdcap ▸ hb.caps.delayed_cap_lt, hscap ▸ hb.caps.scratch_cap_lt⟩,
      htl' ▸ hmax ▸ hb.tmp_len_le, hmcl' ▸ hmax ▸ hb.min_clr_len_le,
      hxcap ▸ hb.extend_cap_lt, hrcap ▸ hb.red_cap_lt,
      hext' ▸ hxcap ▸ hb.extend_len_le⟩
  have hmrk'' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hm : vs''.mark = vs'.mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .mark ∈ Spec.Vivify.vivFullArrs)
    rw [hm]; exact hmrk'
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Vivify.vivFullArrs)
    rw [hm]; exact hlm'
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Vivify.vivFullArrs)
  have hll_eq : vs''.last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem (by decide : .last_learned ∉ Spec.Vivify.vivFullArrs)
  have hwv_eq : vs''.watch_vec = vs'.watch_vec :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_vec ∈ Spec.Vivify.vivFullArrs)
  have hws_eq : vs''.watch_stk = vs'.watch_stk :=
    Proofs.Probe.mergeArrVals_mem (by decide : .watch_stk ∈ Spec.Vivify.vivFullArrs)
  have hdw_eq : h'.oom = 0#64 → Spec.Dense.DenseWatchLargeOk h' vs'' := fun hoom' => by
    have hdw1 := hdw' hw.watch_ok hoom'
    unfold Spec.Dense.DenseWatchLargeOk at hdw1 ⊢
    rwa [har_eq, hwv_eq, hws_eq]
  have hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    unfold Spec.Dense.LastLearnedWf
    rw [har_eq, hll_eq, hrefs']
    exact hw.last_learned
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Vivify.vivFullArrs)
    rw [hm, hgu23, hmax]; exact hw.swp_sched_len_le
  have hsp'' : Spec.Probe.ProbeSparseInv F0 h' vs'' :=
    ⟨F_cur', {
      witness := probe_cw_merge (by decide) hcw'
      watch_ok := hdw_eq
      cur_level_zero := hcl'
      marks_clear := ⟨hmrk'', hlm''⟩
      arena_nodup := har_eq ▸ hnd'
      last_learned := hll'
      dense_zero := hdm'
      swp_sched_len_le := hgu_le' }⟩
  exact hQ r h' ext' vs'' m' hg' hcfg hpb'
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hfl' hr h20 hsp''
    (probe_m6_merge hsub (by decide) hcfg hm')

public theorem probe_sweep_le :
    (Proofs.Probe.probeDenseCallSpec [i64, i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Sweep.sweepDenseSpec := by
  rintro ⟨hp, _budget, _tlim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hdn, hm, hQ⟩
  have hsub : Spec.Sweep.sweepVarsArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Sweep.sweepVarsArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hdn with ⟨F_cur, hw⟩
  have hsg : Spec.Sweep.SweepHdrGeom h hp :=
    ⟨hb.dense, hb.caps.scratch_cap_lt, hb.tmp_len_le, hb.min_clr_len_le⟩
  have hsw : Spec.Sweep.SweepDenseInv F0 h vs :=
    ⟨F_cur, hw.witness, hw.cur_level_zero, hw.marks_clear.2, hw.arena_nodup, hw.dense_nz⟩
  refine ⟨h, F0, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Sweep.sweepVarsArrs)) vs ⋆
      Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hsg, hsw, fun a ha => hlen a (hsub ha), hw.swp_sched_len_le, by framecalc using hm1, ?_⟩
  intro r h' vs' m' hfr hcv_ge hfl_le hg' hdn' hlen' hrefs hgu' hr hunsat hm'
  rcases hdn' with ⟨F_cur', hw'⟩
  let vs'' := Proofs.Probe.mergeArrVals Spec.Sweep.sweepVarsArrs vs' vs
  have hcfg : h.CfgEq h' := hfr.hdr.cfg
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdcap : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hexlen : h'.extend_len = h.extend_len := hfr.hdr.extend_len
  have hb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨hg'.dense, ⟨hdcap ▸ hb.caps.delayed_cap_lt, hg'.scratch_cap_lt⟩,
      hg'.tmp_len_le, hg'.min_clr_len_le, hxcap ▸ hb.extend_cap_lt,
      hrcap ▸ hb.red_cap_lt, hexlen ▸ hxcap ▸ hb.extend_len_le⟩
  have hmrk' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hnm : vs''.mark = vs.mark :=
      Proofs.Probe.mergeArrVals_not_mem (by decide : .mark ∉ Spec.Sweep.sweepVarsArrs)
    rw [hnm, hmax]; exact hw.marks_clear.1
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Sweep.sweepVarsArrs)
    rw [hm]; exact hw'.lit_marks_clear
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Sweep.sweepVarsArrs)
  have hll_eq : vs''.last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem (by decide : .last_learned ∉ Spec.Sweep.sweepVarsArrs)
  have hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    intro i hi
    rw [har_eq, hll_eq, hrefs]
    exact hw.last_learned i hi
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Sweep.sweepVarsArrs)
    rw [hm]; exact hgu'
  have hdn'' : Proofs.Probe.ProbeDenseInv F0 h' vs'' :=
    ⟨F_cur', {
      witness := probe_cw_merge (by decide) hw'.witness
      watch_ok := fun hdm => absurd hdm hw'.dense_nz
      cur_level_zero := hw'.cur_level_zero
      marks_clear := ⟨hmrk', hlm''⟩
      arena_nodup := har_eq ▸ hw'.arena_nodup
      last_learned := hll'
      dense_nz := hw'.dense_nz
      swp_sched_len_le := hgu_le' }⟩
  rw [Spec.swpSchedRegion_cfgEq hcfg] at hm'
  exact hQ r h' vs'' m' hcfg hb'
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn''
    (by rw [hcv_ge]; exact Nat.le_refl _) hfl_le (by simp [hr]) hunsat
    (probe_dense_merge hsub (by decide) hcfg (by framecalc using hm'))

public theorem probe_factor_le :
    (Proofs.Probe.probeDenseCallSpec [i64] false Proofs.Probe.probeEmpFrame).Le
      Spec.Factor.factorSpec := by
  rintro ⟨hp, lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hdn, hm, hQ⟩
  have hsub : Spec.Factor.factorAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Factor.factorAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  rcases hdn with ⟨F_cur, hw⟩
  have hsc : h.scratch_cap.toNat < 2 * dimacsBound := by
    have := hb.caps.scratch_cap_lt; unfold dimacsBound at *; omega
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Factor.factorAllArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hb.dense, hsc⟩, fun a ha => hlen a (hsub ha), hw.witness.toLevel0 hw.cur_level_zero,
    hw.arena_nodup, hw.marks_clear.1, hw.marks_clear.2, hw.dense_nz,
    by framecalc using hm1, ?_⟩
  intro res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
    bva' qcs' qsi' qss' asz' rsz' vs' m'
  dsimp only
  intro hfb' hlen' hl0' hnd' hmz' hlz' hdnz' hcv_le hal_le har_mono hte_le hgu23 hres hm'
  let h' := Spec.Factor.factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
    qf' ql' inc' oom' bva' qcs' qsi' qss' asz' rsz'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hfl' : h'.fuel = h.fuel := by cases h; rfl
  have htmp' : h'.tmp_len = h.tmp_len := by cases h; rfl
  have hmcl' : h'.min_clr_len = h.min_clr_len := by cases h; rfl
  have hexl' : h'.extend_len = h.extend_len := by cases h; rfl
  have hmax' : h'.max_vars = h.max_vars := by cases h; rfl
  have hdcap' : h'.delayed_cap = h.delayed_cap := by cases h; rfl
  have hscap' : h'.scratch_cap = h.scratch_cap := by cases h; rfl
  have hxcap' : h'.extend_cap = h.extend_cap := by cases h; rfl
  have hrcap' : h'.red_cap = h.red_cap := by cases h; rfl
  have hpb' : Spec.Probe.ProbeHdrBounds h' :=
    ⟨hfb'.toDenseHdrBounds,
      ⟨hdcap' ▸ hb.caps.delayed_cap_lt, hscap' ▸ hb.caps.scratch_cap_lt⟩,
      htmp' ▸ hmax' ▸ hb.tmp_len_le, hmcl' ▸ hmax' ▸ hb.min_clr_len_le,
      hxcap' ▸ hb.extend_cap_lt, hrcap' ▸ hb.red_cap_lt,
      hexl' ▸ hxcap' ▸ hb.extend_len_le⟩
  rcases hl0' with ⟨F_cur', hl0w'⟩
  let vs'' := Proofs.Probe.mergeArrVals Spec.Factor.factorAllArrs vs' vs
  have hmrk' : ∀ v < h'.max_vars.toNat, vs''.mark[v]?.getD 0#8 = 0#8 := by
    have hm : vs''.mark = vs'.mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .mark ∈ Spec.Factor.factorAllArrs)
    rw [hm]; exact hmz'
  have hlm'' : ∀ l < 2 * h'.max_vars.toNat, vs''.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hm : vs''.lit_mark = vs'.lit_mark :=
      Proofs.Probe.mergeArrVals_mem (by decide : .lit_mark ∈ Spec.Factor.factorAllArrs)
    rw [hm]; exact hlz'
  have har_eq : vs''.arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (by decide : .arena ∈ Spec.Factor.factorAllArrs)
  have hll_eq : vs''.last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem (by decide : .last_learned ∉ Spec.Factor.factorAllArrs)
  have hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    intro i hi
    rw [har_eq, hll_eq]
    exact (hw.last_learned i hi).imp id (fun hr => har_mono _ hr)
  have hgu_le' : (vs''.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    have hm : vs''.glue_used = vs'.glue_used :=
      Proofs.Probe.mergeArrVals_mem (by decide : .glue_used ∈ Spec.Factor.factorAllArrs)
    rw [hm, hgu23, hmax']; exact hw.swp_sched_len_le
  have hdn' : Proofs.Probe.ProbeDenseInv F0 h' vs'' :=
    ⟨F_cur', {
      witness := (probe_l0_merge (by decide) hl0w').toCore0
      watch_ok := fun hdm => absurd hdm hdnz'
      cur_level_zero := hl0w'.cur_level_zero
      marks_clear := ⟨hmrk', hlm''⟩
      arena_nodup := har_eq ▸ hnd'
      last_learned := hll'
      dense_nz := hdnz'
      swp_sched_len_le := hgu_le' }⟩
  exact hQ res h' vs'' m' hcfg hpb'
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn' hcv_le
    (by rw [hfl']; exact Nat.le_refl _) hres (fun h20 => by simp [hres] at h20)
    (probe_dense_merge hsub (by decide) hcfg hm')

end LeanQbe.T.Examples.Kissat.Proofs.Full
