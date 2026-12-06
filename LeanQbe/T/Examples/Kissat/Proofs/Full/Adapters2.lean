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
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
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
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 4. Definition Adapters (`Gates`, `Backtrack`, & `Kitten`) -/

private theorem def_bv32_bit0_cases (x : BitVec 32) :
    x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))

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
  rintro ⟨hp, p1, p2, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlm, hcap, hp1, hp2, hbin1, hbin2, hm, hQ⟩
  have hsub : ([.values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    by change 2 * h.cur_vars.toNat ≤ vs.lit_mark.length; omega,
    hlm, Nat.le_trans (by decide) (hsl ▸ hcap), hp1, hp2, hbin1, hbin2,
    by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) (by arr_congr) hm_sub
  exact hQ ok lm' scr' m' (by change lm'.length = 2 * h.max_vars.toNat; omega) hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findAndGateM7_le :
    (Proofs.Definition.findAndGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findAndGateFallbackSpec := by
  rintro ⟨hp, lit, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, _hlit, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hge0' : ∀ i < n0.toNat, Spec.Gates.GateEntryOk vs.arena h.cur_vars.toNat
      (vs.scratch_buf[((lit &&& 1#32) <<< 9).toNat + i]?.getD 0#32) := fun i hi => by
    have h0 := hge0 i hi
    rcases def_bv32_bit0_cases lit with hb0 | hb0 <;> simp [hb0] at h0 ⊢ <;> exact h0
  have hge1' : ∀ j < n1.toNat, Spec.Gates.GateEntryOk vs.arena h.cur_vars.toNat
      (vs.scratch_buf[(512#32 - (lit &&& 1#32) <<< 9).toNat + j]?.getD 0#32) := fun j hj => by
    have h0 := hge1 j hj
    rcases def_bv32_bit0_cases lit with hb0 | hb0 <;> simp [hb0] at h0 ⊢ <;> exact h0
  refine ⟨h, vs.arena, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    by change 2 * h.cur_vars.toNat ≤ vs.lit_mark.length; omega,
    hlm, Nat.le_trans (by decide) (hsl ▸ hcap), hn0, hn1, hge0', hge1',
    by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) (by arr_congr) hm_sub
  exact hQ ok lm' scr' m' (by change lm'.length = 2 * h.max_vars.toNat; omega) hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findIteGateM7_le :
    (Proofs.Definition.findIteGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findIfThenElseGateFallbackSpec := by
  rintro ⟨hp, _v, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, _hlm, hcap, _hv, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, vs.arena, vs.values, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    Nat.le_trans (by decide) (hsl ▸ hcap), hn0, hn1, hge0, hge1,
    by framecalc using hm1, ?_⟩
  intro ok scr' m' hscr h1059 hm'
  let vs' := vs.set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) (by arr_congr) hm_sub
  exact hQ ok scr' m' hscr (fun _ => h1059)
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findXorGateM7_le :
    (Proofs.Definition.findXorGateM7SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findXorGateSpec := by
  rintro ⟨hp, _v, n0, n1, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, _hcap, _hv, hn0, hn1, hge0, hge1, hm, hQ⟩
  have hsub : ([.arena, .values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  refine ⟨h, vs.arena, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    by change 2 * h.cur_vars.toNat ≤ vs.lit_mark.length; omega,
    hlm, hlen .scratch_buf (by decide), hn0, hn1, hge0, hge1,
    by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.arena, .values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) (by arr_congr) hm_sub
  exact hQ ok lm' scr' m' (by change lm'.length = 2 * h.max_vars.toNat; omega) hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_assignAtLevel0_le :
    Proofs.Definition.assignAtLevel0Spec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, lvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte, hval, hlvl, hm, hQ⟩
  have hcv := hb.cur_vars_le
  have hlen_d : Spec.Dense.ArrLensOk h Spec.Definition.defAssignArrs vs := fun a ha => by
    rw [hlen a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  have hperm : Spec.Definition.defAssignArrs.Perm assignDeactStdArrs := by decide
  have ha : ∀ a, a ∈ assignDeactStdArrs → a ∈ Spec.Definition.defAssignArrs :=
    fun a hmem => hperm.symm.mem_iff.mp hmem
  obtain ⟨hvl, hph_l, hfl_l, hlv_l, hrs_l, htr_l, htp_l⟩ :=
    assignArrLens_of_dense hlen_d fun a hm_a =>
      ha a ((by decide : assignStdArrs ⊆ assignDeactStdArrs) hm_a)
  dsimp only [Proofs.Definition.defUnitEmpFrame] at hm
  refine assignAtLevel_lvl0_core (R := R) hperm hlvl hcv hb.max_vars_lt
    (hvl ▸ Nat.mul_le_mul_left 2 hcv) (hph_l ▸ hcv) (hfl_l ▸ hcv) (hlv_l ▸ hcv)
    (hrs_l ▸ hcv) (htp_l ▸ hcv) (htr_l ▸ Nat.le_refl _)
    ((hlen_d .q_prev (ha _ (by decide))) ▸ hcv) ((hlen_d .q_next (ha _ (by decide))) ▸ hcv)
    ((hlen_d .q_stamp (ha _ (by decide))) ▸ hcv) ((hlen_d .heap (ha _ (by decide))) ▸ hcv)
    ((hlen_d .pos (ha _ (by decide))) ▸ hcv) ((hlen_d .score (ha _ (by decide))) ▸ hcv)
    (Nat.div_lt_of_lt_mul hlit) (Nat.lt_of_lt_of_le hte hcv) hval
    (by simpa only [sep_emp, sep_assoc] using hm)
    fun unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm' => ?_
  let phases' :=
    if h.probing = 0#64 then
      vs.phases.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vs.phases
  have hh' : Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' =
      (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
        (h.unflushed + 1#64)).set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
        qf').set_q_last ql').set_heap_len hl' := rfl
  exact hQ fl' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
    (hfl'.trans hfl_l) (hqp'.trans (hlen_d .q_prev (ha _ (by decide))))
    (hqn'.trans (hlen_d .q_next (ha _ (by decide)))) (hhp'.trans (hlen_d .heap (ha _ (by decide))))
    (hps'.trans (hlen_d .pos (ha _ (by decide))))
    (by dsimp [phases']; split <;> simp [hph_l])
    (by dsimp only [Proofs.Definition.defUnitEmpFrame]
        rw [hh'] at hm'
        simpa only [phases', sep_emp, sep_assoc] using hm')

public theorem def_findEquivGateDirM8_le :
    (Proofs.Definition.findEquivGateDirM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findEquivalenceGateDirSpec := by
  rintro ⟨hp, np, nn, _swap, ⟨⟩⟩ m Q X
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
  refine ⟨h, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    by change 2 * h.cur_vars.toNat ≤ vs.lit_mark.length; omega,
    hlm, hsl ▸ hcap, hnp, hnn, hbinp, hbinn, by framecalc using hm1, ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', ArrVals.set]
    framecalc using hm'
  have hm_post := defGate_merge hsub (by decide) (by arr_congr) hm_sub
  exact hQ ok lm' scr' m' (by change lm'.length = 2 * h.max_vars.toNat; omega) hlm' hscr
    (by simp only [vs', ArrVals.set] at hm_post; framecalc using hm_post)

public theorem def_findAndGateM8Bve_le :
    (Proofs.Definition.findAndGateM8BveSpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findAndGateSpec := by
  rintro ⟨hp, _lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hwsl, _hlit, hln, hon, hgl, hgo, hhp, hm, hQ⟩
  have hgm8 : Spec.Gates.gatesM8.capMin ≤ h.scratch_cap.toNat := Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveGateM8Arrs vs := fun a ha => by
    rw [hlen a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hgm8, hlen', hlm, hwsl, hln, hon, hgl, hgo, hhp,
    by framecalc using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp' hm'
  refine hQ ok h' vs' m' hrel (fun a ha => by
    rw [har_len a ha]; cases a <;> first | rfl | exact absurd ha (by decide))
    hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp'
    (by dsimp only [Proofs.Definition.defGatesEmpFrame]; framecalc using hm')

public theorem def_findIteGateSideM8_le :
    (Proofs.Definition.findIteGateSideM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findIteGateSideSpec := by
  rintro ⟨hp, v, np, nn, _neg, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hwsl, hv, hnp, hnn, hgp, hgn, hhp, hm, hQ⟩
  have hite : Spec.Gates.gatesM8Ite.capMin ≤ h.scratch_cap.toNat :=
    Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveElimClauseArrs vs := fun a ha => by
    rw [hlen a ha]; cases a <;> first | rfl | exact absurd ha (by decide)
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hite, hlen', hwsl, hv, hnp, hnn,
    (fun i hi h0 => by have hg := hgp i hi; unfold Spec.Gates.GateEntryOk at hg
                       simp only [h0] at hg; have := hg.1; omega),
    (fun j hj h0 => by have hg := hgn j hj; unfold Spec.Gates.GateEntryOk at hg
                       simp only [h0] at hg; have := hg.1; omega),
    hhp, by framecalc using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv' hwv hws hqs hsc hfl har hscr hhp' hm'
  refine hQ ok h' vs' m' hrel (fun a ha => by
    rw [har_len a ha]; cases a <;> first | rfl | exact absurd ha (by decide))
    hv' hwv hws hqs hsc hfl har hscr hhp'
    (by dsimp only [Proofs.Definition.defGatesEmpFrame]; framecalc using hm')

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
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hlen .glue_used (by decide), hlen .scratch_buf (by decide),
    hb.scratch_cap_lt, hge, hnv, hhwm, by framecalc using hm1, ?_⟩
  intro gu' scr' m' hpost hm'
  let vs' := { vs with glue_used := gu', scratch_buf := scr' }
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.glue_used, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs']
    framecalc using hm'
  exact hQ gu' scr' m' hpost.gu_len hpost.scr_len hpost.prefix_eq hpost.hwmClean hpost.inv
    hpost.sync hpost.lvl_eq hpost.nv_eq hpost.nassump_eq
    (hpost.gu_other 23 (by decide) (by decide) (by decide))
    (defUnit_merge rfl hsub (by decide) (by arr_congr) hm_sub)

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
  refine ⟨h, P, vs.glue_used, vs.scratch_buf, vs.tmp_lits,
    ArrSet h (Spec.Definition.defUnitArrs.filter
        (· ∉ [.glue_used, .scratch_buf, .tmp_lits])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hge, hb.scratch_cap_lt, hlen .glue_used (by decide), hlen .scratch_buf (by decide),
    hinv, hsync, hlvl, hsz_le, hsz_lt, hxs, hent, hhwm, by framecalc using hm1, ?_⟩
  intro ok gu' scr' m' hpost hm'
  let vs' := { vs with glue_used := gu', scratch_buf := scr' }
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
    (defUnit_merge rfl hsub (by decide) (by arr_congr) hm_sub)

public theorem def_kitten_solve_le :
    Proofs.Definition.kittenSolveUnitSpec.Le Spec.Kitten.kittenSolveFullSpec := by
  rintro ⟨hp, _tl, ⟨⟩⟩ m Q X ⟨h, P, vs, R, hb, hlen, hge, hinv, hna, hm, hQ⟩
  have hsub : ([.scratch_buf] : List ArrayFieldTag) ⊆ Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  refine ⟨P, h, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    ⟨hge, hb.scratch_cap_lt, hlen .scratch_buf (by decide), hinv⟩,
    by framecalc using hm1, ?_⟩
  intro r fuel' scr' m' hpost hm'
  let h' := h.set_fuel fuel'
  let vs' := { vs with scratch_buf := scr' }
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' [.scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs', h', FullHdr.set_fuel]
    framecalc using hm'
  refine hQ r fuel' scr' m' hpost.scr_len hpost.fuel_le hpost.prefix_eq (fun hr20 β hP => ?_)
    (defUnit_merge rfl hsub (by decide) (by arr_congr) hm_sub)
  apply hpost.unsat_ok hr20 β hP
  have hna' : (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 :=
    hpost.nassump_eq.trans hna
  have heq_nil : Spec.Kitten.kittenAssumpLits (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr') = [] := by
    unfold Spec.Kitten.kittenAssumpLits; rw [hna']; rfl
  rw [heq_nil]; simp [unitsCnf]

/-! ## 5. Probe Adapters
(`Internal`, `Congruence`, `Substitute`, `Backbone`, `Vivify`, `Sweep`, `Factor`) -/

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
        Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' := by
    framecalc using hm'
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  framecalc using hm1

private theorem probe_m6_merge {sub : List ArrayFieldTag}
    (hsub : sub ⊆ Spec.Probe.probeArrs) (hnd : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h')
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext' (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' := by
    framecalc using hm'
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  framecalc using hm1

private theorem probe_hdrBounds_of_cfg {h h' : FullHdr} (hcfg : h.CfgEq h')
    (hb : Spec.Probe.ProbeHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htl : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hexl : h'.extend_len.toNat ≤ h'.extend_cap.toNat) : Spec.Probe.ProbeHdrBounds h' :=
  have hdcap : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hscap : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  ⟨hd, ⟨hdcap ▸ hb.caps.delayed_cap_lt, hscap ▸ hb.caps.scratch_cap_lt⟩,
    htl, hmcl, hxcap ▸ hb.extend_cap_lt, hrcap ▸ hb.red_cap_lt, hexl⟩

private theorem probe_hdrBounds_keep_lens {h h' : FullHdr} (hcfg : h.CfgEq h')
    (hb : Spec.Probe.ProbeHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htl : h'.tmp_len = h.tmp_len) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hexl : h'.extend_len = h.extend_len) : Spec.Probe.ProbeHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  probe_hdrBounds_of_cfg hcfg hb hd (htl ▸ hmax ▸ hb.tmp_len_le)
    (hmcl ▸ hmax ▸ hb.min_clr_len_le) (hexl ▸ hxcap ▸ hb.extend_len_le)

private theorem probe_mark_unowned {sub : List ArrayFieldTag} {h h' : FullHdr} {vs vs' : ArrVals}
    (hnm : .mark ∉ sub) (hcfg : h.CfgEq h')
    (hmrk : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8) :
    ∀ v < h'.max_vars.toNat, (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8 := by
  intro v hv
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have heq : (Proofs.Probe.mergeArrVals sub vs' vs).mark = vs.mark :=
    Proofs.Probe.mergeArrVals_not_mem hnm
  rw [heq]; exact hmrk v (hmax ▸ hv)

private theorem probe_mark_owned {sub : List ArrayFieldTag} {h' : FullHdr} {vs vs' : ArrVals}
    (hm : .mark ∈ sub) (hmrk' : ∀ v < h'.max_vars.toNat, vs'.mark[v]?.getD 0#8 = 0#8) :
    ∀ v < h'.max_vars.toNat, (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8 := by
  intro v hv
  have heq : (Proofs.Probe.mergeArrVals sub vs' vs).mark = vs'.mark :=
    Proofs.Probe.mergeArrVals_mem hm
  rw [heq]; exact hmrk' v hv

private theorem probe_ll_unowned {sub : List ArrayFieldTag} {h h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub) (hll_nm : .last_learned ∉ sub)
    (hrefs : ∀ r, r ∈ Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ Spec.Dense.arenaClauseRefs vs'.arena h'.arena_len.toNat)
    (hll : Spec.Dense.LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) :
    Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned := fun i hi => by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hll_eq : (Proofs.Probe.mergeArrVals sub vs' vs).last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem hll_nm
  rw [har_eq, hll_eq]; exact (hll i hi).imp id (fun hr => hrefs _ hr)

private theorem probe_ll_owned {sub : List ArrayFieldTag} {h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub) (hll_in : .last_learned ∈ sub)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned) :
    Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned := by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hll_eq : (Proofs.Probe.mergeArrVals sub vs' vs).last_learned = vs'.last_learned :=
    Proofs.Probe.mergeArrVals_mem hll_in
  rwa [har_eq, hll_eq]

private theorem probe_denseInv_build {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur' : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hlm_in : .lit_mark ∈ sub) (har_in : .arena ∈ sub) (hgu_in : .glue_used ∈ sub)
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur' h' (Proofs.Probe.mergeArrVals sub vs' vs))
    (hcl0 : h'.cur_level = 0#64) (hdnz : h'.dense_mode ≠ 0#64)
    (hmrk' : ∀ v < h'.max_vars.toNat,
      (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hnd' : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned)
    (hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) :
    Proofs.Probe.ProbeDenseInv F0 h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  have hlm_eq : (Proofs.Probe.mergeArrVals sub vs' vs).lit_mark = vs'.lit_mark :=
    Proofs.Probe.mergeArrVals_mem hlm_in
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hgu_eq : (Proofs.Probe.mergeArrVals sub vs' vs).glue_used = vs'.glue_used :=
    Proofs.Probe.mergeArrVals_mem hgu_in
  ⟨F_cur', {
    witness := hcw
    watch_ok := fun hdm => absurd hdm hdnz
    cur_level_zero := hcl0
    marks_clear := ⟨hmrk', fun l hl => by rw [hlm_eq]; exact hlm' l hl⟩
    arena_nodup := har_eq ▸ hnd'
    last_learned := hll'
    dense_nz := hdnz
    swp_sched_len_le := by rw [hgu_eq]; exact hgu' }⟩

private theorem probe_sparseInv_build {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur' : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hcw_sub : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hlm_in : .lit_mark ∈ sub) (hgu_in : .glue_used ∈ sub)
    (hcw' : Spec.Dense.CoreWitnessInv F0 F_cur' h' vs')
    (hwat' : h'.oom = 0#64 → Spec.Dense.DenseWatchLargeOk h' vs')
    (hcl0 : h'.cur_level = 0#64) (hdm0 : h'.dense_mode = 0#64)
    (hmrk' : ∀ v < h'.max_vars.toNat,
      (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hnd' : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned)
    (hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) :
    Spec.Probe.ProbeSparseInv F0 h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  have hlm_eq : (Proofs.Probe.mergeArrVals sub vs' vs).lit_mark = vs'.lit_mark :=
    Proofs.Probe.mergeArrVals_mem hlm_in
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .arena (by decide))
  have hwv_eq : (Proofs.Probe.mergeArrVals sub vs' vs).watch_vec = vs'.watch_vec :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .watch_vec (by decide))
  have hws_eq : (Proofs.Probe.mergeArrVals sub vs' vs).watch_stk = vs'.watch_stk :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .watch_stk (by decide))
  have hgu_eq : (Proofs.Probe.mergeArrVals sub vs' vs).glue_used = vs'.glue_used :=
    Proofs.Probe.mergeArrVals_mem hgu_in
  ⟨F_cur', {
    witness := probe_cw_merge hcw_sub hcw'
    watch_ok := fun hoom' => by
      have hw1 := hwat' hoom'
      unfold Spec.Dense.DenseWatchLargeOk at hw1 ⊢
      rwa [har_eq, hwv_eq, hws_eq]
    cur_level_zero := hcl0
    marks_clear := ⟨hmrk', fun l hl => by rw [hlm_eq]; exact hlm' l hl⟩
    arena_nodup := har_eq ▸ hnd'
    last_learned := hll'
    dense_zero := hdm0
    swp_sched_len_le := by rw [hgu_eq]; exact hgu' }⟩

public theorem probe_congruence_le :
    (Proofs.Probe.probeDenseCallSpec [i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Congruence.congDenseSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Congruence.congAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Congruence.congAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Congruence.congAllArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    fun a ha => hlen a (hsub ha),
    ⟨hb.dense, ⟨hb.caps.scratch_cap_lt, hb.red_cap_lt⟩, hw.witness,
      hw.arena_nodup, hw.cur_level_zero, hw.dense_nz⟩,
    hw.marks_clear.2, by framecalc using hm1, ?_⟩
  intro r F_cur' h' vs' m' hcfg hlen' hcore hlm' hcv hfl _harl htl hmcl hel _hdl _hd har hr
    hunsat hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdn' := probe_denseInv_build (sub := Spec.Congruence.congAllArrs)
    (by decide) (by decide) (by decide) (probe_cw_merge (by decide) hcore.witness)
    hcore.cur_level_zero hcore.dense_nonzero
    (probe_mark_unowned (by decide) hcfg hw.marks_clear.1) hlm' hcore.nodup
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => har ▸ hr) hw.last_learned)
    (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' _ m' hcfg (probe_hdrBounds_keep_lens hcfg hb hcore.bounds htl hmcl hel)
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn'
    (by rw [hcv]; exact Nat.le_refl _) (by rw [hfl]; exact Nat.le_refl _)
    hr hunsat (probe_dense_merge hsub (by decide) hcfg hm')

public theorem probe_substitute_le :
    (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame false).Le
      Spec.Substitute.substituteSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Substitute.substArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Substitute.substArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  refine ⟨F0, h, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Substitute.substArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, ⟨hb.dense, hb.caps, hb.tmp_len_le, hb.min_clr_len_le, hb.extend_cap_lt, hb.extend_len_le⟩,
    fun a ha => hlen a (hsub ha),
    ⟨F_cur, ⟨hw.witness, hw.marks_clear.2, hw.arena_nodup, hw.last_learned, hw.dense_zero⟩⟩,
    (fun h => h.elim hw.watch_ok (fun hne => absurd hw.cur_level_zero hne)),
    by dsimp only [Spec.Substitute.SubstM6Mem]; framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' hg' _hw2a hfrm hb' hlen' ⟨F_cur', hsw'⟩ hwok' hl0' hfl' hr hunsat
    hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrm.cfg
  have hsp'' : r = 1#64 → Spec.Probe.ProbeSparseInv F0 h'
      (Proofs.Probe.mergeArrVals Spec.Substitute.substArrs vs' vs) := fun hr1 =>
    probe_sparseInv_build (by decide) (by decide) (by decide) hsw'.witness (hwok' hr1)
      hl0' hsw'.dense_zero (probe_mark_unowned (by decide) hfrm.cfg hw.marks_clear.1)
      hsw'.lit_mark_zero hsw'.arena_nodup (probe_ll_owned (by decide) (by decide) hsw'.last_learned)
      (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  dsimp only [Spec.Substitute.SubstM6Mem] at hm'
  exact hQ r h' ext' _ m' hg' hfrm.cfg
    (probe_hdrBounds_of_cfg hfrm.cfg hb hb'.dense hb'.tmp_len_le hb'.min_clr_len_le
      hb'.extend_len_le)
    (Proofs.Probe.arrLensOk_merge_sub hfrm.cfg hlen' hlen) hfl' hr hunsat hsp''
    (probe_m6_merge hsub (by decide) hfrm.cfg hm')

public theorem probe_backbone_le :
    (Proofs.Probe.probeSparseM6CallSpec [i64] Proofs.Probe.probeEmpFrame).Le
      Spec.Backbone.binaryClausesBackboneSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Backbone.bbTopArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Backbone.bbTopArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  refine ⟨h, F0, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Backbone.bbTopArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hg, hb.dense, hb.caps, fun a ha => hlen a (hsub ha), ⟨F_cur, hw.witness⟩,
      hw.watch_ok, hw.marks_clear.1, hw.arena_nodup, hw.last_learned, hw.dense_zero⟩,
    by framecalc using hm1, ?_⟩
  rintro r h' ext' vs' m' ⟨tok, hfr, _hext, hl0, _hpr, hfl, hlm_eq, hgu_eq, hr, h20⟩ hm'
  rcases tok.witness with ⟨F_cur', hcw'⟩
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hsp'' := probe_sparseInv_build (sub := Spec.Backbone.bbTopArrs) (vs := vs)
    (by decide) (by decide) (by decide) hcw' tok.watch_ok hl0 tok.dense_zero
    (probe_mark_owned (by decide) tok.mrk_zero)
    (fun l hl => by rw [hlm_eq]; exact hw.marks_clear.2 l (hmax ▸ hl))
    tok.arena_nodup (probe_ll_owned (by decide) (by decide) tok.last_learned_wf)
    (by rw [hgu_eq, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' ext' _ m' tok.m6_geom hfr.cfg
    (probe_hdrBounds_keep_lens hfr.cfg hb tok.bounds hfr.tmp_len hfr.min_clr_len hfr.extend_len)
    (Proofs.Probe.arrLensOk_merge_sub hfr.cfg tok.arrs_ok hlen) hfl (Or.imp id Or.inr hr) h20
    hsp'' (probe_m6_merge hsub (by decide) hfr.cfg hm')

public theorem probe_vivify_le :
    Spec.Le (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame)
      Spec.Vivify.vivifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Vivify.vivFullArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Vivify.vivFullArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  refine ⟨F0, F_cur, ext, h, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Vivify.vivFullArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, hb.dense, ⟨hb.red_cap_lt, hb.caps.scratch_cap_lt, hb.caps.delayed_cap_lt⟩,
    fun a ha => hlen a (hsub ha), hw.witness, hw.arena_nodup, hw.watch_ok,
    hw.marks_clear.2, hw.marks_clear.1, hw.dense_zero, by framecalc using hm1, ?_⟩
  intro r ext' h' vs' m' hcfg hg' _hm6 hdb' hlen' ⟨F_cur', hcw'⟩ hnd' hlm' hmrk' hdm' hcl' _hpr
    hfl' htl' hmcl' hext' _har' hrefs' hdw' _hun hr h20 hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsp'' := probe_sparseInv_build (sub := Spec.Vivify.vivFullArrs) (vs := vs)
    (by decide) (by decide) (by decide) hcw' (hdw' hw.watch_ok) hcl' hdm'
    (probe_mark_owned (by decide) hmrk') hlm' hnd'
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => hrefs' ▸ hr) hw.last_learned)
    (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' ext' _ m' hg' hcfg
    (probe_hdrBounds_keep_lens hcfg hb hdb' htl' hmcl' hext')
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hfl' hr h20 hsp''
    (probe_m6_merge hsub (by decide) hcfg hm')

public theorem probe_sweep_le :
    (Proofs.Probe.probeDenseCallSpec [i64, i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Sweep.sweepDenseSpec := by
  rintro ⟨hp, _budget, _tlim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Sweep.sweepVarsArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Sweep.sweepVarsArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
  refine ⟨h, F0, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Sweep.sweepVarsArrs)) vs ⋆
      Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hb.dense, hb.caps.scratch_cap_lt, hb.tmp_len_le, hb.min_clr_len_le⟩,
    ⟨F_cur, hw.witness, hw.cur_level_zero, hw.marks_clear.2, hw.arena_nodup, hw.dense_nz⟩,
    fun a ha => hlen a (hsub ha), hw.swp_sched_len_le, by framecalc using hm1, ?_⟩
  intro r h' vs' m' hfr hcv_ge hfl_le hg' ⟨F_cur', hw'⟩ hlen' hrefs hgu' hr hunsat hm'
  have hcfg : h.CfgEq h' := hfr.hdr.cfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdn'' := probe_denseInv_build (sub := Spec.Sweep.sweepVarsArrs)
    (by decide) (by decide) (by decide) (probe_cw_merge (by decide) hw'.witness)
    hw'.cur_level_zero hw'.dense_nz (probe_mark_unowned (by decide) hcfg hw.marks_clear.1)
    hw'.lit_marks_clear hw'.arena_nodup
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => hrefs ▸ hr) hw.last_learned) hgu'
  rw [Spec.swpSchedRegion_cfgEq hcfg] at hm'
  exact hQ r h' _ m' hcfg
    (probe_hdrBounds_of_cfg hcfg hb hg'.dense hg'.tmp_len_le hg'.min_clr_len_le
      (hfr.hdr.extend_len ▸ hxcap ▸ hb.extend_len_le))
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn''
    (by rw [hcv_ge]; exact Nat.le_refl _) hfl_le (by simp [hr]) hunsat
    (probe_dense_merge hsub (by decide) hcfg (by framecalc using hm'))

public theorem probe_factor_le :
    (Proofs.Probe.probeDenseCallSpec [i64] false Proofs.Probe.probeEmpFrame).Le
      Spec.Factor.factorSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Factor.factorAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm0 : (Spec.Probe.ProbeMem hp h ext vs ⋆
      (Proofs.Probe.probeEmpFrame hp h ⋆ R)) m := by framecalc using hm
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Factor.factorAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m hm0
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
  intro hfb' hlen' ⟨F_cur', hl0w'⟩ hnd' hmz' hlz' hdnz' hcv_le _hal_le har_mono _hte_le hgu23
    hres hm'
  let h' := Spec.Factor.factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
    qf' ql' inc' oom' bva' qcs' qsi' qss' asz' rsz'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hfl' : h'.fuel = h.fuel := by cases h; rfl
  have htmp' : h'.tmp_len = h.tmp_len := by cases h; rfl
  have hmcl' : h'.min_clr_len = h.min_clr_len := by cases h; rfl
  have hexl' : h'.extend_len = h.extend_len := by cases h; rfl
  have hmax' : h'.max_vars = h.max_vars := by cases h; rfl
  have hdn' := probe_denseInv_build (sub := Spec.Factor.factorAllArrs) (vs := vs)
    (by decide) (by decide) (by decide) (probe_l0_merge (by decide) hl0w').toCore0
    hl0w'.cur_level_zero hdnz' (probe_mark_owned (by decide) hmz') hlz' hnd'
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => har_mono _ hr) hw.last_learned)
    (by rw [hgu23, hmax']; exact hw.swp_sched_len_le)
  exact hQ res h' _ m' hcfg
    (probe_hdrBounds_keep_lens hcfg hb hfb'.toDenseHdrBounds htmp' hmcl' hexl')
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn' hcv_le
    (by rw [hfl']; exact Nat.le_refl _) hres (fun h20 => by simp [hres] at h20)
    (probe_dense_merge hsub (by decide) hcfg hm')

end LeanQbe.T.Examples.Kissat.Proofs.Full
