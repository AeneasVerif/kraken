/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Decision + `kissat_assign` Preservation for Vivify (`Proofs.Vivify.VivDecide`)

`viv_decide_assign`: the vivify decision step (`frame_trail[nlvl] := trail_end`,
`frame_dec[nlvl] := lit`, `cur_level := nlvl`, `kissat_assign(h, lit, -1)`) preserves
`DenseHdrBounds`, `ArrLensOk _ vivFullArrs`, and `CoreWitnessInv` (via
`decide_preserves_coreWitness`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Proofs.Decide
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- `CoreWitnessInv` only reads `9` arrays and `7` header fields. -/
public theorem viv_core_congr {F0 : CNF Nat} {F_cur : List (List Nat)} {h h' : FullHdr}
    {A B : ArrVals} (hw : CoreWitnessInv F0 F_cur h A)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hin : h'.inconsistent = h.inconsistent)
    (e1 : B.values = A.values) (e2 : B.level = A.level) (e3 : B.reason = A.reason)
    (e4 : B.trail = A.trail) (e5 : B.trail_pos = A.trail_pos)
    (e6 : B.frame_trail = A.frame_trail) (e7 : B.arena = A.arena)
    (e8 : B.watch_vec = A.watch_vec) (e9 : B.watch_stk = A.watch_stk) :
    CoreWitnessInv F0 F_cur h' B := by
  have hw' : CoreWitnessInv F0 F_cur h B := by
    cases A; cases B
    simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9
    subst e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact
      { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound,
        arena := hw.arena, watches := hw.watches, cur_level_le := hw.cur_level_le,
        trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup,
        vals_domain := hw.vals_domain, vals_neg_iff := hw.vals_neg_iff,
        trail_vals_true := hw.trail_vals_true, vals_pos_on_trail := hw.vals_pos_on_trail,
        vals_lvl_le := hw.vals_lvl_le, dec_earliest := hw.dec_earliest,
        levels_inhabited := hw.levels_inhabited, vals_level0_sound := hw.vals_level0_sound,
        trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none,
        frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono,
        frame_trail_before_lt := hw.frame_trail_before_lt, reason_inv := hw.reason_inv,
        reason_lit_mem := hw.reason_lit_mem, srch_ok := hw.srch_ok }
  exact
    { ext_sound := hcv ▸ hw'.ext_sound
      inconsistent_sound := hin ▸ hw'.inconsistent_sound
      arena := hcv ▸ hal ▸ hw'.arena
      watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw'.watches
      cur_level_le := hcl ▸ hte ▸ hw'.cur_level_le
      trail_lits_lt := hte ▸ hcv ▸ hw'.trail_lits_lt
      trail_vars_nodup := hte ▸ hw'.trail_vars_nodup
      vals_domain := hcv ▸ hw'.vals_domain
      vals_neg_iff := hcv ▸ hw'.vals_neg_iff
      trail_vals_true := hte ▸ hw'.trail_vals_true
      vals_pos_on_trail := hcv ▸ hte ▸ hw'.vals_pos_on_trail
      vals_lvl_le := hcv ▸ hcl ▸ hw'.vals_lvl_le
      dec_earliest := hte ▸ hw'.dec_earliest
      levels_inhabited := hcl ▸ hte ▸ hw'.levels_inhabited
      vals_level0_sound := hcv ▸ hw'.vals_level0_sound
      trail_pos_inv := hte ▸ hw'.trail_pos_inv
      vals_level0_rsn_none := hcv ▸ hw'.vals_level0_rsn_none
      frame_trail_lt := hcl ▸ hte ▸ hw'.frame_trail_lt
      frame_trail_mono := hcl ▸ hw'.frame_trail_mono
      frame_trail_before_lt := hcl ▸ hw'.frame_trail_before_lt
      reason_inv := hte ▸ hcv ▸ hal ▸ hw'.reason_inv
      reason_lit_mem := hte ▸ hw'.reason_lit_mem
      srch_ok := hal ▸ hw'.srch_ok }

/-- An unassigned literal's even sibling is unassigned. -/
private theorem viv_val0_even {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) {lit : Nat}
    (hlit : lit < 2 * h.cur_vars.toNat) (hval0 : vs.values[lit]?.getD 0#8 = 0#8) :
    vs.values[2 * (lit / 2)]?.getD 0#8 = 0#8 := by
  have h2 : 2 * (lit / 2) < 2 * h.cur_vars.toNat := by omega
  rcases (by omega : lit = 2 * (lit / 2) ∨ lit = 2 * (lit / 2) + 1) with he | ho
  · rw [← he]; exact hval0
  · have hx1 : 2 * (lit / 2) ^^^ 1 = lit := by
      change litNeg (2 * (lit / 2)) = lit; rw [litNeg_eq]; split <;> omega
    have hx2 : lit ^^^ 1 = 2 * (lit / 2) := by
      change litNeg lit = _; rw [litNeg_eq]; split <;> omega
    rcases hw.vals_domain _ h2 with h0 | h1 | hff
    · exact h0
    · have := (hw.vals_neg_iff lit hlit).mpr (by rw [hx2]; exact h1)
      rw [hval0] at this; cases this
    · have := (hw.vals_neg_iff _ h2).mp hff
      rw [hx1, hval0] at this; cases this

public theorem viv_decide_assign {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {lit : BitVec 32}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hval0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    let nlvl := h.cur_level + 1#64
    let h1 := h.set_cur_level nlvl
    let vs1 : ArrVals :=
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat lit }
    let h' := assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
    let vs' := assignVals h1 vs1 lit 0xFFFFFFFF#32
    nlvl.toNat = h.cur_level.toNat + 1 ∧ nlvl.toNat ≤ h.max_vars.toNat ∧
    h.trail_end.toNat < h.cur_vars.toNat ∧
    DenseHdrBounds h' ∧ h.CfgEq h' ∧ ArrLensOk h' vivFullArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' := by
  intro nlvl h1 vs1 h' vs'
  have hmx := hbd.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hbd.cur_vars_le
  have hcvpos : 0 < h.cur_vars.toNat := by omega
  let vs0 : ArrVals :=
    { vs with
      frame_dec := List.replicate (expectedArrLen h .frame_dec) 0#32
      q_prev := List.replicate (expectedArrLen h .q_prev) 0#32
      glue_used := List.replicate (expectedArrLen h .glue_used) 0 }
  have hsub0 : ∀ a ∈ decideArrs,
      a ∉ [ArrayFieldTag.frame_dec, .q_prev, .glue_used] → a ∈ vivFullArrs := by decide
  have hlen0 : ArrLensOk h decideArrs vs0 := fun a ha => by
    by_cases hx : a ∈ [ArrayFieldTag.frame_dec, .q_prev, .glue_used]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact List.length_replicate ..
    · have := hlen a (hsub0 a ha hx)
      cases a <;> first | exact absurd ha (by decide) | exact this | exact absurd (by decide) hx
  have hw0 : CoreWitnessInv F0 F_cur h vs0 :=
    viv_core_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfd0 : DecideFrameDecOk h vs0.frame_dec := fun L _ _ => by
    have h0 : ((List.replicate (expectedArrLen h .frame_dec) (0#32))[L]?.getD 0#32) = 0#32 := by
      rw [List.getElem?_replicate]; split <;> rfl
    show ((List.replicate _ (0#32))[L]?.getD 0#32).toNat < _
    rw [h0]; show 0 < _; omega
  have hph : vs'.phases.length = h.max_vars.toNat := by
    show (assignVals h1 vs1 lit _).phases.length = _
    unfold assignVals; dsimp only
    split <;> (try simp only [List.length_set]) <;> exact hlen .phases (by decide)
  have hres := decide_preserves_coreWitness (vs := vs0) (v := lit.toNat / 2) (lit := lit)
    (flags' := vs.flags) (phases' := vs'.phases) (unass' := h'.unassigned)
    (rng' := h.rng_state) (hl' := h.heap_len) (qsi' := h.q_search_idx)
    (qss' := h.q_search_stamp) hbd hlen0 hw0 hfd0 (hlen .flags (by decide)) hph (by omega)
    (viv_val0_even hw hlit hval0) (by omega)
  obtain ⟨hbd2, -, hw2, -, -, hte_lt, hnl⟩ := hres
  have hcl := hw.cur_level_le; have hte := hbd.trail_end_le
  have hnl1 : nlvl.toNat = h.cur_level.toNat + 1 := bv64_add1_toNat (by omega)
  have hcfg : h.CfgEq h' := by cases h; rfl
  refine ⟨hnl1, hnl, hte_lt, ⟨hbd2.max_vars_lt, hbd2.arena_cap_lt, hbd2.wcap_lt,
    hbd2.cur_vars_le, hbd2.arena_len_le, hbd2.wlen_le, hbd2.trail_end_le, hbd2.propagated_le⟩,
    hcfg, ?_, ?_⟩
  · refine viv_arrLensOk_of_cfgEq hcfg (viv_arrLensOk_with_tag hlen fun a _ => ?_)
    cases a <;> dsimp only [vs', vs1, assignVals, ArrVals.get, ArrayFieldTag.elemTy, Val] <;>
      first
      | rfl
      | simp only [List.length_set]
      | (split <;> (try simp only [List.length_set]) <;> rfl)
  · refine viv_core_congr hw2 rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl ?_ rfl rfl rfl
    · show (assignVals h1 vs1 lit _).reason = _
      simp only [assignVals, ite_self]; rfl
    · show vs.frame_trail.set _ (h.trail_end.setWidth 32) =
        vs.frame_trail.set _ (BitVec.ofNat 32 h.trail_end.toNat)
      congr 1

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
