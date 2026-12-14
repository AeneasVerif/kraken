/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers & Invariants for `Proofs.Sweep` (`Proofs.Sweep.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `FullMem`,
zero `public section`. Extends `Proofs.Dense.Basic`, `Proofs.Forward.Basic`, and
`Proofs.Kitten.K2Base` with:
1. Pure `SweepHdrBounds`, `SweepDenseFrame`, and `ArrLensOk` preservation lemmas.
2. `SweepCoreInvW` / `SweepDenseInvW` congruence & update lemmas.
3. `LitEquiv`, `CongReprWf`, `CongReprInv`, and `SweepEqBufOk` preservation lemmas.
4. `SweepTmkZero` and `SweepHwmOk` helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. `SweepHdrBounds`, `SweepDenseFrame`, & `ArrLensOk` Helpers -/

public theorem sweepHdrBounds_set_fuel {h : FullHdr} (hb : SweepHdrBounds h) (v : BitVec 64) :
    SweepHdrBounds (h.set_fuel v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_oom {h : FullHdr} (hb : SweepHdrBounds h) (v : BitVec 64) :
    SweepHdrBounds (h.set_oom v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_inconsistent {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) : SweepHdrBounds (h.set_inconsistent v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_sweep_cnt {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) : SweepHdrBounds (h.set_sweep_cnt v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_wusable {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) : SweepHdrBounds (h.set_wusable v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_num_binary {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) : SweepHdrBounds (h.set_num_binary v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_arena_garbage {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) : SweepHdrBounds (h.set_arena_garbage v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_set_wlen {h : FullHdr} (hb : SweepHdrBounds h)
    (v : BitVec 64) (hv : v.toNat ≤ h.wcap.toNat) : SweepHdrBounds (h.set_wlen v) :=
  { dense := { hb.dense with wlen_le := hv }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_of_assignUnitHdr {h : FullHdr} (hb : SweepHdrBounds h)
    (te' prop' cl' unass' unfl' inc' ta' ba' qsi' qss' qf' ql' hl' : BitVec 64)
    (hte : te'.toNat ≤ h.cur_vars.toNat) (hpr : prop'.toNat ≤ te'.toNat) :
    SweepHdrBounds
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' qsi' qss' qf' ql' hl') :=
  { dense :=
      { max_vars_lt := hb.dense.max_vars_lt
        arena_cap_lt := hb.dense.arena_cap_lt
        wcap_lt := hb.dense.wcap_lt
        cur_vars_le := hb.dense.cur_vars_le
        arena_len_le := hb.dense.arena_len_le
        wlen_le := hb.dense.wlen_le
        trail_end_le := hte
        propagated_le := hpr }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

public theorem sweepHdrBounds_of_denseProp {h h' : FullHdr} {vs vs' : ArrVals}
    (hb : SweepHdrBounds h) (hfr : DensePropFrame h h' vs vs') (hb' : DenseHdrBounds h') :
    SweepHdrBounds h' :=
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
  { dense := hb'
    scratch_cap_lt := hsc ▸ hb.scratch_cap_lt
    tmp_len_le := by rw [hfr.hdr.tmp_len, hmv]; exact hb.tmp_len_le
    min_clr_len_le := by rw [hfr.hdr.min_clr_len, hmv]; exact hb.min_clr_len_le }

public theorem sweepDenseFrame_set_fuel {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_fuel v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_oom {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_oom v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_inconsistent {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_inconsistent v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_sweep_cnt {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_sweep_cnt v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_wusable {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_wusable v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_num_binary {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_num_binary v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_arena_garbage {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_arena_garbage v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_set_wlen {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (v : BitVec 64) : SweepDenseFrame h (h.set_wlen v) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_of_assignUnitHdr {h : FullHdr}
    (te' prop' cl' unass' unfl' inc' ta' ba' qsi' qss' qf' ql' hl' : BitVec 64)
      (hcl0 : cl' = 0#64) :
    SweepDenseFrame h
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' qsi' qss' qf' ql' hl') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hcl0⟩

public theorem sweepDenseFrame_of_denseProp {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DensePropFrame h h' vs vs') (hl0 : h'.cur_level = 0#64) :
    SweepDenseFrame h h' :=
  ⟨hfr.hdr, hfr.arena_len, hfr.first_reducible, hfr.dense_mode, hl0⟩

public theorem arrLensOk_subset {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hlen a (hsub ha)

export LeanQbe.T.Examples.Kissat.Proofs.Lib (arrLensOk_congr_hdr)

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hlen : ArrLensOk h as vs) (t : ArrayFieldTag) (xs : List (Val t.elemTy))
    (hx : xs.length = expectedArrLen h t) : ArrLensOk h as (vs.set t xs) := by
  intro a ha
  by_cases hta : a = t
  · subst hta; simpa [ArrVals.get_set_self] using hx
  · rw [ArrVals.get_set_ne vs hta xs]; exact hlen a ha

public theorem arrLensOk_merge {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h')
    (hlen_as : ArrLensOk h as vs) (hlen_sub : ArrLensOk h' sub vs')
    (hout : ∀ a, a ∉ sub → vs' a = vs a) : ArrLensOk h' as vs' := by
  intro a ha
  by_cases hmem : a ∈ sub
  · exact hlen_sub a hmem
  · rw [hout a hmem, expectedArrLen_congr_hdr hcfg a]; exact hlen_as a ha

/-! ## 2. `SweepCoreInvW` & `SweepDenseInvW` Helpers -/

public theorem sweepCoreInvW_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : SweepCoreInvW F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl0 : h'.cur_level = 0#64) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    SweepCoreInvW F0 F_cur h' vs' :=
  { witness := coreWitnessInv_congr hw.witness hcv hal hwl hdm (hcl0.trans hw.cur_level_zero.symm)
      hte hinc hva hlv hrs htr htp hft har hwv hws
    cur_level_zero := hcl0
    arena_nodup := hal ▸ har ▸ hw.arena_nodup
    dense_nz := hdm ▸ hw.dense_nz }

public theorem sweepDenseInvW_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : SweepDenseInvW F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl0 : h'.cur_level = 0#64) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hlm : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h' vs' :=
  { witness := coreWitnessInv_congr hw.witness hcv hal hwl hdm (hcl0.trans hw.cur_level_zero.symm)
      hte hinc hva hlv hrs htr htp hft har hwv hws
    cur_level_zero := hcl0
    lit_marks_clear := hlm
    arena_nodup := hal ▸ har ▸ hw.arena_nodup
    dense_nz := hdm ▸ hw.dense_nz }

/-- `hft0`-free lift of `Level0WitnessInv` to `CoreWitnessInv` (the `L = 0` frame-trail
entries are guarded by `if L = 0 then 0`, so no `frame_trail[0]` bound is needed). -/
theorem level0WitnessInv_toCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 hpos => by
        have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ hpos => by
        have := hw.lvl_zero j hj; omega
      levels_inhabited := fun L h1 hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

public theorem sweepDenseInvW_of_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs' : ArrVals}
    (hl0' : Level0WitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hdm' : h'.dense_mode ≠ 0#64) :
    SweepDenseInvW F0 F_cur h' vs' :=
  ⟨level0WitnessInv_toCore hl0', hl0'.cur_level_zero, hlm', hnd', hdm'⟩

public theorem sweepDenseInvW_unsat_of_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : SweepDenseInvW F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.witness.ext_sound.2 (hw.witness.inconsistent_sound hinc)

public theorem sweepCoreInvW_unsat_of_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : SweepCoreInvW F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.witness.ext_sound.2 (hw.witness.inconsistent_sound hinc)

public theorem sweepCoreInvW_of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {lit : BitVec 32}
    (hw : SweepCoreInvW F0 F_cur h vs) (ok : Bool)
    (hfr : SweepDenseFrame h h') (hcv : h'.cur_vars = h.cur_vars) (hwl : h'.wlen = h.wlen)
    (hau : AssignUnitPost F0 F_cur h h' vs vs' lit ok)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) :
    SweepCoreInvW F0 F_cur h' vs' :=
  { witness := coreWitnessInv_of_clauseTrailOk_lvl0 hau.ok_post.trail_ok hfr.cur_level_zero
      (hcv ▸ hfr.arena_len ▸ har ▸ hw.witness.arena)
      (hcv ▸ hfr.arena_len ▸ hwl ▸ hfr.dense_mode ▸ har ▸ hwv ▸ hws ▸ hw.witness.watches)
      (hfr.arena_len ▸ har ▸ hw.witness.srch_ok)
    cur_level_zero := hfr.cur_level_zero
    arena_nodup := hfr.arena_len ▸ har ▸ hw.arena_nodup
    dense_nz := hfr.dense_mode ▸ hw.dense_nz }

/-! ## 3. `LitEquiv` & `CongReprInv` Helpers -/

public theorem litEquiv_refl (f : CNF Nat) (l : Nat) : LitEquiv f l l := by
  refine ⟨?_, ?_⟩ <;> rw [CNF.entails_clause_def] <;> intro α hα <;>
    simp only [clause_sat_cnfClause_iff, List.mem_cons, List.not_mem_nil, or_false]
  · by_cases h : α (litVar l) = !(litSign l)
    · exact ⟨l, Or.inr rfl, h⟩
    · refine ⟨litNeg l, Or.inl rfl, ?_⟩
      rw [litVar_litNeg, litSign_litNeg, Bool.not_not]
      revert h; cases α (litVar l) <;> cases litSign l <;> decide
  · by_cases h : α (litVar l) = !(litSign l)
    · exact ⟨l, Or.inl rfl, h⟩
    · refine ⟨litNeg l, Or.inr rfl, ?_⟩
      rw [litVar_litNeg, litSign_litNeg, Bool.not_not]
      revert h; cases α (litVar l) <;> cases litSign l <;> decide

private theorem evalLitVal_eq_of_litEquiv {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b)
    (α : Nat → Bool) (hα : f.Sat α) : evalLitVal α a = evalLitVal α b := by
  have h1 := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp h.1 α hα)
  have h2 := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp h.2 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨_, hl1, ha⟩; rcases h2 with ⟨_, hl2, hb⟩
  rcases hl1 with h1e | h1e <;> rcases hl2 with h2e | h2e
  · rw [h1e, litVar_litNeg, litSign_litNeg, Bool.not_not] at ha
    rw [h2e] at hb
    exfalso; revert ha hb; cases α (litVar a) <;> cases litSign a <;> decide
  · rw [h1e, litVar_litNeg, litSign_litNeg, Bool.not_not] at ha
    rw [h2e, litVar_litNeg, litSign_litNeg, Bool.not_not] at hb
    simp only [evalLitVal]; rw [ha, hb]; cases litSign a <;> cases litSign b <;> rfl
  · rw [h1e] at ha; rw [h2e] at hb
    simp only [evalLitVal]; rw [ha, hb]; cases litSign b <;> cases litSign a <;> rfl
  · rw [h1e] at ha; rw [h2e, litVar_litNeg, litSign_litNeg, Bool.not_not] at hb
    exfalso; revert ha hb; cases α (litVar b) <;> cases litSign b <;> decide

public theorem litEquiv_iff_eval {f : CNF Nat} {a b : Nat} :
    LitEquiv f a b ↔ ∀ α : Nat → Bool, f.Sat α → evalLitVal α a = evalLitVal α b := by
  constructor
  · exact evalLitVal_eq_of_litEquiv
  · intro h
    refine ⟨?_, ?_⟩ <;> rw [CNF.entails_clause_def] <;> intro α hα <;>
      simp only [clause_sat_cnfClause_iff, List.mem_cons, List.not_mem_nil, or_false]
    · have hEq := h α hα; simp only [evalLitVal] at hEq
      by_cases hb : α (litVar b) = !(litSign b)
      · exact ⟨b, Or.inr rfl, hb⟩
      · refine ⟨litNeg a, Or.inl rfl, ?_⟩
        rw [litVar_litNeg, litSign_litNeg, Bool.not_not]
        revert hEq hb
        cases α (litVar b) <;> cases litSign b <;>
          cases α (litVar a) <;> cases litSign a <;> decide
    · have hEq := h α hα; simp only [evalLitVal] at hEq
      by_cases ha : α (litVar a) = !(litSign a)
      · exact ⟨a, Or.inl rfl, ha⟩
      · refine ⟨litNeg b, Or.inr rfl, ?_⟩
        rw [litVar_litNeg, litSign_litNeg, Bool.not_not]
        revert hEq ha
        cases α (litVar a) <;> cases litSign a <;>
          cases α (litVar b) <;> cases litSign b <;> decide

public theorem litEquiv_symm {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f b a :=
  litEquiv_iff_eval.mpr fun α hα => (litEquiv_iff_eval.mp h α hα).symm

public theorem litEquiv_neg {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f (a ^^^ 1) (b ^^^ 1) :=
  litEquiv_iff_eval.mpr fun α hα => by
    have heq := litEquiv_iff_eval.mp h α hα
    simp only [show ∀ x : Nat, x ^^^ 1 = litNeg x from fun _ => rfl, evalLitVal_litNeg, heq]

public theorem litEquiv_contra_unsat {f : CNF Nat} {a : Nat}
    (h : LitEquiv f a (a ^^^ 1)) : f.Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  have heq := litEquiv_iff_eval.mp h α hα
  rw [show a ^^^ 1 = litNeg a from rfl, evalLitVal_litNeg] at heq
  revert heq; cases evalLitVal α a <;> decide

public theorem congReprInv_init_id (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) (hlen : nlits ≤ repr.length) (hnl : nlits < 2 ^ 32)
    (hid : ∀ l < nlits, repr[l]?.getD 0#32 = BitVec.ofNat 32 l) :
    CongReprInv F_cur nlits repr := by
  refine ⟨⟨hlen, fun l hl => ?_⟩, fun l hl => ?_⟩
  · rw [hid l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hnl)]
    exact Nat.le_refl l
  · rw [hid l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hnl)]
    exact litEquiv_refl _ l

/-! ## 4. `SweepTmkZero` & `SweepHwmOk` Helpers -/

end LeanQbe.T.Examples.Kissat.Proofs.Sweep

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Internal

public theorem sweepApplyCoreArrs_nodup : sweepApplyCoreArrs.Nodup := by decide

public theorem sweepConeArrs_nodup : sweepConeArrs.Nodup := by decide

public theorem sweepSimArrs_nodup : sweepSimArrs.Nodup := by decide

public theorem sweepUnitsArrs_nodup : sweepUnitsArrs.Nodup := by decide

public theorem sweepClassesArrs_nodup : sweepClassesArrs.Nodup := by decide

public theorem sweepElsArArrs_nodup : sweepElsArArrs.Nodup := by decide

public theorem sweepVarArrs_nodup : sweepVarArrs.Nodup := by decide

public theorem sweepScheduleArrs_nodup : sweepScheduleArrs.Nodup := by decide

public theorem sweepCollectCandsArrs_nodup : sweepCollectCandsArrs.Nodup := by decide

public theorem sweepVarsArrs_nodup : sweepVarsArrs.Nodup := by decide

public theorem assignUnitArrs_sub_sweepApplyCore : assignUnitArrs ⊆ sweepApplyCoreArrs := by decide

public theorem assignUnitArrs_sub_sweepUnits : assignUnitArrs ⊆ sweepUnitsArrs := by decide

public theorem assignUnitArrs_sub_sweepElsAr : assignUnitArrs ⊆ sweepElsArArrs := by decide

public theorem addBinRawArrs_sub_sweepClasses : addBinRawArrs ⊆ sweepClassesArrs := by decide

public theorem sweepApplyCoreArrs_sub_sweepUnits : sweepApplyCoreArrs ⊆ sweepUnitsArrs := by decide

public theorem sweepApplyCoreArrs_sub_sweepClasses :
    sweepApplyCoreArrs ⊆ sweepClassesArrs := by decide

public theorem sweepRefinePartStackArrs_sub_sweepUnits :
    sweepRefinePartStackArrs ⊆ sweepUnitsArrs := by decide

public theorem sweepRefinePartStackArrs_sub_sweepClasses :
    sweepRefinePartStackArrs ⊆ sweepClassesArrs := by decide

public theorem sweepElsArArrs_sub_sweepClasses : sweepElsArArrs ⊆ sweepClassesArrs := by decide

public theorem densePropArrs_sub_sweepVars : densePropArrs ⊆ sweepVarsArrs := by decide

public theorem sweepConeArrs_sub_sweepVar : sweepConeArrs ⊆ sweepVarArrs := by decide

public theorem sweepSimArrs_sub_sweepVar : sweepSimArrs ⊆ sweepVarArrs := by decide

public theorem sweepUnitsArrs_sub_sweepVar : sweepUnitsArrs ⊆ sweepVarArrs := by decide

public theorem sweepClassesArrs_sub_sweepVar : sweepClassesArrs ⊆ sweepVarArrs := by decide

public theorem sweepScheduleArrs_sub_sweepVars : sweepScheduleArrs ⊆ sweepVarsArrs := by decide

public theorem sweepCollectCandsArrs_sub_sweepVars :
    sweepCollectCandsArrs ⊆ sweepVarsArrs := by decide

public theorem sweepVarArrs_sub_sweepVars : sweepVarArrs ⊆ sweepVarsArrs := by decide

namespace SweepDenseFrame

public theorem refl {h : FullHdr} (hl0 : h.cur_level = 0#64) : SweepDenseFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, hl0⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : SweepDenseFrame h₁ h₂) (h₂₃ : SweepDenseFrame h₂ h₃) : SweepDenseFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.cur_level_zero⟩

end SweepDenseFrame

/-- Project `SweepValsSound` from `CoreWitnessInv` at `h.cur_level = 0#64`. -/
public theorem sweepValsSound_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) :
    SweepValsSound F_cur h.cur_vars.toNat vs.values :=
  let hl := hw.toLevel0 hl0
  { domain := hl.vals_domain
    false_sound := fun l hl_lt hf =>
      hl.vals_level0_sound _ (Spec.Dense.xor1_lt_two_mul hl_lt) ((hl.vals_neg_iff l hl_lt).mp hf) }

/-- Project `SweepCoreInvW` from `SweepDenseInvW`. -/
public theorem SweepDenseInvW.toCoreInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs) :
    SweepCoreInvW F0 F_cur h vs :=
  ⟨hd.witness, hd.cur_level_zero, hd.arena_nodup, hd.dense_nz⟩

/-- Combine `SweepCoreInvW` and `lit_marks_clear` into `SweepDenseInvW`. -/
public theorem SweepCoreInvW.toDenseInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : SweepCoreInvW F0 F_cur h vs)
    (hlm : ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h vs :=
  ⟨hc.witness, hc.cur_level_zero, hlm, hc.arena_nodup, hc.dense_nz⟩

/-- Pure `SweepKittenHdr` preservation under `FullHdr.CfgEq` and `SweepHdrBounds`. -/
public theorem sweepKittenHdr_of_frame {h h' : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) (hb : SweepHdrBounds h') (hcfg : h.CfgEq h') :
    SweepKittenHdr h' hp :=
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  ⟨hb, hsc ▸ hk.2⟩

/-- Pure `SweepHdrGeom` preservation under `FullHdr.CfgEq` and `SweepHdrBounds`. -/
public theorem sweepHdrGeom_of_frame {h h' : FullHdr} {hp : BitVec 64}
    (_hg : SweepHdrGeom h hp) (hb : SweepHdrBounds h') (_hcfg : h.CfgEq h') :
    SweepHdrGeom h' hp :=
  hb

/-- Project `SweepHdrBounds` from `SweepKittenHdr`. -/
public theorem SweepKittenHdr.toBounds {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) : SweepHdrBounds h :=
  hk.1

/-- Project `kittenMinScr ≤ h.scratch_cap.toNat` from `SweepKittenHdr`. -/
public theorem SweepKittenHdr.scr_ge {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) : kittenMinScr ≤ h.scratch_cap.toNat :=
  hk.2

end LeanQbe.T.Examples.Kissat.Spec.Sweep
