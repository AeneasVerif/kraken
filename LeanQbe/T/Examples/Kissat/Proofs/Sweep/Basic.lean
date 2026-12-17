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
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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
open LeanQbe.T.Examples.Kissat.Proofs.Common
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

public theorem sweepDenseInvW_of_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs' : ArrVals}
    (hl0' : Level0WitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hdm' : h'.dense_mode ≠ 0#64) :
    SweepDenseInvW F0 F_cur h' vs' :=
  ⟨hl0'.toCore0, hl0'.cur_level_zero, hlm', hnd', hdm'⟩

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

/-! ## 4. Shared Sweep Micro-Kit & `O(1)` Array/Header `wp` Combinators -/

public theorem sweep_sub_lt_sub {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1

public theorem sweep_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

public theorem sweep_div2_lt {l n : Nat} (hl : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ hl)

public theorem sweep_lt_2mul {x n : Nat} (hx : x < n) : x < 2 * n :=
  Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left n Nat.zero_lt_two)

public theorem sweep_add_lt_2mul {a b n : Nat} (ha : a ≤ n) (hb : b < n) : a + b < 2 * n := by
  rw [Nat.two_mul]; exact Nat.add_lt_add_of_le_of_lt ha hb

public theorem sweep_lt30_of_db {mv : Nat} (hmv : mv < 2 * dimacsBound) : mv < 2 ^ 30 :=
  Nat.lt_trans hmv (by decide)

public theorem sweep_lt31_of_db {x mv : Nat} (hx : x < mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 31 :=
  Nat.lt_trans hx (Nat.lt_trans hmv (by decide))

public theorem sweep_lt61_of_db {x mv : Nat} (hx : x < mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans hmv (by decide))

public theorem sweep_4mv_lt61 {x mv : Nat} (hx : x < 4 * mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))

public theorem sweep_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : 2 * l + 2 = 2 * (l + 1) := (Nat.mul_add 2 l 1).symm
  exact Nat.lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left (by decide : 1 < 2) (2 * l))
    (by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))

public theorem sweep_2mul_lt_of_lt {a b : Nat} (h : a < b) (c : Nat) (hc : c < 2) :
    2 * a + c < 2 * b :=
  Nat.lt_of_lt_of_le ((Nat.mul_add 2 a 1).symm ▸ Nat.add_lt_add_left hc (2 * a))
    (Nat.mul_le_mul_left 2 h)

public theorem sweep_k6_sub_add_lt {maxV k len : Nat} (hk : k < maxV)
    (hle : 1280 + 2 * maxV ≤ len) : 1280 + maxV + k < len :=
  Nat.lt_of_lt_of_le (by rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.add_lt_add_left hk _) hle

public theorem sweep_comm_1280 (m k : Nat) : 1280 + m + k = m + k + 1280 := by
  rw [Nat.add_comm 1280 m, Nat.add_right_comm]

public theorem sweep_bv64_shl1_32 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := by
  rw [show BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 = BitVec.setWidth 64 x <<< (1 : Nat)
      from rfl, BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide))]

public theorem sweep_bv64_shl1_32_add1 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, sweep_bv64_shl1_32, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide))]

public theorem sweep_bv32_add1_of_lt {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h y.isLt)]

public theorem sweep_bv64_add1_of_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h y.isLt)]

public theorem sweep_bv32_add1_db {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ 2 * mv) (hmv : mv < 2 ^ 30) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hx hn)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two) (by decide)))

public theorem sweep_bv64_addk_cap {x : BitVec 64} {k n cap : Nat}
    (h1 : x.toNat + k ≤ n) (h2 : n ≤ cap) (hcap : cap < 2 * dimacsBound) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  have hlt : x.toNat + k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans hcap (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) hlt), Nat.mod_eq_of_lt hlt]

public theorem sweep_bv32_shl1_props {v : BitVec 32} {cv mv : Nat}
    (hv : v.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (BitVec.setWidth 64 (v <<< 1#32)).toNat = 2 * v.toNat ∧
    (v <<< 1#32).toNat = 2 * v.toNat ∧
    ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 ∧
    (BitVec.setWidth 64 v).toNat = v.toNat ∧ 2 * v.toNat + 1 < 2 * mv := by
  have hv_mv : v.toNat < mv := Nat.lt_of_lt_of_le hv hcv
  have hv30 : v.toNat < 2 ^ 30 := Nat.lt_trans hv_mv (sweep_lt30_of_db hmv)
  have h2v32 : 2 * v.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv30 Nat.zero_lt_two) (by decide)
  have hsh := Common.bv32_shl1_toNat h2v32
  have hsw : v <<< 1#32 = ((v.setWidth 64) <<< 1#64).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [hsh, Common.bv32_lit_bv_even (by rwa [bv32_setWidth64_toNat]), bv32_setWidth64_toNat]
  have hor : ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    rw [hsw, Common.bv32_lit_bv_odd (by rwa [bv32_setWidth64_toNat]), bv32_setWidth64_toNat]
  exact ⟨(bv32_setWidth64_toNat _).trans hsh, hsh, hor, bv32_setWidth64_toNat v,
    sweep_2mul_lt_of_lt hv_mv 1 (by decide)⟩

public theorem sweep_addr_u64 (p i : BitVec 64) {idx : Nat} (hi : i.toNat = idx) :
    p + i * 4#64 = p + BitVec.ofNat 64 (4 * idx) := by
  rw [← hi, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_mul_ofNat]

public theorem sweep_addr_u32 (p : BitVec 64) (i : BitVec 32) {idx : Nat} (hi : i.toNat = idx) :
    p + BitVec.setWidth 64 i * 4#64 = p + BitVec.ofNat 64 (4 * idx) := by
  rw [← hi, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_u32_mul_ofNat]

public theorem sweep_arrVals_set_ne_eq {vs : ArrVals} {b : ArrayFieldTag}
    {xs ys : List (Val b.elemTy)} {a : ArrayFieldTag} (h : a ≠ b) :
    (vs.set b xs).get a = (vs.set b ys).get a := by
  rw [ArrVals.get_set_ne vs h, ArrVals.get_set_ne vs h]

public theorem sweep_arrVals_set_self (vs : ArrVals) (a : ArrayFieldTag) :
    vs.set a (vs a) = vs :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; exact @ArrVals.get_set_self vs b (vs b)
    · exact @ArrVals.get_set_ne vs a b h (vs a)

public theorem sweep_arrVals_set_set (vs : ArrVals) (a : ArrayFieldTag)
    (x y : List (Val a.elemTy)) : (vs.set a x).set a y = vs.set a y :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h
      exact (@ArrVals.get_set_self (vs.set b x) b y).trans (@ArrVals.get_set_self vs b y).symm
    · exact (@ArrVals.get_set_ne (vs.set a x) a b h y).trans
        ((@ArrVals.get_set_ne vs a b h x).trans (@ArrVals.get_set_ne vs a b h y).symm)

public theorem sweep_denseWatchSliceOk_cast {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off1 off2 sz1 sz2 : Nat} (hoff : off1 = off2) (hsz : sz1 = sz2)
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off1 sz1) :
    DenseWatchSliceOk F_cur cv al ar wstk l off2 sz2 :=
  hoff ▸ hsz ▸ h

public theorem sweep_carve1 {arrs : List ArrayFieldTag} (hnd : arrs.Nodup)
    (tag : ArrayFieldTag) (hmem : tag ∈ arrs) (h : FullHdr) (vs : ArrVals) :
    ArrSet h arrs vs = (arrAtom h tag vs ⋆ ArrSet h (arrs.filter (· ≠ tag)) vs) := by
  simpa only [ArrSet.cons, ArrSet.nil, sep_emp, List.mem_singleton] using
    ArrSet.carve (h := h) (as := arrs) (vs := vs) [tag]
      (fun _ hx => (List.mem_singleton.mp hx) ▸ hmem) hnd (by simp)

public theorem sweep_wp_ld_hdr64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h arrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk

public theorem sweep_wp_st_hdr64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hcfg : h.CfgEq h')
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' arrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h arrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [bytes_slice hp h.toBytes off 8 hlen (hblen.symm ▸ (by decide)), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (hp + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  have hpost : (bytes hp h'.toBytes ⋆ (ArrSet h arrs vs ⋆ R))
      (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt) := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) (hblen.symm ▸ (by decide)), sep_assoc]
    exact Mem.storeInt_sep (hp + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
      ⟨hm1, hsliceLen⟩ v.val.toInt
  rw [ArrSet.congr_hdr hcfg] at hpost
  change (Eq (h'.At hp) ⋆ ArrSet h' arrs vs ⋆ R)
    (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt)
  fperm [FullHdr.At, bytes] hpost

public theorem sweep_wp_ld8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h : FullHdr} {hp p i : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {idx : Nat} {k : Val i8 → Expr Val Cont rs}
    (hnd : arrs.Nodup) (hmem : .values ∈ arrs) (hp_eq : p = h.values)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m) (hidx : i.toNat = idx)
    (hi : idx < vs.values.length) (hk : wp Γ Q X (k (vs.values[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (p + i)) k) m := by
  rw [hp_eq]; rw [sweep_carve1 hnd .values hmem] at hm
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ ArrSet h (arrs.filter (· ≠ .values)) vs ⋆ R)) m := by
    fperm [arrAtom] hm
  have hi' : i.toNat < vs.values.length := hidx ▸ hi; have hld := c0_load_array8 hm1 hi'
  have hget : vs.values[i.toNat]'hi' = vs.values[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

public theorem sweep_wp_ld32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h : FullHdr} {hp addr p : BitVec 64} {vs : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat} {k : Val i32 → Expr Val Cont rs}
    (hnd : arrs.Nodup) (tag : ArrayFieldTag) (hmem : tag ∈ arrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  rw [sweep_carve1 hnd tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (arrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have hld := c0_load_array (t := i32) hm1 hi' rfl (by decide)
  have hget : xs[(BitVec.ofNat 64 idx).toNat]'hi' = xs[idx]'hi := by congr 1
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hget, hmul, ← haddr] at hld; exact wp_load_of hld hk

public theorem sweep_wp_st32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h : FullHdr} {hp addr p : BitVec 64} {v : Arg Val i32}
    {vs vs' : ArrVals} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont rs} (hnd : arrs.Nodup) (tag : ArrayFieldTag) (hmem : tag ∈ arrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (hatom' : arrAtom h tag vs' = array (t := i32) p (xs.set idx v.val))
    (hother : ∀ a, a ≠ tag → vs'.get a = vs.get a)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h arrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m := by
  rw [sweep_carve1 hnd tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (arrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm1 hi' rfl (by decide)
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hmul, ← haddr] at hok hm'; rw [hidx_eq] at hm'
  refine ⟨hok, hk _ ?_⟩; rw [sweep_carve1 hnd tag hmem, hatom']
  have hrest : ArrSet h (arrs.filter (· ≠ tag)) vs' = ArrSet h (arrs.filter (· ≠ tag)) vs :=
    ArrSet.congr_vals fun a ha => hother a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrest]
  change (Eq (h.At hp) ⋆ (array (t := i32) p (xs.set idx v.val) ⋆
      ArrSet h (arrs.filter (· ≠ tag)) vs) ⋆ R) (storeMem m i32 addr v.val)
  fperm hm'

public theorem sweep_wp_st32_scr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {arrs : List ArrayFieldTag} {h : FullHdr} {hp addr : BitVec 64} {v : Arg Val i32}
    {vs : ArrVals} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont rs} (hnd : arrs.Nodup) (hmem : .scratch_buf ∈ arrs)
    (haddr : addr = h.scratch_buf + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs (vs.set .scratch_buf xs) ⋆ R) m)
    (hi : idx < xs.length) (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h arrs (vs.set .scratch_buf (xs.set idx v.val)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  sweep_wp_st32 (vs' := vs.set .scratch_buf (xs.set idx v.val)) hnd .scratch_buf hmem rfl rfl
    (fun _ hne => sweep_arrVals_set_ne_eq hne) haddr hm hi hidx61 hk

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
