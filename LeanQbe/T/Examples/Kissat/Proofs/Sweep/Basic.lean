/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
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

open Std.Sat Std.ExtHashMap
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

public theorem sweepHdrBounds_set_tmp_len {h : FullHdr} (hb : SweepHdrBounds h) (v : BitVec 64)
    (hv : v.toNat ≤ h.max_vars.toNat) : SweepHdrBounds (h.set_tmp_len v) :=
  { dense := { hb.dense with max_vars_lt := hb.dense.max_vars_lt }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hv
    min_clr_len_le := hb.min_clr_len_le }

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

public theorem sweepHdrBounds_of_addBinHdr {h : FullHdr} (hb : SweepHdrBounds h)
    (te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
    (hte : te'.toNat ≤ h.cur_vars.toNat) (hwl : wlen'.toNat ≤ h.wcap.toNat)
    (hpr : h.propagated.toNat ≤ te'.toNat) :
    SweepHdrBounds
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') :=
  { dense :=
      { max_vars_lt := hb.dense.max_vars_lt
        arena_cap_lt := hb.dense.arena_cap_lt
        wcap_lt := hb.dense.wcap_lt
        cur_vars_le := hb.dense.cur_vars_le
        arena_len_le := hb.dense.arena_len_le
        wlen_le := hwl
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

public theorem sweepDenseFrame_of_addBinHdr {h : FullHdr}
    (te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
    (hl0 : h.cur_level = 0#64) :
    SweepDenseFrame h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem sweepDenseFrame_of_denseProp {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : DensePropFrame h h' vs vs') (hl0 : h'.cur_level = 0#64) :
    SweepDenseFrame h h' :=
  ⟨hfr.hdr, hfr.arena_len, hfr.first_reducible, hfr.dense_mode, hl0⟩

public theorem arrLensOk_subset {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hlen a (hsub ha)

public theorem arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hlen : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hlen a ha).trans (expectedArrLen_congr_hdr hc a).symm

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

public theorem sweepDenseInvW_of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {lit : BitVec 32}
    (hw : SweepDenseInvW F0 F_cur h vs) (ok : Bool)
    (hfr : SweepDenseFrame h h') (hcv : h'.cur_vars = h.cur_vars) (hwl : h'.wlen = h.wlen)
    (hau : AssignUnitPost F0 F_cur h h' vs vs' lit ok)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk)
    (hlm : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h' vs' :=
  { witness := coreWitnessInv_of_clauseTrailOk_lvl0 hau.ok_post.trail_ok hfr.cur_level_zero
      (hcv ▸ hfr.arena_len ▸ har ▸ hw.witness.arena)
      (hcv ▸ hfr.arena_len ▸ hwl ▸ hfr.dense_mode ▸ har ▸ hwv ▸ hws ▸ hw.witness.watches)
      (hfr.arena_len ▸ har ▸ hw.witness.srch_ok)
    cur_level_zero := hfr.cur_level_zero
    lit_marks_clear := hlm
    arena_nodup := hfr.arena_len ▸ har ▸ hw.arena_nodup
    dense_nz := hfr.dense_mode ▸ hw.dense_nz }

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

public theorem sweepDenseInvW_of_addBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : SweepDenseInvW F0 F_cur h vs) (ret : BitVec 64)
    (hfr : SweepDenseFrame h h') (hcv : h'.cur_vars = h.cur_vars)
    (hab : AddBinPost F0 F_cur h h' vs vs' ret) (har : vs'.arena = vs.arena)
    (hlm : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h' vs' :=
  { witness := coreWitnessInv_of_clauseTrailOk_lvl0 hab.ok.trail_ok hfr.cur_level_zero
      (hcv ▸ hfr.arena_len ▸ har ▸ hw.witness.arena)
      (hcv ▸ hfr.arena_len ▸ hfr.dense_mode ▸ har ▸
        modeWatchesInv_of_bin_extend hw.witness.watches (hcv ▸ hab.ok.layout) hab.watch_ext)
      (hfr.arena_len ▸ har ▸ hw.witness.srch_ok)
    cur_level_zero := hfr.cur_level_zero
    lit_marks_clear := hlm
    arena_nodup := hfr.arena_len ▸ har ▸ hw.arena_nodup
    dense_nz := hfr.dense_mode ▸ hw.dense_nz }

/-! ## 3. `LitEquiv` & `CongReprInv` Helpers -/

public theorem litEquiv_refl (f : CNF Nat) (l : Nat) : LitEquiv f l l := by
  refine ⟨?_, ?_⟩ <;> rw [CNF.entails_clause_def] <;> intro α hα <;>
    simp only [clause_sat_cnfClause_iff, List.mem_cons, List.not_mem_nil, or_false]
  · by_cases h : α (litVar l) = !(litSign l)
    · exact ⟨l, Or.inr rfl, h⟩
    · exact ⟨litNeg l, Or.inl rfl, by
        cases ha : α (litVar l) <;> cases hs : litSign l <;> simp_all⟩
  · by_cases h : α (litVar l) = !(litSign l)
    · exact ⟨l, Or.inl rfl, h⟩
    · exact ⟨litNeg l, Or.inr rfl, by
        cases ha : α (litVar l) <;> cases hs : litSign l <;> simp_all⟩

private theorem evalLitVal_eq_of_litEquiv {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b)
    (α : Nat → Bool) (hα : f.Sat α) : evalLitVal α a = evalLitVal α b := by
  have h1 := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp h.1 α hα)
  have h2 := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp h.2 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨_, hl1, ha⟩; rcases h2 with ⟨_, hl2, hb⟩
  rcases hl1 with h1e | h1e <;> rcases hl2 with h2e | h2e
  · rw [h1e, litVar_litNeg, litSign_litNeg, Bool.not_not] at ha
    rw [h2e] at hb
    exfalso; cases hv : α (litVar a) <;> cases hs : litSign a <;> simp_all
  · rw [h1e, litVar_litNeg, litSign_litNeg, Bool.not_not] at ha
    rw [h2e, litVar_litNeg, litSign_litNeg, Bool.not_not] at hb
    simp only [evalLitVal]; rw [ha, hb]; cases litSign a <;> cases litSign b <;> rfl
  · rw [h1e] at ha; rw [h2e] at hb
    simp only [evalLitVal]; rw [ha, hb]; cases litSign b <;> cases litSign a <;> rfl
  · rw [h1e] at ha; rw [h2e, litVar_litNeg, litSign_litNeg, Bool.not_not] at hb
    exfalso; cases hv : α (litVar b) <;> cases hs : litSign b <;> simp_all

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
        cases hvb : α (litVar b) <;> cases hsb : litSign b <;>
          cases hva : α (litVar a) <;> cases hsa : litSign a <;> simp_all
    · have hEq := h α hα; simp only [evalLitVal] at hEq
      by_cases ha : α (litVar a) = !(litSign a)
      · exact ⟨a, Or.inl rfl, ha⟩
      · refine ⟨litNeg b, Or.inr rfl, ?_⟩
        rw [litVar_litNeg, litSign_litNeg, Bool.not_not]
        cases hva : α (litVar a) <;> cases hsa : litSign a <;>
          cases hvb : α (litVar b) <;> cases hsb : litSign b <;> simp_all

public theorem litEquiv_symm {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f b a :=
  litEquiv_iff_eval.mpr fun α hα => (litEquiv_iff_eval.mp h α hα).symm

public theorem litEquiv_trans {f : CNF Nat} {a b c : Nat}
    (hab : LitEquiv f a b) (hbc : LitEquiv f b c) : LitEquiv f a c :=
  litEquiv_iff_eval.mpr fun α hα =>
    (litEquiv_iff_eval.mp hab α hα).trans (litEquiv_iff_eval.mp hbc α hα)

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
  cases hval : evalLitVal α a <;> simp_all

public theorem congReprInv_init_id (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) (hlen : nlits ≤ repr.length) (hnl : nlits < 2 ^ 32)
    (hid : ∀ l < nlits, repr[l]?.getD 0#32 = BitVec.ofNat 32 l) :
    CongReprInv F_cur nlits repr := by
  refine ⟨⟨hlen, fun l hl => ?_⟩, fun l hl => ?_⟩
  · rw [hid l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hnl)]
    exact Nat.le_refl l
  · rw [hid l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hnl)]
    exact litEquiv_refl _ l

public theorem congReprInv_bind_pair {F_cur : List (List Nat)} {nlits : Nat}
    {repr : List (BitVec 32)} (hinv : CongReprInv F_cur nlits repr)
    (heven : nlits % 2 = 0)
    {ra rb : BitVec 32} (_ha : ra.toNat < nlits) (hb : rb.toNat < nlits)
    (hlt : ra.toNat < rb.toNat) (hne : ra.toNat ≠ rb.toNat ^^^ 1)
    (heq : LitEquiv (cnfOfClauses F_cur) rb.toNat ra.toNat) :
    CongReprInv F_cur nlits
      ((repr.set rb.toNat ra).set (rb.toNat ^^^ 1) (ra ^^^ 1#32)) := by
  have hle : nlits ≤ ((repr.set rb.toNat ra).set (rb.toNat ^^^ 1) (ra ^^^ 1#32)).length := by
    simpa [List.length_set] using hinv.1.1
  have hxor_lt : ∀ x, x < nlits → x ^^^ 1 < nlits := fun x hx => by
    change litNeg x < nlits
    rw [litNeg_eq]; split <;> omega
  have hb1 : rb.toNat ^^^ 1 < nlits := hxor_lt rb.toNat hb
  have hx1 : (ra ^^^ 1#32).toNat = ra.toNat ^^^ 1 := by simp [BitVec.toNat_xor]
  have hle_ra1 : (ra ^^^ 1#32).toNat ≤ rb.toNat ^^^ 1 := by
    rw [hx1]
    change litNeg ra.toNat ≤ litNeg rb.toNat
    change ra.toNat ≠ litNeg rb.toNat at hne
    rw [litNeg_eq rb.toNat] at hne
    rw [litNeg_eq ra.toNat, litNeg_eq rb.toNat]
    split at hne <;> split <;> omega
  have hlen1 : (repr.set rb.toNat ra).length = repr.length := List.length_set
  have hrb1_len : rb.toNat ^^^ 1 < (repr.set rb.toNat ra).length := by
    rw [hlen1]; exact Nat.lt_of_lt_of_le hb1 hinv.1.1
  have hrb_len : rb.toNat < repr.length := Nat.lt_of_lt_of_le hb hinv.1.1
  refine ⟨⟨hle, fun l hl => ?_⟩, fun l hl => ?_⟩
  · by_cases h1 : l = rb.toNat ^^^ 1
    · subst h1
      rw [List.getElem?_set_self hrb1_len, Option.getD_some]
      exact hle_ra1
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h0 : l = rb.toNat
      · subst h0
        rw [List.getElem?_set_self hrb_len, Option.getD_some]
        exact Nat.le_of_lt hlt
      · rw [List.getElem?_set_ne (Ne.symm h0)]
        exact hinv.1.2 l hl
  · by_cases h1 : l = rb.toNat ^^^ 1
    · subst h1
      rw [List.getElem?_set_self hrb1_len, Option.getD_some, hx1]
      exact litEquiv_neg heq
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h0 : l = rb.toNat
      · subst h0
        rw [List.getElem?_set_self hrb_len, Option.getD_some]
        exact heq
      · rw [List.getElem?_set_ne (Ne.symm h0)]
        exact hinv.2 l hl

/-! ## 4. `SweepTmkZero` & `SweepHwmOk` Helpers -/

public theorem sweepTmkZero_set {cv : Nat} {tmk : List (BitVec 32)}
    (ht : SweepTmkZero cv tmk) (v : Nat) : SweepTmkZero cv (tmk.set v 0#32) := by
  intro w hw
  by_cases heq : w = v
  · subst heq
    by_cases hlt : w < tmk.length
    · rw [List.getElem?_set_self hlt, Option.getD_some]
    · have hle : tmk.length ≤ w := Nat.le_of_not_lt hlt
      simp [hle]
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact ht w hw

public theorem sweepHwmOk_ff {h : FullHdr} {gu scr : List (BitVec 32)}
    (hff : gu[swpGuHwm]? = some 0xFFFFFFFF#32) : SweepHwmOk h gu scr := by
  refine ⟨?_, Or.inl hff⟩
  unfold KittenHwmClean; rw [hff]; exact Or.inl rfl

public theorem sweepHwmOk_of_clean_ge {h : FullHdr} {gu scr : List (BitVec 32)}
    (hc : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hge : gu[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ≤
        (gu[swpGuHwm]?.getD 0#32).toNat) : SweepHwmOk h gu scr :=
  ⟨hc, hge⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
