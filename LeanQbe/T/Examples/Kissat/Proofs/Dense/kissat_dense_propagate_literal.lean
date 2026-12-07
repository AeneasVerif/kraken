/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_dense_propagate_literal`
(`Proofs.Dense.kissat_dense_propagate_literal`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private abbrev DplRest : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private theorem dpl_idx_mul4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpl_idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpl_idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpl_mem_carve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL densePropArrs vsL ⋆ F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseProp_scan] at hm
  simpa only [sep_assoc] using hm

private theorem dpl_mem_uncarve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ ArrSet hL densePropArrs vsL ⋆ F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseProp_scan]
  simpa only [sep_assoc] using hm

private theorem dpl_slice_trans {F_cur : List (List Nat)} {h hL h1 : FullHdr}
    {vs vsL vs1 : ArrVals} {nl p rem : Nat}
    (hfrL : DensePropFrame h hL vs vsL) (hfr1 : DensePropFrame h h1 vs vs1)
    (hs : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl p rem) :
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
      nl p rem := by
  have hrefs : arenaClauseRefs vs1.arena h.arena_len.toNat =
      arenaClauseRefs vsL.arena h.arena_len.toNat := by
    have h1 := hfr1.arena_refs; rw [hfr1.arena_len] at h1
    have h2 := hfrL.arena_refs; rw [hfrL.arena_len] at h2
    exact h1.trans h2.symm
  exact denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p)
    (Nat.le_refl _) (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) hs

private theorem dpl_conflict_exit {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL hC : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (huns : (cnfOfClauses F_cur).Unsat)
    (hmC : (Eq (hC.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mC)
    (hC_eq : hC.CfgEq hL ∧ hC.cur_vars = hL.cur_vars ∧ hC.tmp_len = hL.tmp_len ∧
      hC.min_clr_len = hL.min_clr_len ∧ hC.extend_len = hL.extend_len ∧
      hC.delayed_len = hL.delayed_len ∧ hC.d.cur = hL.d.cur ∧ hC.d.val = hL.d.val ∧
      hC.arena_len = hL.arena_len ∧ hC.wlen = hL.wlen ∧ hC.fuel = hL.fuel ∧
      hC.dense_mode = hL.dense_mode ∧ hC.cur_level = hL.cur_level ∧
      hC.trail_end = hL.trail_end ∧ hC.propagated = hL.propagated ∧ hC.inconsistent = 1#64)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    Q (false, ()) mC := by
  obtain ⟨hcfgC, hcv, htl, hmcl, hel, hdl, hdc, hdv, hal, hwl, hfl, hdm, hcl, hte, hpr, hinc⟩ :=
    hC_eq
  have hcfgHC : h.CfgEq hC := hfrL.hdr.cfg.trans hcfgC.symm
  have hfrC : DensePropFrame h hC vs vsL :=
    ⟨⟨hcfgHC, hcv.trans hfrL.hdr.cur_vars, htl.trans hfrL.hdr.tmp_len,
      hmcl.trans hfrL.hdr.min_clr_len, hel.trans hfrL.hdr.extend_len,
      hdl.trans hfrL.hdr.delayed_len, hdc.trans hfrL.hdr.d_cur, hdv.trans hfrL.hdr.d_val⟩,
     hal.trans hfrL.arena_len, hwl.trans hfrL.wlen, hfl.trans hfrL.fuel,
     hdm.trans hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, by rw [hal]; exact hfrL.arena_refs,
     hfrL.arena_tail⟩
  have hmv : hC.max_vars = hL.max_vars := congrArg FullHdrCfg.max_vars hcfgC.symm
  have hac : hC.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hcfgC.symm
  have hwc : hC.wcap = hL.wcap := congrArg FullHdrCfg.wcap hcfgC.symm
  have hbC : DenseHdrBounds hC :=
    ⟨by rw [hmv]; exact hbL.max_vars_lt, by rw [hac]; exact hbL.arena_cap_lt,
     by rw [hwc]; exact hbL.wcap_lt, by rw [hcv, hmv]; exact hbL.cur_vars_le,
     by rw [hal, hac]; exact hbL.arena_len_le, by rw [hwl, hwc]; exact hbL.wlen_le,
     by rw [hte, hcv]; exact hbL.trail_end_le, by rw [hpr, hte]; exact hbL.propagated_le⟩
  have hlenC : ArrLensOk hC densePropArrs vsL := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfgC.symm]; exact hlenL a ha
  have hwC : Level0WitnessInv F0 F_cur hC vsL :=
    ⟨hcl.trans hwL.cur_level_zero, by rw [hcv]; exact hwL.ext_sound, fun _ => huns,
     by rw [hcv, hal]; exact hwL.arena, by rw [hcv, hal, hwl, hdm]; exact hwL.watches,
     by rw [hte, hcv]; exact hwL.trail_lits_lt, by rw [hte]; exact hwL.trail_vars_nodup,
     by rw [hcv]; exact hwL.vals_domain, by rw [hcv]; exact hwL.vals_neg_iff,
     by rw [hte]; exact hwL.trail_vals_true, by rw [hcv]; exact hwL.vals_lvl_zero,
     by rw [hcv]; exact hwL.vals_level0_sound, by rw [hte]; exact hwL.trail_pos_inv,
     by rw [hcv]; exact hwL.vals_level0_rsn_none, by rw [hal]; exact hwL.srch_ok⟩
  refine hQ false hC vsL mC hfrC hbC hlenC hwC (by rw [hal]; exact hndL) (hpr.trans hprL)
    (by rw [hte]; exact hteL) (fun _ => ⟨hwL.ext_sound.2 huns, by rw [hinc]; decide⟩)
    (fun hf => by cases hf) ?_
  rw [hF hp hL hC ⟨hcfgC.symm, hcv, htl, hmcl, hel, hdl, hdc, hdv⟩ hte] at hmC
  exact dpl_mem_uncarve hcfgHC hmC

private theorem dpl_assign_pre {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {u : BitVec 32}
    {Q : Tup Val [] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (hincL : hL.inconsistent = h.inconsistent)
    (hu_lt : u.toNat < 2 * hL.cur_vars.toNat) (hu0 : vsL.values[u.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m)
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 densePropArrs vs1 →
      Level0WitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.propagated = h.propagated → h.trail_end.toNat ≤ h1.trail_end.toNat →
      h1.inconsistent = h.inconsistent →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DplRest vs1 ⋆ F hp h1 ⋆ R) m1 →
      Q () m1) :
    assignAtLevelSpecWith F (hp, u, 0xFFFFFFFF#32, 0#32, ()) m Q X := by
  have hte_lt : hL.trail_end.toNat < hL.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hwL hu_lt hu0
  refine ⟨hL, vsL, R, hbL, hlenL, hu_lt, hte_lt, hu0, rfl, dpl_mem_uncarve hfrL.hdr.cfg hm, ?_⟩
  intro flags' phases' unass' unfl' qsi' qss' qf' ql' hl' qp' qn' hp' ps' m1
    hfl_len hph_len hqp_len hqn_len hhp_len hps_len v h1 vs1 hm1
  obtain ⟨hb1, hlen1, hw1⟩ := level0WitnessInv_assignLvl0_deact hbL hlenL hwL hu_lt hu0 hent
    hfl_len hph_len hqp_len hqn_len hhp_len hps_len unass' unfl' qsi' qss' qf' ql' hl'
  have hmv := hbL.max_vars_lt; unfold dimacsBound at hmv; have hcv := hbL.cur_vars_le
  have hte_inc : (hL.trail_end + 1#64).toNat = hL.trail_end.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hfr1 : DensePropFrame h h1 vs vs1 :=
    ⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.wlen, hfrL.fuel,
     hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, hfrL.arena_refs, hfrL.arena_tail⟩
  exact hK h1 vs1 m1 hfr1 hb1 hlen1 hw1 hndL hprL
    (by change h.trail_end.toNat ≤ (hL.trail_end + 1#64).toNat; omega) hincL
    (dpl_mem_carve hfr1.hdr.cfg hm1)

private theorem dpl_mark_garb_step {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {cr : BitVec 32} {ag' : BitVec 64} {m' : Mem 64}
    {Goal : Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hcr_lt : cr.toNat < vsL.arena.length)
    (hm' : (Eq ((hL.set_arena_garbage ag').At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena (vsL.arena.set cr.toNat (vsL.arena[cr.toNat]'hcr_lt |||
        0x00080000#32)) ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m')
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 densePropArrs vs1 →
      Level0WitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.propagated = hL.propagated → h1.trail_end = hL.trail_end →
      h1.inconsistent = hL.inconsistent →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DplRest vs1 ⋆ F hp h1 ⋆ R) m' →
      Goal m') :
    Goal m' := by
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have halen : hL.arena_len.toNat ≤ vsL.arena.length := by have := hbL.arena_len_le; omega
  obtain ⟨hrefs, hw1, hnd1⟩ := level0WitnessInv_markGarb halen hwL hcr_mem ag'
  have hhdr : arenaHdr vsL.arena cr.toNat = vsL.arena[cr.toNat]'hcr_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  let h1 := hL.set_arena_garbage ag'
  let ar1 := vsL.arena.set cr.toNat (arenaHdr vsL.arena cr.toNat ||| 0x00080000#32)
  let vs1 := { vsL with arena := ar1 }
  refine hK h1 vs1
    ⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.wlen, hfrL.fuel,
      hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, hrefs.trans hfrL.arena_refs,
      fun idx hi => by
        have hb := (arenaScanRefs_mem_bounds hcr_mem).2; rw [hfrL.arena_len] at hb
        exact (List.getElem?_set_ne (by omega)).trans (hfrL.arena_tail idx hi)⟩
    { hbL with } ?_ hw1 (hnd1 hndL) rfl rfl rfl ?_
  · intro a ha
    cases a with
    | arena =>
      change (vsL.arena.set _ _).length = hL.arena_cap.toNat
      rw [List.length_set]; exact har_len
    | _ => exact hlenL _ ha
  · have hrest : ArrSet h DplRest vs1 = ArrSet h DplRest vsL :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest, ← hF hp hL h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl]
    simpa only [hhdr, h1, vs1, ar1] using hm'

private theorem dpl_bin_prep {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {wstk wstkL : List (BitVec 32)}
    {nl : BitVec 32} {p end64 : BitVec 64}
    (hwstk_eq : wstkL = wstk) (hend_le : end64.toNat ≤ wstk.length)
    (hwstk_bd : wstk.length < 2 ^ 61)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk nl.toNat p.toNat (end64.toNat - p.toNat))
    (hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl.toNat ^^^ 1]))
    (hp_lt : p.toNat < end64.toNat)
    (hbin : (wstkL[(p * 4#64).toNat / 4]'(by rw [dpl_idx_mul4 p (by omega), hwstk_eq]; omega) &&&
      0x80000000#32) ≠ 0#32) :
    let w0 := wstkL[(p * 4#64).toNat / 4]'(by rw [dpl_idx_mul4 p (by omega), hwstk_eq]; omega)
    (p + 1#64).toNat = p.toNat + 1 ∧
    end64.toNat - (p + 1#64).toNat < end64.toNat - p.toNat ∧
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar wstk nl.toNat (p + 1#64).toNat
      (end64.toNat - (p + 1#64).toNat) := by
  have hp_stk : p.toNat < wstkL.length := by rw [hwstk_eq]; omega
  have hidx_p := dpl_idx_mul4 p (by omega)
  let w0 := wstkL[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
  have hw0_at : wstk[p.toNat]? = some w0 := by
    rw [← hwstk_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
  obtain ⟨_, hot_lt, hbin_ent, hslice1⟩ := denseSlice_step_bin hslice (by omega) hw0_at hbin
  have hot_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(w0 &&& 0x7FFFFFFF#32).toNat]) := by
    simpa only [↓reduceIte] using dense_resolve_bin_unit hbin_ent (Or.inl rfl) hnl_ent
  have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hp1_eq, by omega, hot_lt, hot_ent, denseSlice_congr hp1_eq.symm (by omega) hslice1⟩

private theorem dpl_occ_skip {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {wstk wstkL : List (BitVec 32)}
    {nl : BitVec 32} {p end64 : BitVec 64}
    (hwstk_eq : wstkL = wstk) (hend_le : end64.toNat ≤ wstk.length)
    (hwstk_bd : wstk.length < 2 ^ 61)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk nl.toNat p.toNat (end64.toNat - p.toNat))
    (hp_lt : p.toNat < end64.toNat)
    (hocc : (wstkL[(p * 4#64).toNat / 4]'(by rw [dpl_idx_mul4 p (by omega), hwstk_eq]; omega) &&&
      0x80000000#32) = 0#32) :
    (p + 1#64 + 1#64).toNat ≤ end64.toNat ∧
    end64.toNat - (p + 1#64 + 1#64).toNat < end64.toNat - p.toNat ∧
    DenseWatchSliceOk F_cur cv al ar wstk nl.toNat (p + 1#64 + 1#64).toNat
      (end64.toNat - (p + 1#64 + 1#64).toNat) := by
  have hp_stk : p.toNat < wstkL.length := by rw [hwstk_eq]; omega
  have hidx_p := dpl_idx_mul4 p (by omega)
  have hw0_at : wstk[p.toNat]? = some (wstkL[(p * 4#64).toNat / 4]'(by
      rw [hidx_p]; exact hp_stk)) := by
    rw [← hwstk_eq, List.getElem?_eq_getElem hp_stk]; simp only [hidx_p]
  obtain ⟨_, h2rem, _, _, _, _, hslice2⟩ := denseSlice_step_occ hslice (by omega) hw0_at hocc
  have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, denseSlice_congr hp2_eq.symm (by omega) hslice2⟩

private abbrev DplScanInv (cv cr csz : Nat) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (sat : Bool) (nf u ii : BitVec 32) : Prop :=
  ii.toNat ≤ csz ∧ nf.toNat ≤ 1 ∧
  (sat = false → nf.toNat = 0 → ∀ k < ii.toNat,
    vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
  (sat = false → nf.toNat = 1 →
    u.toNat < 2 * cv ∧ vals[u.toNat]?.getD 0#8 = 0#8 ∧
    ∀ k < ii.toNat, (ar[cr + 3 + k]?.getD 0#32).toNat ≠ u.toNat →
      vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)

private theorem dpl_all_false_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr : Nat}
    (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hall : ∀ k < arenaClauseSize vsL.arena cr,
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat :=
  dense_clause_all_false_unsat hwL (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
      rw [← heq]; exact hall k hk

private theorem dpl_one_unass_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr u : Nat}
    (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hoth : ∀ k < arenaClauseSize vsL.arena cr,
      (vsL.arena[cr + 3 + k]?.getD 0#32).toNat ≠ u →
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [u]) :=
  dense_clause_one_unass_entails hwL (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl hne => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
      rw [← heq] at hne ⊢; exact hoth k hk hne

private theorem dpl_scan_step_zero {cv cr csz : Nat} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)}
    {nf u ii cl : BitVec 32}
    (hinv : DplScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1).toNat = ii.toNat + 1)
    (hnf_le1 : ¬ 1 < (nf + 1).toNat)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl)
    (hcl_lt : cl.toNat < 2 * cv) (hcl0 : vals[cl.toNat]?.getD 0#8 = 0#8) :
    DplScanInv cv cr csz ar vals false (nf + 1) cl (ii + 1) := by
  have hnf_le := hinv.2.1
  have hnf1 : (nf + 1).toNat = nf.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnf_z : nf.toNat = 0 := by omega
  refine ⟨by rw [hni]; omega, by omega, fun _ h0 => by omega,
    fun _ _ => ⟨hcl_lt, hcl0, fun k hk hne => ?_⟩⟩
  by_cases hki : k < ii.toNat
  · exact hinv.2.2.1 rfl hnf_z k hki
  · have hke : k = ii.toNat := by rw [hni] at hk; omega
    subst hke; rw [hcl_eq] at hne; exact absurd rfl hne

private theorem dpl_scan_step_neg {cv cr csz : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {nf u ii cl : BitVec 32}
    (hinv : DplScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1).toNat = ii.toNat + 1)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl)
    (hcl_neg : vals[cl.toNat]?.getD 0#8 = 0xFF#8) :
    DplScanInv cv cr csz ar vals false nf u (ii + 1) := by
  refine ⟨by rw [hni]; omega, hinv.2.1, fun _ h0 k hk => ?_, fun _ h1 => ?_⟩
  · by_cases hki : k < ii.toNat
    · exact hinv.2.2.1 rfl h0 k hki
    · have hke : k = ii.toNat := by rw [hni] at hk; omega
      subst hke; rw [hcl_eq]; exact hcl_neg
  · obtain ⟨hu, hvu, hoth⟩ := hinv.2.2.2 rfl h1
    refine ⟨hu, hvu, fun k hk hne => ?_⟩
    by_cases hki : k < ii.toNat
    · exact hoth k hki hne
    · have hke : k = ii.toNat := by rw [hni] at hk; omega
      subst hke; rw [hcl_eq]; exact hcl_neg

private abbrev dplScanAst (arenaPtr valuesPtr nlits : BitVec 64) (cr csz : BitVec 32)
    (J : Cont [Ty.bool, i32, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js : Tup Cont [[i32, i32, i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32, i32, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_1.snd.snd.fst, Arg.var csz, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 3, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_1.snd.snd.fst, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.var p_3.fst, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.group
                (fun (_ : Tup Cont [[Ty.bool, i32, i32]]) =>
                  Blocks.cons
                    (fun (p : Tup Val [Ty.bool, i32, i32]) =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_1.snd.snd.fst, Arg.imm 1, ()) } fun p_4 =>
                      Expr.jump Js.fst
                        (Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p_4.fst, ()))
                    Blocks.nil)
                fun (Js_2 : Tup Cont [[Ty.bool, i32, i32]]) =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                    args := (Arg.var p.fst, Arg.var nlits, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var valuesPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.load i8 (Arg.var p.fst) fun ld_1 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_1, ()) } fun p_4 =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                      args := (Arg.var p_4.fst, Arg.var p.fst, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump (J, ()).fst
                      (Arg.imm true, Arg.var p_1.fst, Arg.var p_1.snd.fst,
                        Arg.var p_1.snd.snd.fst, ()))
                    (Expr.group
                      (fun (_ : Tup Cont [[i32, i32]]) =>
                        Blocks.cons
                          (fun (p : Tup Val [i32, i32]) => Expr.jump Js_2.fst
                            (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))
                          Blocks.nil)
                      fun (Js_3 : Tup Cont [[i32, i32]]) =>
                      Expr.let_
                        { sig := [i32], code := OpCode.trunc 32 8,
                          args := (Arg.imm 0, ()) } fun p =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var ld_1, ()) } fun p_4 =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var p.fst, ()) } fun p =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                          args := (Arg.var p_4.fst, Arg.var p.fst, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p_4 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp .ugt i32 Ty.bool rfl,
                            args := (Arg.var p_4.fst, Arg.imm 1, ()) } fun p =>
                        Expr.jnz (Arg.var p.fst)
                          (Expr.jump (J, ()).fst
                            (Arg.imm false, Arg.var p_4.fst, Arg.var ld,
                              Arg.var p_1.snd.snd.fst, ()))
                          (Expr.jump Js_3.fst (Arg.var p_4.fst, Arg.var ld, ())))
                        (Expr.jump Js_3.fst (Arg.var p_1.fst, Arg.var p_1.snd.fst, ()))))
                  (Expr.jump Js_2.fst (Arg.imm false, Arg.var p_1.fst, Arg.var p_1.snd.fst, ())))
            (Expr.jump (J, ()).fst
              (Arg.imm false, Arg.var p_1.fst, Arg.var p_1.snd.fst,
                Arg.var p_1.snd.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 4294967295, Arg.imm 0, ())

private theorem dpl_scan_loop_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (arenaPtr valuesPtr nlits : BitVec 64) (cr csz : BitVec 32)
    (J : Cont [.bool, i32, i32, i32]) (cv : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (R_scan : Mem 64 → Prop) (ml : Mem 64)
    (hnlits : nlits.toNat = 2 * cv) (hvals_le : 2 * cv ≤ vals.length)
    (har_bd : ar.length < 2 ^ 61) (hbd_cr : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hlits_lt : ∀ (k : Nat) (hk : k < csz.toNat),
      (ar[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr)).toNat < 2 * cv)
    (hdom : ∀ l < 2 * cv,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hm_scan : (array (t := i8) valuesPtr vals ⋆ array (t := i32) arenaPtr ar ⋆ R_scan) ml)
    (hScanDone : ∀ xs mS,
      (match xs with
      | (sat, nf, u, _, ()) => mS = ml ∧
        (sat = false → nf.toNat ≤ 1 → DplScanInv cv cr.toNat csz.toNat ar vals sat nf u csz)) →
      J xs mS) :
    wp Γ Q X (dplScanAst arenaPtr valuesPtr nlits cr csz J) ml := by
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  unfold dplScanAst
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (nf, u, ii, ()) m1 => m1 = ml ∧ DplScanInv cv cr.toNat csz.toNat ar vals false nf u ii)
    (fun (_, _, ii, ()) _ => csz.toNat - ii.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, by change 0 ≤ csz.toNat; omega, by change 0 ≤ 1; omega,
          fun _ _ k hk => by omega, fun _ h1 => by cases h1⟩
  · rintro _ ⟨nf, u, ii, ⟨⟩⟩ m1 ⟨rfl, hinv⟩ hIn
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_lt : ii.toNat < csz.toNat := by assumption
          have hii_ar : cr.toNat + 3 + ii.toNat < ar.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hbd_cr
          have hidx_i := dpl_idx_add3_zext_mul4 (cr.setWidth 64) ii (by omega)
          have hcl_lt := hlits_lt ii.toNat hii_lt
          let cl := ar[((cr.setWidth 64 + 3#64 + ii.setWidth 64) * 4#64).toNat / 4]'(by
            rw [hidx_i, hcr_n]; exact hii_ar)
          have hcl_eq : cl = ar[cr.toNat + 3 + ii.toNat]'hii_ar := by
            simp only [cl, hidx_i, hcr_n]
          have hcl_get : ar[cr.toNat + 3 + ii.toNat]?.getD 0#32 = cl := by
            rw [List.getElem?_eq_getElem hii_ar, Option.getD_some, hcl_eq]
          have hcl_lt' : cl.toNat < 2 * cv := by rw [hcl_eq]; exact hcl_lt
          have hcl_bd : cl.toNat < vals.length := Nat.lt_of_lt_of_le hcl_lt' hvals_le
          have hcl_n : (cl.setWidth 64).toNat = cl.toNat := bv32_setWidth64_toNat cl
          have hni : (ii + 1).toNat = ii.toNat + 1 := by have := csz.isLt; bv_omega
          have hidx_raw : (cr.toNat + 3 + ii.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              cr.toNat + 3 + ii.toNat := by
            rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hcl_raw : ar[(cr.toNat + 3 + ii.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
              (by rw [hidx_raw]; exact hii_ar) = cl := by
            rw [hcl_eq]; congr 1
          have hdom_cl := hdom cl.toNat hcl_lt'
          rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some] at hdom_cl
          refine wp_join_group (ts := [.bool, i32, i32])
            (fun (_, nf', u', ()) m2 => m2 = m1 ∧
              DplScanInv cv cr.toNat csz.toNat ar vals false nf' u' (ii + 1#32)) ?_ ?_
          · rintro _ ⟨_, nf', u', ⟨⟩⟩ m2 ⟨rfl, hinv'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  change csz.toNat - (ii + 1#32).toNat < csz.toNat - ii.toNat
                  rw [show (ii + 1#32).toNat = ii.toNat + 1 from hni]; omega
              · ftactic => exact ⟨rfl, hinv'⟩
          · intro _ hNext
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, fun hf => by cases hf⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, i32])
                    (fun (nf', u', ()) m3 => m3 = m1 ∧
                      DplScanInv cv cr.toNat csz.toNat ar vals false nf' u' (ii + 1#32)) ?_ ?_
                  · rintro _ ⟨nf', u', ⟨⟩⟩ m3 ⟨rfl, hinv'⟩
                    rw [Blocks.get_here]
                    exact hNext (false, nf', u', ()) m3 ⟨rfl, hinv'⟩
                  · intro _ hNext3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hgt : 1 < (nf + 1).toNat := by assumption
                          exact ⟨rfl, fun _ hle => by omega⟩
                      · ftactic =>
                          have hcl0 : vals[cl.toNat]?.getD 0#8 = 0#8 := by
                            have h0 : (vals[cl.toNat]'hcl_bd).signExtend 32 = 0#32 := by
                              have : (vals[(ar[(cr.toNat + 3 + ii.toNat) % 2 ^ 64 *
                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                  (by rw [hidx_raw]; exact hii_ar)).toNat]'
                                  (by rw [hcl_raw]; exact hcl_bd)).signExtend 32 = 0#32 := by
                                assumption
                              simpa only [hcl_raw] using this
                            rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                            exact (bv8_sext32_eq0_iff hdom_cl).mp h0
                          exact ⟨rfl, dpl_scan_step_zero hinv hii_lt hni (by assumption)
                            hcl_get hcl_lt' hcl0⟩
                      · ftactic =>
                          have hcl_neg : vals[cl.toNat]?.getD 0#8 = 0xFF#8 := by
                            have hnp : (BitVec.ofNat 32 0).slt
                                ((vals[cl.toNat]'hcl_bd).signExtend 32) = false := by
                              have : (BitVec.ofNat 32 0).slt ((vals[(ar[(cr.toNat + 3 + ii.toNat) %
                                  2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                  (by rw [hidx_raw]; exact hii_ar)).toNat]'
                                  (by rw [hcl_raw]; exact hcl_bd)).signExtend 32) = false := by
                                assumption
                              simpa only [hcl_raw] using this
                            have hne0 : (vals[cl.toNat]'hcl_bd).signExtend 32 ≠ 0#32 := by
                              have : (vals[(ar[(cr.toNat + 3 + ii.toNat) % 2 ^ 64 *
                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                  (by rw [hidx_raw]; exact hii_ar)).toNat]'
                                  (by rw [hcl_raw]; exact hcl_bd)).signExtend 32 ≠ 0#32 := by
                                assumption
                              simpa only [hcl_raw] using this
                            rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                            exact bv8_dom_neg_of_not_pos_ne0 hdom_cl (by rw [hnp]; decide) hne0
                          exact ⟨rfl, dpl_scan_step_neg hinv hii_lt hni hcl_get hcl_neg⟩
      · ftactic =>
          have hge : ¬ ii.toNat < csz.toNat := by assumption
          have hieq : ii = csz := by have := hinv.1; exact BitVec.eq_of_toNat_eq (by omega)
          subst hieq; exact ⟨rfl, fun _ _ => hinv⟩

private abbrev DplStateOk (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (hL : FullHdr) (vsL : ArrVals) (ml : Mem 64) : Prop :=
  DensePropFrame h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL densePropArrs vsL ∧
  Level0WitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
  hL.propagated = h.propagated ∧ h.trail_end.toNat ≤ hL.trail_end.toNat ∧
  hL.inconsistent = h.inconsistent ∧
  (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
    array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
    array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) ml

private abbrev DplRestNoFlags : List ArrayFieldTag :=
  [.level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private theorem dpl_hdrFrame_decClauseCountHdr (h : FullHdr) (hdr : BitVec 32) :
    DenseHdrFrame h (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
  · simp [h1, DenseHdrFrame.refl]
  · by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
    · by_cases h3 : 0#64 < h.num_redundant
      · simp [h1, h2, h3, FullHdr.set_num_redundant]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]
    · by_cases h3 : 0#64 < h.num_irred
      · simp [h1, h2, h3, FullHdr.set_num_irred]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]

private theorem dpl_dec_clause_count_pres {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {hdr0 : BitVec 32} {mD : Mem 64}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hmD : (Eq ((decClauseCountHdr hL hdr0).At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mD) :
    let hD := decClauseCountHdr hL hdr0
    DensePropFrame h hD vs vsL ∧ DenseHdrBounds hD ∧ ArrLensOk hD densePropArrs vsL ∧
    Level0WitnessInv F0 F_cur hD vsL ∧ hD.arena_len = hL.arena_len ∧
    hD.propagated = hL.propagated ∧ hD.trail_end = hL.trail_end ∧
    hD.inconsistent = hL.inconsistent ∧
    (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hD ⋆ R) mD := by
  intro hD
  have hhd := dpl_hdrFrame_decClauseCountHdr hL hdr0
  have hred : ∀ x, DensePropFrame h (hL.set_num_redundant x) vs vsL ∧
      DenseHdrBounds (hL.set_num_redundant x) ∧
      Level0WitnessInv F0 F_cur (hL.set_num_redundant x) vsL ∧
      (hL.set_num_redundant x).arena_len = hL.arena_len ∧
      (hL.set_num_redundant x).propagated = hL.propagated ∧
      (hL.set_num_redundant x).trail_end = hL.trail_end ∧
      (hL.set_num_redundant x).inconsistent = hL.inconsistent := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_redundant]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.wlen, hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk,
      hfrL.arena_refs, hfrL.arena_tail⟩,
      { hbL with }, { hwL with cur_level_zero := hwL.cur_level_zero },
      rfl, rfl, rfl, rfl⟩
  have hirr : ∀ x, DensePropFrame h (hL.set_num_irred x) vs vsL ∧
      DenseHdrBounds (hL.set_num_irred x) ∧
      Level0WitnessInv F0 F_cur (hL.set_num_irred x) vsL ∧
      (hL.set_num_irred x).arena_len = hL.arena_len ∧
      (hL.set_num_irred x).propagated = hL.propagated ∧
      (hL.set_num_irred x).trail_end = hL.trail_end ∧
      (hL.set_num_irred x).inconsistent = hL.inconsistent := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_irred]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.wlen, hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk,
      hfrL.arena_refs, hfrL.arena_tail⟩,
      { hbL with }, { hwL with cur_level_zero := hwL.cur_level_zero },
      rfl, rfl, rfl, rfl⟩
  have ⟨hfrD, hbD, hwD, halD, hprD, hteD, hincD⟩ :
      DensePropFrame h hD vs vsL ∧ DenseHdrBounds hD ∧
      Level0WitnessInv F0 F_cur hD vsL ∧ hD.arena_len = hL.arena_len ∧
      hD.propagated = hL.propagated ∧ hD.trail_end = hL.trail_end ∧
      hD.inconsistent = hL.inconsistent := by
    dsimp only [hD, decClauseCountHdr]
    repeat' split
    all_goals first | exact ⟨hfrL, hbL, hwL, rfl, rfl, rfl, rfl⟩ | exact hred _ | exact hirr _
  have hlenD : ArrLensOk hD densePropArrs vsL := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := hL) (h' := hD) hhd.cfg]
    exact hlenL a ha
  refine ⟨hfrD, hbD, hlenD, hwD, halD, hprD, hteD, hincD, ?_⟩
  dsimp only [hD] at hmD ⊢; rw [← hF hp hL hD hhd hteD]; exact hmD

private abbrev dplMarkElimAst (hp flPtr arenaPtr valuesPtr : BitVec 64) (cr csz : BitVec 32)
    (Jdone : Cont []) : Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_2 : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_67 : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_67.fst, Arg.var csz, ()) } fun p_68 =>
          Expr.jnz (Arg.var p_68.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) }
              fun p_69 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_69.fst, Arg.imm 3, ()) } fun p_70 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_67.fst, ()) }
              fun p_71 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_70.fst, Arg.var p_71.fst, ()) } fun p_72 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_72.fst, Arg.imm 4, ()) } fun p_73 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_73.fst, ()) } fun p_74 =>
            Expr.load i32 (Arg.var p_74.fst) fun ld_14 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var ld_14, Arg.imm 1, ()) } fun p_75 =>
            Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_67.fst, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js_2.fst (Arg.var p.fst, ()))
                  Blocks.nil)
              fun (Js : Tup Cont [[]]) =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_75.fst, ()) }
              fun p_76 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 776, ()) }
              fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld_15 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p_76.fst, Arg.var ld_15, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_75.fst, ()) }
                fun p =>
              Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                fun p_77 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p.fst, Arg.var p_77.fst, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var valuesPtr, Arg.var p.fst, ()) } fun p =>
              Expr.load i8 (Arg.var p.fst) fun ld =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                fun p_78 =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
                fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                  args := (Arg.var p_78.fst, Arg.var p.fst, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_75.fst, ()) }
                  fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var flPtr, Arg.var p.fst, ()) } fun p =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_75.fst, ()) }
                  fun p_79 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_79.fst, Arg.imm 4, ()) } fun p_80 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var flPtr, Arg.var p_80.fst, ()) } fun p_81 =>
                Expr.load i32 (Arg.var p_81.fst) fun ld =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.or i32,
                    args := (Arg.var ld, Arg.imm 16, ()) } fun p_82 =>
                Expr.store (Arg.var p_82.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
                (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
            (Expr.jump Jdone ()))
        Blocks.nil)
    fun (Js_2 : Tup Cont [[i32]]) => Expr.jump Js_2.fst (Arg.imm 0, ())

private theorem dpl_mark_elim_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (Q : Post [.bool]) (X : XPost) (hp : BitVec 64) (h hD : FullHdr)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (cr csz : BitVec 32) (Jdone : Cont []) (mD : Mem 64)
    (hfrD : DensePropFrame h hD vs vsL) (hbD : DenseHdrBounds hD)
    (hlenD : ArrLensOk hD densePropArrs vsL) (hwD : Level0WitnessInv F0 F_cur hD vsL)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (hmD : (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hD ⋆ R) mD)
    (hDone : ∀ (vs1 : ArrVals) (m1 : Mem 64),
      vs1.arena = vsL.arena →
      DensePropFrame h hD vs vs1 → ArrLensOk hD densePropArrs vs1 →
      Level0WitnessInv F0 F_cur hD vs1 → ArenaVarsNodup hD.arena_len.toNat vs1.arena →
      (Eq (hD.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DplRest vs1 ⋆ F hp hD ⋆ R) m1 →
      Jdone () m1)
    (hndD : ArenaVarsNodup hD.arena_len.toNat vsL.arena) :
    wp Γ Q X (dplMarkElimAst hp hD.flags h.arena h.values cr csz Jdone) mD := by
  have hmvD := hbD.max_vars_lt; have hacD := hbD.arena_cap_lt
  have hcvD := hbD.cur_vars_le; have halD := hbD.arena_len_le
  unfold dimacsBound at hmvD hacD
  have har_len : vsL.arena.length = hD.arena_cap.toNat := hlenD .arena (by decide)
  have hvals_len : vsL.values.length = 2 * hD.max_vars.toNat := hlenD .values (by decide)
  have hfl_len : vsL.flags.length = hD.max_vars.toNat := hlenD .flags (by decide)
  have hcr_wf := hwD.arena.refs_wf cr.toNat hcr_mem
  have hbd_cr : cr.toNat + 3 + csz.toNat ≤ vsL.arena.length := by rw [hcsz_eq]; omega
  have hfl_ptr : hD.flags = h.flags := congrArg FullHdrCfg.flags hfrD.hdr.cfg
  have hmD_carve : (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) hD.flags vsL.flags ⋆
      ArrSet h DplRestNoFlags vsL ⋆ F hp hD ⋆ R) mD := by
    change (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆
      (array (t := i32) h.flags vsL.flags ⋆ ArrSet h DplRestNoFlags vsL) ⋆ F hp hD ⋆ R) mD at hmD
    rw [← hfl_ptr] at hmD
    framecalc
  clear hmD
  let Inv : (BitVec 32 × ArrVals) → Mem 64 → Prop := fun (mi, vsS) ml =>
    mi.toNat ≤ csz.toNat ∧
    vsS.values = vsL.values ∧ vsS.watch_vec = vsL.watch_vec ∧
    vsS.watch_stk = vsL.watch_stk ∧ vsS.arena = vsL.arena ∧
    ArrSet h DplRestNoFlags vsS = ArrSet h DplRestNoFlags vsL ∧
    vsS.flags.length = hD.max_vars.toNat ∧
    ArrLensOk hD densePropArrs vsS ∧
    Level0WitnessInv F0 F_cur hD vsS ∧
    (Eq (hD.At hp) ⋆ array (t := i8) h.values vsS.values ⋆
      array (t := i32) h.watch_vec vsS.watch_vec ⋆ array (t := i32) h.watch_stk vsS.watch_stk ⋆
      array (t := i32) h.arena vsS.arena ⋆ array (t := i32) hD.flags vsS.flags ⋆
      ArrSet h DplRestNoFlags vsS ⋆ F hp hD ⋆ R) ml
  unfold dplMarkElimAst
  refine wp_while_state1 (α := BitVec 32 × ArrVals) (t := i32) (fun st => st.1)
    (fun st => csz.toNat - st.1.toNat) Inv ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hIn (0#32, vsL) mD ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, hfl_len, hlenD,
          hwD, hmD_carve⟩
  · rintro _ ⟨mi, vsS⟩ ml
      ⟨hmi_le, hvs_eq, hwv_eq, hws_eq, har_eq, hrest_eq, hflS_len, hlenS, hwS, hmS⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmi_lt : mi.toNat < csz.toNat := by assumption
          have hmi_ar : cr.toNat + 3 + mi.toNat < vsS.arena.length := by rw [har_eq]; omega
          have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
          have hidx_k := dpl_idx_add3_zext_mul4 (cr.setWidth 64) mi (by rw [hcr_n]; omega)
          have hmi_inc : (mi + 1#32).toNat = mi.toNat + 1 := by
            have := csz.isLt; bv_omega
          have hlt_dec : csz.toNat - (mi + 1#32).toNat < csz.toNat - mi.toNat := by
            rw [hmi_inc]; omega
          refine wp_join_group (ts := []) (fun _ mN => ∃ vsN, Inv (mi + 1#32, vsN) mN) ?_ ?_
          · rintro _ ⟨⟩ mN ⟨vsN, hinvN⟩
            rw [Blocks.get_here]
            exact hLoop (mi + 1#32, vsN) mN hlt_dec hinvN
          · intro _ hNext
            let ml32 := vsS.arena[((cr.setWidth 64 + 3#64 + mi.setWidth 64) * 4#64).toNat / 4]'
              (by rw [hidx_k, hcr_n]; exact hmi_ar)
            let mv := ml32 >>> 1#32
            have hmv_n : (mv.setWidth 64).toNat = mv.toNat := bv32_setWidth64_toNat mv
            have hidx_raw : (cr.toNat + 3 + mi.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                cr.toNat + 3 + mi.toNat := by
              rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
              omega
            have hml_eq : ml32 = vsL.arena[cr.toNat + 3 + mi.toNat]'(by
                rw [← har_eq]; exact hmi_ar) := by
              simp only [ml32, hidx_k, hcr_n, har_eq]
            have hml_raw :
                vsS.arena[(cr.toNat + 3 + mi.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                  (by rw [hidx_raw]; exact hmi_ar) = ml32 := by
              rw [hml_eq]; congr 1
            have hmv_lt : mv.toNat < hD.cur_vars.toNat := by
              have hmi_arL : cr.toNat + 3 + mi.toNat < vsL.arena.length := by
                rw [← har_eq]; exact hmi_ar
              have hm_lit := (arenaClauseLits_mem_iff (by rw [← hcsz_eq]; exact hbd_cr)).mpr
                ⟨mi.toNat, by rw [← hcsz_eq]; exact hmi_lt, by
                  rw [List.getElem?_eq_getElem hmi_arL, Option.getD_some]⟩
              have hl_lt := hwD.arena.lits_lt cr.toNat hcr_mem hng _ hm_lit
              rw [← hml_eq] at hl_lt
              have hsh : mv.toNat = ml32.toNat / 2 := by
                rw [show mv = ml32 >>> (1#32 : BitVec 32).toNat from rfl,
                  BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                rfl
              omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hshl_mv :
                      ((mv.setWidth 64) <<<
                        (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat).toNat =
                      2 * mv.toNat := by
                    have h1 : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
                    rw [h1, BitVec.toNat_shiftLeft, hmv_n, Nat.shiftLeft_eq, Nat.pow_one,
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hmv2_bd : 2 * mv.toNat < vsS.values.length := by
                    rw [hvs_eq, hvals_len]; omega
                  have hmv_fl : mv.toNat < vsS.flags.length := by rw [hflS_len]; omega
                  have hidx_fl := dpl_idx_mul4 (mv.setWidth 64) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m1 pk1 hpk1 _ hm1
                        let vsN := { vsS with flags := pk1 }
                        have hfl'_len : pk1.length = hD.max_vars.toNat := by
                          rw [hpk1, List.length_set, hflS_len]
                        have hlenN : ArrLensOk hD densePropArrs vsN := fun a ha => by
                          cases a with
                          | flags => exact hfl'_len
                          | _ => exact hlenS _ ha
                        have hwN : Level0WitnessInv F0 F_cur hD vsN :=
                          { hwS with cur_level_zero := hwS.cur_level_zero }
                        have hrestN : ArrSet h DplRestNoFlags vsN = ArrSet h DplRestNoFlags vsS :=
                          ArrSet.congr_vals fun a ha => by
                            cases a <;> first | rfl | exact absurd ha (by decide)
                        refine ⟨vsN, by omega, hvs_eq, hwv_eq, hws_eq, har_eq,
                          hrestN.trans hrest_eq, hfl'_len, hlenN, hwN, ?_⟩
                        rw [hrestN]
                        dsimp only [vsN]
                        framecalc
              · ftactic =>
                  exact ⟨vsS, by omega, hvs_eq, hwv_eq, hws_eq, har_eq, hrest_eq,
                    hflS_len, hlenS, hwS, hmS⟩
      · ftactic =>
          have hfrS : DensePropFrame h hD vs vsS :=
            ⟨hfrD.hdr, hfrD.arena_len, hfrD.wlen, hfrD.fuel, hfrD.dense_mode,
              by rw [hwv_eq]; exact hfrD.watch_vec, by rw [hws_eq]; exact hfrD.watch_stk,
              by rw [har_eq]; exact hfrD.arena_refs, by rw [har_eq]; exact hfrD.arena_tail⟩
          have hmS_uncarve : (Eq (hD.At hp) ⋆ array (t := i8) h.values vsS.values ⋆
              array (t := i32) h.watch_vec vsS.watch_vec ⋆
              array (t := i32) h.watch_stk vsS.watch_stk ⋆
              array (t := i32) h.arena vsS.arena ⋆ ArrSet h DplRest vsS ⋆ F hp hD ⋆ R) ml := by
            change (Eq (hD.At hp) ⋆ array (t := i8) h.values vsS.values ⋆
              array (t := i32) h.watch_vec vsS.watch_vec ⋆
              array (t := i32) h.watch_stk vsS.watch_stk ⋆
              array (t := i32) h.arena vsS.arena ⋆
              (array (t := i32) h.flags vsS.flags ⋆ ArrSet h DplRestNoFlags vsS) ⋆
              F hp hD ⋆ R) ml
            rw [← hfl_ptr]
            framecalc
          exact hDone vsS ml har_eq hfrS hlenS hwS (by rw [har_eq]; exact hndD) hmS_uncarve

private abbrev dplMarkGarbBodyAst (hp arenaPtr : BitVec 64) (cr hdr0 csz : BitVec 32)
    (p2 : BitVec 64) (Jloop : Cont [i64]) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p_63 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_63.fst, Arg.imm 4, ()) }
    fun p_64 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var arenaPtr, Arg.var p_64.fst, ()) } fun p_65 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var hdr0, Arg.imm 524288, ()) }
    fun p_66 =>
  Expr.store (Arg.var p_66.fst) (Arg.var p_65.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_67 =>
    Expr.load i64 (Arg.var p_67.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 3, ()) }
      fun p_68 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var csz, ()) } fun p_69 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var p_68.fst, Arg.var p_69.fst, ()) } fun p_70 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_71 =>
    Expr.store (Arg.var p_70.fst) (Arg.var p_71.fst) (Expr.jump Jloop (Arg.var p2, ())))

private abbrev dplPostScanAst (hp arenaPtr valuesPtr : BitVec 64) (cr hdr0 csz : BitVec 32)
    (p2 : BitVec 64) (Jloop : Cont [i64]) (p_62 : Tup Val [.bool, i32, i32, i32]) :
    Expr Val Cont [.bool] :=
  Expr.jnz (Arg.var p_62.fst)
    (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdr0, ()) fun (_ : Tup Val []) =>
    Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons
          (fun (_ : Tup Val []) => dplMarkGarbBodyAst hp arenaPtr cr hdr0 csz p2 Jloop)
          Blocks.nil)
      fun (Js : Tup Cont [[]]) =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var hdr0, Arg.imm 4194304, ()) }
      fun p_64 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_64.fst, Arg.imm 0, ()) } fun p_65 =>
    Expr.jnz (Arg.var p_65.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 800, ()) }
        fun p_66 =>
      Expr.load i64 (Arg.var p_66.fst) fun ld_13 =>
      dplMarkElimAst hp ld_13 arenaPtr valuesPtr cr csz Js.fst)
      (Expr.jump Js.fst ()))
    (Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_62.snd.fst, Arg.imm 0, ()) } fun p_63 =>
    Expr.jnz (Arg.var p_63.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1024, ()) }
        fun p_64 =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p_64.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 528, ()) }
          fun p_65 =>
        Expr.store (t := i64) (Arg.imm 2) (Arg.var p_65.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) }
            fun p_66 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 176, ()) }
            fun p_67 =>
          Expr.store (Arg.var p_66.fst) (Arg.var p_67.fst) (Expr.ret (Arg.imm false, ())))))
      (Expr.group
        (fun (_ : Tup Cont [[]]) =>
          Blocks.cons (fun (_ : Tup Val []) => Expr.jump Jloop (Arg.var p2, ())) Blocks.nil)
        fun (Js : Tup Cont [[]]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
          args := (Arg.var p_62.snd.fst, Arg.imm 1, ()) } fun p_64 =>
      Expr.jnz (Arg.var p_64.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_62.snd.snd.fst, ()) }
          fun p_65 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var valuesPtr, Arg.var p_65.fst, ()) } fun p_66 =>
        Expr.load i8 (Arg.var p_66.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_67 =>
        Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p_68 =>
        Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_67.fst, ()) }
          fun p_69 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
            args := (Arg.var p_68.fst, Arg.var p_69.fst, ()) } fun p_70 =>
        Expr.jnz (Arg.var p_70.fst)
          (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
            (Arg.var hp, Arg.var p_62.snd.snd.fst, Arg.imm 4294967295, Arg.imm 0, ())
            fun (_ : Tup Val []) => Expr.jump Js.fst ())
          (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ())))

private theorem dpl_post_scan_sat_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (_hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp p2 : BitVec 64) (h hD : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (nl32 cr hdr0 csz : BitVec 32) (end64 : BitVec 64) (Jloop : Cont [i64]) (mD : Mem 64)
    (hfrD : DensePropFrame h hD vs vsL) (hbD : DenseHdrBounds hD)
    (hlenD : ArrLensOk hD densePropArrs vsL) (hwD : Level0WitnessInv F0 F_cur hD vsL)
    (hndD : ArenaVarsNodup hD.arena_len.toNat vsL.arena)
    (hprD : hD.propagated = h.propagated) (hteD : h.trail_end.toNat ≤ hD.trail_end.toNat)
    (hincD : hD.inconsistent = h.inconsistent) (hcr_ar : cr.toNat < vsL.arena.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (hslice2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl32.toNat p2.toNat (end64.toNat - p2.toNat))
    (hhdr0 : hdr0 = vsL.arena[cr.toNat]'hcr_ar)
    (hmD : (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hD ⋆ R) mD)
    (hCont : ∀ h1 vs1 m1,
      DplStateOk F F0 F_cur hp h vs R h1 vs1 m1 →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
        nl32.toNat p2.toNat (end64.toNat - p2.toNat) →
      Jloop (p2, ()) m1) :
    wp Γ Q X (Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons
          (fun (_ : Tup Val []) => dplMarkGarbBodyAst hp h.arena cr hdr0 csz p2 Jloop)
          Blocks.nil)
      fun (Js : Tup Cont [[]]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.and i32,
          args := (Arg.var hdr0, Arg.imm 4194304, ()) } fun p_64 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
          args := (Arg.var p_64.fst, Arg.imm 0, ()) } fun p_65 =>
      Expr.jnz (Arg.var p_65.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 800, ()) }
          fun p_66 =>
        Expr.load i64 (Arg.var p_66.fst) fun ld_13 =>
        dplMarkElimAst hp ld_13 h.arena h.values cr csz Js.fst)
        (Expr.jump Js.fst ())) mD := by
  have halD : hD.arena_len = h.arena_len := hfrD.arena_len
  have hacD : hD.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrD.hdr.cfg
  have hac0 := hbD.arena_cap_lt; unfold dimacsBound at hac0
  have harD_len : vsL.arena.length = h.arena_cap.toNat := by
    rw [← hacD]; exact hlenD .arena (by decide)
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  have hidx_cr := dpl_idx_mul4 (cr.setWidth 64) (by omega)
  refine wp_join_group (ts := []) (fun _ mE => ∃ vsE,
    vsE.arena = vsL.arena ∧ DensePropFrame h hD vs vsE ∧ ArrLensOk hD densePropArrs vsE ∧
    Level0WitnessInv F0 F_cur hD vsE ∧ ArenaVarsNodup hD.arena_len.toNat vsE.arena ∧
    (Eq (hD.At hp) ⋆ array (t := i8) h.values vsE.values ⋆
      array (t := i32) h.watch_vec vsE.watch_vec ⋆ array (t := i32) h.watch_stk vsE.watch_stk ⋆
      array (t := i32) h.arena vsE.arena ⋆ ArrSet h DplRest vsE ⋆ F hp hD ⋆ R) mE) ?_ ?_
  · rintro _ ⟨⟩ mE ⟨vsE, harE_eq, hfrE, hlenE, hwE, hndE, hmE⟩
    rw [Blocks.get_here]
    unfold dplMarkGarbBodyAst
    sym =>
      fsteps_nogrp
      ftactic =>
        refine dpl_mark_garb_step (hp := hp) (R := R) hF hfrE hbD hlenE hwE hndE
          (by rw [harE_eq]; exact hcr_mem) (by rw [harE_eq]; exact hcr_ar)
          (ag' := hD.arena_garbage + 3#64 + csz.setWidth 64) ?_ ?_
        · simp only [harE_eq]; framecalc
        · intro h1 vs1 hfr1 hb1 hlen1 hw1 hnd1 hpr1 hte1 hinc1 hm1
          exact hCont h1 vs1 _
            ⟨hfr1, hb1, hlen1, hw1, hnd1, hpr1.trans hprD, hte1 ▸ hteD, hinc1.trans hincD, hm1⟩
            (dpl_slice_trans hfrD hfr1 hslice2)
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact dpl_mark_elim_wp Γ F Q X hp h hD F0 F_cur vs vsL R cr csz Js mD hfrD hbD
            hlenD hwD hcr_mem hng hcsz_eq hmD (fun vs1 m1 har1 hfr1 hlen1 hw1 hnd1 hm1 =>
              hJs () m1 ⟨vs1, har1, hfr1, hlen1, hw1, hnd1, hm1⟩) hndD
      · ftactic =>
          exact ⟨vsL, rfl, hfrD, hlenD, hwD, hndD, hmD⟩

private theorem dpl_post_scan_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (_hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp p2 : BitVec 64) (h hL : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (nl32 cr csz : BitVec 32) (end64 : BitVec 64)
    (sat : Bool) (nf u u_d : BitVec 32) (Jloop : Cont [i64]) (ml : Mem 64)
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (hincL : hL.inconsistent = h.inconsistent) (hcr_ar : cr.toNat < vsL.arena.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (_hp2_le : p2.toNat ≤ end64.toNat)
    (hslice2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl32.toNat p2.toNat (end64.toNat - p2.toNat))
    (hscan : sat = false → nf.toNat ≤ 1 →
      DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values sat nf u csz)
    (hmL : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) ml)
    (hCont : ∀ h1 vs1 m1,
      DplStateOk F F0 F_cur hp h vs R h1 vs1 m1 →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
        nl32.toNat p2.toNat (end64.toNat - p2.toNat) →
      Jloop (p2, ()) m1)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dplPostScanAst hp h.arena h.values cr (vsL.arena[cr.toNat]'hcr_ar) csz p2 Jloop
      (sat, nf, u, u_d, ())) ml := by
  have hcvL : hL.cur_vars = h.cur_vars := hfrL.hdr.cur_vars
  have halL : hL.arena_len = h.arena_len := hfrL.arena_len
  have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
  have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
  have hmv0 := hbL.max_vars_lt; have hac0 := hbL.arena_cap_lt
  have hcv0 := hbL.cur_vars_le; have hal0 := hbL.arena_len_le
  rw [hmvL] at hmv0; rw [hacL] at hac0; rw [hcvL, hmvL] at hcv0; rw [halL, hacL] at hal0
  unfold dimacsBound at hmv0 hac0
  have hvalsL_len : vsL.values.length = 2 * h.max_vars.toNat := by
    rw [← hmvL]; exact hlenL .values (by decide)
  have harL_len : vsL.arena.length = h.arena_cap.toNat := by
    rw [← hacL]; exact hlenL .arena (by decide)
  have hcr_wf := hwL.arena.refs_wf cr.toNat (by rw [halL]; exact hcr_mem)
  rw [halL] at hcr_wf
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  have hidx_cr := dpl_idx_mul4 (cr.setWidth 64) (by omega)
  have hskip2 : DplStateOk F F0 F_cur hp h vs R hL vsL ml :=
    ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩
  unfold dplPostScanAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm_pre : (Eq (hL.At hp) ⋆ (array (t := i8) h.values vsL.values ⋆
            array (t := i32) h.watch_vec vsL.watch_vec ⋆
            array (t := i32) h.watch_stk vsL.watch_stk ⋆
            array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R)) ml := by
          framecalc
        refine wp_call_of_spec _ _ (_hDec _ ml _ X ?_)
        dsimp only [decClauseCountSpec, vals, Arg.val]
        refine ⟨hL, _, hm_pre, fun mD hmD => ?_⟩
        have hmD1 : (Eq ((decClauseCountHdr hL (vsL.arena[cr.toNat]'hcr_ar)).At hp) ⋆
            array (t := i8) h.values vsL.values ⋆
            array (t := i32) h.watch_vec vsL.watch_vec ⋆
            array (t := i32) h.watch_stk vsL.watch_stk ⋆
            array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mD := by
          framecalc
        obtain ⟨hfrD, hbD, hlenD, hwD, halD, hprD, hteD, hincD, hmD'⟩ :=
          dpl_dec_clause_count_pres hF hfrL hbL hlenL hwL hmD1
        exact dpl_post_scan_sat_wp Γ F hF _hDec Q X hp p2 h _ F0 F_cur vs vsL R nl32 cr
          (vsL.arena[cr.toNat]'hcr_ar) csz end64 Jloop mD hfrD hbD hlenD hwD
          (by rw [halD]; exact hndL) (hprD.trans hprL) (by rw [hteD]; exact hteL)
          (hincD.trans hincL) hcr_ar (by rw [halD, halL]; exact hcr_mem) hng hcsz_eq hslice2 rfl
          hmD' hCont
    · ftactic =>
        have hsf : sat = false := by cases sat <;> simp_all
        have h0 : nf = 0#32 := by assumption
        have hnf0 : nf.toNat = 0 := by rw [h0]; rfl
        have huns := dpl_all_false_unsat hwL (by rw [halL]; exact hcr_mem)
          hng (by omega) fun k hk => (hscan hsf (by omega)).2.2.1 hsf hnf0 k (by omega)
        exact dpl_conflict_exit
          (hC := ((hL.set_inconsistent 1#64).set_confl_type 2#64).set_confl_ref (cr.setWidth 64))
          hF hfrL hbL hlenL hwL hndL hprL hteL huns (by framecalc)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hQ
    · ftactic =>
        have hsf : sat = false := by cases sat <;> simp_all
        refine wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1,
          DplStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
          DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
            nl32.toNat p2.toNat (end64.toNat - p2.toNat)) ?_ ?_
        · rintro _ ⟨⟩ mN ⟨h1, vs1, hst1, hsl1⟩
          rw [Blocks.get_here]; exact hCont h1 vs1 mN hst1 hsl1
        · intro _ hJ
          by_cases hnf1_eq : nf = 1#32
          · have hnf1 : nf.toNat = 1 := by rw [hnf1_eq]; rfl
            obtain ⟨hu_lt, hu0, hoth⟩ := (hscan hsf (by omega)).2.2.2 hsf hnf1
            have hu_bd : u.toNat < vsL.values.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hu_ent := dpl_one_unass_entails hwL (by rw [halL]; exact hcr_mem) hng
                    (by omega) fun k hk hne => hoth k (by omega) hne
                  refine wp_call_of_spec _ _ (hAssign _ ml _ X ?_)
                  refine dpl_assign_pre hfrL hbL hlenL hwL hndL hprL hteL hincL
                    (by rw [hcvL]; exact hu_lt) hu0 hu_ent hmL ?_
                  intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hpr1 hte1 hinc1 hm1
                  exact hJ () m1 ⟨h1, vs1, ⟨hfr1, hb1, hlen1, hw1, hnd1, hpr1, hte1, hinc1, hm1⟩,
                    dpl_slice_trans hfrL hfr1 hslice2⟩
              · ftactic => exact ⟨hL, vsL, hskip2, hslice2⟩
          · sym =>
              fsteps_nogrp
              ftactic => exact ⟨hL, vsL, hskip2, hslice2⟩

private abbrev dplWhileAst (hp valuesPtr wstkPtr arenaPtr nlits off64 end64 : BitVec 64)
    (nl32 : BitVec 32) (Jexit : Cont [i64]) : Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p_31 : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_31.fst, Arg.var end64, ()) } fun p_32 =>
          Expr.jnz (Arg.var p_32.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var wstkPtr, Arg.var p_33.fst, ()) } fun p_34 =>
            Expr.load i32 (Arg.var p_34.fst) fun ld_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_31.fst, Arg.imm 1, ()) } fun p_35 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_7, Arg.imm 2147483648, ()) } fun p_36 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_36.fst, Arg.imm 0, ()) } fun p_37 =>
            Expr.jnz (Arg.var p_37.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_7, Arg.imm 2147483647, ()) } fun p_38 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) }
                fun p_39 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                  args := (Arg.var p_39.fst, Arg.var nlits, ()) } fun p_40 =>
              Expr.jnz (Arg.var p_40.fst) (Expr.jump Js_1.fst (Arg.var p_35.fst, ()))
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) }
                  fun p_41 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var valuesPtr, Arg.var p_41.fst, ()) } fun p_42 =>
                Expr.load i8 (Arg.var p_42.fst) fun ld_8 =>
                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_43 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_8, ()) }
                  fun p_44 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_43.fst, ()) }
                  fun p_45 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                    args := (Arg.var p_44.fst, Arg.var p_45.fst, ()) } fun p_46 =>
                Expr.jnz (Arg.var p_46.fst) (Expr.jump Js_1.fst (Arg.var p_35.fst, ()))
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) }
                    fun p_47 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var valuesPtr, Arg.var p_47.fst, ()) } fun p_48 =>
                  Expr.load i8 (Arg.var p_48.fst) fun ld =>
                  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                    fun p_49 =>
                  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                    fun p_50 =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_49.fst, ()) }
                    fun p_51 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .slt i32 Ty.bool rfl,
                      args := (Arg.var p_50.fst, Arg.var p_51.fst, ()) } fun p_52 =>
                  Expr.jnz (Arg.var p_52.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 1024, ()) } fun p_53 =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var p_53.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 528, ()) } fun p_54 =>
                      Expr.store (t := i64) (Arg.imm 1) (Arg.var p_54.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl32, ()) }
                          fun p_55 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hp, Arg.imm 536, ()) } fun p_56 =>
                        Expr.store (Arg.var p_55.fst) (Arg.var p_56.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p_38.fst, ()) } fun p_57 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 544, ()) } fun p_58 =>
                          Expr.store (Arg.var p_57.fst) (Arg.var p_58.fst)
                            (Expr.ret (Arg.imm false, ()))))))
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 800, ()) } fun p_53 =>
                    Expr.load i64 (Arg.var p_53.fst) fun ld =>
                    Expr.group
                      (fun (_Js : Tup Cont [[]]) =>
                        Blocks.cons
                          (fun (_ : Tup Val []) => Expr.jump Js_1.fst (Arg.var p_35.fst, ()))
                          Blocks.nil)
                      fun Js =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.lshr i32,
                        args := (Arg.var p_38.fst, Arg.imm 1, ()) } fun p_54 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_54.fst, ()) } fun p_55 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 776, ()) } fun p_56 =>
                    Expr.load i64 (Arg.var p_56.fst) fun ld_9 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                        args := (Arg.var p_55.fst, Arg.var ld_9, ()) } fun p_57 =>
                    Expr.jnz (Arg.var p_57.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.lshr i32,
                          args := (Arg.var p_38.fst, Arg.imm 1, ()) } fun p_58 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var p_58.fst, ()) } fun p_59 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_59.fst, Arg.imm 4, ()) } fun p_60 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld, Arg.var p_60.fst, ()) } fun p_61 =>
                      Expr.load i32 (Arg.var p_61.fst) fun ld =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.and i32,
                          args := (Arg.var ld, Arg.imm 2, ()) } fun p_62 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                          args := (Arg.var p_62.fst, Arg.imm 0, ()) } fun p_63 =>
                      Expr.jnz (Arg.var p_63.fst)
                        (Expr.call (as := [i64, i32, i32, i32]) (bs := [])
                          "kissat_assign_at_level"
                          (Arg.var hp, Arg.var p_38.fst, Arg.imm 4294967295, Arg.imm 0, ())
                          fun (_ : Tup Val []) => Expr.jump Js.fst ())
                        (Expr.jump Js.fst ()))
                      (Expr.jump Js.fst ())))))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                  args := (Arg.var p_35.fst, Arg.var end64, ()) } fun p_38 =>
              Expr.jnz (Arg.var p_38.fst) (Expr.jump Jexit (Arg.var p_35.fst, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_35.fst, Arg.imm 4, ()) } fun p_39 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var wstkPtr, Arg.var p_39.fst, ()) } fun p_40 =>
                Expr.load i32 (Arg.var p_40.fst) fun ld_8 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_35.fst, Arg.imm 1, ()) } fun p_41 =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                  fun p_42 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_42.fst, Arg.imm 3, ()) } fun p_43 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 48, ()) } fun p_44 =>
                Expr.load i64 (Arg.var p_44.fst) fun ld_9 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                    args := (Arg.var p_43.fst, Arg.var ld_9, ()) } fun p_45 =>
                Expr.jnz (Arg.var p_45.fst) (Expr.jump Js_1.fst (Arg.var p_41.fst, ()))
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                    fun p_46 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_46.fst, Arg.imm 4, ()) } fun p_47 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_47.fst, ()) } fun p_48 =>
                  Expr.load i32 (Arg.var p_48.fst) fun ld_10 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                    fun p_49 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_49.fst, Arg.imm 2, ()) } fun p_50 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_50.fst, Arg.imm 4, ()) } fun p_51 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_51.fst, ()) } fun p_52 =>
                  Expr.load i32 (Arg.var p_52.fst) fun ld_11 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld_10, Arg.imm 524288, ()) } fun p_53 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                      args := (Arg.var p_53.fst, Arg.imm 0, ()) } fun p_54 =>
                  Expr.jnz (Arg.var p_54.fst) (Expr.jump Js_1.fst (Arg.var p_41.fst, ()))
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                        args := (Arg.var ld_11, Arg.imm 3, ()) } fun p_55 =>
                    Expr.jnz (Arg.var p_55.fst) (Expr.jump Js_1.fst (Arg.var p_41.fst, ()))
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                        fun p_56 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_56.fst, Arg.imm 3, ()) } fun p_57 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
                        fun p_58 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_57.fst, Arg.var p_58.fst, ()) } fun p_59 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 48, ()) } fun p_60 =>
                      Expr.load i64 (Arg.var p_60.fst) fun ld_12 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                          args := (Arg.var p_59.fst, Arg.var ld_12, ()) } fun p_61 =>
                      Expr.jnz (Arg.var p_61.fst) (Expr.jump Js_1.fst (Arg.var p_41.fst, ()))
                        (Expr.group
                          (fun (_ : Tup Cont [[.bool, i32, i32, i32]]) =>
                            Blocks.cons
                              (fun (p_62 : Tup Val [.bool, i32, i32, i32]) =>
                                dplPostScanAst hp arenaPtr valuesPtr ld_8 ld_10 ld_11 p_41.fst
                                  Js_1.fst p_62)
                              Blocks.nil)
                          fun (Js_s : Tup Cont [[.bool, i32, i32, i32]]) =>
                          dplScanAst arenaPtr valuesPtr nlits ld_8 ld_11 Js_s.fst)))))))
            (Expr.jump Jexit (Arg.var p_31.fst, ())))
        Blocks.nil)
    fun (Js_1 : Tup Cont [[i64]]) => Expr.jump Js_1.fst (Arg.var off64, ())

private theorem dpl_while_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp off64 end64 : BitVec 64) (nl32 : BitVec 32)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (Jexit : Cont [i64]) (m : Mem 64)
    (hb0 : DenseHdrBounds h) (hlen0 : ArrLensOk h densePropArrs vs)
    (hw0 : Level0WitnessInv F0 F_cur h vs) (hnd0 : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdm0 : h.dense_mode ≠ 0#64) (hnl_lt : nl32.toNat < 2 * h.cur_vars.toNat)
    (hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl32.toNat ^^^ 1]))
    (hoff_eq : off64.toNat = watchOff vs.watch_vec nl32.toNat)
    (hend_eq : end64.toNat = off64.toNat + watchSize vs.watch_vec nl32.toNat)
    (hend_le : end64.toNat ≤ h.wlen.toNat)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.arena vs.arena ⋆ ArrSet h DplRest vs ⋆ F hp h ⋆ R) m)
    (hExit : ∀ xs mE, (∃ hE vsE, DplStateOk F F0 F_cur hp h vs R hE vsE mE) → Jexit xs mE)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dplWhileAst hp h.values h.watch_stk h.arena (h.cur_vars <<< 1#64) off64 end64 nl32
      Jexit) m := by
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := bv64_shl1_toNat (by omega)
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (p, hL, vsL) ml =>
    p.toNat ≤ end64.toNat ∧ DplStateOk F F0 F_cur hp h vs R hL vsL ml ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl32.toNat p.toNat (end64.toNat - p.toNat)
  unfold dplWhileAst
  refine wp_while_state1 (α := St) (fun st => st.1) (fun st => end64.toNat - st.1.toNat) Inv ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hLoop (off64, h, vs) m ⟨by omega,
          ⟨DensePropFrame.refl h vs, hb0, hlen0, hw0, hnd0, rfl, Nat.le_refl _, rfl, hm0⟩, ?_⟩
        exact denseSlice_congr hoff_eq.symm (by omega) (hdw0.slices nl32.toNat hnl_lt)
  · rintro _ ⟨p, hL, vsL⟩ ml
      ⟨hp_le, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsliceL⟩ hLoop
    clear hm0
    have hcvL : hL.cur_vars = h.cur_vars := hfrL.hdr.cur_vars
    have halL : hL.arena_len = h.arena_len := hfrL.arena_len
    have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
    have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
    have hvalsL_len : vsL.values.length = 2 * h.max_vars.toNat := by
      rw [← hmvL]; exact hlenL .values (by decide)
    have harL_len : vsL.arena.length = h.arena_cap.toNat := by
      rw [← hacL]; exact hlenL .arena (by decide)
    have hwstkL_eq : vsL.watch_stk = vs.watch_stk := hfrL.watch_stk
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          obtain ⟨hp1, hlt1, _, _, hslice1⟩ := dpl_bin_prep hwstkL_eq (by omega)
            (by omega) hsliceL hnl_ent (by assumption) (by assumption)
          exact hLoop (p + 1#64, hL, vsL) ml hlt1
            ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hslice1⟩
      · ftactic =>
          obtain ⟨hp1, hlt1, _, _, hslice1⟩ := dpl_bin_prep hwstkL_eq (by omega)
            (by omega) hsliceL hnl_ent (by assumption) (by assumption)
          exact hLoop (p + 1#64, hL, vsL) ml hlt1
            ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hslice1⟩
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hidx_p := dpl_idx_mul4 p (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          obtain ⟨_, _, hot_lt, hot_ent, _⟩ := dpl_bin_prep hwstkL_eq (by omega)
            (by omega) hsliceL hnl_ent hp_lt (by assumption)
          let ot := w0 &&& 0x7FFFFFFF#32
          have hot_lt' : ot.toNat < 2 * h.cur_vars.toNat := hot_lt
          have hdom_ot := hwL.vals_domain ot.toNat (by rw [hcvL]; exact hot_lt')
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom_ot
          have hneg : vsL.values[ot.toNat]?.getD 0#8 = 0xFF#8 := by
            have hlt0 : ((vsL.values[ot.toNat]'(by omega)).signExtend 32).slt 0#32 = true := by
              assumption
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact (bv8_sext32_slt0_iff hdom_ot).mp hlt0
          have huns := dense_unsat_of_lit_neg hot_ent
            (dense_vals_false_entails hwL (by rw [hcvL]; exact hot_lt') hneg)
          exact dpl_conflict_exit
            (hC := (((hL.set_inconsistent 1#64).set_confl_type 1#64).set_confl_lit0
              (nl32.setWidth 64)).set_confl_lit1 (ot.setWidth 64))
            hF hfrL hbL hlenL hwL hndL hprL hteL huns (by framecalc)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hQ
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hidx_p := dpl_idx_mul4 p (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          obtain ⟨hp1, hlt1, hot_lt, hot_ent, hslice1⟩ := dpl_bin_prep hwstkL_eq (by omega)
            (by omega) hsliceL hnl_ent hp_lt (by assumption)
          let ot := w0 &&& 0x7FFFFFFF#32
          have hot_lt' : ot.toNat < 2 * h.cur_vars.toNat := hot_lt
          have hdom_ot := hwL.vals_domain ot.toNat (by rw [hcvL]; exact hot_lt')
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom_ot
          have hot0 : vsL.values[ot.toNat]?.getD 0#8 = 0#8 := by
            have hnp : (BitVec.ofNat 32 0).slt
                ((vsL.values[ot.toNat]'(by omega)).signExtend 32) = false := by assumption
            have hnn : ((vsL.values[ot.toNat]'(by omega)).signExtend 32).slt 0#32 = false := by
              assumption
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact bv8_dom_zero_of_not_pos_neg hdom_ot (by rw [hnp]; decide) (by rw [hnn]; decide)
          have hfl_ptr : hL.flags = h.flags := congrArg FullHdrCfg.flags hfrL.hdr.cfg
          have hfl_len : vsL.flags.length = h.max_vars.toNat := by
            rw [← hmvL]; exact hlenL .flags (by decide)
          have hotv_lt : (ot >>> 1#32).toNat < h.cur_vars.toNat := by
            have hsh : (ot >>> 1#32).toNat = ot.toNat / 2 := by
              rw [show ot >>> 1#32 = ot >>> (1#32 : BitVec 32).toNat from rfl,
                BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              rfl
            omega
          have hotv_mul4 : (((ot >>> 1#32).setWidth 64) * 4#64).toNat / 4 =
              (ot >>> 1#32).toNat := by
            have hz : ((ot >>> 1#32).setWidth 64).toNat = (ot >>> 1#32).toNat :=
              bv32_setWidth64_toNat _
            rw [BitVec.toNat_mul, hz, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hotv_bd : (((ot >>> 1#32).setWidth 64) * 4#64).toNat / 4 < vsL.flags.length := by
            rw [hotv_mul4]; omega
          have hmL_fl : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
              array (t := i32) h.watch_vec vsL.watch_vec ⋆
              array (t := i32) h.watch_stk vsL.watch_stk ⋆
              array (t := i32) h.arena vsL.arena ⋆ array (t := i32) hL.flags vsL.flags ⋆
              ArrSet h DplRestNoFlags vsL ⋆ F hp hL ⋆ R) ml := by
            change (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
              array (t := i32) h.watch_vec vsL.watch_vec ⋆
              array (t := i32) h.watch_stk vsL.watch_stk ⋆
              array (t := i32) h.arena vsL.arena ⋆
              (array (t := i32) h.flags vsL.flags ⋆ ArrSet h DplRestNoFlags vsL) ⋆
              F hp hL ⋆ R) ml at hmL
            rw [← hfl_ptr] at hmL
            framecalc
          clear hmL
          refine wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1,
            DplStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
            DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
              nl32.toNat (p + 1#64).toNat (end64.toNat - (p + 1#64).toNat)) ?_ ?_
          · rintro _ ⟨⟩ mN ⟨h1, vs1, hst1, hsl1⟩
            rw [Blocks.get_here]
            exact hLoop (p + 1#64, h1, vs1) mN hlt1 ⟨by omega, hst1, hsl1⟩
          · intro _ hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmL_back : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆
                      F hp hL ⋆ R) ml := by
                    change (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆
                      (array (t := i32) h.flags vsL.flags ⋆ ArrSet h DplRestNoFlags vsL) ⋆
                      F hp hL ⋆ R) ml
                    rw [← hfl_ptr]
                    framecalc
                  refine wp_call_of_spec _ _ (hAssign _ ml _ X ?_)
                  refine dpl_assign_pre hfrL hbL hlenL hwL hndL hprL hteL hincL
                    (by rw [hcvL]; exact hot_lt') hot0 hot_ent hmL_back ?_
                  intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hpr1 hte1 hinc1 hm1
                  exact hJ () m1 ⟨h1, vs1, ⟨hfr1, hb1, hlen1, hw1, hnd1, hpr1, hte1, hinc1, hm1⟩,
                    dpl_slice_trans hfrL hfr1 hslice1⟩
              · ftactic =>
                  have hmL_back : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆
                      F hp hL ⋆ R) ml := by
                    change (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆
                      (array (t := i32) h.flags vsL.flags ⋆ ArrSet h DplRestNoFlags vsL) ⋆
                      F hp hL ⋆ R) ml
                    rw [← hfl_ptr]
                    framecalc
                  exact ⟨hL, vsL, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL_back⟩,
                    hslice1⟩
              · ftactic =>
                  have hmL_back : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆
                      F hp hL ⋆ R) ml := by
                    change (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
                      array (t := i32) h.watch_vec vsL.watch_vec ⋆
                      array (t := i32) h.watch_stk vsL.watch_stk ⋆
                      array (t := i32) h.arena vsL.arena ⋆
                      (array (t := i32) h.flags vsL.flags ⋆ ArrSet h DplRestNoFlags vsL) ⋆
                      F hp hL ⋆ R) ml
                    rw [← hfl_ptr]
                    framecalc
                  exact ⟨hL, vsL, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL_back⟩,
                    hslice1⟩
      · ftactic =>
          exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩
      · ftactic =>
          obtain ⟨hle2, hlt2, hsl2⟩ := dpl_occ_skip hwstkL_eq (by omega) (by omega)
            hsliceL (by assumption) (by assumption)
          exact hLoop (p + 1#64 + 1#64, hL, vsL) ml hlt2
            ⟨hle2, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsl2⟩
      · ftactic =>
          obtain ⟨hle2, hlt2, hsl2⟩ := dpl_occ_skip hwstkL_eq (by omega) (by omega)
            hsliceL (by assumption) (by assumption)
          exact hLoop (p + 1#64 + 1#64, hL, vsL) ml hlt2
            ⟨hle2, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsl2⟩
      · ftactic =>
          obtain ⟨hle2, hlt2, hsl2⟩ := dpl_occ_skip hwstkL_eq (by omega) (by omega)
            hsliceL (by assumption) (by assumption)
          exact hLoop (p + 1#64 + 1#64, hL, vsL) ml hlt2
            ⟨hle2, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsl2⟩
      · ftactic =>
          obtain ⟨hle2, hlt2, hsl2⟩ := dpl_occ_skip hwstkL_eq (by omega) (by omega)
            hsliceL (by assumption) (by assumption)
          exact hLoop (p + 1#64 + 1#64, hL, vsL) ml hlt2
            ⟨hle2, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsl2⟩
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hidx_p := dpl_idx_mul4 p (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
            rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨cr, h2rem, hp1_at, _, _, hcr_mem, hslice2⟩ :=
            denseSlice_step_occ hsliceL (by omega) hw0_at (by assumption)
          have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
            rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hidx_p1 := dpl_idx_add_mul4 p 1 (by omega)
          have hp1_stk : p.toNat + 1 < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hcr_eq : vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'(by
              rw [hidx_p1]; exact hp1_stk) = cr := by
            rw [← hwstkL_eq, List.getElem?_eq_getElem hp1_stk] at hp1_at
            simp only [Option.some.injEq] at hp1_at; simpa only [hidx_p1] using hp1_at
          have hcr_wf := hwL.arena.refs_wf cr.toNat (by rw [halL]; exact hcr_mem)
          rw [halL] at hcr_wf
          have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
          have hidx_cr := dpl_idx_mul4 (cr.setWidth 64) (by omega)
          have hidx_cr2 := dpl_idx_add_mul4 (cr.setWidth 64) 2 (by omega)
          have hcr_ar : cr.toNat < vsL.arena.length := by omega
          have hcr2_ar : cr.toNat + 2 < vsL.arena.length := by omega
          have hslice2' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
              vsL.arena vs.watch_stk nl32.toNat (p + 1#64 + 1#64).toNat
              (end64.toNat - (p + 1#64 + 1#64).toNat) :=
            denseSlice_congr hp2_eq.symm (by omega) hslice2
          have hlt2 : end64.toNat - (p + 1#64 + 1#64).toNat < end64.toNat - p.toNat := by omega
          have hng : arenaClauseGarb vsL.arena cr.toNat = false := by
            have hg0 : (vsL.arena[cr.toNat]'hcr_ar &&& 0x00080000#32) = 0#32 := by
              have : (vsL.arena[(vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'
                  (by rw [hidx_p1]; exact hp1_stk)).toNat]'
                  (by rw [hcr_eq]; exact hcr_ar) &&& 0x00080000#32) = 0#32 := by assumption
              simpa only [hcr_eq] using this
            unfold arenaClauseGarb arenaHdr
            rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]; exact hg0
          let csz := vsL.arena[((cr.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
            rw [hidx_cr2, hcr_n]; exact hcr2_ar)
          have hcsz_eq : csz.toNat = arenaClauseSize vsL.arena cr.toNat := by
            dsimp only [csz]; unfold arenaClauseSize
            rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]; simp only [hidx_cr2, hcr_n]
          have hbd_cr : cr.toNat + 3 + csz.toNat ≤ vsL.arena.length := by omega
          have hlits_lt : ∀ (k : Nat) (hk : k < csz.toNat),
              (vsL.arena[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le
                (Nat.add_lt_add_left hk _) hbd_cr)).toNat < 2 * h.cur_vars.toNat := fun k hk => by
            have hkr : cr.toNat + 3 + k < vsL.arena.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr
            have hm := (arenaClauseLits_mem_iff (by rw [← hcsz_eq]; exact hbd_cr)).mpr
              ⟨k, by rw [← hcsz_eq]; exact hk, by
                rw [List.getElem?_eq_getElem hkr, Option.getD_some]⟩
            rw [← hcvL]; exact hwL.arena.lits_lt cr.toNat (by rw [halL]; exact hcr_mem) hng _ hm
          refine wp_join_group (ts := [.bool, i32, i32, i32])
            (fun (sat, nf, u, _, ()) mS => mS = ml ∧
              (sat = false → nf.toNat ≤ 1 →
                DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values
                  sat nf u csz)) ?_ ?_
          · rintro _ ⟨sat, nf, u, u_d, ⟨⟩⟩ mS ⟨rfl, hscan⟩
            rw [Blocks.get_here]; simp only [hcr_eq]
            exact dpl_post_scan_wp Γ F hF hAssign hDec Q X hp (p + 1#64 + 1#64) h hL F0 F_cur
              vs vsL R nl32 cr csz end64 sat nf u u_d _ mS hfrL hbL hlenL hwL hndL hprL
              hteL hincL hcr_ar hcr_mem hng hcsz_eq (by omega) hslice2' hscan hmL
              (fun h1 vs1 m1 hst1 hsl1 => hLoop (p + 1#64 + 1#64, h1, vs1) m1 hlt2
                ⟨by omega, hst1, hsl1⟩) hQ
          · intro J hScanDone
            simp only [hcr_eq]
            exact dpl_scan_loop_wp Γ Q X h.arena h.values (h.cur_vars <<< 1#64) cr csz J
              h.cur_vars.toNat vsL.arena vsL.values _ ml hnlits (by omega) (by omega)
              hbd_cr hlits_lt (fun l hl => by rw [← hcvL] at hl; exact hwL.vals_domain l hl)
              (by framecalc) hScanDone
      · ftactic =>
          exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩

/-- Framed WP soundness proof for `kissat_dense_propagate_literal`. -/
public theorem kissat_dense_propagate_literal_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropLitSpecWith F a m Q X →
      Func.wp Γ kissat_dense_propagate_literal_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb0, hlen0, hw0, hnd0, hdm0, hm0, hQ⟩
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hvals0_len : vs.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have hwvec0_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen0 .watch_vec (by decide)
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := bv64_shl1_toNat (by omega)
  have hnl_eq : ((lit ^^^ 1#32).setWidth 64).toNat = lit.toNat ^^^ 1 := by
    rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
  let nl32 := lit ^^^ 1#32
  replace hm0 := dpl_mem_carve rfl hm0
  unfold Func.wp kissat_dense_propagate_literal_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h vs m (DensePropFrame.refl h vs) hb0 hlen0 hw0 hnd0 rfl (Nat.le_refl _)
          (fun hf => by cases hf) (fun _ => rfl) (dpl_mem_uncarve rfl hm0)
    · ftactic =>
        exact hQ true h vs m (DensePropFrame.refl h vs) hb0 hlen0 hw0 hnd0 rfl (Nat.le_refl _)
          (fun hf => by cases hf) (fun _ => rfl) (dpl_mem_uncarve rfl hm0)
    · ftactic =>
        have hnl_lt : nl32.toNat < 2 * h.cur_vars.toNat := by
          have hlt : ¬ (h.cur_vars <<< 1#64).toNat ≤ nl32.toNat % 2 ^ 64 := by assumption
          have := nl32.isLt; rw [hnlits, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have hnl_val : vs.values[nl32.toNat]?.getD 0#8 = 0xFF#8 := by
          have hnot : (BitVec.ofNat 32 0).sle
              ((vs.values[nl32.toNat]'(by omega)).signExtend 32) = false := by assumption
          have hdom := hw0.vals_domain nl32.toNat hnl_lt
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom ⊢
          rcases hdom with h0 | h1 | hff
          · rw [h0] at hnot; cases hnot
          · rw [h1] at hnot; cases hnot
          · exact hff
        have hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl32.toNat ^^^ 1]) :=
          dense_vals_false_entails hw0 hnl_lt hnl_val
        have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            vs.arena vs.watch_vec vs.watch_stk := by
          have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
        have hshl_nl : ((nl32.setWidth 64) <<< 1#64).toNat = 2 * nl32.toNat := by
          rw [bv64_shl1_bv_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
        have hidx_off : (((nl32.setWidth 64) <<< 1#64) * 4#64).toNat / 4 = 2 * nl32.toNat := by
          rw [dpl_idx_mul4 _ (by omega), hshl_nl]
        have hidx_sz : ((((nl32.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4 =
            2 * nl32.toNat + 1 := by
          rw [dpl_idx_add_mul4 _ 1 (by omega), hshl_nl]
        let off64 := (vs.watch_vec[(((nl32.setWidth 64) <<< 1#64) * 4#64).toNat / 4]'(by
          rw [hidx_off]; omega)).setWidth 64
        let sz64 := (vs.watch_vec[((((nl32.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4]'(by
          rw [hidx_sz]; omega)).setWidth 64
        let end64 := off64 + sz64
        have hoff_eq : off64.toNat = watchOff vs.watch_vec nl32.toNat := by
          dsimp only [off64]; unfold watchOff
          rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hidx_off]
        have hsz_eq : sz64.toNat = watchSize vs.watch_vec nl32.toNat := by
          dsimp only [sz64]; unfold watchSize
          rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hidx_sz]
        have hbd_nl := hdw0.layout.bounds nl32.toNat hnl_lt
        have hend_eq : end64.toNat = off64.toNat + sz64.toNat := by
          dsimp only [end64]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        refine wp_join_group (ts := [i64])
          (fun _ mE => ∃ hE vsE, DplStateOk F F0 F_cur hp h vs R hE vsE mE) ?_ ?_
        · rintro _ ⟨_, ⟨⟩⟩ mE ⟨hE, vsE, hfrE, hbE, hlenE, hwE, hndE, hprE, hteE, hincE, hmE⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ true hE vsE mE hfrE hbE hlenE hwE hndE hprE hteE
                (fun hf => by cases hf) (fun _ => hincE) (dpl_mem_uncarve hfrE.hdr.cfg hmE)
        · intro _ hExit
          exact dpl_while_wp Γ F hF hAssign hDec Q X hp off64 end64 nl32 h F0 F_cur vs R _ m hb0
            hlen0 hw0 hnd0 hdm0 hnl_lt hnl_ent hoff_eq (by rw [hend_eq, hsz_eq])
            (by rw [hend_eq, hoff_eq, hsz_eq]; exact hbd_nl) hm0 hExit hQ

/-- Unframed small-footprint WP soundness proof for `kissat_dense_propagate_literal`. -/
public theorem kissat_dense_propagate_literal_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropagateLiteralSpec a m Q X →
      Func.wp Γ kissat_dense_propagate_literal_body a m Q X :=
  fun a m Q X hs =>
    kissat_dense_propagate_literal_wp_framed Γ denseEmpFrame
      (fun hp h h' hf _ => denseEmpFrame_cfgEq hp h h' hf.cfg) hAssign hDec
      a m Q X (densePropLitSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
