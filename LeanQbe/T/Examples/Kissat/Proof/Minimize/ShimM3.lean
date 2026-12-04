/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.LegacySpec
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_block
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_and_minimize_impl
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shim for `kissat_shrink_block` & `kissat_shrink_and_minimize_impl`
(`Proof.Minimize.ShimM3`)

Proves `Proof.Minimize.Spec.shrinkBlkSpec.Le Spec.Minimize.kissatShrinkBlockSpec` and
`Proof.Minimize.Spec.minShrinkSpec.Le Spec.Minimize.kissatShrinkAndMinimizeImplSpec`,
bridging monolithic `FullMem` contracts to the Wave 4A small-footprint `FrameCalc` specs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Minimize

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open Kraken.Bedrock2.Test

private theorem fullOtfsWitness_with_min {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} (hw : FullOtfsWitnessInv c F0 F_cur k)
    {tmp1 : List (BitVec 32)} {tl1 : Nat} {mrk1 : List (BitVec 8)}
    {mstk1 mclr1 : List (BitVec 32)} {mcl1 : Nat} {mcf1 : BitVec 64} :
    FullOtfsWitnessInv c F0 F_cur
      { k with tmp := tmp1, tmp_len := tl1, mrk := mrk1, min_stk := mstk1,
               min_clr := mclr1, min_clr_len := mcl1, min_clr_full := mcf1 } :=
  { hw with arena := { hw.arena with len_ok := hw.arena.len_ok }
            watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
            bcp_ok := hw.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl }

private theorem fullOtfsCoreInv_with_min_tmp {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    (hcore : FullOtfsCoreInv c F0 s) {tmp1 : List (BitVec 32)} {tl1 : Nat}
    {mrk1 : List (BitVec 8)} {mstk1 mclr1 : List (BitVec 32)}
    {mcl1 : Nat} {mcf1 : BitVec 64} {sc1 : FullScratch}
    (htmp : tmp1.length = c.max_vars) (htl : tl1 ≤ c.max_vars)
    (hmrk : mrk1.length = c.max_vars) (hmstk : mstk1.length = 2 * c.minDepth)
    (hmclr : mclr1.length = c.max_vars) (hmcl : mcl1 ≤ c.max_vars) (hsc : sc1.LengthsOk c) :
    FullOtfsCoreInv c F0 {
      core := { s.core with
        tmp := tmp1, tmp_len := tl1, mrk := mrk1, min_stk := mstk1,
        min_clr := mclr1, min_clr_len := mcl1, min_clr_full := mcf1 }
      scratch := sc1 } := by
  obtain ⟨F_cur, hw⟩ := hcore.2
  exact ⟨⟨{ hcore.1.core_ok with
      tmp_len_arr := htmp, tmp_len_le := htl, mrk_len := hmrk,
      min_stk_len := hmstk, min_clr_len_arr := hmclr, min_clr_len_le := hmcl }, hsc⟩,
    F_cur, fullOtfsWitness_with_min hw⟩

private abbrev m8ShrinkBlkBoolState (s : FullState) (tmp : List (BitVec 32))
    (mrk : List (BitVec 8)) (mclr sstk wsort : List (BitVec 32))
    (mcl : Nat) (mcf ticks : BitVec 64) : FullState :=
  { core := { s.core with
      tmp := tmp, mrk := mrk, min_clr := mclr, min_clr_len := mcl, min_clr_full := mcf },
    scratch := { s.scratch with
      shrink_stk := sstk, wsort := wsort, search_ticks := ticks } }

private abbrev fullMinShrinkState (s : FullState) (tmp : List (BitVec 32)) (tl : Nat)
    (mrk : List (BitVec 8)) (mclr sstk wsort ws1 : List (BitVec 32)) (mcl : Nat)
    (mcf conf llits mrem ticks resSz : BitVec 64) : FullState :=
  { core := { s.core with
      tmp := tmp, tmp_len := tl, mrk := mrk, min_clr := mclr,
      min_clr_len := mcl, min_clr_full := mcf },
    scratch := { s.scratch with
      conflicts := conf, learned_lits := llits, min_removed := mrem,
      shrink_stk := sstk, wsort := wsort, search_ticks := ticks,
      work_stk1 := ws1, res_sz := resSz } }

private theorem arenaSkipShrk_eq_full (ar : List (BitVec 32)) (alen p : Nat) :
    ∀ fuel, arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | 0 => rfl
  | f + 1 => by
    unfold arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_full ar alen (p + 1) f
      · rfl
    · rfl

private theorem arenaNextOff_eq_full (ar : List (BitVec 32)) (alen cref : Nat) :
    arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold arenaNextOff fullArenaNextOff
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · exact arenaSkipShrk_eq_full ar alen (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
          (alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat))
      · rfl

private theorem arenaScanRefs_eq_full (ar : List (BitVec 32)) (alen pos : Nat) :
    ∀ fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | 0 => rfl
  | f + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_full, arenaScanRefs_eq_full]
    · rfl

private theorem arenaClauseRefs_eq_full (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_full k.arena k.arena_len 0 k.arena_len

private theorem shim_toBaseBounds {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    MinBaseBounds (toFullHdr c s) s.core.mrk s.core.min_clr s.core.lvl s.core.rsns
      s.scratch.shrink_stk s.scratch.wsort s.core.arena s.core.trl s.core.vals := by
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hte := hlen.core_ok.trail_end_le
  have hmcl := hlen.core_ok.min_clr_len_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  have hmv_eq : (toFullHdr c s).max_vars.toNat = c.max_vars := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmcl_eq : (toFullHdr c s).min_clr_len.toNat = s.core.min_clr_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [hmv_eq]; omega, by rw [hcv_eq, hmv_eq]; exact hcv,
    by rw [hal_eq]; omega, by rw [hte_eq, hcv_eq]; exact hte,
    by rw [hmcl_eq, hmv_eq]; exact hmcl,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.mrk_len.symm,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.min_clr_len_arr.symm,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.lvl_len.symm,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.rsns_len.symm,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.scratch_ok.shrink_stk_len.symm,
    by rw [hmv_eq]; exact Nat.le_of_eq hlen.scratch_ok.wsort_len.symm,
    by rw [hal_eq]; exact Nat.le_trans hal (Nat.le_of_eq hlen.core_ok.arena_len_arr.symm),
    by rw [hte_eq]; exact Nat.le_trans hte
         (Nat.le_trans hcv (Nat.le_of_eq hlen.core_ok.trl_len.symm)),
    by rw [hcv_eq]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hcv)
         (Nat.le_of_eq hlen.core_ok.vals_len.symm)⟩

private def canonBlkFormula (k : FullCoreState) (keepLen : Nat) : List (List Nat) :=
  Spec.activeTmpLits k.tmp keepLen ::
  ((List.range k.trail_end).filterMap (fun i =>
      let p := (k.trl[i]?.getD 0#32).toNat
      if (k.lvl[p / 2]?.getD 0#32).toNat = 0 then some [p] else none) ++
   (List.range k.trail_end).filterMap (fun idx =>
      let p := (k.trl[idx]?.getD 0#32).toNat
      let rsn := k.rsns[p / 2]?.getD 0xFFFFFFFF#32
      if (k.lvl[p / 2]?.getD 0#32).toNat < k.cur_level ∧ rsn ≠ 0xFFFFFFFF#32 ∧
          (rsn &&& 0x80000000#32) ≠ 0#32 then
        some [p, (rsn &&& 0x7FFFFFFF#32).toNat]
      else none) ++
   (arenaClauseRefs k.arena k.arena_len).filterMap (fun r =>
      if arenaClauseGarb k.arena r = false then some (arenaClauseLits k.arena r) else none))

private theorem entails_of_mem {F : List (List Nat)} {C : List Nat} (hmem : C ∈ F) :
    (cnfOfClauses F).EntailsClause (cnfClause C) := by
  rw [CNF.entails_clause_def]
  intro α hα
  exact (cnf_sat_cnfOfClauses_iff α F).mp hα C hmem

private theorem canonBlk_trans {c : FullCfg} {F0 : CNF Nat} {F' : List (List Nat)}
    {k : FullCoreState} {keepLen : Nat} {C : List Nat}
    (hw' : FullOtfsWitnessInv c F0 F' k)
    (hent : (cnfOfClauses F').EntailsClause (cnfClause (Spec.activeTmpLits k.tmp keepLen)))
    (hpost : (cnfOfClauses (canonBlkFormula k keepLen)).EntailsClause (cnfClause C)) :
    (cnfOfClauses F').EntailsClause (cnfClause C) := by
  rw [CNF.entails_clause_def] at hpost ⊢
  intro α hα
  refine hpost α ((cnf_sat_cnfOfClauses_iff α _).mpr fun cls hmem => ?_)
  dsimp only [canonBlkFormula] at hmem
  rcases List.mem_cons.mp hmem with rfl | hrest
  · exact (CNF.entails_clause_def.mp hent) α hα
  rcases List.mem_append.mp hrest with h12 | har
  · rcases List.mem_append.mp h12 with hl0 | hbin
    · rw [List.mem_filterMap] at hl0
      obtain ⟨i, hi, hif⟩ := hl0
      rw [List.mem_range] at hi
      split at hif
      · next hz =>
        cases hif
        exact (CNF.entails_clause_def.mp (hw'.level0_sound i hi hz)) α hα
      · cases hif
    · rw [List.mem_filterMap] at hbin
      obtain ⟨idx, hidx, hif⟩ := hbin
      rw [List.mem_range] at hidx
      split at hif
      · next hcond =>
        cases hif
        have hrsn := hw'.reason_inv_below idx hidx hcond.1 hcond.2.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond.2.2)] at hrsn
        exact (CNF.entails_clause_def.mp hrsn.2.1) α hα
      · cases hif
  · rw [List.mem_filterMap] at har
    obtain ⟨r, hr, hif⟩ := har
    split at hif
    · next hng =>
      cases hif
      rw [arenaClauseRefs_eq_full] at hr
      exact (CNF.entails_clause_def.mp (hw'.arena.entails r hr hng)) α hα
    · cases hif

private theorem shim_canonBlkTrailInv {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {keepLen : Nat} (hlen : s.LengthsOk c)
    (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    MinTrailInv (canonBlkFormula s.core keepLen) (toFullHdr c s) s.core.vals s.core.lvl
      s.core.rsns s.core.trl s.core.arena := by
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hte := hlen.core_ok.trail_end_le
  have hcl := hw.cur_level_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hare : MinArenaInv (canonBlkFormula s.core keepLen) s.core.cur_vars s.core.arena_len
      s.core.arena :=
    ⟨fun r hr => by
        rw [arenaClauseRefs_eq_full] at hr
        have hwf := hw.arena.refs_wf r hr
        rw [arenaNextOff_eq_full]
        exact ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1, hwf.2.2.2.1⟩,
     fun r hr hg => by
        rw [arenaClauseRefs_eq_full] at hr
        exact hw.arena.lits_lt r hr hg,
     fun r hr hg => by
        refine entails_of_mem (List.mem_cons_of_mem _ ?_)
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr, ?_⟩)
        simp [hg]⟩
  refine ⟨by rw [hcv_eq, hal_eq]; exact hare, by rw [hcl_eq, hte_eq]; exact hw.cur_level_le,
    by rw [hte_eq, hcv_eq]; exact hw.trail_lits_lt, by rw [hte_eq]; exact hw.trail_vars_nodup,
    by rw [hcv_eq, hte_eq]; exact hw.vals_false_iff,
    by rw [hte_eq, hcl_eq]; exact hw.lvl_le,
    fun i hi hz => by
      rw [hte_eq] at hi
      refine entails_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩))))
      simp [hz],
    fun idx hidx hlt hrsn => by
      rw [hte_eq] at hidx; rw [hcl_eq] at hlt
      have hbase := hw.reason_inv_below idx hidx hlt hrsn
      split
      · next hbit =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbit)] at hbase
        refine ⟨by rw [hcv_eq]; exact hbase.1, entails_of_mem (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr
            ⟨idx, List.mem_range.mpr hidx, by simp [hlt, hrsn, hbit]⟩)))), hbase.2.2⟩
      · next hbit =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false hbit)] at hbase
        rw [hal_eq, arenaClauseRefs_eq_full]
        exact hbase⟩

private theorem shim_toTrailInv {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    MinTrailInv F_cur (toFullHdr c s) s.core.vals s.core.lvl s.core.rsns s.core.trl
      s.core.arena := by
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hte := hlen.core_ok.trail_end_le
  have hcl := hw.cur_level_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hare : MinArenaInv F_cur s.core.cur_vars s.core.arena_len s.core.arena :=
    ⟨fun r hr => by
        rw [arenaClauseRefs_eq_full] at hr
        have hwf := hw.arena.refs_wf r hr
        rw [arenaNextOff_eq_full]
        exact ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1, hwf.2.2.2.1⟩,
     fun r hr hg => by
        rw [arenaClauseRefs_eq_full] at hr
        exact hw.arena.lits_lt r hr hg,
     fun r hr hg => by
        rw [arenaClauseRefs_eq_full] at hr
        exact hw.arena.entails r hr hg⟩
  have hrsn := hw.reason_inv_below
  simp only [← arenaClauseRefs_eq_full] at hrsn
  exact ⟨by rw [hcv_eq, hal_eq]; exact hare, by rw [hcl_eq, hte_eq]; exact hw.cur_level_le,
    by rw [hte_eq, hcv_eq]; exact hw.trail_lits_lt, by rw [hte_eq]; exact hw.trail_vars_nodup,
    by rw [hcv_eq, hte_eq]; exact hw.vals_false_iff,
    by rw [hte_eq, hcl_eq]; exact hw.lvl_le, by rw [hte_eq]; exact hw.level0_sound,
    by rw [hte_eq, hcl_eq, hcv_eq, hal_eq]; exact hrsn⟩

private theorem shim_toMinMarkInv {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullOtfsWitnessInv c F0 F_cur s.core)
    {keep : List Nat} (hm : FullMinMarkInv s.core keep) :
    MinMarkInv (toFullHdr c s).cur_vars.toNat (toFullHdr c s).cur_level.toNat
      (toFullHdr c s).trail_end.toNat (toFullHdr c s).arena_len.toNat
      (toFullHdr c s).min_clr_len.toNat s.core.min_clr_full
      s.core.mrk s.core.min_clr s.core.trl s.core.lvl s.core.rsns s.core.arena keep := by
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hte := hlen.core_ok.trail_end_le
  have hcl := hw.cur_level_le
  have hmcl := hlen.core_ok.min_clr_len_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmcl_eq : (toFullHdr c s).min_clr_len.toNat = s.core.min_clr_len := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    dsimp [toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hcv_eq, hcl_eq, hte_eq, hal_eq, hmcl_eq]
  have hrem := hm.rem_sound
  simp only [← arenaClauseRefs_eq_full] at hrem
  exact ⟨hm.mrk_dom, hm.clr_cov, hrem⟩

private theorem bv64_ofNat_eq_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem shim_minDfsHdrUpd_eq (c : FullCfg) (s : FullState) (mcl' mcf' ticks' : BitVec 64) :
    minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks' =
      toFullHdr c { core := { s.core with min_clr_len := mcl'.toNat, min_clr_full := mcf' },
                    scratch := { s.scratch with search_ticks := ticks' } } := by
  dsimp only [minDfsHdrUpd, toFullHdr]
  simp only [FullHdr.set_min_clr_len, FullHdr.set_min_clr_full, FullHdr.set_search_ticks,
    bv64_ofNat_eq_self]

private theorem shim_minShrinkHdrUpd_eq (c : FullCfg) (s : FullState)
    (tl' mcl' mcf' conf' llits' mrem' ticks' resSz' : BitVec 64) :
    minShrinkHdrUpd (toFullHdr c s) tl' mcl' mcf' conf' llits' mrem' ticks' resSz' =
      toFullHdr c
        { core := { s.core with tmp_len := tl'.toNat, min_clr_len := mcl'.toNat,
                                min_clr_full := mcf' },
          scratch := { s.scratch with conflicts := conf', learned_lits := llits',
                                      min_removed := mrem', search_ticks := ticks',
                                      res_sz := resSz' } } := by
  dsimp only [minShrinkHdrUpd, toFullHdr]
  simp only [FullHdr.set_tmp_len, FullHdr.set_min_clr_len, FullHdr.set_min_clr_full,
    FullHdr.set_conflicts, FullHdr.set_learned_lits, FullHdr.set_min_removed,
    FullHdr.set_search_ticks, FullHdr.set_res_sz, bv64_ofNat_eq_self]

/-- `Spec.Minimize.kissatShrinkBlockSpec` refines `Proof.Minimize.Spec.shrinkBlkSpec`. -/
public theorem shrink_block_legacy_le :
    Proof.Minimize.Spec.shrinkBlkSpec.Le Spec.Minimize.kissatShrinkBlockSpec := by
  rintro ⟨hp, beg, end_b, blvl, max_tr, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨F0, keepLen⟩, R, rfl, hlen, hpre, hm, hQ⟩
  obtain ⟨hcore_inv, hmin0, hno8, hbeg1, hbe, hekl, hklcv, hblvl_bds, hblk, hkeep⟩ := hpre
  obtain ⟨_, F_cur, hw⟩ := hcore_inv
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  let h : FullHdr := toFullHdr c s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcv_eq : h.cur_vars.toNat = s.core.cur_vars := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_le := hlen.core_ok.trail_end_le
  have hal_le := hlen.core_ok.arena_len_le
  have hcle := hw.cur_level_le
  have hcl_eq : h.cur_level.toNat = s.core.cur_level := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_eq : h.trail_end.toNat = s.core.trail_end := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_eq : h.arena_len.toNat = s.core.arena_len := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hspre : Spec.Minimize.ShrinkBlkPre (canonBlkFormula s.core keepLen) h keepLen beg end_b
      max_tr blvl s.core.vals s.core.mrk s.core.tmp s.core.min_clr s.core.lvl s.core.rsns
      s.scratch.shrink_stk s.scratch.wsort s.core.arena s.core.trl s.core.trail_pos :=
    ⟨shim_toBaseBounds hlen, by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.tmp_len_arr.symm,
      by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.trail_pos_len.symm,
      shim_canonBlkTrailInv hlen hw, by rw [hte_eq]; exact hw.trail_pos_inv,
      shim_toMinMarkInv hlen hw hmin0,
      fun v hv => by rw [hcv_eq] at hv; exact hno8 v hv,
      hbeg1, hbe, hekl, by rw [hcv_eq]; exact hklcv,
      ⟨hblvl_bds.1, by rw [hcl_eq]; exact hblvl_bds.2⟩,
      fun j hj1 hj2 => by rw [hcv_eq]; exact hblk j hj1 hj2,
      fun k hk hne => by rw [hcv_eq]; exact hkeep k hk hne⟩
  legacy_open [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk, .arena, .wsort, .min_clr] at hm
  refine ⟨canonBlkFormula s.core keepLen, h, keepLen, s.core.vals, s.core.mrk, s.core.tmp,
    s.core.min_clr, s.core.lvl, s.core.rsns, s.scratch.shrink_stk, s.scratch.wsort, s.core.arena,
    s.core.trl, s.core.trail_pos, (hole c s [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk,
      .arena, .wsort, .min_clr] ⋆ R), hspre, ?_, ?_⟩
  · dsimp only [h, toFullHdr]; framecalc
  · intro ok mrk' tmp' mclr' sstk' wsort' mcl' mcf' ticks' m' _h' hpost hm'
    let s' : FullState := m8ShrinkBlkBoolState s tmp' mrk' mclr' sstk' wsort' mcl'.toNat mcf' ticks'
    have hmcl' : mcl'.toNat ≤ c.max_vars := by have := hpost.mcl_le; rwa [hmv_eq] at this
    have htmp' : tmp'.length = c.max_vars := hpost.tmp_len.trans hlen.core_ok.tmp_len_arr
    have hmrk' : mrk'.length = c.max_vars := hpost.mrk_len.trans hlen.core_ok.mrk_len
    have hmclr' : mclr'.length = c.max_vars := hpost.mclr_len.trans hlen.core_ok.min_clr_len_arr
    have hsstk' : sstk'.length = c.max_vars := hpost.sstk_len.trans hlen.scratch_ok.shrink_stk_len
    have hwsort' : wsort'.length = 2 * c.max_vars := hpost.wsort_len.trans hlen.scratch_ok.wsort_len
    have hlen' : s'.LengthsOk c :=
      ⟨{ hlen.core_ok with
         tmp_len_arr := htmp', mrk_len := hmrk', min_clr_len_arr := hmclr',
         min_clr_len_le := hmcl' },
       { hlen.scratch_ok with shrink_stk_len := hsstk', wsort_len := hwsort' }⟩
    have hcore' : FullOtfsCoreInv c F0 s' :=
      fullOtfsCoreInv_with_min_tmp ⟨hlen, F_cur, hw⟩ htmp' hlen.core_ok.tmp_len_le hmrk'
        hlen.core_ok.min_stk_len hmclr' hmcl' hlen'.scratch_ok
    have hs'_min : FullMinMarkInv s'.core (Spec.activeTmpLits s'.core.tmp keepLen) := by
      have hm := hpost.min_inv
      rw [hcv_eq, hcl_eq, hte_eq, hal_eq] at hm
      have hrem := hm.rem_sound
      simp only [arenaClauseRefs_eq_full] at hrem
      exact ⟨hm.mrk_dom, hm.clr_cov, hrem⟩
    have hs'_post : Spec.ShrinkBlkPost c F0 s s' keepLen beg end_b blvl ok :=
      { frame := rfl
        core_inv := hcore'
        min_inv := hs'_min
        mrk_hi_pres := fun v hv => by rw [← hcv_eq] at hv; exact hpost.mrk_hi_pres v hv
        no_bit8 := fun v hv => by rw [← hcv_eq] at hv; exact hpost.no_bit8 v hv
        bit2_mono := fun v hv => by rw [← hcv_eq] at hv; exact hpost.bit2_mono v hv
        false_tmp_eq := hpost.false_tmp_eq
        outside_tmp_eq := hpost.outside_tmp_eq
        blk_lvl_ok := hpost.blk_lvl_ok
        nodup_pres := hpost.nodup_pres
        entails_pres := fun F' hw' hent =>
          ⟨fullOtfsWitness_with_min hw',
           canonBlk_trans hw' hent (hpost.entails_pres (entails_of_mem (List.mem_cons_self)))⟩
        keep_ok := fun k hk hne => by
          have hk' := hpost.keep_ok k hk hne
          rwa [hcv_eq] at hk' }
    have hhole : hole c s' [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk, .arena, .wsort, .min_clr] =
        hole c s [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk, .arena, .wsort, .min_clr] := by
      dsimp only [s', hole]
      rfl
    refine hQ (ok, ()) s' m' hlen' hs'_post ?_
    have hm'_norm : (Eq ((toFullHdr c s').At c.hdr) ⋆ (array (t := i32) c.pTmp s'.core.tmp ⋆
        (array (t := i8) c.pMark s'.core.mrk ⋆ (array (t := i32) c.pLevel s'.core.lvl ⋆
        (array (t := i32) c.pReason s'.core.rsns ⋆ (array (t := i32) c.pTrail s'.core.trl ⋆
        (array (t := i32) c.pShrinkStk s'.scratch.shrink_stk ⋆
        (array (t := i32) c.pArena s'.core.arena ⋆ (array (t := i32) c.pWsort s'.scratch.wsort ⋆
        (array (t := i32) c.pMinClr s'.core.min_clr ⋆
          (hole c s' [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk, .arena, .wsort, .min_clr] ⋆
            R))))))))))) m' := by
      rw [hhole]
      have hhdr' : minDfsHdrUpd h mcl' mcf' ticks' = toFullHdr c s' := by
        dsimp only [h]; rw [shim_minDfsHdrUpd_eq]; rfl
      dsimp only [_h'] at hm'
      rw [hhdr'] at hm'
      dsimp only [h, toFullHdr, s', m8ShrinkBlkBoolState] at hm' ⊢
      framecalc
    legacy_close [.tmp, .mrk, .lvl, .rsns, .trl, .shrink_stk, .arena, .wsort, .min_clr]
      (s := s') at hm'_norm

/-- `Spec.Minimize.kissatShrinkAndMinimizeImplSpec` refines
`Proof.Minimize.Spec.minShrinkSpec`. -/
public theorem shrink_and_minimize_impl_legacy_le :
    Proof.Minimize.Spec.minShrinkSpec.Le Spec.Minimize.kissatShrinkAndMinimizeImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨F0, F_cur⟩, R, rfl, hlen, hpre, hm, hQ⟩
  obtain ⟨hotfs, hmclr, htp, htle, hnd, hent, hlits, hlvls, huip⟩ := hpre
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hca : c.arena_cap < 2 ^ 32 := by
    have := c.harena; unfold dimacsBound at this; omega
  let h : FullHdr := toFullHdr c s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcv_eq : h.cur_vars.toNat = s.core.cur_vars := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hte_le := hlen.core_ok.trail_end_le
  have htl_le := hlen.core_ok.tmp_len_le
  have hcle := hotfs.cur_level_le
  have htl_eq : h.tmp_len.toNat = s.core.tmp_len := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl_eq : h.cur_level.toNat = s.core.cur_level := by
    dsimp [h, toFullHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmpre : Spec.Minimize.MinShrinkPre F_cur h s.core.vals s.core.mrk s.core.tmp s.core.min_clr
      s.core.lvl s.core.rsns s.scratch.shrink_stk s.scratch.wsort s.core.arena s.core.trl
      s.core.trail_pos s.scratch.work_stk1 :=
    ⟨shim_toBaseBounds hlen, by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.tmp_len_arr.symm,
      by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.trail_pos_len.symm,
      by rw [hmv_eq, hlen.scratch_ok.work_stk1_len]; omega,
      shim_toTrailInv hlen hotfs,
      by dsimp [h, toFullHdr]
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
         exact hotfs.trail_pos_inv,
      fun v hv => by rw [hmv_eq] at hv; exact hmclr.1 v hv,
      by rw [htl_eq]; exact htp, by rw [htl_eq, hcv_eq]; exact htle,
      by rw [htl_eq]; exact hnd, by rw [htl_eq]; exact hent,
      fun k hk => by rw [htl_eq] at hk; rw [hcv_eq]; exact hlits k hk,
      fun k hk1 hk2 => by rw [htl_eq] at hk2; rw [hcl_eq]; exact hlvls k hk1 hk2,
      by rw [hcl_eq]; exact huip⟩
  legacy_open [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk, .wsort, .min_clr,
    .arena, .work_stk1] at hm
  refine ⟨F_cur, h, s.core.vals, s.core.mrk, s.core.tmp, s.core.min_clr, s.core.lvl, s.core.rsns,
    s.scratch.shrink_stk, s.scratch.wsort, s.core.arena, s.core.trl, s.core.trail_pos,
    s.scratch.work_stk1, (hole c s [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk,
      .wsort, .min_clr, .arena, .work_stk1] ⋆ R), hmpre, ?_, ?_⟩
  · dsimp only [h, toFullHdr]; framecalc
  · intro mrk' tmp' mclr' sstk' wsort' ws1' tl' mcl' mcf' conf' llits' mrem' ticks' resSz' m'
      _h' hpost hm'
    let s' : FullState := fullMinShrinkState s tmp' tl'.toNat mrk' mclr' sstk' wsort' ws1'
      mcl'.toNat mcf' conf' llits' mrem' ticks' resSz'
    have htmp' : tmp'.length = c.max_vars := hpost.tmp_len.trans hlen.core_ok.tmp_len_arr
    have hmrk' : mrk'.length = c.max_vars := hpost.mrk_len.trans hlen.core_ok.mrk_len
    have hmclr' : mclr'.length = c.max_vars := hpost.mclr_len.trans hlen.core_ok.min_clr_len_arr
    have hsstk' : sstk'.length = c.max_vars := hpost.sstk_len.trans hlen.scratch_ok.shrink_stk_len
    have hwsort' : wsort'.length = 2 * c.max_vars := hpost.wsort_len.trans hlen.scratch_ok.wsort_len
    have hws1' : ws1'.length = 2 * c.max_vars := hpost.ws1_len.trans hlen.scratch_ok.work_stk1_len
    have hmcl' : mcl'.toNat ≤ c.max_vars := by have := hpost.mcl_le; rwa [hmv_eq] at this
    have htl' : tl'.toNat ≤ c.max_vars := by
      have := hpost.tl_le; rw [htl_eq] at this; exact Nat.le_trans this (Nat.le_trans htle hcv)
    have hlen' : s'.LengthsOk c :=
      ⟨{ hlen.core_ok with
         tmp_len_arr := htmp', tmp_len_le := htl', mrk_len := hmrk',
         min_clr_len_arr := hmclr', min_clr_len_le := hmcl' },
       { hlen.scratch_ok with
         shrink_stk_len := hsstk', wsort_len := hwsort', work_stk1_len := hws1' }⟩
    have hmclr'_0 : FullLitMarksClear c s' :=
      ⟨fun v hv => by rw [← hmv_eq] at hv; exact hpost.mrk_zero v hv, hmclr.2⟩
    have hs'_post : Spec.MinShrinkPost c F0 F_cur s s' :=
      { frame := rfl
        otfs_inv := fullOtfsWitness_with_min hotfs
        marks_clear := hmclr'_0
        tl_pos := hpost.tl_pos
        tl_le := by have := hpost.tl_le; rwa [htl_eq] at this
        head_eq := hpost.head_eq
        vars_nodup := hpost.vars_nodup
        tail_ok := fun j hj1 hj2 => by
          have := hpost.tail_ok j hj1 hj2
          rwa [hcv_eq, hcl_eq] at this
        entails := hpost.entails }
    have hhole : hole c s' [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk, .wsort,
        .min_clr, .arena, .work_stk1] =
        hole c s [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk, .wsort, .min_clr,
          .arena, .work_stk1] := rfl
    refine hQ () s' m' hlen' hs'_post ?_
    have hm'_norm : (Eq ((toFullHdr c s').At c.hdr) ⋆ (array (t := i32) c.pTmp s'.core.tmp ⋆
        (array (t := i8) c.pMark s'.core.mrk ⋆ (array (t := i32) c.pLevel s'.core.lvl ⋆
        (array (t := i32) c.pReason s'.core.rsns ⋆ (array (t := i32) c.pTrail s'.core.trl ⋆
        (array (t := i32) c.pTrailPos s'.core.trail_pos ⋆
        (array (t := i32) c.pShrinkStk s'.scratch.shrink_stk ⋆
        (array (t := i32) c.pWsort s'.scratch.wsort ⋆
        (array (t := i32) c.pMinClr s'.core.min_clr ⋆ (array (t := i32) c.pArena s'.core.arena ⋆
        (array (t := i32) c.pWorkStk1 s'.scratch.work_stk1 ⋆
          (hole c s' [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk, .wsort, .min_clr,
            .arena, .work_stk1] ⋆ R))))))))))))) m' := by
      rw [hhole]
      have hhdr' : minShrinkHdrUpd h tl' mcl' mcf' conf' llits' mrem' ticks' resSz' =
          toFullHdr c s' := by
        dsimp only [h]; rw [shim_minShrinkHdrUpd_eq]; rfl
      dsimp only [_h'] at hm'
      rw [hhdr'] at hm'
      dsimp only [h, toFullHdr, s', fullMinShrinkState] at hm' ⊢
      framecalc
    legacy_close [.tmp, .mrk, .lvl, .rsns, .trl, .trail_pos, .shrink_stk, .wsort, .min_clr,
      .arena, .work_stk1] (s := s') at hm'_norm

end LeanQbe.T.Examples.Kissat.Proof.Minimize
