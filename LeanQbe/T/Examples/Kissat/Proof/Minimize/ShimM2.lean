/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.LegacySpec
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_lower_literal
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shims for `Minimize` M2 (`Proof.Minimize.ShimM2`)

Proves `minimize_mark_legacy_le`, `minimize_literal_legacy_le`, and
`shrink_lower_literal_legacy_le` (`Proof.Minimize.Spec.<legacy>.Le <newSpec>`),
bridging the Wave 4A small-footprint `FrameCalc` specifications to the legacy `FullMem` contracts.
-/

set_option autoImplicit false
set_option framecalc.check false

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

private theorem toFullHdr_max_vars (c : FullCfg) (s : FullState) :
    (toFullHdr c s).max_vars.toNat = c.max_vars := by
  have h : c.max_vars < 2 ^ 64 := by have := c.hmaxv; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_cur_vars (c : FullCfg) (s : FullState)
    (hcv : s.core.cur_vars ≤ c.max_vars) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have h : s.core.cur_vars < 2 ^ 64 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_arena_len (c : FullCfg) (s : FullState)
    (hal : s.core.arena_len ≤ c.arena_cap) :
    (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
  have h : s.core.arena_len < 2 ^ 64 := by
    have := c.harena; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_trail_end (c : FullCfg) (s : FullState)
    (hte : s.core.trail_end ≤ s.core.cur_vars) (hcv : s.core.cur_vars ≤ c.max_vars) :
    (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
  have h : s.core.trail_end < 2 ^ 64 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_cur_level (c : FullCfg) (s : FullState)
    (hcl : s.core.cur_level ≤ s.core.trail_end) (hte : s.core.trail_end ≤ s.core.cur_vars)
    (hcv : s.core.cur_vars ≤ c.max_vars) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have h : s.core.cur_level < 2 ^ 64 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_min_clr_len (c : FullCfg) (s : FullState)
    (hmc : s.core.min_clr_len ≤ c.max_vars) :
    (toFullHdr c s).min_clr_len.toNat = s.core.min_clr_len := by
  have h : s.core.min_clr_len < 2 ^ 64 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem arenaSkipShrk_eq_full (ar : List (BitVec 32)) (alen p fuel : Nat) :
    arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    unfold arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact ih (p + 1)
      · rfl
    · rfl

private theorem arenaNextOff_eq_full (ar : List (BitVec 32)) (alen cref : Nat) :
    arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold arenaNextOff fullArenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact arenaSkipShrk_eq_full _ _ _ _
      · rfl

private theorem arenaScanRefs_eq_full (ar : List (BitVec 32)) (alen pos fuel : Nat) :
    arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ f ih =>
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_full, ih]
    · rfl

private theorem arenaClauseRefs_eq_full (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_full k.arena k.arena_len 0 k.arena_len

private theorem fullMinMarkInv_to_minMarkInv {k : FullCoreState} {keep : List Nat}
    (h : FullMinMarkInv k keep) :
    MinMarkInv k.cur_vars k.cur_level k.trail_end k.arena_len k.min_clr_len k.min_clr_full
      k.mrk k.min_clr k.trl k.lvl k.rsns k.arena keep := by
  refine ⟨h.mrk_dom, h.clr_cov, fun idx hidx h2 => ?_⟩
  have hr := h.rem_sound idx hidx h2
  rw [← arenaClauseRefs_eq_full k] at hr
  exact hr

private theorem minMarkInv_to_fullMinMarkInv {k : FullCoreState} {keep : List Nat}
    (h : MinMarkInv k.cur_vars k.cur_level k.trail_end k.arena_len k.min_clr_len k.min_clr_full
      k.mrk k.min_clr k.trl k.lvl k.rsns k.arena keep) :
    FullMinMarkInv k keep := by
  refine ⟨h.mrk_dom, h.clr_cov, fun idx hidx h2 => ?_⟩
  have hr := h.rem_sound idx hidx h2
  rw [arenaClauseRefs_eq_full k] at hr
  exact hr

private theorem toMinLitDfsPre {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {keepSet : List Nat} {lit : BitVec 32}
    (hpre : Spec.MinLitBasePre c F0 s keepSet lit) (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    MinLitDfsPre F_cur (toFullHdr c s) lit s.core.vals s.core.mrk s.core.min_clr s.core.lvl
      s.core.rsns s.scratch.shrink_stk s.scratch.wsort s.core.arena s.core.trl keepSet := by
  have hlen := hpre.core_inv.1
  have hmv := toFullHdr_max_vars c s
  have hcv := toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le
  have hal := toFullHdr_arena_len c s hlen.core_ok.arena_len_le
  have hte := toFullHdr_trail_end c s hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  have hcl := toFullHdr_cur_level c s hw.cur_level_le hlen.core_ok.trail_end_le
    hlen.core_ok.cur_vars_le
  have hmc := toFullHdr_min_clr_len c s hlen.core_ok.min_clr_len_le
  have hal_lt : s.core.arena_len < 2 ^ 32 := by
    have h1 := c.harena; have h2 := hlen.core_ok.arena_len_le
    unfold dimacsBound at h1; omega
  refine
    { bounds :=
        { mv_lt := by rw [hmv]; have := c.hmaxv; unfold dimacsBound at this; omega
          cv_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
          alen_lt := by rw [hal]; exact hal_lt
          trl_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
          mcl_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
          mrk_len := by rw [hmv]; exact Nat.le_of_eq hlen.core_ok.mrk_len.symm
          mclr_len := by rw [hmv]; exact Nat.le_of_eq hlen.core_ok.min_clr_len_arr.symm
          lvl_len := by rw [hmv]; exact Nat.le_of_eq hlen.core_ok.lvl_len.symm
          rsns_len := by rw [hmv]; exact Nat.le_of_eq hlen.core_ok.rsns_len.symm
          sstk_len := by rw [hmv]; exact Nat.le_of_eq hlen.scratch_ok.shrink_stk_len.symm
          wsort_len := by rw [hmv]; exact Nat.le_of_eq hlen.scratch_ok.wsort_len.symm
          ar_len := by
            rw [hal]
            exact Nat.le_trans hlen.core_ok.arena_len_le
              (Nat.le_of_eq hlen.core_ok.arena_len_arr.symm)
          trl_len := by
            rw [hte]
            exact Nat.le_trans hlen.core_ok.trail_end_le
              (Nat.le_trans hlen.core_ok.cur_vars_le (Nat.le_of_eq hlen.core_ok.trl_len.symm))
          vals_len := by
            rw [hcv]
            have := hlen.core_ok.cur_vars_le
            have := hlen.core_ok.vals_len
            omega }
      trail_inv :=
        { arena :=
            { refs_wf := fun r hr => by
                rw [hal] at hr; rw [arenaClauseRefs_eq_full] at hr
                have hwf := hw.arena.refs_wf r hr
                rw [hal]
                exact ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1,
                  by rw [arenaNextOff_eq_full]; exact hwf.2.2.2.1⟩
              lits_lt := fun r hr hg l hl => by
                rw [hal, arenaClauseRefs_eq_full] at hr
                rw [hcv]
                exact hw.arena.lits_lt r hr hg l hl
              entails := fun r hr hg => by
                rw [hal, arenaClauseRefs_eq_full] at hr
                exact hw.arena.entails r hr hg }
          cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
          trail_lits_lt := fun i hi => by rw [hte] at hi; rw [hcv]; exact hw.trail_lits_lt i hi
          trail_vars_nodup := fun i j hi hj => by
            rw [hte] at hi hj; exact hw.trail_vars_nodup i j hi hj
          vals_false_iff := fun l hl => by
            rw [hcv] at hl; rw [hte]; exact hw.vals_false_iff l hl
          lvl_le := fun i hi => by rw [hte] at hi; rw [hcl]; exact hw.lvl_le i hi
          level0_sound := fun i hi => by rw [hte] at hi; exact hw.level0_sound i hi
          reason_inv_below := fun idx hidx hlv hne => by
            rw [hte] at hidx; rw [hcl] at hlv
            have hr := hw.reason_inv_below idx hidx hlv hne
            rw [hcv, hal, arenaClauseRefs_eq_full]; exact hr }
      min_inv := by
        rw [hcv, hcl, hte, hal, hmc]
        exact fullMinMarkInv_to_minMarkInv hpre.min_inv
      lit_lt := by rw [hcv]; exact hpre.lit_lt
      lit_false := hpre.lit_false
      lvl_lt := by rw [hcl]; exact hpre.lvl_lt
      no_bit8 := fun v hv => hpre.no_bit8 v (by rwa [← hcv]) }

private def dfsPostState (s : FullState) (mrk' : List (BitVec 8))
    (mclr' wsort' : List (BitVec 32)) (mcl' mcf' ticks' : BitVec 64) : FullState :=
  { core := { s.core with
      mrk := mrk', min_clr := mclr', min_clr_len := mcl'.toNat, min_clr_full := mcf' }
    scratch := { s.scratch with wsort := wsort', search_ticks := ticks' } }

private theorem dfsPostState_lengths {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) {mrk' : List (BitVec 8)} {mclr' wsort' : List (BitVec 32)}
    {mcl' mcf' ticks' : BitVec 64}
    (hmrk : mrk'.length = s.core.mrk.length) (hmclr : mclr'.length = s.core.min_clr.length)
    (hwsort : wsort'.length = s.scratch.wsort.length) (hmcl : mcl'.toNat ≤ c.max_vars) :
    (dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks').LengthsOk c :=
  ⟨{ hlen.core_ok with
      mrk_len := hmrk.trans hlen.core_ok.mrk_len
      min_clr_len_arr := hmclr.trans hlen.core_ok.min_clr_len_arr
      min_clr_len_le := hmcl },
   { hlen.scratch_ok with wsort_len := hwsort.trans hlen.scratch_ok.wsort_len }⟩

private theorem toFullHdr_dfsPostState (c : FullCfg) (s : FullState)
    (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32)) (mcl' mcf' ticks' : BitVec 64) :
    toFullHdr c (dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks') =
      minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks' := by
  dsimp only [toFullHdr, dfsPostState, minDfsHdrUpd, FullHdr.set_min_clr_len,
    FullHdr.set_min_clr_full, FullHdr.set_search_ticks]
  simp [BitVec.ofNat_toNat]

private theorem dfsPostState_hole (c : FullCfg) (s : FullState)
    (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32)) (mcl' mcf' ticks' : BitVec 64) :
    hole c (dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks')
        [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] =
      hole c s [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] :=
  hole_congr fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl

private theorem dfsPostState_markPost {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {keepSet : List Nat} (hlen : s.LengthsOk c)
    (hw : FullOtfsWitnessInv c F0 F_cur s.core)
    {mrk' : List (BitVec 8)} {mclr' wsort' : List (BitVec 32)} {mcl' mcf' ticks' : BitVec 64}
    (hpost : MinMarkPost (toFullHdr c s) s.core.mrk mrk' s.core.min_clr mclr' s.scratch.wsort
      wsort' s.core.trl s.core.lvl s.core.rsns s.core.arena mcl' mcf' keepSet) :
    let s' := dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks'
    Spec.MinMarkPost s s' keepSet := by
  intro s'
  have hcv := toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le
  have hcl := toFullHdr_cur_level c s hw.cur_level_le hlen.core_ok.trail_end_le
    hlen.core_ok.cur_vars_le
  have hte := toFullHdr_trail_end c s hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  have hal := toFullHdr_arena_len c s hlen.core_ok.arena_len_le
  refine
    { frame := rfl
      mrk_hi_pres := fun v hv => hpost.mrk_hi_pres v (by rw [hcv]; exact hv)
      bit2_mono := fun v hv => hpost.bit2_mono v (by rw [hcv]; exact hv)
      bit8_pres := fun v hv => hpost.bit8_pres v (by rw [hcv]; exact hv)
      min_inv := minMarkInv_to_fullMinMarkInv (by
        have hmi := hpost.min_inv
        rw [hcv, hcl, hte, hal] at hmi
        exact hmi) }

private theorem dfsPostState_close {c : FullCfg} {s : FullState} {R : Mem 64 → Prop}
    {mrk' : List (BitVec 8)} {mclr' wsort' : List (BitVec 32)} {mcl' mcf' ticks' : BitVec 64}
    {m' : Mem 64}
    (hm' : (Eq ((minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').At c.hdr) ⋆
        array (t := i32) (toFullHdr c s).reason s.core.rsns ⋆
        array (t := i8) (toFullHdr c s).mark mrk' ⋆
        array (t := i32) (toFullHdr c s).level s.core.lvl ⋆
        array (t := i32) (toFullHdr c s).arena s.core.arena ⋆
        array (t := i32) (toFullHdr c s).wsort wsort' ⋆
        array (t := i32) (toFullHdr c s).shrink_stk s.scratch.shrink_stk ⋆
        array (t := i32) (toFullHdr c s).min_clr mclr' ⋆
        (hole c s [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] ⋆ R)) m') :
    let s' := dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks'
    (FullMem c s' ⋆ R) m' := by
  intro s'
  have hm'_norm :
      (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i32) c.pReason s'.core.rsns ⋆
        array (t := i8) c.pMark s'.core.mrk ⋆ array (t := i32) c.pLevel s'.core.lvl ⋆
        array (t := i32) c.pArena s'.core.arena ⋆ array (t := i32) c.pWsort s'.scratch.wsort ⋆
        array (t := i32) c.pShrinkStk s'.scratch.shrink_stk ⋆
        array (t := i32) c.pMinClr s'.core.min_clr ⋆
        (hole c s' [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] ⋆ R)) m' := by
    rw [toFullHdr_dfsPostState, dfsPostState_hole]
    dsimp only [s', dfsPostState, toFullHdr] at hm' ⊢
    exact hm'
  legacy_close [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] (s := s') at hm'_norm

public section

/-- `Spec.Minimize.kissatMinimizeMarkSpec` refines `Proof.Minimize.Spec.minMarkSpec`. -/
theorem minimize_mark_legacy_le :
    Proof.Minimize.Spec.minMarkSpec.Le Spec.Minimize.kissatMinimizeMarkSpec := by
  rintro ⟨hp, v, tag, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, _, hm, hQ⟩
  have hmv_lt : c.max_vars < 2 ^ 32 := by have := c.hmaxv; unfold dimacsBound at this; omega
  have hcv_le := hlen.core_ok.cur_vars_le
  have hcv := toFullHdr_cur_vars c s hcv_le
  have hmc := toFullHdr_min_clr_len c s hlen.core_ok.min_clr_len_le
  legacy_open [.mrk, .min_clr] at hm
  refine ⟨toFullHdr c s, s.core.mrk, s.core.min_clr, hole c s [.mrk, .min_clr] ⋆ R,
    by rw [hcv]; omega,
    by rw [hcv]; exact Nat.le_trans hcv_le (Nat.le_of_eq hlen.core_ok.mrk_len.symm),
    by rw [hcv]; exact Nat.le_trans hcv_le (Nat.le_of_eq hlen.core_ok.min_clr_len_arr.symm),
    by dsimp only [toFullHdr]; framecalc, fun m' hm' => ?_⟩
  by_cases hnoop : s.core.cur_vars ≤ v.toNat ∨ (s.core.mrk[v.toNat]?.getD 0#8 &&& tag) ≠ 0#8
  · have hnoop' : (toFullHdr c s).cur_vars.toNat ≤ v.toNat ∨
        (s.core.mrk[v.toNat]?.getD 0#8 &&& tag) ≠ 0#8 := by rwa [hcv]
    simp only [minMarkHdr, minMarkMrk, minMarkMclr, hnoop', ↓reduceIte] at hm'
    refine hQ () s m' hlen (by simp [hnoop]) ?_
    have hm'_norm :
        (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i8) c.pMark s.core.mrk ⋆
          array (t := i32) c.pMinClr s.core.min_clr ⋆
          (hole c s [.mrk, .min_clr] ⋆ R)) m' := by
      dsimp only [toFullHdr] at hm' ⊢; framecalc
    legacy_close [.mrk, .min_clr] (s := s) at hm'_norm
  · have hnoop' : ¬ ((toFullHdr c s).cur_vars.toNat ≤ v.toNat ∨
        (s.core.mrk[v.toNat]?.getD 0#8 &&& tag) ≠ 0#8) := by rwa [hcv]
    let s' := fullMinMarkState s v.toNat tag
    have hs'_mrk : s'.core.mrk = minMarkMrk (toFullHdr c s) s.core.mrk v.toNat tag := by
      dsimp only [s', fullMinMarkState, fullMinMarkCore, minMarkMrk]
      rw [ite_eq_right hnoop']
    have hs'_mclr : s'.core.min_clr =
        minMarkMclr (toFullHdr c s) s.core.mrk s.core.min_clr v.toNat tag := by
      dsimp only [s', fullMinMarkState, fullMinMarkCore, minMarkMclr]
      rw [ite_eq_right hnoop', hcv, hmc]
    have hs'_hdr : toFullHdr c s' = minMarkHdr (toFullHdr c s) s.core.mrk v.toNat tag := by
      dsimp only [s', fullMinMarkState, fullMinMarkCore, minMarkHdr]
      rw [ite_eq_right hnoop', hcv, hmc]
      by_cases hcur0 : s.core.mrk[v.toNat]?.getD 0#8 = 0#8
      · by_cases hclt : s.core.min_clr_len < s.core.cur_vars
        · have hadd1 : BitVec.ofNat 64 (s.core.min_clr_len + 1) =
              BitVec.ofNat 64 s.core.min_clr_len + 1#64 := by
            have hm := c.hmaxv; unfold dimacsBound at hm
            have := hlen.core_ok.min_clr_len_le
            bv_omega
          simp [hcur0, hclt, toFullHdr, FullHdr.set_min_clr_len, hadd1]
        · simp [hcur0, hclt, toFullHdr, FullHdr.set_min_clr_full]
      · simp [hcur0, toFullHdr]
    have hlen' : s'.LengthsOk c := by
      dsimp only [s', fullMinMarkState, fullMinMarkCore]
      refine ⟨{ hlen.core_ok with
        mrk_len := by simp [hlen.core_ok.mrk_len]
        min_clr_len_arr := by split <;> simp [hlen.core_ok.min_clr_len_arr]
        min_clr_len_le := by
          dsimp only; split
          · omega
          · exact hlen.core_ok.min_clr_len_le },
        hlen.scratch_ok⟩
    have hhole : hole c s' [.mrk, .min_clr] = hole c s [.mrk, .min_clr] :=
      hole_congr fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
    refine hQ () s' m' hlen' (by simp [s', hnoop]) ?_
    have hm'_norm :
        (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i8) c.pMark s'.core.mrk ⋆
          array (t := i32) c.pMinClr s'.core.min_clr ⋆
          (hole c s' [.mrk, .min_clr] ⋆ R)) m' := by
      rw [hs'_hdr, hs'_mrk, hs'_mclr, hhole]
      dsimp only [toFullHdr] at hm' ⊢; framecalc
    legacy_close [.mrk, .min_clr] (s := s') at hm'_norm

/-- `Spec.Minimize.kissatMinimizeLiteralSpec` refines `Proof.Minimize.Spec.minLitDfsSpec`. -/
theorem minimize_literal_legacy_le :
    Proof.Minimize.Spec.minLitDfsSpec.Le Spec.Minimize.kissatMinimizeLiteralSpec := by
  rintro ⟨hp, root_lit, minimizing, check_used, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨F0, keepSet⟩, R, rfl, hlen, hpre, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hpre.core_inv.2
  have hcv := toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le
  have hcl := toFullHdr_cur_level c s hw.cur_level_le hlen.core_ok.trail_end_le
    hlen.core_ok.cur_vars_le
  have hte := toFullHdr_trail_end c s hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  have hal := toFullHdr_arena_len c s hlen.core_ok.arena_len_le
  have hmv := toFullHdr_max_vars c s
  legacy_open [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] at hm
  refine ⟨F_cur, toFullHdr c s, s.core.vals, s.core.mrk, s.core.min_clr, s.core.lvl, s.core.rsns,
    s.scratch.shrink_stk, s.scratch.wsort, s.core.arena, s.core.trl, keepSet,
    hole c s [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] ⋆ R,
    toMinLitDfsPre hpre hw, by dsimp only [toFullHdr]; framecalc,
    fun ok mrk' mclr' wsort' mcl' mcf' ticks' m' hpost hok hm' => ?_⟩
  let s' := dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks'
  have hlen' : s'.LengthsOk c :=
    dfsPostState_lengths hlen hpost.mrk_len hpost.mclr_len hpost.wsort_len
      (by have := hpost.mcl_le; rwa [hmv] at this)
  have hs'_post : Spec.MinMarkPost s s' keepSet := dfsPostState_markPost hlen hw hpost
  have hcv_s' : s'.core.cur_vars = (toFullHdr c s).cur_vars.toNat := hcv.symm
  have hcl_s' : s'.core.cur_level = (toFullHdr c s).cur_level.toNat := hcl.symm
  have hte_s' : s'.core.trail_end = (toFullHdr c s).trail_end.toNat := hte.symm
  have hal_s' : s'.core.arena_len = (toFullHdr c s).arena_len.toNat := hal.symm
  have hok' : ok = true →
      (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
        FullMinMarkInv s'.core keep') ∧
      FullMinMarkInv (fullMinMarkCore s'.core (root_lit.toNat / 2) 2#8) keepSet := fun htrue => by
    obtain ⟨hk1, hk2⟩ := hok htrue
    refine ⟨fun keep' hkp => minMarkInv_to_fullMinMarkInv (by
      rw [hcv_s', hcl_s', hte_s', hal_s']
      exact hk1 keep' hkp), ?_⟩
    apply minMarkInv_to_fullMinMarkInv
    let v := root_lit.toNat / 2
    have hv_lt : v < s'.core.cur_vars := by have := hpre.lit_lt; exact Nat.div_lt_of_lt_mul this
    have hv_mrk : v < mrk'.length := by
      have hml := hlen'.core_ok.mrk_len
      have hcvl := hlen'.core_ok.cur_vars_le
      dsimp only [s', dfsPostState] at hml hcvl
      omega
    have hnoop_f : ¬ ((minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').cur_vars.toNat ≤ v ∨
        (mrk'[v]?.getD 0#8 &&& 2#8) ≠ 0#8) ↔ (mrk'[v]?.getD 0#8 &&& 2#8) = 0#8 := by
      have hcv_d : (minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').cur_vars.toNat =
          s'.core.cur_vars := hcv
      rw [hcv_d]
      constructor
      · intro h
        exact Classical.byContradiction fun hne => h (Or.inr hne)
      · intro hz h
        rcases h with hge | hne
        · omega
        · exact hne hz
    by_cases h2 : (mrk'[v]?.getD 0#8 &&& 2#8) = 0#8
    · have hnot : ¬ ((minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').cur_vars.toNat ≤
          root_lit.toNat / 2 ∨ (mrk'[root_lit.toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) :=
        hnoop_f.mpr h2
      have hk2' := hk2
      have hadd1 : (mcl' + 1#64).toNat = mcl'.toNat + 1 := by
        have hmcl_max := hpost.mcl_le; rw [hmv] at hmcl_max
        have hmv32 : c.max_vars < 2 ^ 32 := by have := c.hmaxv; unfold dimacsBound at this; omega
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      dsimp only [minMarkHdr, minMarkMrk, minMarkMclr] at hk2'
      simp only [hnot, ↓reduceIte] at hk2'
      rw [hcv, hcl, hte, hal] at hk2'
      dsimp only [fullMinMarkCore, s', dfsPostState, minDfsHdrUpd, FullHdr.set_min_clr_len,
        FullHdr.set_min_clr_full, FullHdr.set_search_ticks] at hk2' ⊢
      simp only [hcv] at hk2'
      by_cases hcur0 : mrk'[root_lit.toNat / 2]?.getD 0#8 = 0#8
      · by_cases hclt : mcl'.toNat < s.core.cur_vars
        · simp only [hcur0, hclt, ↓reduceIte, not_true_eq_false, and_false, and_self] at hk2' ⊢
          rw [hadd1] at hk2'
          exact hk2'
        · simp only [hcur0, hclt, ↓reduceIte, not_false_eq_true, and_false, and_self] at hk2' ⊢
          exact hk2'
      · simp only [hcur0, false_and, ↓reduceIte] at hk2' ⊢
        exact hk2'
    · have hyes : (minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').cur_vars.toNat ≤
          root_lit.toNat / 2 ∨ (mrk'[root_lit.toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := Or.inr h2
      have hk2' := hk2
      have hmcl_d : (minDfsHdrUpd (toFullHdr c s) mcl' mcf' ticks').min_clr_len.toNat =
          mcl'.toNat := by
        dsimp only [minDfsHdrUpd, FullHdr.set_min_clr_len, FullHdr.set_min_clr_full,
          FullHdr.set_search_ticks]
      have hne0 : mrk'[root_lit.toNat / 2]?.getD 0#8 ≠ 0#8 := fun hz =>
        h2 (by change (mrk'[root_lit.toNat / 2]?.getD 0#8 &&& 2#8) = 0#8; simp [hz])
      have hor_self : mrk'[v]?.getD 0#8 ||| 2#8 = mrk'[v]?.getD 0#8 := by
        have hb := h2
        rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some] at hb ⊢
        have hdec : ∀ x : BitVec 8, (x &&& 2#8) ≠ 0#8 → x ||| 2#8 = x := by decide
        exact hdec _ hb
      have hset_self : mrk'.set (root_lit.toNat / 2)
          (mrk'[root_lit.toNat / 2]?.getD 0#8 ||| 2#8) = mrk' := by
        change mrk'.set v (mrk'[v]?.getD 0#8 ||| 2#8) = mrk'
        rw [hor_self, List.getElem?_eq_getElem hv_mrk, Option.getD_some, List.set_getElem_self]
      dsimp only [minMarkHdr, minMarkMrk, minMarkMclr] at hk2'
      simp only [hyes, ↓reduceIte, hmcl_d] at hk2'
      rw [hcv, hcl, hte, hal] at hk2'
      dsimp only [fullMinMarkCore, s', dfsPostState]
      simp only [hne0, false_and, ↓reduceIte, hset_self]
      exact hk2'
  exact hQ (ok, ()) s' m' hlen' ⟨hs'_post, hok'⟩ (dfsPostState_close hm')

/-- `Spec.Minimize.kissatShrinkLowerLiteralSpec` refines `Proof.Minimize.Spec.shrinkLowerSpec`. -/
theorem shrink_lower_literal_legacy_le :
    Proof.Minimize.Spec.shrinkLowerSpec.Le Spec.Minimize.kissatShrinkLowerLiteralSpec := by
  rintro ⟨hp, ot, ov, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, keepSet⟩, R, rfl, hlen, ⟨hov, hpre⟩, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hpre.core_inv.2
  have hcv := toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le
  have hcl := toFullHdr_cur_level c s hw.cur_level_le hlen.core_ok.trail_end_le
    hlen.core_ok.cur_vars_le
  have hte := toFullHdr_trail_end c s hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  have hal := toFullHdr_arena_len c s hlen.core_ok.arena_len_le
  have hmv := toFullHdr_max_vars c s
  legacy_open [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] at hm
  refine ⟨F_cur, toFullHdr c s, s.core.vals, s.core.mrk, s.core.min_clr, s.core.lvl, s.core.rsns,
    s.scratch.shrink_stk, s.scratch.wsort, s.core.arena, s.core.trl, keepSet,
    hole c s [.rsns, .mrk, .lvl, .arena, .wsort, .shrink_stk, .min_clr] ⋆ R,
    hov, toMinLitDfsPre hpre hw, by dsimp only [toFullHdr]; framecalc,
    fun ok mrk' mclr' wsort' mcl' mcf' ticks' m' hpost hok hm' => ?_⟩
  let s' := dfsPostState s mrk' mclr' wsort' mcl' mcf' ticks'
  have hlen' : s'.LengthsOk c :=
    dfsPostState_lengths hlen hpost.mrk_len hpost.mclr_len hpost.wsort_len
      (by have := hpost.mcl_le; rwa [hmv] at this)
  exact hQ (ok, ()) s' m' hlen' ⟨dfsPostState_markPost hlen hw hpost, hok⟩ (dfsPostState_close hm')

end

end LeanQbe.T.Examples.Kissat.Proof.Minimize
