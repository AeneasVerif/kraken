/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefineBase
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# Refinement Bridge: `Proof.Kitten.Spec` -> `Spec.Kitten` (`Proof.Kitten.SpecRefine`)

Connects the pure `FullMem`-free contracts in `Kissat.Spec.Kitten` (`kittenMaxVarsSpec`,
`kittenInitSpec`, `kittenAddClauseSpec`, `kittenSolveSpec`, and `Spec.Kitten.specs`) to the
existing `K6` proof certificates in `Kissat.Proof.Kitten.Spec` without importing `Proof.Full`:
1. `Spec.XFree` and table hygiene (`kittenSpecs_nodup`, `kittenSpecs_noExit`, `kittenSpecs_xfree`).
2. Refinement theorems (`kittenMaxVarsSpec_le_m6`, `kittenInitSpec_le_step13`,
   `kittenAddClauseSpec_le_step13`, `kittenAddClauseSpec_le_hw`, `kittenSolveSpec_le_step13`)
   and `has_kitten_*` / `sat_kittenSpecs_of_sat_proof` projections.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. `XFree` & Table Hygiene for `Spec.Kitten.specs` -/

theorem kittenMaxVarsSpec_xfree : Spec.Kitten.kittenMaxVarsSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨cap, ⟨⟩⟩; exact h

theorem kittenInitSpec_xfree : Spec.Kitten.kittenInitSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, nv, ⟨⟩⟩; exact h

theorem kittenAddClauseSpec_xfree : Spec.Kitten.kittenAddClauseSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, lp, sz, ⟨⟩⟩; exact h

theorem kittenSolveSpec_xfree : Spec.Kitten.kittenSolveSpec.XFree := by
  intro xs m Q X1 X2 h; rcases xs with ⟨hp, tl, ⟨⟩⟩; exact h

theorem kittenSpecs_nodup : (Spec.Kitten.specs.map SpecEntry.name).Nodup := by
  decide

theorem kittenSpecs_noExit : ∀ e ∈ Spec.Kitten.specs, e.noExit = true := by
  intro e he
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

theorem kittenSpecs_xfree : ∀ e ∈ Spec.Kitten.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact kittenMaxVarsSpec_xfree
  · exact kittenInitSpec_xfree
  · exact kittenAddClauseSpec_xfree
  · exact kittenSolveSpec_xfree


/-! ## 2. Refinement Theorems (`Spec.Kitten` <- `Proof.Kitten.Spec`) -/

private theorem k6MaxV_eq_kittenMaxVars (n : Nat) : k6MaxV n = kittenMaxVars n := by
  unfold k6MaxV kittenMaxVars k6MinScr kittenMinScr k6MaxVCap kittenMaxVCap
  rfl

public theorem toKittenLayout_k6LayoutOfCap {cap : Nat} (hge : k6MinScr ≤ cap)
    (hlt : cap < dimacsBound) :
    toKittenLayout (k6LayoutOfCap cap hge hlt) = kittenLayoutOfCap cap := by
  dsimp only [toKittenLayout, k6LayoutOfCap, kittenLayoutOfCap]
  rw [k6MaxV_eq_kittenMaxVars]

/-- Bridge from `Spec.Kitten.kittenMaxVarsSpec` to `Proof.Kitten.Spec.m6MaxVSpec`. -/
public theorem kittenMaxVarsSpec_le_m6 :
    Spec.Le Spec.Kitten.kittenMaxVarsSpec Spec.m6MaxVSpec := by
  rintro ⟨cap, ⟨⟩⟩ m Q _ h
  change Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m at h
  change Q (BitVec.ofNat 64 (k6MaxV cap.toNat), ()) m
  rwa [k6MaxV_eq_kittenMaxVars]

/-- Bridge from `Spec.Kitten.kittenInitSpec` to `Proof.Kitten.Spec.step13K6InitSpec`. -/
public theorem kittenInitSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenInitSpec Spec.step13K6InitSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q _ ⟨h, avail, maxV, gu, scr, R, hk, hnv, hgu, hscr, hhwm, hm, hQ⟩
  let c := cfgOfKittenHdr h hp avail maxV hk
  obtain ⟨s0, hlok, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hgu hscr hm
  let s := s0.withHdr h
  refine ⟨c, s, R, rfl, hlok, hm_full, ?_, ?_⟩
  · intro hbad
    exfalso
    have hge : kittenMinScr ≤ h.scratch_cap.toNat := hk.scr_ge
    have hmveq : maxV = kittenMaxVars h.scratch_cap.toNat := hk.maxV_eq
    have hkv : k6MaxV c.scratch_cap = kittenMaxVars h.scratch_cap.toNat :=
      k6MaxV_eq_kittenMaxVars _
    have hc_scr : c.scratch_cap = h.scratch_cap.toNat := rfl
    change c.scratch_cap < kittenMinScr ∨ k6MaxV c.scratch_cap < nv.toNat at hbad
    omega
  · intro hscr_ge hnv_le
    let L := k6LayoutOfCap c.scratch_cap hscr_ge hk.scratch_cap_lt
    have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
      toKittenLayout_k6LayoutOfCap hscr_ge hk.scratch_cap_lt
    have hhwm' : K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s.scratch.scratch_buf) := by
      rw [k6HwmClean_iff, toKittenState_ofScratch, hL, hs_gu, hs_scr]
      exact hhwm
    refine ⟨L, k6LayoutOfCap_scrLen hscr_ge hk.scratch_cap_lt, rfl, hhwm', ?_⟩
    intro scr' gu' m'
    dsimp only
    intro hlok' _hpref _hgu_pres _hhw_eq _hhw_lt hhwm_st hinv_st hsync_st hnv_st _hnc hlvl_st
      _hprop _htrl _hunass _hinc hnass_st _hst _hop _hneq hm'
    have hlive : ∀ P : (Nat → Bool) → Prop, KittenLive P h hp avail maxV nv.toNat gu' scr' :=
      fun P =>
        { hdrOk := hk
          nv_le := hnv
          gu_len := hlok'.scratch_ok.glue_used_len
          scr_len := hlok'.scratch_ok.scratch_buf_len
          inv := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6Inv_iff.mp (hinv_st P)
          trailSynced := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6TrailSynced_iff.mp hsync_st
          lvl_zero := by
            rw [← hL, ← toKittenState_ofScratch]
            exact hlvl_st
          nv_eq := by
            rw [← hL, ← toKittenState_ofScratch]
            change (k6StateOfScratch L scr').nv = BitVec.ofNat 32 nv.toNat
            rw [hnv_st, BitVec.ofNat_toNat]
            rfl
          nassump_zero := by
            rw [← hL, ← toKittenState_ofScratch]
            exact hnass_st
          hwmClean := by
            rw [← hL, ← toKittenState_ofScratch]
            exact k6HwmClean_iff.mp hhwm_st }
    have htoh' : toFullHdr c
        { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } } = h :=
      htoh
    exact hQ gu' scr' m' hlive (fullMem_to_kittenWorkMem hk hlok' htoh' hm')

private def mkDummyAddCore (c : FullCfg) : FullCoreState :=
  mkBaseCore (List.replicate (2 * c.max_vars) 0#8) (List.replicate (2 * c.max_vars) 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate (c.max_vars + 1) 0#32) (List.replicate (c.max_vars + 1) 0#32)
    (List.replicate (4 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.minDepth) 0#32) (List.replicate c.arena_cap 0#32)
    (List.replicate c.wcap 0#32)

private def mkDummyAddScratch (c : FullCfg) (gu scr : List (BitVec 32)) : FullScratch :=
  mkBaseScratch (List.replicate (2 * c.max_vars) 0#8) (List.replicate c.max_vars 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#8)
    (List.replicate c.max_vars 0#8) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate c.max_vars 0#32)
    (List.replicate c.max_vars 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate (2 * c.max_vars) 0#32) (List.replicate (2 * c.max_vars) 0#32)
    (List.replicate c.max_vars 0#64) (List.replicate c.max_vars 0#64)
    gu (List.replicate 16 0#32) (List.replicate (3 * c.delayed_cap) 0#32)
    (List.replicate c.red_cap 0#32) (List.replicate c.extend_cap 0#32) scr

/-- Bridge from `Spec.Kitten.kittenAddClauseSpec` to `Proof.Kitten.Spec.step13K6AddClauseSpec`. -/
public theorem kittenAddClauseSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenAddClauseSpec Spec.step13K6AddClauseSpec := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q _
    ⟨h, avail, maxV, nv, P, gu, scr, xs, R, hkLive, hsz_le, hsz_lt, hxs_bnd, hsem, hm, hQ⟩
  have hk := hkLive.hdrOk
  have hgu_len := hkLive.gu_len
  have hscr_len := hkLive.scr_len
  let c := cfgOfKittenHdr h hp avail maxV hk
  let s0 : FullState := ⟨mkDummyAddCore c, mkDummyAddScratch c gu scr⟩
  let s := s0.withHdr h
  have hcore_ok : s.core.LengthsOk c := by
    refine withHdr_baseCore_lengthsOk hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact List.length_replicate
  have hscr_ok : s.scratch.LengthsOk c := by
    refine ⟨List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_replicate, List.length_replicate, List.length_replicate, hgu_len,
      List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
      hscr_len⟩
  have hlok : s.LengthsOk c := ⟨hcore_ok, hscr_ok⟩
  have htoh : toFullHdr c s = h := toFullHdr_withHdr (cfgEq_ofKittenHdr hk s0)
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  have hinv_st : K6Inv L P (k6StateOfScratch L scr) := by
    rw [k6Inv_iff, toKittenState_ofScratch, hL]; exact hkLive.inv
  have hsync_st : K6TrailSynced (k6StateOfScratch L scr) := by
    rw [k6TrailSynced_iff, toKittenState_ofScratch, hL]; exact hkLive.trailSynced
  have hlvl_st : (k6StateOfScratch L scr).lvl = 0#32 := by
    have h0 := hkLive.lvl_zero; rw [← hL, ← toKittenState_ofScratch] at h0; exact h0
  have hnv_eq_nat : (k6StateOfScratch L scr).nv.toNat = nv := by
    have hnv0 := hkLive.nv_eq; rw [← hL, ← toKittenState_ofScratch] at hnv0
    have hnv_eq_bv : (k6StateOfScratch L scr).nv = BitVec.ofNat 32 nv := hnv0
    have hnv_lt_cap : nv ≤ 8192 := by
      have hm1 := hkLive.nv_le
      have hm2 : maxV = k6MaxV h.scratch_cap.toNat := by
        rw [hk.maxV_eq, k6MaxV_eq_kittenMaxVars]
      have hm3 := (k6MaxV_bounds hk.scr_ge).2.1
      omega
    rw [hnv_eq_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxs_bnd' :
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * (k6StateOfScratch L scr).nv.toNat :=
    fun i hi => by rw [hnv_eq_nat]; exact hxs_bnd i hi
  have hsem' : SemEntails P ((xs.take sz.toNat).map BitVec.toNat) := hsem
  have hhwm_st : K6HwmClean L (gu[33]?.getD 0#32) (k6StateOfScratch L scr) := by
    rw [k6HwmClean_iff, toKittenState_ofScratch, hL]; exact hkLive.hwmClean
  let R' := dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur
    s.core.d_val ⋆ R
  have hm_pre : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ array (t := i32) c.pScratchBuf scr ⋆
      array (t := i32) c.pGlueUsed gu ⋆ array (t := i32) lits_ptr xs ⋆ R') m := by
    have hp_eq : hp = c.hdr := rfl
    have hgu_eq : h.glue_used = c.pGlueUsed := (cfgOfKittenHdr_pGlueUsed hk).symm
    have hscr_eq : h.scratch_buf = c.pScratchBuf := (cfgOfKittenHdr_pScratchBuf hk).symm
    rw [hp_eq, hgu_eq, hscr_eq, ← htoh, ← fullHdr_bytes_sep c s] at hm
    dsimp only [R']
    exact sep_cast hm (by ac_rfl)
  refine ⟨c, s, P, L, scr, gu, xs, R', rfl, hlok, rfl, rfl,
    k6LayoutOfCap_scrLen hk.scr_ge hk.scratch_cap_lt, rfl, hinv_st, hsync_st, hlvl_st,
    hsz_le, hsz_lt, hxs_bnd', hsem', hhwm_st, hm_pre, ?_⟩
  intro ok scr' gu' m'
  dsimp only
  intro hlok' _hpref _hgu_pres hhwm' hinv' hsync' hlvl' hnv' hnass' _hass_eq hok_f _ _ hm'
  have hlive' : KittenLive P h hp avail maxV nv gu' scr' :=
    { hdrOk := hk
      nv_le := hkLive.nv_le
      gu_len := hlok'.scratch_ok.glue_used_len
      scr_len := hlok'.scratch_ok.scratch_buf_len
      inv := by rw [← hL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv'
      trailSynced := by rw [← hL, ← toKittenState_ofScratch]; exact k6TrailSynced_iff.mp hsync'
      lvl_zero := by rw [← hL, ← toKittenState_ofScratch]; exact hlvl'
      nv_eq := by
        rw [← hL, ← toKittenState_ofScratch]
        have hnv0 := hkLive.nv_eq; rw [← hL, ← toKittenState_ofScratch] at hnv0
        exact hnv'.trans hnv0
      nassump_zero := by
        rw [← hL, ← toKittenState_ofScratch]
        have hna0 := hkLive.nassump_zero; rw [← hL, ← toKittenState_ofScratch] at hna0
        exact hnass'.trans hna0
      hwmClean := by rw [← hL, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm' }
  have hne' : ok = false →
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
        kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr := fun hfalse => by
    rw [← hL, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
    exact congrArg toKittenState (hok_f hfalse)
  have hm_out : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    let s' : FullState :=
      { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
    have hp_eq : c.hdr = hp := rfl
    have hgu_eq : c.pGlueUsed = h.glue_used := cfgOfKittenHdr_pGlueUsed hk
    have hscr_eq : c.pScratchBuf = h.scratch_buf := cfgOfKittenHdr_pScratchBuf hk
    have htoh' : toFullHdr c s' = h := htoh
    dsimp only [R'] at hm'
    have hm1 : ((dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s'.core.d_cur
          s'.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s')) ⋆
        array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) c.pScratchBuf scr' ⋆
        array (t := i32) lits_ptr xs ⋆ R) m' := sep_cast hm' (by ac_rfl)
    rw [fullHdr_bytes_sep c s', htoh', hp_eq, hgu_eq, hscr_eq] at hm1
    exact hm1
  exact hQ ok gu' scr' m' hlive' hne' hm_out

/-- Bridge from `Spec.Kitten.kittenAddClauseSpec` to `Proof.Kitten.Spec.step13K6AddClauseHwSpec`. -/
public theorem kittenAddClauseSpec_le_hw :
    Spec.Le Spec.Kitten.kittenAddClauseSpec Spec.step13K6AddClauseHwSpec :=
  fun a m Q X h =>
    Spec.step13K6AddClauseSpec_le_hw a m Q X (kittenAddClauseSpec_le_step13 a m Q X h)

/-- Bridge from `Spec.Kitten.kittenSolveSpec` to `Proof.Kitten.Spec.step13K6SolveSpec`. -/
public theorem kittenSolveSpec_le_step13 :
    Spec.Le Spec.Kitten.kittenSolveSpec Spec.step13K6SolveSpec := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q _ ⟨h, avail, maxV, nv, P, gu, scr, R, hkLive, hm, hQ⟩
  have hk := hkLive.hdrOk
  let c := cfgOfKittenHdr h hp avail maxV hk
  obtain ⟨s0, hlok, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hkLive.gu_len hkLive.scr_len hm
  let s := s0.withHdr h
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  have hinv_st : K6Inv L P (k6StateOfScratch L s.scratch.scratch_buf) := by
    rw [k6Inv_iff, toKittenState_ofScratch, hL, hs_scr]; exact hkLive.inv
  refine ⟨c, s, P, L, R, rfl, hlok, k6LayoutOfCap_scrLen hk.scr_ge hk.scratch_cap_lt, rfl,
    hinv_st, hm_full, ?_⟩
  intro r fuel' scr' m'
  dsimp only
  intro hlok' hfuel _hpref _hinv' _hsync' _hnv' _htail hnass_eq _hass_eq _hneq hr hinc hunsat hm'
  let h' : FullHdr := { h with fuel := fuel' }
  have hk' : KittenHdrOk h' hp avail maxV := Proofs.Kitten.kittenHdrOk_with_fuel hk fuel'
  have hscr' : scr'.length = h.scratch_cap.toNat := hlok'.scratch_ok.scratch_buf_len
  have hfuel_le : fuel'.toNat ≤ h.fuel.toNat := by
    have hsf : s.core.fuel = h.fuel := by have := congrArg FullHdr.fuel htoh; exact this
    rwa [← hsf]
  have hinc' :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
        r = 20#64 := fun hne => by
    have hl0 : (k6StateOfScratch L s.scratch.scratch_buf).lvl = 0#32 := by
      have hk0 := hkLive.lvl_zero
      rwa [← hL, ← toKittenState_ofScratch, ← hs_scr] at hk0
    have hi0 : (k6StateOfScratch L s.scratch.scratch_buf).incons ≠ 0#32 := by
      rwa [← hL, ← toKittenState_ofScratch, ← hs_scr] at hne
    exact hinc ⟨hl0, hi0⟩
  have hunsat' : r = 20#64 → ∀ β, ¬ P β := fun hr20 β hβ => by
    have hn0 : (k6StateOfScratch L scr').nassump = 0#32 := by
      have hna0 := hkLive.nassump_zero
      rw [← hL, ← toKittenState_ofScratch, ← hs_scr] at hna0
      exact hnass_eq.trans hna0
    have hemp : k6AssumpLitsS L scr' = [] := by
      unfold k6AssumpLitsS k6AssumpLits
      rw [hn0]
      simp
    have hsat_nil : (unitsCnf (k6AssumpLitsS L scr')).Sat β := by
      rw [hemp]
      exact (sat_unitsCnf_iff β []).mpr (fun _ hmem => nomatch hmem)
    exact hunsat hr20 β hβ hsat_nil
  let s' : FullState :=
    { s with
      core := { s.core with fuel := fuel' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have htoh' : toFullHdr c s' = h' := by
    change { toFullHdr c s with fuel := fuel' } = h'
    rw [htoh]
  have hm_out := fullMem_to_kittenWorkMem hk' hlok' htoh' hm'
  change (Eq (h'.At hp) ⋆ kittenWorkMem h' hp avail s.scratch.glue_used scr' ⋆ R) m' at hm_out
  rw [hs_gu] at hm_out
  exact hQ r fuel' scr' m' hk' hscr' hfuel_le hr hunsat' hinc' hm_out

/-- Project `Γ.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_max_vars {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec :=
  (Spec.has_kitten_max_vars h).of_le kittenMaxVarsSpec_le_m6

/-- Project `Γ.Has "kitten_init" Spec.Kitten.kittenInitSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_init {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_init" Spec.Kitten.kittenInitSpec :=
  (Spec.has_kitten_init h).of_le kittenInitSpec_le_step13

/-- Project `Γ.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_add_clause {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec :=
  (Spec.has_kitten_add_clause_hw h).of_le kittenAddClauseSpec_le_hw

/-- Project `Γ.Has "kitten_solve" Spec.Kitten.kittenSolveSpec` from
`Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem has_kitten_solve {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kitten_solve" Spec.Kitten.kittenSolveSpec :=
  (Spec.has_kitten_solve h).of_le kittenSolveSpec_le_step13

/-- Derive `Γ.Sat Spec.Kitten.specs` directly from `Γ.Sat Proof.Kitten.Spec.specs`. -/
public theorem sat_kittenSpecs_of_sat_proof {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Sat Spec.Kitten.specs := by
  intro e he xs m Q X hs
  simp only [Spec.Kitten.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact has_kitten_max_vars h xs m Q X (kittenMaxVarsSpec_xfree xs m Q X _ hs)
  · exact has_kitten_init h xs m Q X (kittenInitSpec_xfree xs m Q X _ hs)
  · exact has_kitten_add_clause h xs m Q X (kittenAddClauseSpec_xfree xs m Q X _ hs)
  · exact has_kitten_solve h xs m Q X (kittenSolveSpec_xfree xs m Q X _ hs)

end LeanQbe.T.Examples.Kissat.Proof.Kitten
