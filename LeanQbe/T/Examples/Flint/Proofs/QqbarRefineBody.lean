/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarGeom
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Point-Newton & Enclosure Refinement (`20`–`21`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `20`–`21` of `Flint/Src/Qqbar.lean`:
* Fn `20`: `qqbar_point_newton_to_box` (heuristic point-Newton + Krawczyk certified sub-box)
* Fn `21`: `qqbar_refine_enclosure` (linear exact path + degree `≥ 2` Interval-Newton loop).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure-Math & Lazy Scratch-Region Helpers for Refinement (`20`–`21`) -/


theorem q_poly_monoR {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st' p P alloc) d ⋆ R) m :=
  sep_mono (P' := WithDom (FmpzPolyAtCap st' p P alloc) d)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) hm

theorem arb_zero_rad_repack {st : PoolState} {p : BitVec 64} {vMid : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p vMid ⋆ MagAt (p + 24#64) (some 0) ⋆ R) m) :
    ∃ v : ArbVal, (ArbAt st p v ⋆ R) m := by
  cases vMid with
  | finite q =>
    exact ⟨.ball (RatBall.point q),
      q_arbAt_pack (v := .ball (RatBall.point q)) ⟨rfl, rfl⟩ hm⟩
  | posInf => exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩
  | negInf => exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩
  | nan => exact ⟨.indet, q_arbAt_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩

@[expose] def acbSlotsAtR (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => AcbSlot p ⋆ acbSlotsAtR (p + 80#64) n

theorem region_to_acbSlotsAtR :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n < 2 ^ 64 → (region p (80 * n) ⋆ R) m → (acbSlotsAtR p n ⋆ R) m
  | 0, _, _, _, _, hm => by rw [Nat.mul_zero, region_zero] at hm; unfold acbSlotsAtR; exact hm
  | n + 1, p, R, m, hlt, hm => by
    have hsp : (region p (80 + 80 * n) ⋆ R) m := by
      rw [show 80 + 80 * n = 80 * (n + 1) by omega]; exact hm
    rw [region_split (by omega)] at hsp
    have hs := sep_mono (P' := AcbSlot p) (fun _ h => q_region80_to_acbSlot h)
      (by framecalc using hsp : (region p 80 ⋆ _) m)
    have hr := region_to_acbSlotsAtR n (p + 80#64) (by omega)
      (by framecalc using hs : (region (p + 80#64) (80 * n) ⋆ _) m)
    unfold acbSlotsAtR; framecalc using hr

theorem acbSlotsAtR_to_region :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n < 2 ^ 64 → (acbSlotsAtR p n ⋆ R) m → (region p (80 * n) ⋆ R) m
  | 0, _, _, _, _, hm => by unfold acbSlotsAtR at hm; rw [Nat.mul_zero, region_zero]; exact hm
  | n + 1, p, R, m, hlt, hm => by
    unfold acbSlotsAtR at hm
    have hr := acbSlotsAtR_to_region n (p + 80#64) (by omega)
      (by framecalc using hm : (acbSlotsAtR (p + 80#64) n ⋆ _) m)
    have h0 := sep_mono (P' := region p 80) (fun _ h => q_acbSlot_to_region80 h)
      (by framecalc using hr : (AcbSlot p ⋆ _) m)
    have hmg := region_merge_step (m := m) (a := 80) (b := 80 * n) (by omega)
      (by framecalc using h0 : (region p 80 ⋆ region (p + 80#64) (80 * n) ⋆ _) m)
    rw [show 80 + 80 * n = 80 * (n + 1) by omega] at hmg; framecalc using hmg

theorem acbVal_imag_zero_of_isReal {v : AcbVal} {z0 : CComplex}
    (hR : v.isReal = true) (hc : v.contains z0) : z0.2 = 0 := by
  cases v with
  | mk vr vi =>
    cases vi with
    | indet => simp [AcbVal.isReal, ArbVal.isExactZero] at hR
    | ball bi =>
      simp only [AcbVal.isReal, ArbVal.isExactZero, decide_eq_true_eq] at hR
      obtain ⟨hlo, hhi⟩ := hc.2
      rw [hR.1, hR.2] at hlo hhi
      change CReal.ofRat (0 - 0) ≤ z0.2 at hlo
      change z0.2 ≤ CReal.ofRat (0 + 0) at hhi
      have h0 : CReal.ofRat 0 = 0 := rfl
      rw [show (0 : Rat) - 0 = 0 by grind, h0] at hlo
      rw [show (0 : Rat) + 0 = 0 by grind, h0] at hhi
      exact CReal.le_antisymm hhi hlo

theorem acbVal_finite_of_subset {v w : AcbVal} {z0 : CComplex}
    (hwf : w.isFinite = true) (hv0 : v.contains z0)
    (hsub : ∀ u : CComplex, v.contains u → w.contains u) : v.isFinite = true := by
  cases w with
  | mk wr wi =>
    cases wr with
    | indet => simp [AcbVal.isFinite, ArbVal.isFinite] at hwf
    | ball br =>
      cases wi with
      | indet => simp [AcbVal.isFinite, ArbVal.isFinite] at hwf
      | ball bi =>
        cases v with
        | mk vr vi =>
          cases vr with
          | indet =>
            have h := (hsub (CReal.ofRat (br.mid + br.rad + 1), z0.2) ⟨trivial, hv0.2⟩).1.2
            have hlt : br.mid + br.rad < br.mid + br.rad + 1 := by grind
            have hle := (CReal.ofRat_le_iff _ _).mp h
            exact absurd hle (by grind)
          | ball _ =>
            cases vi with
            | indet =>
              have h := (hsub (z0.1, CReal.ofRat (bi.mid + bi.rad + 1)) ⟨hv0.1, trivial⟩).2.2
              have hle := (CReal.ofRat_le_iff _ _).mp h
              exact absurd hle (by grind)
            | ball _ => rfl

theorem acbVal_zero_imag_iso {P : FmpzPoly} {v : AcbVal} {z0 : CComplex}
    (hz2 : z0.2 = 0) (hf : v.isFinite = true) (hc : v.contains z0)
    (hu : ∀ u : CComplex, v.contains u → evalZPolyC P u = (0, 0) → u = z0) :
    let v' : AcbVal := (v.1, .ball (RatBall.point 0))
    v'.isFinite = true ∧ v'.contains z0 ∧
      (∀ u : CComplex, v'.contains u → evalZPolyC P u = (0, 0) → u = z0) := by
  refine ⟨?_, ⟨hc.1, ?_⟩, fun u hu' hpu => ?_⟩
  · cases h : v.1 with
    | indet => simp [h, AcbVal.isFinite, ArbVal.isFinite] at hf
    | ball _ => rfl
  · rw [hz2]; exact ArbVal.contains_point 0
  · have hu2 : u.2 = 0 := acbVal_imag_zero_of_isReal (v := (v.1, .ball (RatBall.point 0)))
      (by simp [AcbVal.isReal, ArbVal.isExactZero, RatBall.point]) hu'
    exact hu u ⟨hu'.1, by rw [hu2, ← hz2]; exact hc.2⟩ hpu

theorem refine_pt_newton_iso {P : FmpzPoly} {vw vw5 : AcbVal} {z0 : CComplex}
    (hwf : vw.isFinite = true)
    (hu : ∀ u : CComplex, vw.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hsub : ∀ u : CComplex, vw5.contains u → vw.contains u)
    (huniq5 : ∃ z1 : CComplex, vw5.contains z1 ∧ evalZPolyC P z1 = (0, 0) ∧
      ∀ u : CComplex, vw5.contains u → evalZPolyC P u = (0, 0) → u = z1) :
    vw5.isFinite = true ∧ vw5.contains z0 ∧
      (∀ u : CComplex, vw5.contains u → evalZPolyC P u = (0, 0) → u = z0) := by
  obtain ⟨z1, hz1c, hz1r, hz1u⟩ := huniq5
  have hzEq : z1 = z0 := hu z1 (hsub z1 hz1c) hz1r
  subst hzEq
  exact ⟨acbVal_finite_of_subset hwf hz1c hsub, hz1c, hz1u⟩

theorem ratBall_mid_mem (b : RatBall) :
    (ArbVal.ball b).contains (CReal.ofRat b.mid) := by
  have hnn := b.rad_nonneg
  exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩

theorem refine_newton_step_contains {P : FmpzPoly} {vw vw1 vw2 vw3 vw5a vw4 vw5 : AcbVal}
    {z0 : CComplex} {isReal : BitVec 64}
    (hwf : vw.isFinite = true) (hcon : vw.contains z0) (hroot : evalZPolyC P z0 = (0, 0))
    (hR0 : isReal ≠ 0#64 → z0.2 = 0)
    (hMid : ∀ br bi : RatBall, vw = (.ball br, .ball bi) →
      vw1 = (.ball (RatBall.point br.mid),
        if isReal = 0#64 then .ball (RatBall.point bi.mid) else .ball (RatBall.point 0)))
    (hev2 : ∀ u : CComplex, vw1.contains u → vw2.contains (evalZPolyC P u))
    (hD3 : ∀ u : CComplex, vw.contains u → vw3.contains (evalZPolyC (zPolyDeriv P) u))
    (hNz3 : ¬ vw3.contains (0, 0))
    (hDiv : ∀ a b : CComplex, vw2.contains a → vw3.contains b → b ≠ (0, 0) →
      vw5a.contains (caComplexDiv a b))
    (hSub : ∀ a b : CComplex, vw1.contains a → vw5a.contains b → True →
      vw4.contains (CComplex.cSub a b))
    (hInt : ∀ u : CComplex,
      AcbVal.contains u (if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4) →
      vw.contains u → vw5.contains u)
    (hFin5 : vw.isFinite = true → vw5.isFinite = true) :
    let vw5f : AcbVal := if isReal ≠ 0#64 then (vw5.1, .ball (RatBall.point 0)) else vw5
    vw5f.isFinite = true ∧ vw5f.contains z0 := by
  cases hvw : vw with
  | mk vr vi =>
    cases vr with
    | indet => simp [hvw, AcbVal.isFinite, ArbVal.isFinite] at hwf
    | ball br =>
      cases vi with
      | indet => simp [hvw, AcbVal.isFinite, ArbVal.isFinite] at hwf
      | ball bi =>
        have hvw1 := hMid br bi hvw
        let m0 : CComplex :=
          (CReal.ofRat br.mid, if isReal = 0#64 then CReal.ofRat bi.mid else 0)
        have hm0_w1 : vw1.contains m0 := by
          rw [hvw1]; dsimp only [m0]
          split
          · exact ⟨ArbVal.contains_point br.mid, ArbVal.contains_point bi.mid⟩
          · exact ⟨ArbVal.contains_point br.mid, ArbVal.contains_point 0⟩
        have hm0_w : vw.contains m0 := by
          rw [hvw]; dsimp only [m0]
          refine ⟨ratBall_mid_mem br, ?_⟩
          by_cases h0 : isReal = 0#64
          · simp only [h0, ↓reduceIte]; exact ratBall_mid_mem bi
          · simp only [h0, ↓reduceIte]
            have hz2 := hR0 h0
            rw [hvw] at hcon; rw [← hz2]; exact hcon.2
        have hw4z : vw4.contains z0 :=
          qqbar_interval_newton_step hcon hm0_w
            (by rwa [← evalZPolyC_eq_evalZPolyComplex])
            (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hev2 m0 hm0_w1)
            (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hD3 u hu)
            hNz3
            (fun u v hu hv hvn => by rw [← caComplexDiv_eq_cComplexDiv]; exact hDiv u v hu hv hvn)
            (fun s hs => hSub m0 s hm0_w1 hs trivial)
        have hw4f_z :
            AcbVal.contains z0 (if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4) :=
              by
          split
          · rename_i hR; exact ⟨hw4z.1, by rw [hR0 hR]; exact ArbVal.contains_point 0⟩
          · exact hw4z
        have hw5z : vw5.contains z0 := hInt z0 hw4f_z hcon
        have hw5f : vw5.isFinite = true := hFin5 hwf
        dsimp only
        split
        · rename_i hR
          refine ⟨?_, ⟨hw5z.1, by rw [hR0 hR]; exact ArbVal.contains_point 0⟩⟩
          cases h1 : vw5.1 with
          | indet => simp [h1, AcbVal.isFinite, ArbVal.isFinite] at hw5f
          | ball _ => rfl
        · exact ⟨hw5f, hw5z⟩

theorem refine_merge528 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 480 ⋆ region (p + 480#64) 48 ⋆ R) m) : (region p 528 ⋆ R) m := by
  have u := region_merge_step (m := m) (a := 480) (b := 48) (by decide)
    (by framecalc using h : (region p 480 ⋆ region (p + 480#64) 48 ⋆ _) m)
  framecalc using u

theorem refine_split_w0 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 528 ⋆ R) m) : (AcbSlot p ⋆ region (p + 80#64) 448 ⋆ R) m := by
  have h1 : (region p (80 + 448) ⋆ R) m := h
  rw [region_split (by decide)] at h1
  have s0 := sep_mono (P' := AcbSlot p) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using h1 : (region p 80 ⋆ _) m)
  framecalc using s0

theorem refine_merge_w0 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ region (p + 80#64) 448 ⋆ R) m) : (region p 528 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using h : (AcbSlot p ⋆ _) m)
  have u := region_merge_step (m := m) (a := 80) (b := 448) (by decide)
    (by framecalc using r0 : (region p 80 ⋆ region (p + 80#64) 448 ⋆ _) m)
  framecalc using u

theorem refine_split_w35 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 80#64) 448 ⋆ R) m) :
    (region (p + 80#64) 160 ⋆ AcbSlot (p + 240#64) ⋆ region (p + 320#64) 80 ⋆
     AcbSlot (p + 400#64) ⋆ region (p + 480#64) 48 ⋆ R) m := by
  have h1 : (region (p + 80#64) (160 + 288) ⋆ R) m := h
  rw [region_split (by decide),
      show p + 80#64 + 160#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 : (region (p + 240#64) (80 + 208) ⋆ (region (p + 80#64) 160 ⋆ R)) m := by
    framecalc using h1
  rw [region_split (by decide),
      show p + 240#64 + 80#64 = p + 320#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h3 : (region (p + 320#64) (80 + 128) ⋆
      (region (p + 240#64) 80 ⋆ region (p + 80#64) 160 ⋆ R)) m := by framecalc using h2
  rw [region_split (by decide),
      show p + 320#64 + 80#64 = p + 400#64 by rw [BitVec.add_assoc]; rfl] at h3
  have h4 : (region (p + 400#64) (80 + 48) ⋆
      (region (p + 320#64) 80 ⋆ region (p + 240#64) 80 ⋆ region (p + 80#64) 160 ⋆ R)) m := by
    framecalc using h3
  rw [region_split (by decide),
      show p + 400#64 + 80#64 = p + 480#64 by rw [BitVec.add_assoc]; rfl] at h4
  have s3 := sep_mono (P' := AcbSlot (p + 240#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using h4 : (region (p + 240#64) 80 ⋆ _) m)
  have s5 := sep_mono (P' := AcbSlot (p + 400#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using s3 : (region (p + 400#64) 80 ⋆ _) m)
  framecalc using s5

theorem refine_collapse_w35 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 80#64) 160 ⋆ AcbSlot (p + 240#64) ⋆ region (p + 320#64) 80 ⋆
     AcbSlot (p + 400#64) ⋆ region (p + 480#64) 48 ⋆ R) m) :
    (region (p + 80#64) 448 ⋆ R) m := by
  have r3 := sep_mono (P' := region (p + 240#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using h : (AcbSlot (p + 240#64) ⋆ _) m)
  have r5 := sep_mono (P' := region (p + 400#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using r3 : (AcbSlot (p + 400#64) ⋆ _) m)
  have u1 := region_merge_step (p := p + 80#64) (m := m) (a := 160) (b := 80) (by decide)
    (by rw [show p + 80#64 + 160#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using r5)
  have u2 := region_merge_step (p := p + 80#64) (m := m) (a := 240) (b := 80) (by decide)
    (by rw [show p + 80#64 + 240#64 = p + 320#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using u1)
  have u3 := region_merge_step (p := p + 80#64) (m := m) (a := 320) (b := 80) (by decide)
    (by rw [show p + 80#64 + 320#64 = p + 400#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using u2)
  have u4 := region_merge_step (p := p + 80#64) (m := m) (a := 400) (b := 48) (by decide)
    (by rw [show p + 80#64 + 400#64 = p + 480#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using u3)
  framecalc using u4

theorem refine_split_mw {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 480#64) 48 ⋆ R) m) :
    (MagSlot (p + 480#64) ⋆ MagSlot (p + 496#64) ⋆ MagSlot (p + 512#64) ⋆ R) m := by
  have h1 : (region (p + 480#64) (16 + 32) ⋆ R) m := h
  rw [region_split (by decide),
      show p + 480#64 + 16#64 = p + 496#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 : (region (p + 496#64) (16 + 16) ⋆ (region (p + 480#64) 16 ⋆ R)) m := by
    framecalc using h1
  rw [region_split (by decide),
      show p + 496#64 + 16#64 = p + 512#64 by rw [BitVec.add_assoc]; rfl] at h2
  have s0 := sep_mono (P' := MagSlot (p + 480#64)) (fun _ x => region16_to_magSlot x)
    (by framecalc using h2 : (region (p + 480#64) 16 ⋆ _) m)
  have s1 := sep_mono (P' := MagSlot (p + 496#64)) (fun _ x => region16_to_magSlot x)
    (by framecalc using s0 : (region (p + 496#64) 16 ⋆ _) m)
  have s2 := sep_mono (P' := MagSlot (p + 512#64)) (fun _ x => region16_to_magSlot x)
    (by framecalc using s1 : (region (p + 512#64) 16 ⋆ _) m)
  framecalc using s2

theorem refine_collapse_mw {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (MagSlot (p + 480#64) ⋆ MagSlot (p + 496#64) ⋆ MagSlot (p + 512#64) ⋆ R) m) :
    (region (p + 480#64) 48 ⋆ R) m := by
  have r0 := sep_mono (P' := region (p + 480#64) 16) (fun _ x => magSlot_to_region16 x)
    (by framecalc using h : (MagSlot (p + 480#64) ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 496#64) 16) (fun _ x => magSlot_to_region16 x)
    (by framecalc using r0 : (MagSlot (p + 496#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 512#64) 16) (fun _ x => magSlot_to_region16 x)
    (by framecalc using r1 : (MagSlot (p + 512#64) ⋆ _) m)
  have u1 := region_merge_step (p := p + 480#64) (m := m) (a := 16) (b := 16) (by decide)
    (by rw [show p + 480#64 + 16#64 = p + 496#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using r2)
  have u2 := region_merge_step (p := p + 480#64) (m := m) (a := 32) (b := 16) (by decide)
    (by rw [show p + 480#64 + 32#64 = p + 512#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using u1)
  framecalc using u2

theorem refine_split_w124 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 80#64) 160 ⋆ region (p + 320#64) 80 ⋆ R) m) :
    (AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 320#64) ⋆ R) m := by
  have h1 : (region (p + 80#64) (80 + 80) ⋆ (region (p + 320#64) 80 ⋆ R)) m := by
    framecalc using h
  rw [region_split (by decide),
      show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl] at h1
  have s1 := sep_mono (P' := AcbSlot (p + 80#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using h1 : (region (p + 80#64) 80 ⋆ _) m)
  have s2 := sep_mono (P' := AcbSlot (p + 160#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using s1 : (region (p + 160#64) 80 ⋆ _) m)
  have s4 := sep_mono (P' := AcbSlot (p + 320#64)) (fun _ x => q_region80_to_acbSlot x)
    (by framecalc using s2 : (region (p + 320#64) 80 ⋆ _) m)
  framecalc using s4

theorem refine_collapse_w124 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 320#64) ⋆ R) m) :
    (region (p + 80#64) 160 ⋆ region (p + 320#64) 80 ⋆ R) m := by
  have r1 := sep_mono (P' := region (p + 80#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using h : (AcbSlot (p + 80#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 160#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using r1 : (AcbSlot (p + 160#64) ⋆ _) m)
  have r4 := sep_mono (P' := region (p + 320#64) 80) (fun _ x => q_acbSlot_to_region80 x)
    (by framecalc using r2 : (AcbSlot (p + 320#64) ⋆ _) m)
  have u1 := region_merge_step (p := p + 80#64) (m := m) (a := 80) (b := 80) (by decide)
    (by rw [show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using r4)
  framecalc using u1

theorem refine_ptrs {w mw p : BitVec 64} (hw : w = p) (hmw : mw = p + 480#64) :
    (w + BitVec.signExtend 64 (1 : BitVec 32) * 80 = p + 80#64) ∧
    (w + BitVec.signExtend 64 (2 : BitVec 32) * 80 = p + 160#64) ∧
    (w + BitVec.signExtend 64 (3 : BitVec 32) * 80 = p + 240#64) ∧
    (w + BitVec.signExtend 64 (4 : BitVec 32) * 80 = p + 320#64) ∧
    (w + BitVec.signExtend 64 (5 : BitVec 32) * 80 = p + 400#64) ∧
    (mw + BitVec.signExtend 64 (1 : BitVec 32) * 16 = p + 496#64) ∧
    (mw + BitVec.signExtend 64 (2 : BitVec 32) * 16 = p + 512#64) := by
  subst hw; subst hmw
  refine ⟨by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide],
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 by decide],
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 by decide],
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 80 = 320#64 by decide],
    by rw [show BitVec.signExtend 64 (5 : BitVec 32) * 80 = 400#64 by decide],
    by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 by decide, BitVec.add_assoc]; rfl⟩


@[expose] def RefineGenInv (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
    (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex)
    (R : Mem 64 → Prop) (okJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (vzJ : AcbVal),
    (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (okJ = 1#64 →
      vzJ.contains z0 ∧
      (∀ u : CComplex, vzJ.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ AcbAt stJ zPtr vzJ ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ R) mJ) ∧
    (okJ = 0#64 →
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ (if 3 ≤ P.length then AcbAt stJ zPtr vz else AcbSlot zPtr) ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ R) mJ)

@[expose] def RefineLoopInv (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
    (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex)
    (R : Mem 64 → Prop) (it okL : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ (stL : PoolState) (vw : AcbVal),
    stL.Wf ∧ st.Extends stL ∧ okL = 1#64 ∧ it.toNat ≤ 40 ∧
    vw.isFinite = true ∧ vw.contains z0 ∧
    (∀ u : CComplex, vw.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
    (ArbCtxPtrs ctx pool stL (scrPtr + 528#64) (scrCap - 528) ⋆
     AcbAt stL scrPtr vw ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt stL zPtr vz ⋆
     WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL

@[expose] def RefineBrkInv (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
    (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex)
    (R : Mem 64 → Prop) (okB : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (stB : PoolState) (vw : AcbVal),
    (okB = 0#64 ∨ okB = 1#64) ∧ stB.Wf ∧ st.Extends stB ∧
    (okB = 1#64 →
      vw.contains z0 ∧
      (∀ u : CComplex, vw.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
      (ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt stB scrPtr vw ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt stB zPtr vz ⋆
       WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB) ∧
    (okB = 0#64 →
      (ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆
       region scrPtr 528 ⋆ AcbAt stB zPtr vz ⋆
       WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB)

theorem refine_fail_region {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {z0 : CComplex} {R : Mem 64 → Prop}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf : st.Wf)
    (used : Nat) (mF : Mem 64) (hle : used ≤ scrCap)
    (hmF : (AcbCtxPtrs ctx pool st (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
      region scrPtr used ⋆ AcbAt st zPtr vz ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) mF) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 mF := by
  have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
  have ha := acbCtxPtrs_to_arbCtx (m := mF) hb.1 hb.2.1 hb.2.2
    (by framecalc using hmF : (AcbCtxPtrs ctx pool st _ _ ⋆ _) mF)
  refine ⟨st, used, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st, hle,
    fun h => absurd h (by decide), fun _ => ?_⟩
  by_cases h3 : 3 ≤ P.length
  · simp only [h3, ↓reduceIte]; framecalc using ha
  · simp only [h3, ↓reduceIte]
    have hz := q_acbAt_to_slot_sep (by framecalc using ha : (AcbAt st zPtr vz ⋆ _) mF)
    framecalc using hz

theorem refine_brk_fail {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stB : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {z0 : CComplex} {R : Mem 64 → Prop} {mB : Mem 64}
    (hwfB : stB.Wf) (hExtB : st.Extends stB)
    (hmB : (ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbSlot scrPtr ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt stB zPtr vz ⋆ WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB) :
    RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 mB := by
  have h1 := refine_collapse_w35 (p := scrPtr) (m := mB) (by framecalc using hmB)
  have h2 := refine_merge_w0 (p := scrPtr) (m := mB) (by framecalc using h1)
  exact ⟨stB, (.indet, .indet), Or.inl rfl, hwfB, hExtB,
    fun h => absurd h (by decide), fun _ => by framecalc using h2⟩


/-! ## 2. Factored Phase & CPS Helpers for `qqbar_point_newton_to_box` (`20`) -/

theorem pt_newt_join_body {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u : CComplex, vres.contains u → vz.contains u) →
        (∃ z0 : CComplex, vres.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
          ∀ u : CComplex, vres.contains u → evalZPolyC P u = (0, 0) → u = z0) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        Q (0#64, ()) m'))
    {certJ : BitVec 64} {mJ : Mem 64}
    (hInv : ∃ (stJ : PoolState) (used : Nat) (vresJ : AcbVal),
      (certJ = 0#64 ∨ certJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
      (certJ = 1#64 →
        (∀ u : CComplex, vresJ.contains u → vz.contains u) ∧
        (∃ z0 : CComplex, vresJ.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
          ∀ u : CComplex, vresJ.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
        (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ AcbAt stJ resPtr vresJ ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) ∧
      (certJ = 0#64 →
        (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ AcbSlot resPtr ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ)) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (certJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vresJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ (.indet, .indet) _ (Or.inl rfl) hwfJ hExtJ).2 rfl
      (by framecalc using hmR)⟩
  · obtain ⟨hsubV, huniqV, hm1⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vresJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl hsubV huniqV
      (by framecalc using hmR)⟩

theorem pt_newt_ptrs {w p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hw : w = p)
    (hm : (region p 400 ⋆ R) m) :
    (w + (0 : BitVec 64) * 80 = p) ∧
    (w + BitVec.signExtend 64 (1 : BitVec 32) * 80 = p + 80#64) ∧
    (w + BitVec.signExtend 64 (2 : BitVec 32) * 80 = p + 160#64) ∧
    (w + BitVec.signExtend 64 (3 : BitVec 32) * 80 = p + 240#64) ∧
    (w + BitVec.signExtend 64 (4 : BitVec 32) * 80 = p + 320#64) ∧
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆
     AcbSlot (p + 240#64) ⋆ AcbSlot (p + 320#64) ⋆ R) m := by
  subst hw
  have hw5 := region_to_acbSlotsAtR 5 w (by decide) hm
  simp only [acbSlotsAtR] at hw5
  rw [show w + 80#64 + 80#64 = w + 160#64 by rw [BitVec.add_assoc]; rfl,
      show w + 160#64 + 80#64 = w + 240#64 by rw [BitVec.add_assoc]; rfl,
      show w + 240#64 + 80#64 = w + 320#64 by rw [BitVec.add_assoc]; rfl] at hw5
  refine ⟨by rw [show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero],
    by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide],
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 by decide],
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 by decide],
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 80 = 320#64 by decide],
    by framecalc using hw5⟩

theorem pt_newt_div_wp {rs : List Ty} {Γ : Env}
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    {ctx pool resPtr pPtr zPtr scrPtr w1 w2 w3 wpArg : BitVec 64} {scrCap : Nat}
    {st stS st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vw1 vw2 : AcbVal} {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hExtS2 : stS.Extends st2) (hExt12 : st1.Extends st2)
    (hExt2 : st1.Extends st2 → stS.Extends st2 → st.Extends st2)
    (hwf2 : st2.Wf) (hw3 : w3 = scrPtr + 240#64) (hw1 : w1 = scrPtr + 80#64) (hw2 : w2 = scrPtr +
      160#64)
    (hm4 : (AcbCtxPtrs ctx pool st2 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st2 scrPtr vwL ⋆ AcbAt st1 (scrPtr + 80#64) vw1 ⋆
      AcbAt st2 (scrPtr + 160#64) vw2 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m4)
    (hOk : ∀ st3 vw3 m5, st3.Wf → st2.Extends st3 →
      (AcbCtxPtrs ctx pool st3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbAt st3 scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m5 →
      wp Γ Q X (k (1#64, ())) m5)
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (ArbCtxPtrs ctx pool st' (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_div"
      (Arg.var ctx, Arg.var w3, Arg.var w1, Arg.var w2, Arg.var wpArg, ()) k) m4 := by
  have hm4w1 := sep_mono (P' := AcbAt st2 (scrPtr + 80#64) vw1) (fun _ h => q_acbAt_mono hExt12 h)
    (by framecalc using hm4 : (AcbAt st1 (scrPtr + 80#64) vw1 ⋆ _) m4)
  refine wp_call_spec (hAcbDiv.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 400#64, scrCap - 400, st2, vw1, vw2, _, hwf2, hs1.1, hs1.2.1, hs1.2.2,
    by rw [hw3, hw1, hw2]; framecalc using hm4w1,
    fun rc3 st3 vw3 m5 _ hwf3 hExt3 => ⟨fun h1 _ hm5 => ?_, fun h0 hm5 => ?_⟩⟩
  · subst h1; rw [hw3, hw1, hw2] at hm5
    have h0 := sep_mono (P' := AcbAt st3 scrPtr vwL) (fun _ h => q_acbAt_mono hExt3 h)
      (by framecalc using hm5 : (AcbAt st2 scrPtr vwL ⋆ _) m5)
    have h1 := q_acbAt_to_slot_sep (by framecalc using h0 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m5)
    have h2 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m5)
    exact hOk st3 vw3 m5 hwf3 hExt3 (by framecalc using h2)
  · subst h0; rw [hw3, hw1, hw2] at hm5
    have hExtS3 := PoolState.Extends.trans hExtS2 hExt3
    have h0 := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st2 scrPtr vwL ⋆ _) m5)
    have h1 := q_acbAt_to_slot_sep (by framecalc using h0 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m5)
    have h2 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m5)
    have hz := sep_mono (P' := AcbAt st3 zPtr vz) (fun _ h => q_acbAt_mono hExtS3 h)
      (by framecalc using h2 : (AcbAt stS zPtr vz ⋆ _) m5)
    have hp :=
      q_poly_monoR hExt3 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m5)
    have hc := acbCtxPtrs_to_arbCtx (m := m5) hs1.1 hs1.2.1 hs1.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st3 (scrPtr + 400#64) (scrCap - 400) ⋆ _) m5)
    exact hFail st3 m5 hwf3 (PoolState.Extends.trans (hExt2 hExt12 hExtS2) hExt3)
      (by framecalc using hc)

theorem pt_newt_sub_collapse {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stS st2 st3 st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw3 vw4 : AcbVal} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hExtS2 : stS.Extends st2) (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hm6 : (AcbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st4 scrPtr vw4 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbAt st4 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m6) :
    (ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st4 scrPtr vw4 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m6 := by
  have hExtS4 := PoolState.Extends.trans hExtS2 (PoolState.Extends.trans hExt3 hExt4)
  have h3 := q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st4 (scrPtr + 240#64) vw3 ⋆ _) m6)
  have hz := sep_mono (P' := AcbAt st4 zPtr vz) (fun _ h => q_acbAt_mono hExtS4 h)
    (by framecalc using h3 : (AcbAt stS zPtr vz ⋆ _) m6)
  have hp := q_poly_monoR (PoolState.Extends.trans hExt3 hExt4)
    (by framecalc using hz : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
  have hc := acbCtxPtrs_to_arbCtx (m := m6) hs1.1 hs1.2.1 hs1.2.2
    (by framecalc using hp : (AcbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆ _) m6)
  framecalc using hc

theorem pt_newt_zero_re_unpack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw4 : AcbVal} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hm6 : (ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st4 scrPtr vw4 ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m6) :
    ∃ mR : ArfVal, ∃ _rR : Option Rat, True ∧
      (MagSlot (scrPtr + 24#64) ⋆ ArfAt st4 scrPtr mR ⋆ ArbAt st4 (scrPtr + 40#64) vw4.2 ⋆
       ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
       AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m6 := by
  have hw0u := q_acbAt_unpack (by framecalc using hm6 : (AcbAt st4 scrPtr vw4 ⋆ _) m6)
  obtain ⟨mR, rR, _, hw0ru⟩ := q_arbAt_unpack
    (by framecalc using hw0u : (ArbAt st4 scrPtr vw4.1 ⋆ _) m6)
  have hms := magAt_to_slot_sepQ (by framecalc using hw0ru : (MagAt (scrPtr + 24#64) rR ⋆ _) m6)
  exact ⟨mR, rR, trivial, by framecalc using hms⟩

theorem pt_newt_zero_im_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {vrNew : ArbVal} {mI : ArfVal} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hm8 : (ArfAt st4 (scrPtr + 40#64) mI ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
      ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆ ArbAt st4 scrPtr vrNew ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
      AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m8) :
    ∃ viNew : ArbVal,
      (ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
       ArbAt st4 scrPtr vrNew ⋆ ArbAt st4 (scrPtr + 40#64) viNew ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
       AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m8 := by
  obtain ⟨viNew, hvi⟩ := arb_zero_rad_repack (by
    framecalc using hm8 :
      (ArfAt st4 (scrPtr + 40#64) mI ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆ _) m8)
  exact ⟨viNew, by framecalc using hvi⟩

theorem pt_newt_brk_m4_deriv {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stS st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vw1 : AcbVal} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hExtS2 : st1.Extends st2 → stS.Extends st2) (hExt12 : st1.Extends st2)
    (hm4 : (AcbCtxPtrs ctx pool st2 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st2 scrPtr vwL ⋆ AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m4)
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64) :
    (ArbCtxPtrs ctx pool st2 (scrPtr + 400#64) (scrCap - 400) ⋆
     AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
     AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
     WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt st2 zPtr vz ⋆ R) m4 := by
  have hs0 := q_acbAt_to_slot_sep (by framecalc using hm4 : (AcbAt st2 scrPtr vwL ⋆ _) m4)
  have hs1' :=
    q_acbAt_to_slot_sep (by framecalc using hs0 : (AcbAt st1 (scrPtr + 80#64) vw1 ⋆ _) m4)
  have hz2 := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono (hExtS2 hExt12) h)
    (by framecalc using hs1' : (AcbAt stS zPtr vz ⋆ _) m4)
  have hc := acbCtxPtrs_to_arbCtx (m := m4) hs1.1 hs1.2.1 hs1.2.2 (by framecalc using hz2)
  framecalc using hc

theorem pt_newt_brk_m4 {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stS st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vw1 vw2 : AcbVal} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hExtS2 : st1.Extends st2 → stS.Extends st2) (hExt12 : st1.Extends st2)
    (hm4 : (AcbCtxPtrs ctx pool st2 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st2 scrPtr vwL ⋆ AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbAt st2 (scrPtr + 160#64) vw2 ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m4)
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64) :
    (ArbCtxPtrs ctx pool st2 (scrPtr + 400#64) (scrCap - 400) ⋆
     AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
     AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
     WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt st2 zPtr vz ⋆ R) m4 := by
  have hs0 := q_acbAt_to_slot_sep (by framecalc using hm4 : (AcbAt st2 scrPtr vwL ⋆ _) m4)
  have hs1' :=
    q_acbAt_to_slot_sep (by framecalc using hs0 : (AcbAt st1 (scrPtr + 80#64) vw1 ⋆ _) m4)
  have hs2' :=
    q_acbAt_to_slot_sep (by framecalc using hs1' : (AcbAt st2 (scrPtr + 160#64) vw2 ⋆ _) m4)
  have hz2 := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono (hExtS2 hExt12) h)
    (by framecalc using hs2' : (AcbAt stS zPtr vz ⋆ _) m4)
  have hc := acbCtxPtrs_to_arbCtx (m := m4) hs1.1 hs1.2.1 hs1.2.2 (by framecalc using hz2)
  framecalc using hc

theorem pt_newt_krawczyk_ok_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stK stC : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vBox : AcbVal} {R : Mem 64 → Prop} {mF : Mem 64}
    (hExtC : stK.Extends stC)
    (hmF : (ArbCtxPtrs ctx pool stC (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt stK scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbAt stC (scrPtr + 320#64) vBox ⋆
      AcbAt stC resPtr vBox ⋆ WithDom (FmpzPolyAtCap stK pPtr P allocP) dP ⋆
      AcbAt stC zPtr vz ⋆ R) mF) :
    (ArbCtxPtrs ctx pool stC (scrPtr + 400#64) (scrCap - 400) ⋆
     region scrPtr 400 ⋆ AcbAt stC resPtr vBox ⋆
     WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R) mF := by
  have hs0 := q_acbAt_to_slot_sep (by framecalc using hmF : (AcbAt stK scrPtr vwL ⋆ _) mF)
  have hs4 :=
    q_acbAt_to_slot_sep (by framecalc using hs0 : (AcbAt stC (scrPtr + 320#64) vBox ⋆ _) mF)
  have hpp := q_poly_monoR hExtC
    (by framecalc using hs4 : (WithDom (FmpzPolyAtCap stK pPtr P allocP) dP ⋆ _) mF)
  have hr := acbSlotsAtR_to_region (m := mF) 5 scrPtr (by decide)
    (by simp only [acbSlotsAtR]
        rw [show scrPtr + 80#64 + 80#64 = scrPtr + 160#64 by rw [BitVec.add_assoc]; rfl,
            show scrPtr + 160#64 + 80#64 = scrPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
            show scrPtr + 240#64 + 80#64 = scrPtr + 320#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using hpp)
  framecalc using hr

theorem pt_newt_krawczyk_fail_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stK stC : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vBox : AcbVal} {R : Mem 64 → Prop} {mC : Mem 64}
    (hExtC : stK.Extends stC)
    (hmC : (ArbCtxPtrs ctx pool stC (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt stK scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbAt stC (scrPtr + 320#64) vBox ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stK pPtr P allocP) dP ⋆
      AcbAt stC zPtr vz ⋆ R) mC) :
    (ArbCtxPtrs ctx pool stC (scrPtr + 400#64) (scrCap - 400) ⋆
     AcbAt stC scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
     AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
     AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆
     AcbAt stC zPtr vz ⋆ R) mC := by
  have hs4 :=
    q_acbAt_to_slot_sep (by framecalc using hmC : (AcbAt stC (scrPtr + 320#64) vBox ⋆ _) mC)
  have hw0c := sep_mono (P' := AcbAt stC scrPtr vwL) (fun _ h => q_acbAt_mono hExtC h)
    (by framecalc using hs4 : (AcbAt stK scrPtr vwL ⋆ _) mC)
  have hpp := q_poly_monoR hExtC
    (by framecalc using hw0c : (WithDom (FmpzPolyAtCap stK pPtr P allocP) dP ⋆ _) mC)
  framecalc using hpp

/-! ## 3. Factored Phase & CPS Helpers for `qqbar_refine_enclosure` (`21`) -/

theorem refine_join_body {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → vz'.contains z0 →
        (∀ u : CComplex, vz'.contains u → evalZPolyC P u = (0, 0) → u = z0) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆
         (if 3 ≤ P.length then AcbAt st' zPtr vz else AcbSlot zPtr) ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m'))
    {okJ : BitVec 64} {mJ : Mem 64}
    (hInv : RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R okJ mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (okJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vzJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ)
      (m := mJ) hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ (.indet, .indet) _ (Or.inl rfl) hwfJ hExtJ).2 rfl
      (by framecalc using hmR)⟩
  · obtain ⟨hcJ, huJ, hm1⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ)
      (m := mJ) hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vzJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl hcJ huJ
      (by framecalc using hmR)⟩

theorem refine_lin_brnorm_ok_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 stZ : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {R : Mem 64 → Prop} {m3 : Mem 64} (hc1Nz : c1 ≠ 0) (hRat : c1 ≠ 0)
    (hm3 : (AcbCtxPtrs ctx pool st2 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.At st2 scrPtr (BigRat.mkNorm (-c0) c1 hRat) ⋆ region scrPtr 0 ⋆
      AcbAt stZ zPtr vz ⋆ WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R) m3) :
    (AcbCtxPtrs ctx pool st2 (scrPtr + 16#64) (scrCap - 16) ⋆
     BigRat.AtRat st2 scrPtr (-(c0 : Rat) / (c1 : Rat)) ⋆
     AcbSlot zPtr ⋆ WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R) m3 := by
  have hqVal : (BigRat.mkNorm (-c0) c1 hc1Nz).toRat = -(c0 : Rat) / (c1 : Rat) := by
    rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div, Rat.intCast_neg]
  have hm3a := q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt stZ zPtr vz ⋆ _) m3)
  have hbrEq : BigRat.mkNorm (-c0) c1 hRat = BigRat.ofRat (-(c0 : Rat) / (c1 : Rat)) := by
    have h1 : (BigRat.mkNorm (-c0) c1 hRat).toRat =
        (BigRat.ofRat (-(c0 : Rat) / (c1 : Rat))).toRat := by
      rw [hqVal, BigRat.toRat_ofRat]
    generalize BigRat.mkNorm (-c0) c1 hRat = a at h1 ⊢
    generalize BigRat.ofRat (-(c0 : Rat) / (c1 : Rat)) = b at h1 ⊢
    cases a; cases b; simp only [BigRat.toRat, Rat.mk'.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl
  have hm3r := sep_mono (P' := BigRat.AtRat st2 scrPtr (-(c0 : Rat) / (c1 : Rat)))
    (fun _ h => by unfold BigRat.AtRat; rwa [← hbrEq])
    (by framecalc using hm3a : (BigRat.At st2 scrPtr (BigRat.mkNorm (-c0) c1 hRat) ⋆ _) m3)
  framecalc using hm3r

theorem refine_lin_ok_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st3 : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vz' : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hs1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3) (hExt13 : st1.Extends st3) (h16Le : 16 ≤ scrCap)
    (hc1Nz : c1 ≠ 0) (hz0Eq : z0 = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0))
    (hcon' : vz'.contains (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0))
    (hm4 : (AcbCtxPtrs ctx pool st3 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.AtRat st3 scrPtr (-(c0 : Rat) / (c1 : Rat)) ⋆
      AcbAt st3 zPtr vz' ⋆ WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m4) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R 1#64 m4 := by
  have hreg16 := q_bigRatAtRat_to_region16_sep
    (by framecalc using hm4 : (BigRat.AtRat st3 scrPtr _ ⋆ _) m4)
  have hp3 := q_poly_monoR hExt13
    (by framecalc using hreg16 : (WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ _) m4)
  have hctx := acbCtxPtrs_to_arbCtx (m := m4) hs1.1 hs1.2.1 hs1.2.2
    (by framecalc using hp3 : (AcbCtxPtrs ctx pool st3 _ _ ⋆ _) m4)
  exact ⟨st3, 16, vz', Or.inr rfl, hwf3, hExt03, h16Le,
    fun _ => ⟨hz0Eq ▸ hcon', fun w _ hpw => by
      rw [evalZPolyC_eq_evalZPolyComplex] at hpw
      rw [hz0Eq]; exact (evalZPolyComplex_linear_iff hc1Nz w).mp hpw,
      by framecalc using hctx⟩,
    (fun h => by cases h)⟩

theorem refine_lin_fail_set {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st3 : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hs1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3) (hExt13 : st1.Extends st3) (h16Le : 16 ≤ scrCap)
    (hm4 : (AcbCtxPtrs ctx pool st3 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.AtRat st3 scrPtr (-(c0 : Rat) / (c1 : Rat)) ⋆
      AcbSlot zPtr ⋆ WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m4) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R 0#64 m4 := by
  have hreg16 := q_bigRatAtRat_to_region16_sep
    (by framecalc using hm4 : (BigRat.AtRat st3 scrPtr _ ⋆ _) m4)
  have hp3 := q_poly_monoR hExt13
    (by framecalc using hreg16 : (WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ _) m4)
  have hctx := acbCtxPtrs_to_arbCtx (m := m4) hs1.1 hs1.2.1 hs1.2.2
    (by framecalc using hp3 : (AcbCtxPtrs ctx pool st3 _ _ ⋆ _) m4)
  refine ⟨st3, 16, (.indet, .indet), Or.inl rfl, hwf3, hExt03, h16Le,
    (fun h => by cases h), fun _ => ?_⟩
  simp only [List.length_cons, List.length_nil, show ¬ (3 ≤ (0 + 1) + 1) by omega, ↓reduceIte]
  framecalc using hctx

theorem refine_lin_fail_slot {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m3 : Mem 64}
    (_hs1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (hExt12 : st1.Extends st2) (h16Le : 16 ≤ scrCap)
    (hm3 : (BigRat.Slot scrPtr ⋆ WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆
      AcbAt st1 zPtr vz ⋆ ArbCtxPtrs ctx pool st2 (scrPtr + 16#64) (scrCap - 16) ⋆ R) m3) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R 0#64 m3 := by
  have hreg16 := sep_mono (P' := region scrPtr 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using hm3 : (BigRat.Slot scrPtr ⋆ _) m3)
  have hp2 := q_poly_monoR hExt12
    (by framecalc using hreg16 : (WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ _) m3)
  have hz2 := q_acbAt_to_slot_sep (by framecalc using hp2 : (AcbAt st1 zPtr vz ⋆ _) m3)
  refine ⟨st2, 16, (.indet, .indet), Or.inl rfl, hwf2, hExt02, h16Le,
    (fun h => by cases h), fun _ => ?_⟩
  simp only [List.length_cons, List.length_nil, show ¬ (3 ≤ (0 + 1) + 1) by omega, ↓reduceIte]
  framecalc using hz2

theorem pt_newt_brk_m6 {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stS st1 st2 st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw3 : AcbVal} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hExt14 : st1.Extends st4) (hExtS1 : stS.Extends st1)
    (hm6 : (AcbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbAt st4 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m6)
    (hExt24 : st2.Extends st4) :
    (ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
     AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
     AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
     WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz ⋆ R) m6 := by
  have hs3' :=
    q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st4 (scrPtr + 240#64) vw3 ⋆ _) m6)
  have hz := sep_mono (P' := AcbAt st4 zPtr vz)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExtS1 hExt14) h)
    (by framecalc using hs3' : (AcbAt stS zPtr vz ⋆ _) m6)
  have hp :=
    q_poly_monoR hExt24 (by framecalc using hz :
      (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
  have hc := acbCtxPtrs_to_arbCtx (m := m6) hs1.1 hs1.2.1 hs1.2.2 (by framecalc using hp)
  framecalc using hc

theorem pt_newt_brk_m5 {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stS st1 st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwL vw1 vw2 : AcbVal} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hExtS1 : stS.Extends st1) (hExt13 : st1.Extends st3) (hExt23 : st2.Extends st3)
    (hm5 : (AcbCtxPtrs ctx pool st3 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st2 scrPtr vwL ⋆ AcbAt st3 (scrPtr + 80#64) vw1 ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) m5) :
    (ArbCtxPtrs ctx pool st3 (scrPtr + 400#64) (scrCap - 400) ⋆
     AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
     AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
     WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ AcbAt st3 zPtr vz ⋆ R) m5 := by
  have hs0 := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st2 scrPtr vwL ⋆ _) m5)
  have hs1' :=
    q_acbAt_to_slot_sep (by framecalc using hs0 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m5)
  have hs2' :=
    q_acbAt_to_slot_sep (by framecalc using hs1' : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m5)
  have hz := sep_mono (P' := AcbAt st3 zPtr vz)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExtS1 hExt13) h)
    (by framecalc using hs2' : (AcbAt stS zPtr vz ⋆ _) m5)
  have hp :=
    q_poly_monoR hExt23 (by framecalc using hz :
      (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m5)
  have hc := acbCtxPtrs_to_arbCtx (m := m5) hs1.1 hs1.2.1 hs1.2.2 (by framecalc using hp)
  framecalc using hc

theorem refine_ptrs_all {ctx pool zPtr pPtr scrPtr w mw : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hwEq : w = scrPtr) (hmwEq : mw = scrPtr + 480#64) (_h528Le : 528 ≤ scrCap)
    (hm2 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + 528#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 528)) ⋆ region scrPtr 480 ⋆
      region (scrPtr + 480#64) 48 ⋆ region (scrPtr + 528#64) (scrCap - 528) ⋆
      BiPool.At pool st ⋆ AcbAt st zPtr vz ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m2) :
    (w + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr + 80#64) ∧
    (w + BitVec.signExtend 64 (2 : BitVec 32) * 80 = scrPtr + 160#64) ∧
    (w + BitVec.signExtend 64 (3 : BitVec 32) * 80 = scrPtr + 240#64) ∧
    (w + BitVec.signExtend 64 (4 : BitVec 32) * 80 = scrPtr + 320#64) ∧
    (w + BitVec.signExtend 64 (5 : BitVec 32) * 80 = scrPtr + 400#64) ∧
    (mw + BitVec.signExtend 64 (1 : BitVec 32) * 16 = scrPtr + 496#64) ∧
    (mw + BitVec.signExtend 64 (2 : BitVec 32) * 16 = scrPtr + 512#64) ∧
    (w + (0 : BitVec 64) * 80 = scrPtr) ∧
    (w + (4 : BitVec 64) * 80 = scrPtr + 320#64) ∧
    (w + (5 : BitVec 64) * 80 = scrPtr + 400#64) ∧
    (mw + (2 : BitVec 64) * 16 = scrPtr + 512#64) ∧
    (AcbCtxPtrs ctx pool st (scrPtr + 528#64) (scrCap - 528) ⋆ AcbSlot scrPtr ⋆
     region (scrPtr + 80#64) 448 ⋆ AcbAt st zPtr vz ⋆
     WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m2 := by
  have hm2r := refine_merge528 (p := scrPtr) (m := m2)
    (by framecalc using hm2 : (region scrPtr 480 ⋆ region (scrPtr + 480#64) 48 ⋆ _) m2)
  have hm2w0 := refine_split_w0 (p := scrPtr) (m := m2)
    (by framecalc using hm2r : (region scrPtr 528 ⋆ _) m2)
  obtain ⟨hw1p, hw2p, hw3p, hw4p, hw5p, hm1p, hm2p⟩ := refine_ptrs hwEq hmwEq
  refine ⟨hw1p, hw2p, hw3p, hw4p, hw5p, hm1p, hm2p,
    by rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero],
    by rw [hwEq, show (4 : BitVec 64) * 80 = 320#64 by decide],
    by rw [hwEq, show (5 : BitVec 64) * 80 = 400#64 by decide],
    by rw [hmwEq, BitVec.add_assoc, show 480#64 + (2 : BitVec 64) * 16 = 512#64 by decide],
    by unfold AcbCtxPtrs; framecalc using hm2w0⟩

theorem refine_brk0_to_join {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stB : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mB : Mem 64}
    (hwfB : stB.Wf) (hExtB : st.Extends stB) (h528Le : 528 ≤ scrCap)
    (hmB : (ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆ region scrPtr 528 ⋆
      AcbAt stB zPtr vz ⋆ WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 mB := by
  refine ⟨stB, 528, (.indet, .indet), Or.inl rfl, hwfB, hExtB, h528Le,
    (fun h => by cases h), fun _ => ?_⟩
  by_cases h3 : 3 ≤ P.length
  · simp only [h3, ↓reduceIte]; framecalc using hmB
  · simp only [h3, ↓reduceIte]
    have hzB := q_acbAt_to_slot_sep (by framecalc using hmB : (AcbAt stB zPtr vz ⋆ _) mB)
    framecalc using hzB

theorem refine_brk1_to_join {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stB : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwB : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfB : stB.Wf) (hExtB : st.Extends stB) (h528Le : 528 ≤ scrCap)
    (hcB : vwB.contains z0) (huB : ∀ u : CComplex,
      vwB.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hmF : (AcbAt stB zPtr vwB ⋆ AcbAt stB scrPtr vwB ⋆
      ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆
      region (scrPtr + 80#64) 448 ⋆ WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mF) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 1#64 mF := by
  have hs0 := q_acbAt_to_slot_sep (by framecalc using hmF : (AcbAt stB scrPtr vwB ⋆ _) mF)
  have hr528 := refine_merge_w0 (p := scrPtr) (m := mF) (by framecalc using hs0)
  exact ⟨stB, 528, vwB, Or.inr rfl, hwfB, hExtB, h528Le,
    fun _ => ⟨hcB, huB, by framecalc using hr528⟩, fun h => by cases h⟩

theorem refine_fallback_iso_set_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctx pool zPtr pPtr scrPtr w w5 : BitVec 64} {scrCap : Nat}
    {st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5 : AcbVal} {R : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf2 : st2.Wf) (hw5p : w5 = scrPtr + 400#64) (hwEq : w = scrPtr)
    (hm5 : (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbAt st2 (scrPtr + 400#64) vw5 ⋆ region (scrPtr + 480#64) 48 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ AcbAt st2 zPtr vz ⋆ R) m5)
    (hCont : ∀ m6,
      (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st2 scrPtr vw5 ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt st2 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m6 → wp Γ Q X k m6) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var w, Arg.var w5, ())
      (fun _ => k)) m5 := by
  have hw0d := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st1 scrPtr vw ⋆ _) m5)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, vw5, _, hwf2, by rw [hw5p, hwEq]; framecalc using hw0d, fun m6 hm6 => by
    rw [hw5p, hwEq] at hm6
    have hw5d :=
      q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st2 (scrPtr + 400#64) vw5 ⋆ _) m6)
    have hr448 := refine_collapse_w35 (p := scrPtr) (m := m6) (by framecalc using hw5d)
    exact hCont m6 (by framecalc using hr448)⟩

@[expose] def q_arbRel (v : ArbVal) (mv : ArfVal) (rv : Option Rat) : Prop :=
  match v with
  | .ball b => mv = .finite b.mid ∧ rv = some b.rad
  | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none

theorem refine_stop_unpack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3 : AcbVal} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hm4z : (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m4) :
    ∃ m0r r0r m0i r0i, q_arbRel vw.1 m0r r0r ∧ q_arbRel vw.2 m0i r0i ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + 528#64) ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 528)) ⋆ BiPool.At pool st1 ⋆
       region (scrPtr + 528#64) (scrCap - 528) ⋆
       ArfAt st1 scrPtr m0r ⋆ MagAt (scrPtr + 24#64) r0r ⋆
       ArfAt st1 (scrPtr + 40#64) m0i ⋆ MagAt (scrPtr + 40#64 + 24#64) r0i ⋆
       region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆
       MagSlot (scrPtr + 480#64) ⋆ MagSlot (scrPtr + 496#64) ⋆ MagSlot (scrPtr + 512#64) ⋆
       AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m4 := by
  have hm4mw := refine_split_mw (p := scrPtr) (m := m4)
    (by framecalc using hm4z : (region (scrPtr + 480#64) 48 ⋆ _) m4)
  have hw0u := q_acbAt_unpack (by framecalc using hm4mw : (AcbAt st1 scrPtr vw ⋆ _) m4)
  obtain ⟨m0r, r0r, hrel0r, hw0ru⟩ :=
    q_arbAt_unpack (by framecalc using hw0u : (ArbAt st1 scrPtr vw.1 ⋆ _) m4)
  obtain ⟨m0i, r0i, hrel0i, hw0iu⟩ := q_arbAt_unpack
    (by framecalc using hw0ru : (ArbAt st1 (scrPtr + 40#64) vw.2 ⋆ _) m4)
  obtain ⟨_, _, _, hw0iuA⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hw0iu : (ArbCtxPtrs ctx pool st1 _ _ ⋆ _) m4)
  unfold AcbCtxPtrs at hw0iuA
  exact ⟨m0r, r0r, m0i, r0i, hrel0r, hrel0i, by framecalc using hw0iuA⟩

theorem refine_stop_repack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3 : AcbVal} {m0r m0i : ArfVal} {r0r r0i vm0' vm1 vm2 : Option Rat}
    {R : Mem 64 → Prop} {m8 : Mem 64}
    (hs2 : scrCap - 528 < 2 ^ 58 ∧ 0 < (scrPtr + 528#64).toNat ∧
      (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hrel0r : q_arbRel vw.1 m0r r0r) (hrel0i : q_arbRel vw.2 m0i r0i)
    (hm8 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + 528#64) ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 528)) ⋆ BiPool.At pool st1 ⋆
       region (scrPtr + 528#64) (scrCap - 528) ⋆
       ArfAt st1 scrPtr m0r ⋆ MagAt (scrPtr + 24#64) r0r ⋆
       ArfAt st1 (scrPtr + 40#64) m0i ⋆ MagAt (scrPtr + 40#64 + 24#64) r0i ⋆
       region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆
       MagAt (scrPtr + 480#64) vm0' ⋆ MagAt (scrPtr + 496#64) vm1 ⋆ MagAt (scrPtr + 512#64) vm2 ⋆
       AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m8) :
    ∃ (bm : BitVec 64) (be : BitVec 64) (r2m r2e : BitVec 64),
      loadVal m8 i64 (scrPtr + 480#64) = some bm ∧ loadVal m8 i64 ((scrPtr + 480#64) + 8#64) =
        some be ∧
      loadVal m8 i64 (scrPtr + 512#64) = some r2m ∧ loadVal m8 i64 ((scrPtr + 512#64) + 8#64) =
        some r2e ∧
      (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
       AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m8 := by
  obtain ⟨bm, be, _, _, hlb0, hlb1⟩ :=
    magAt_load_pair (by framecalc using hm8 : (MagAt (scrPtr + 480#64) vm0' ⋆ _) m8)
  obtain ⟨r2m, r2e, _, _, hlr20, hlr21⟩ :=
    magAt_load_pair (by framecalc using hm8 : (MagAt (scrPtr + 512#64) vm2 ⋆ _) m8)
  have hm8re := q_arbAt_pack (v := vw.1) hrel0r
    (by framecalc using hm8 : (ArfAt st1 scrPtr m0r ⋆ MagAt (scrPtr + 24#64) r0r ⋆ _) m8)
  have hm8im := q_arbAt_pack (v := vw.2) hrel0i
    (by framecalc using hm8re :
      (ArfAt st1 (scrPtr + 40#64) m0i ⋆ MagAt (scrPtr + 40#64 + 24#64) r0i ⋆ _) m8)
  have hm8w0 :=
    q_acbAt_pack (by framecalc using hm8im :
      (ArbAt st1 scrPtr vw.1 ⋆ ArbAt st1 (scrPtr + 40#64) vw.2 ⋆ _) m8)
  have hm8mw0 :=
    magAt_to_slot_sepQ (by framecalc using hm8w0 : (MagAt (scrPtr + 480#64) vm0' ⋆ _) m8)
  have hm8mw1 :=
    magAt_to_slot_sepQ (by framecalc using hm8mw0 : (MagAt (scrPtr + 496#64) vm1 ⋆ _) m8)
  have hm8mw2 :=
    magAt_to_slot_sepQ (by framecalc using hm8mw1 : (MagAt (scrPtr + 512#64) vm2 ⋆ _) m8)
  have hm8c0 := refine_collapse_mw (p := scrPtr) (m := m8) (by framecalc using hm8mw2)
  have hm8c := acbCtxPtrs_to_arbCtx (m := m8) hs2.1 hs2.2.1 hs2.2.2
    (by unfold AcbCtxPtrs; framecalc using hm8c0 :
      (AcbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆ _) m8)
  exact ⟨bm, be, r2m, r2e, hlb0, hlb1, hlr20, hlr21, by framecalc using hm8c⟩

theorem refine_arf_get_mag_wp {rs : List Ty} {Γ : Env}
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    {pool ptrSrc ptrDst : BitVec 64} {st : PoolState} {vSrc : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf : st.Wf) (hm : (BiPool.At pool st ⋆ ArfAt st ptrSrc vSrc ⋆ MagSlot ptrDst ⋆ R) m)
    (hCont : ∀ vMag m',
      (BiPool.At pool st ⋆ ArfAt st ptrSrc vSrc ⋆ MagAt ptrDst vMag ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var pool, Arg.var ptrDst, Arg.var ptrSrc, ()) (fun _ => k)) m := by
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vSrc, _, hwf, arfReads_of_arfAt (by framecalc using hm), by framecalc using hm,
    fun vMag m' _ _ hm' => hCont vMag m' (by framecalc using hm')⟩

theorem refine_mag_max_wp {rs : List Ty} {Γ : Env}
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {dst s1 s2 : BitVec 64} {v1 v2 : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagSlot dst ⋆ MagAt s1 v1 ⋆ MagAt s2 v2 ⋆ R) m)
    (hCont : ∀ vOut m', (MagAt dst vOut ⋆ MagAt s1 v1 ⋆ MagAt s2 v2 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max"
      (Arg.var dst, Arg.var s1, Arg.var s2, ()) (fun _ => k)) m := by
  obtain ⟨m1m, m1e, hw1, _, hl10, hl11⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt s1 v1 ⋆ _) m)
  obtain ⟨m2m, m2e, hw2, _, hl20, hl21⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt s2 v2 ⋆ _) m)
  refine wp_call_spec hMagMax ?_; dsimp only [vals, Arg.val]
  refine ⟨m1m, m1e, m2m, m2e, _, hl10, hl11, hl20, hl21, hw1, hw2, by framecalc using hm,
    fun vOut m' _ _ _ hm' => hCont vOut m' (by framecalc using hm')⟩

theorem refine_mag_max_alias_wp {rs : List Ty} {Γ : Env}
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {s1 s2 : BitVec 64} {v1 v2 : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt s1 v1 ⋆ MagAt s2 v2 ⋆ R) m)
    (hCont : ∀ vOut m', (MagAt s1 vOut ⋆ MagAt s2 v2 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max"
      (Arg.var s1, Arg.var s1, Arg.var s2, ()) (fun _ => k)) m := by
  obtain ⟨m1m, m1e, hw1, _, hl10, hl11⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt s1 v1 ⋆ _) m)
  obtain ⟨m2m, m2e, hw2, _, hl20, hl21⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt s2 v2 ⋆ _) m)
  refine wp_call_spec hMagMax ?_; dsimp only [vals, Arg.val]
  refine ⟨m1m, m1e, m2m, m2e, _, hl10, hl11, hl20, hl21, hw1, hw2,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt s1 v1 ⋆ _) m),
    fun vOut m' _ _ _ hm' => hCont vOut m' (by framecalc using hm')⟩

theorem refine_in_div_wp {rs : List Ty} {Γ : Env}
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    {ctx pool zPtr pPtr scrPtr w5 w2 w3 wpArg : BitVec 64} {scrCap : Nat}
    {st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw1 vw2 vw3 : AcbVal} {R : Mem 64 → Prop} {m10 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 528 < 2 ^ 58 ∧ 0 < (scrPtr + 528#64).toNat ∧
      (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hwf2 : st2.Wf) (hExt12 : st1.Extends st2)
    (hw5p : w5 = scrPtr + 400#64) (hw2p : w2 = scrPtr + 160#64) (hw3p : w3 = scrPtr + 240#64)
    (hm10 : (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ AcbAt st2 (scrPtr + 80#64) vw1 ⋆ AcbAt st2 (scrPtr + 160#64) vw2 ⋆
      AcbAt st1 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m10)
    (hOk : ∀ st3 vw5a m11, st3.Wf → st2.Extends st3 →
      (∀ a b, vw2.contains a → vw3.contains b → b ≠ (0, 0) → vw5a.contains (caComplexDiv a b)) →
      (ArbCtxPtrs ctx pool st3 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st1 scrPtr vw ⋆ AcbAt st3 (scrPtr + 80#64) vw1 ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆
         AcbAt st3 (scrPtr + 400#64) vw5a ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m11 → wp Γ Q X (k (1#64, ())) m11)
    (hFail : ∀ st3 m11, st3.Wf → st2.Extends st3 →
      (ArbCtxPtrs ctx pool st3 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st3 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ R) m11 → wp Γ Q X (k (0#64, ())) m11) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_div"
      (Arg.var ctx, Arg.var w5, Arg.var w2, Arg.var w3, Arg.var wpArg, ()) k) m10 := by
  obtain ⟨_, _, _, hm10a⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm10 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m10)
  have hm10w3 := sep_mono (P' := AcbAt st2 (scrPtr + 240#64) vw3) (fun _ h => q_acbAt_mono hExt12 h)
    (by framecalc using hm10a : (AcbAt st1 (scrPtr + 240#64) vw3 ⋆ _) m10)
  refine wp_call_spec (hAcbDiv.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, st2, vw2, vw3, _, hwf2, hs2.1, hs2.2.1, hs2.2.2,
    by rw [hw5p, hw2p, hw3p]; framecalc using hm10w3,
    fun rc3 st3 vw5a m11 _ hwf3 hExt3 => ⟨fun h1 hDiv hm11 => ?_, fun h0 hm11 => ?_⟩⟩
  · subst h1; rw [hw5p, hw2p, hw3p] at hm11
    have h1 := sep_mono (P' := AcbAt st3 (scrPtr + 80#64) vw1)
      (fun _ h => q_acbAt_mono hExt3 h)
      (by framecalc using hm11 : (AcbAt st2 (scrPtr + 80#64) vw1 ⋆ _) m11)
    have h1 := acbCtxPtrs_to_arbCtx (m := m11) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using h1 : (AcbCtxPtrs ctx pool st3 (scrPtr + 528#64) (scrCap - 528) ⋆ _) m11)
    exact hOk st3 vw5a m11 hwf3 hExt3
      (fun a b ha hb hbn => by rw [caComplexDiv_eq_cComplexDiv]; exact hDiv a b ha hb hbn)
      (by framecalc using h1)
  · subst h0; rw [hw5p, hw2p, hw3p] at hm11
    have hExt13 := PoolState.Extends.trans hExt12 hExt3
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm11 : (AcbAt st1 scrPtr vw ⋆ _) m11)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st2 (scrPtr + 80#64) vw1 ⋆ _) m11)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m11)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m11)
    have hz := sep_mono (P' := AcbAt st3 zPtr vz) (fun _ h => q_acbAt_mono hExt13 h)
      (by framecalc using h1 : (AcbAt st1 zPtr vz ⋆ _) m11)
    have hp :=
      q_poly_monoR hExt3 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m11)
    have hc := acbCtxPtrs_to_arbCtx (m := m11) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hp)
    exact hFail st3 m11 hwf3 hExt3 (by framecalc using hc)

theorem refine_in_sub_wp {rs : List Ty} {Γ : Env}
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    {ctx pool zPtr pPtr scrPtr w4 w1 w5 wpArg : BitVec 64} {scrCap : Nat}
    {st1 st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw1 vw2 vw3 vw5a : AcbVal} {R : Mem 64 → Prop} {m11 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 528 < 2 ^ 58 ∧ 0 < (scrPtr + 528#64).toNat ∧
      (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt12 : st1.Extends st2) (hExt23 : st2.Extends st3)
    (hw4p : w4 = scrPtr + 320#64) (hw1p : w1 = scrPtr + 80#64) (hw5p : w5 = scrPtr + 400#64)
    (hm11 : (ArbCtxPtrs ctx pool st3 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ AcbAt st3 (scrPtr + 80#64) vw1 ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆
        AcbAt st3 (scrPtr + 400#64) vw5a ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m11)
    (hOk : ∀ st4 vw4 m12, st4.Wf → st3.Extends st4 →
      (∀ a b, vw1.contains a → vw5a.contains b → True → vw4.contains (CComplex.cSub a b)) →
      (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st4 scrPtr vw ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbSlot (scrPtr + 240#64) ⋆ AcbAt st4 (scrPtr + 320#64) vw4 ⋆ AcbSlot (scrPtr + 400#64) ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st4 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m12 → wp Γ Q X (k (1#64, ())) m12)
    (hFail : ∀ st4 m12, st4.Wf → st3.Extends st4 →
      (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st4 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m12 → wp Γ Q X (k (0#64, ())) m12) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_sub"
      (Arg.var ctx, Arg.var w4, Arg.var w1, Arg.var w5, Arg.var wpArg, ()) k) m11 := by
  obtain ⟨_, _, _, hm11a⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm11 : (ArbCtxPtrs ctx pool st3 _ _ ⋆ _) m11)
  refine wp_call_spec (hAcbSub.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, st3, vw1, vw5a, _, hwf3, hs2.1, hs2.2.1, hs2.2.2,
    by rw [hw4p, hw1p, hw5p]; framecalc using hm11a,
    fun rc4 st4 vw4 m12 _ hwf4 hExt4 => ⟨fun h1 hSub hm12 => ?_, fun h0 hm12 => ?_⟩⟩
  · subst h1; rw [hw4p, hw1p, hw5p] at hm12
    have hExt24 := PoolState.Extends.trans hExt23 hExt4
    have hExt14 := PoolState.Extends.trans hExt12 hExt24
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using hm12 : (AcbAt st4 (scrPtr + 80#64) vw1 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st4 (scrPtr + 400#64) vw5a ⋆ _) m12)
    have hw0 := sep_mono (P' := AcbAt st4 scrPtr vw) (fun _ h => q_acbAt_mono hExt14 h)
      (by framecalc using h1 : (AcbAt st1 scrPtr vw ⋆ _) m12)
    have hz := sep_mono (P' := AcbAt st4 zPtr vz) (fun _ h => q_acbAt_mono hExt14 h)
      (by framecalc using hw0 : (AcbAt st1 zPtr vz ⋆ _) m12)
    have hp :=
      q_poly_monoR hExt24 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m12)
    have hc := acbCtxPtrs_to_arbCtx (m := m12) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hp)
    exact hOk st4 vw4 m12 hwf4 hExt4 hSub (by framecalc using hc)
  · subst h0; rw [hw4p, hw1p, hw5p] at hm12
    have hExt24 := PoolState.Extends.trans hExt23 hExt4
    have hExt14 := PoolState.Extends.trans hExt12 hExt24
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm12 : (AcbAt st1 scrPtr vw ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st4 (scrPtr + 80#64) vw1 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m12)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st4 (scrPtr + 400#64) vw5a ⋆ _) m12)
    have hz := sep_mono (P' := AcbAt st4 zPtr vz) (fun _ h => q_acbAt_mono hExt14 h)
      (by framecalc using h1 : (AcbAt st1 zPtr vz ⋆ _) m12)
    have hp :=
      q_poly_monoR hExt24 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m12)
    have hc := acbCtxPtrs_to_arbCtx (m := m12) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hp)
    exact hFail st4 m12 hwf4 hExt4 (by framecalc using hc)

theorem refine_in_int_wp {rs : List Ty} {Γ : Env}
    (hAcbInt : Γ.Has "qqbar_acb_intersect" qqbarAcbIntersectFinSpec)
    {ctx pool zPtr pPtr scrPtr w5 w4 w wpArg : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw4f : AcbVal} {R : Mem 64 → Prop} {m13 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf4 : st4.Wf) (hw5p : w5 = scrPtr + 400#64) (hw4p : w4 = scrPtr + 320#64) (hwEq : w = scrPtr)
    (hm13 : (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st4 scrPtr vw ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbAt st4 (scrPtr + 320#64) vw4f ⋆ AcbSlot (scrPtr + 400#64) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st4 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m13)
    (hOk : ∀ st5 vw5 m14, st5.Wf → st4.Extends st5 →
      (∀ u, vw4f.contains u → vw.contains u → vw5.contains u) →
      (vw.isFinite = true → vw5.isFinite = true) →
      (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st5 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbAt st5 (scrPtr + 400#64) vw5 ⋆ region (scrPtr + 480#64) 48 ⋆
       AcbAt st5 zPtr vz ⋆ WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m14 →
      wp Γ Q X (k (1#64, ())) m14)
    (hFail : ∀ st5 m14, st5.Wf → st4.Extends st5 →
      (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbSlot scrPtr ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
       AcbAt st5 zPtr vz ⋆ WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m14 →
      wp Γ Q X (k (0#64, ())) m14) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_acb_intersect"
      (Arg.var ctx, Arg.var w5, Arg.var w4, Arg.var w, Arg.var wpArg, ()) k) m13 := by
  refine wp_call_spec hAcbInt ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, st4, vw4f, vw, _, hwf4,
    by rw [hw5p, hw4p, hwEq]; framecalc using hm13,
    fun rcI st5 vw5 m14 _ hwf5 hExt5 => ⟨fun h1 hInt hFin5 hm14 => ?_, fun h0 hm14 => ?_⟩⟩
  · subst h1; rw [hw5p, hw4p, hwEq] at hm14
    have hd :=
      q_acbAt_to_slot_sep (by framecalc using hm14 : (AcbAt st5 (scrPtr + 320#64) vw4f ⋆ _) m14)
    have hz := sep_mono (P' := AcbAt st5 zPtr vz) (fun _ h => q_acbAt_mono hExt5 h)
      (by framecalc using hd : (AcbAt st4 zPtr vz ⋆ _) m14)
    have hp :=
      q_poly_monoR hExt5 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m14)
    have hc := refine_collapse_w124 (p := scrPtr) (m := m14) (by framecalc using hp)
    exact hOk st5 vw5 m14 hwf5 hExt5 hInt hFin5 (by framecalc using hc)
  · subst h0; rw [hw5p, hw4p, hwEq] at hm14
    have h0 := q_acbAt_to_slot_sep (by framecalc using hm14 : (AcbAt st5 scrPtr vw ⋆ _) m14)
    have h4 :=
      q_acbAt_to_slot_sep (by framecalc using h0 : (AcbAt st5 (scrPtr + 320#64) vw4f ⋆ _) m14)
    have hz := sep_mono (P' := AcbAt st5 zPtr vz) (fun _ h => q_acbAt_mono hExt5 h)
      (by framecalc using h4 : (AcbAt st4 zPtr vz ⋆ _) m14)
    have hp :=
      q_poly_monoR hExt5 (by framecalc using hz :
        (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m14)
    have hc := refine_collapse_w124 (p := scrPtr) (m := m14) (by framecalc using hp)
    exact hFail st5 m14 hwf5 hExt5 (by framecalc using hc)

theorem refine_shrunk_unpack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {m15 : Mem 64}
    (hm15 : (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st5 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbAt st5 (scrPtr + 400#64) vw5f ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st5 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m15) :
    ∃ (a1m a1e b1m b1e a2m a2e b2m b2e : BitVec 64) (_r5r _r0r _r5i _r0i : Option Rat),
      loadVal m15 i64 (scrPtr + 400#64 + 24#64) = some a1m ∧
      loadVal m15 i64 (scrPtr + 400#64 + 24#64 + 8#64) = some a1e ∧
      loadVal m15 i64 (scrPtr + 24#64) = some b1m ∧
      loadVal m15 i64 (scrPtr + 24#64 + 8#64) = some b1e ∧
      loadVal m15 i64 (scrPtr + 400#64 + 40#64 + 24#64) = some a2m ∧
      loadVal m15 i64 (scrPtr + 400#64 + 40#64 + 24#64 + 8#64) = some a2e ∧
      loadVal m15 i64 (scrPtr + 40#64 + 24#64) = some b2m ∧
      loadVal m15 i64 (scrPtr + 40#64 + 24#64 + 8#64) = some b2e ∧
      MagWord.Wf a1m a1e ∧ MagWord.Wf b1m b1e ∧ MagWord.Wf a2m a2e ∧ MagWord.Wf b2m b2e := by
  have hw5u := q_acbAt_unpack (by framecalc using hm15 : (AcbAt st5 (scrPtr + 400#64) vw5f ⋆ _) m15)
  obtain ⟨_, r5r, _, hw5ru⟩ :=
    q_arbAt_unpack (by framecalc using hw5u : (ArbAt st5 (scrPtr + 400#64) vw5f.1 ⋆ _) m15)
  obtain ⟨_, r5i, _, hw5iu⟩ := q_arbAt_unpack
    (by framecalc using hw5ru : (ArbAt st5 (scrPtr + 400#64 + 40#64) vw5f.2 ⋆ _) m15)
  have hw0u := q_acbAt_unpack (by framecalc using hw5iu : (AcbAt st5 scrPtr vw ⋆ _) m15)
  obtain ⟨_, r0r, _, hw0ru⟩ :=
    q_arbAt_unpack (by framecalc using hw0u : (ArbAt st5 scrPtr vw.1 ⋆ _) m15)
  obtain ⟨_, r0i, _, hw0iu⟩ := q_arbAt_unpack
    (by framecalc using hw0ru : (ArbAt st5 (scrPtr + 40#64) vw.2 ⋆ _) m15)
  obtain ⟨a1m, a1e, hwa1, _, hla10, hla11⟩ := magAt_load_pair
    (by framecalc using hw0iu : (MagAt (scrPtr + 400#64 + 24#64) r5r ⋆ _) m15)
  obtain ⟨b1m, b1e, hwb1, _, hlb10, hlb11⟩ := magAt_load_pair
    (by framecalc using hw0iu : (MagAt (scrPtr + 24#64) r0r ⋆ _) m15)
  obtain ⟨a2m, a2e, hwa2, _, hla20, hla21⟩ := magAt_load_pair
    (by framecalc using hw0iu : (MagAt (scrPtr + 400#64 + 40#64 + 24#64) r5i ⋆ _) m15)
  obtain ⟨b2m, b2e, hwb2, _, hlb20, hlb21⟩ := magAt_load_pair
    (by framecalc using hw0iu : (MagAt (scrPtr + 40#64 + 24#64) r0i ⋆ _) m15)
  exact ⟨a1m, a1e, b1m, b1e, a2m, a2e, b2m, b2e, r5r, r0r, r5i, r0i,
    hla10, hla11, hlb10, hlb11, hla20, hla21, hlb20, hlb21, hwa1, hwb1, hwa2, hwb2⟩

theorem refine_brk_fail_deriv {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stL st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hwf1 : st1.Wf) (hExtL1 : st.Extends st1) (hExt1 : stL.Extends st1)
    (hm4 : (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) m4) :
    RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 m4 := by
  have hm4z := sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
    (by framecalc using hm4 : (AcbAt stL zPtr vz ⋆ _) m4)
  have hw0d := q_acbAt_to_slot_sep (by framecalc using hm4z : (AcbAt st1 scrPtr vw ⋆ _) m4)
  exact refine_brk_fail hwf1 hExtL1 (by framecalc using hw0d)

theorem refine_brk_fail_eval {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw1 vw3 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m10 : Mem 64}
    (hwf2 : st2.Wf) (hExtL1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hm10 : (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ AcbAt st2 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbAt st1 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st2 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m10) :
    RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 m10 := by
  have hm10d := q_acbAt_to_slot_sep (by framecalc using hm10 : (AcbAt st1 scrPtr vw ⋆ _) m10)
  have hm10d :=
    q_acbAt_to_slot_sep (by framecalc using hm10d : (AcbAt st2 (scrPtr + 80#64) vw1 ⋆ _) m10)
  have hm10d :=
    q_acbAt_to_slot_sep (by framecalc using hm10d : (AcbAt st1 (scrPtr + 240#64) vw3 ⋆ _) m10)
  have hm10c := refine_collapse_w124 (p := scrPtr) (m := m10) (by framecalc using hm10d)
  exact refine_brk_fail hwf2 (PoolState.Extends.trans hExtL1 hExt2) (by framecalc using hm10c)

theorem refine_brk_fail_w124 {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stK : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mK : Mem 64}
    (hwfK : stK.Wf) (hExtLK : st.Extends stK)
    (hmK : (ArbCtxPtrs ctx pool stK (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt stK zPtr vz ⋆
      WithDom (FmpzPolyAtCap stK pPtr P allocP) dP ⋆ R) mK) :
    RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 mK := by
  have hmKc := refine_collapse_w124 (p := scrPtr) (m := mK) (by framecalc using hmK)
  exact refine_brk_fail hwfK hExtLK (by framecalc using hmKc)

theorem refine_w5ok_deriv_ok_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stC stD : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3' vw5f : AcbVal} {R : Mem 64 → Prop} {mD : Mem 64}
    (hExtD : stC.Extends stD)
    (hmD : (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt stD (scrPtr + 240#64) vw3' ⋆ WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆
      AcbAt stD (scrPtr + 400#64) vw5f ⋆ AcbAt stC scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆
      region (scrPtr + 320#64) 80 ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt stC zPtr vz ⋆ R) mD) :
    (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt stD scrPtr vw ⋆
     region (scrPtr + 80#64) 160 ⋆ AcbAt stD (scrPtr + 240#64) vw3' ⋆
     region (scrPtr + 320#64) 80 ⋆ AcbAt stD (scrPtr + 400#64) vw5f ⋆
     region (scrPtr + 480#64) 48 ⋆ AcbAt stD zPtr vz ⋆
     WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) mD := by
  have hmDw0 := sep_mono (P' := AcbAt stD scrPtr vw) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hmD : (AcbAt stC scrPtr vw ⋆ _) mD)
  have hmDz := sep_mono (P' := AcbAt stD zPtr vz) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hmDw0 : (AcbAt stC zPtr vz ⋆ _) mD)
  framecalc using hmDz

theorem refine_w5ok_deriv_fail_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stC stD : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {mD : Mem 64}
    (hExtD : stC.Extends stD)
    (hmD : (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆
      AcbAt stD (scrPtr + 400#64) vw5f ⋆ AcbAt stC scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆
      region (scrPtr + 320#64) 80 ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt stC zPtr vz ⋆ R) mD) :
    (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt stD scrPtr vw ⋆
     region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
     AcbAt stD (scrPtr + 400#64) vw5f ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt stD zPtr vz ⋆
     WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) mD := by
  have hmDw0 := sep_mono (P' := AcbAt stD scrPtr vw) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hmD : (AcbAt stC scrPtr vw ⋆ _) mD)
  have hmDz := sep_mono (P' := AcbAt stD zPtr vz) (fun _ h => q_acbAt_mono hExtD h)
    (by framecalc using hmDw0 : (AcbAt stC zPtr vz ⋆ _) mD)
  framecalc using hmDz

theorem refine_w5ok_con_mono {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 stC : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {mC : Mem 64}
    (hExtC : st5.Extends stC)
    (hmC : (ArbCtxPtrs ctx pool stC (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt stC scrPtr vw ⋆ AcbAt stC (scrPtr + 400#64) vw5f ⋆ region (scrPtr + 80#64) 160 ⋆
      AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st5 zPtr vz ⋆ WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) mC) :
    (ArbCtxPtrs ctx pool stC (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt stC scrPtr vw ⋆
     region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
     AcbAt stC (scrPtr + 400#64) vw5f ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt stC zPtr vz ⋆
     WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ R) mC := by
  have hmCz := sep_mono (P' := AcbAt stC zPtr vz) (fun _ h => q_acbAt_mono hExtC h)
    (by framecalc using hmC : (AcbAt st5 zPtr vz ⋆ _) mC)
  have hmCp := q_poly_monoR hExtC
    (by framecalc using hmCz : (WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ _) mC)
  framecalc using hmCp

@[expose] def RefineW4Mem (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
    (vz vw vw4f : AcbVal) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArbCtxPtrs ctx pool st (scrPtr + 528#64) (scrCap - 528) ⋆
  AcbAt st scrPtr vw ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
  AcbSlot (scrPtr + 240#64) ⋆ AcbAt st (scrPtr + 320#64) vw4f ⋆ AcbSlot (scrPtr + 400#64) ⋆
  region (scrPtr + 480#64) 48 ⋆ AcbAt st zPtr vz ⋆
  WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R

@[expose] def RefineW5Mem (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
    (vz vw vw5f : AcbVal) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArbCtxPtrs ctx pool st (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st scrPtr vw ⋆
  region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
  AcbAt st (scrPtr + 400#64) vw5f ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt st zPtr vz ⋆
  WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R

@[expose] def RefineW5OkInv (ctx pool zPtr pPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st5 : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
    (vz vw vw5f : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop)
    (w5Ok : BitVec 64) (mW : Mem 64) : Prop :=
  ∃ stW : PoolState, stW.Wf ∧ st5.Extends stW ∧
    (w5Ok ≠ 0#64 → ∀ u : CComplex, vw5f.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
    RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap stW P allocP dP vz vw vw5f R mW

theorem refine_lin_brnorm_wp {rs : List Ty} {Γ : Env}
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    {ctx pool zPtr pPtr scrPtr rPtr numH denH : BitVec 64} {scrCap : Nat}
    {st st1 : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (h16Le : 16 ≤ scrCap) (hrEq : rPtr = scrPtr)
    (hDenNeg : BigInt.Denotes st1 numH (-c0)) (hDen1 : BigInt.Denotes st1 denH c1)
    (hm2 : (ArbCtxPtrs ctx pool st1 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.Slot scrPtr ⋆ AcbAt st1 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m2)
    (hOk : ∀ st2 m3 (hRat : c1 ≠ 0), st2.Wf → st1.Extends st2 →
      (AcbCtxPtrs ctx pool st2 (scrPtr + 16#64) (scrCap - 16) ⋆
       BigRat.At st2 scrPtr (BigRat.mkNorm (-c0) c1 hRat) ⋆
       AcbAt st2 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m3 →
      wp Γ Q X (k (1#64, ())) m3)
    (hFail : ∀ m3,
      RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R 0#64 m3 →
      wp Γ Q X (k (0#64, ())) m3) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
      (Arg.var pool, Arg.var rPtr, Arg.var numH, Arg.var denH, ()) k) m2 := by
  obtain ⟨_, _, _, hm2a⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm2 : (ArbCtxPtrs ctx pool st1 _ _ ⋆ _) m2)
  unfold AcbCtxPtrs at hm2a
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, -c0, c1, _, hwf1, hDenNeg, hDen1, by rw [hrEq]; framecalc using hm2a,
    fun rcN st2 m3 _ hwf2 hExt2 => ⟨fun h1 hRat hm3 => ?_, fun h0 hm3 => ?_⟩⟩
  · subst h1; rw [hrEq] at hm3
    have hm3z := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono hExt2 h)
      (by framecalc using hm3 : (AcbAt st1 zPtr vz ⋆ _) m3)
    exact hOk st2 m3 hRat hwf2 hExt2 (by unfold AcbCtxPtrs; framecalc using hm3z)
  · subst h0; rw [hrEq] at hm3
    have hm3c := acbCtxPtrs_to_arbCtx (m := m3) hsub1.1 hsub1.2.1 hsub1.2.2
      (by unfold AcbCtxPtrs; framecalc using hm3)
    exact hFail m3
      (refine_lin_fail_slot hsub1 hwf2 (PoolState.Extends.trans hExt1 hExt2) hExt2 h16Le
      (m3 := m3) (by framecalc using hm3c))

theorem refine_lin_setfmpq_wp {rs : List Ty} {Γ : Env}
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec)
    {ctx pool zPtr pPtr scrPtr rPtr wpArg : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf2 : st2.Wf) (hExt12 : st.Extends st1) (hExt2 : st1.Extends st2) (h16Le : 16 ≤ scrCap)
    (hrEq : rPtr = scrPtr) (hc1Nz : c1 ≠ 0) (hz0Eq : z0 = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)),
      0))
    (hm3r : (AcbCtxPtrs ctx pool st2 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.AtRat st2 scrPtr (-(c0 : Rat) / (c1 : Rat)) ⋆ AcbSlot zPtr ⋆
      WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m3)
    (hCont : ∀ ok m4,
      RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R ok m4 →
      wp Γ Q X (k (ok, ())) m4) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_set_fmpq"
      (Arg.var ctx, Arg.var zPtr, Arg.var rPtr, Arg.var wpArg, ()) k) m3 := by
  refine wp_call_spec hAcbSetFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 16#64, scrCap - 16, st2, -(c0 : Rat) / (c1 : Rat), _,
    hwf2, hsub1.1, hsub1.2.1, hsub1.2.2, by rw [hrEq]; framecalc using hm3r,
    fun rcF st3 vz' m4 _ hwf3 hExt3 => ⟨fun h1 hcon' _ hm4 => ?_, fun h0 hm4 => ?_⟩⟩
  · subst h1; rw [hrEq] at hm4; exact hCont 1#64 m4 (refine_lin_ok_pack hsub1 hwf3
      (PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt2 hExt3))
      (PoolState.Extends.trans hExt2 hExt3)
      h16Le hc1Nz hz0Eq hcon' (m4 := m4) (by framecalc using hm4))
  · subst h0; rw [hrEq] at hm4; exact hCont 0#64 m4 (refine_lin_fail_set hsub1 hwf3
      (PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt2 hExt3))
      (PoolState.Extends.trans hExt2 hExt3)
      h16Le (m4 := m4) (by framecalc using hm4))

theorem refine_deriv_step_wp {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    {ctx pool zPtr pPtr scrPtr w3 w wpArg : BitVec 64} {scrCap : Nat}
    {st stL : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwfL : stL.Wf) (hExtL : st.Extends stL) (hw3p : w3 = scrPtr + 240#64) (hwEq : w = scrPtr)
    (hmL : (ArbCtxPtrs ctx pool stL (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt stL scrPtr vw ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt stL zPtr vz ⋆
      WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL)
    (hOk : ∀ st1 vw3 m4, st1.Wf → stL.Extends st1 →
      (∀ u, vw.contains u → vw3.contains (evalZPolyC (zPolyDeriv P) u)) →
      (AcbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
       AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m4 →
      wp Γ Q X (k (1#64, ())) m4)
    (hFail : ∀ m4, RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 m4 →
      wp Γ Q X (k (0#64, ())) m4) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var ctx, Arg.var w3, Arg.var pPtr, Arg.var w, Arg.var wpArg, ()) k) mL := by
  have hmLs := refine_split_w35 (p := scrPtr) (m := mL)
    (by framecalc using hmL : (region (scrPtr + 80#64) 448 ⋆ _) mL)
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, stL, P, allocP, dP, vw, _, hwfL,
    by rw [hw3p, hwEq]; framecalc using hmLs,
    fun rcD st1 vw3 m4 _ hwf1 hExt1 => ⟨fun h1 hD3 hm4 => ?_, fun h0 hm4 => ?_⟩⟩
  · subst h1; rw [hw3p, hwEq] at hm4
    have hm4z := sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
      (by framecalc using hm4 : (AcbAt stL zPtr vz ⋆ _) m4)
    obtain ⟨_, _, _, hm4a⟩ :=
      arbCtxPtrs_to_acbCtx (by framecalc using hm4z : (ArbCtxPtrs ctx pool st1 _ _ ⋆ _) m4)
    exact hOk st1 vw3 m4 hwf1 hExt1 hD3 (by framecalc using hm4a)
  · subst h0; rw [hw3p, hwEq] at hm4
    exact hFail m4 (refine_brk_fail_deriv hwf1 (PoolState.Extends.trans hExtL hExt1) hExt1 (m4 :=
      m4)
      (by framecalc using hm4))

theorem refine_pt_newt_step_wp {rs : List Ty} {Γ : Env}
    (hPtNewt : Γ.Has "qqbar_point_newton_to_box" qqbarPointNewtonToBoxSpec)
    {ctx pool zPtr pPtr scrPtr w5 w precArg : BitVec 64} {scrCap : Nat}
    {stS : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mS : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwfS : stS.Wf) (hw5p : w5 = scrPtr + 400#64) (hwEq : w = scrPtr)
    (hvwFin : vw.isFinite = true) (hvwUniq : ∀ u, vw.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hmS : (ArbCtxPtrs ctx pool stS (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt stS scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt stS zPtr vz ⋆ WithDom (FmpzPolyAtCap stS pPtr P allocP) dP ⋆ R) mS)
    (hOk : ∀ st2 vw5 m5, st2.Wf → stS.Extends st2 →
      vw5.isFinite = true → vw5.contains z0 →
      (∀ u, vw5.contains u → evalZPolyC P u = (0, 0) → u = z0) →
      (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st2 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbAt st2 (scrPtr + 400#64) vw5 ⋆ region (scrPtr + 480#64) 48 ⋆
       AcbAt st2 zPtr vz ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m5 →
      wp Γ Q X (k (1#64, ())) m5)
    (hFail : ∀ st2 m5, st2.Wf → stS.Extends st2 →
      (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st2 scrPtr vw ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt st2 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m5 →
      wp Γ Q X (k (0#64, ())) m5) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_point_newton_to_box"
      (Arg.var ctx, Arg.var w5, Arg.var pPtr, Arg.var w, Arg.var precArg, ()) k) mS := by
  refine wp_call_spec hPtNewt ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, stS, P, allocP, dP, vw, _, hwfS,
    by rw [hw5p, hwEq]; framecalc using hmS,
    fun rcN st2 vw5 m5 _ hwf2 hExt2 => ⟨fun h1 hsub5 huniq5 hm5 => ?_, fun h0 hm5 => ?_⟩⟩
  · subst h1; rw [hw5p, hwEq] at hm5
    obtain ⟨hf5, hc5, hu5⟩ := refine_pt_newton_iso hvwFin hvwUniq hsub5 huniq5
    have hm5z := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono hExt2 h)
      (by framecalc using hm5 : (AcbAt stS zPtr vz ⋆ _) m5)
    exact hOk st2 vw5 m5 hwf2 hExt2 hf5 hc5 hu5 (by framecalc using hm5z)
  · subst h0; rw [hw5p, hwEq] at hm5
    have hm5z := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono hExt2 h)
      (by framecalc using hm5 : (AcbAt stS zPtr vz ⋆ _) m5)
    have hr448 := refine_collapse_w35 (p := scrPtr) (m := m5) (by framecalc using hm5z)
    exact hFail st2 m5 hwf2 hExt2 (by framecalc using hr448)

theorem refine_arb_zero_im_wp {rs : List Ty} {Γ : Env}
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    {basePtr offPtr : BitVec 64} {st : PoolState} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf : st.Wf) (hoff : offPtr = basePtr + 40#64)
    (hm : (AcbAt st basePtr v ⋆ R) m)
    (hCont : ∀ m', (AcbAt st basePtr (v.1, .ball (RatBall.point 0)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arb_zero" (Arg.var offPtr, ()) (fun _ => k)) m :=
      by
  subst hoff
  have hwu := q_acbAt_unpack (by framecalc using hm : (AcbAt st basePtr v ⋆ R) m)
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, q_arbAt_to_slot_sep (by framecalc using hwu :
    (ArbAt st (basePtr + 40#64) v.2 ⋆ _) m), fun m' hm' => ?_⟩
  have hp := q_acbAt_pack (by framecalc using hm' :
    (ArbAt st basePtr v.1 ⋆ ArbAt st (basePtr + 40#64) (.ball (RatBall.point 0)) ⋆ _) m')
  exact hCont m' (by framecalc using hp)

theorem refine_eval_step_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    {ctx pool zPtr pPtr scrPtr w2 w1 wpArg : BitVec 64} {scrCap : Nat}
    {st st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw1 vw3 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m9 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf1 : st1.Wf) (hExtL1 : st.Extends st1) (hw2p : w2 = scrPtr + 160#64) (hw1p : w1 = scrPtr +
      80#64)
    (hm9 : (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbAt st1 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m9)
    (hOk : ∀ st2 vw2 m10, st2.Wf → st1.Extends st2 →
      (∀ u, vw1.contains u → vw2.contains (evalZPolyC P u)) →
      (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st1 scrPtr vw ⋆ AcbAt st2 (scrPtr + 80#64) vw1 ⋆ AcbAt st2 (scrPtr + 160#64) vw2 ⋆
       AcbAt st1 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m10 →
      wp Γ Q X (k (1#64, ())) m10)
    (hFail : ∀ m10, RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 m10 →
      wp Γ Q X (k (0#64, ())) m10) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_acb"
      (Arg.var ctx, Arg.var w2, Arg.var pPtr, Arg.var w1, Arg.var wpArg, ()) k) m9 := by
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, st1, P, allocP, dP, vw1, _, hwf1,
    by rw [hw2p, hw1p]; framecalc using hm9,
    fun rc2 st2 vw2 m10 _ hwf2 hExt2 => ⟨fun h1 hev2 hm10 => ?_, fun h0 hm10 => ?_⟩⟩
  · subst h1; rw [hw2p, hw1p] at hm10;
    exact hOk st2 vw2 m10 hwf2 hExt2 hev2 (by framecalc using hm10)
  · subst h0; rw [hw2p, hw1p] at hm10
    have hm10z := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono hExt2 h)
      (by framecalc using hm10 : (AcbAt st1 zPtr vz ⋆ _) m10)
    exact hFail m10 (refine_brk_fail_eval hwf2 hExtL1 hExt2 (m10 := m10) (by framecalc using hm10z))

theorem refine_w5ok_con_wp {rs : List Ty} {Γ : Env}
    (hAcbCon : Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec)
    {ctx pool zPtr pPtr scrPtr w5 w : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m15 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf5 : st5.Wf) (hw5p : w5 = scrPtr + 400#64) (hwEq : w = scrPtr)
    (hvwUniq : ∀ u, vw.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hm15 : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f R m15)
    (hIn : ∀ mC,
      RefineW5OkInv ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f z0 R 1#64 mC →
      wp Γ Q X (k (1#64, ())) mC)
    (hOut : ∀ stC mC, stC.Wf → st5.Extends stC →
      RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap stC P allocP dP vz vw vw5f R mC →
      wp Γ Q X (k (0#64, ())) mC) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_acb_contains"
      (Arg.var ctx, Arg.var w, Arg.var w5, ()) k) m15 := by
  refine wp_call_spec hAcbCon ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, st5, vw, vw5f, _, hwf5,
    by unfold RefineW5Mem at hm15; rw [hw5p, hwEq]; framecalc using hm15,
    fun rcC stC mC h01C hwfC hExtC hConC hmC => ?_⟩
  rw [hw5p, hwEq] at hmC
  have hmCp := refine_w5ok_con_mono hExtC (mC := mC) (by framecalc using hmC)
  rcases h01C with rfl | rfl
  · exact hOut stC mC hwfC hExtC (by unfold RefineW5Mem; framecalc using hmCp)
  · exact hIn mC ⟨stC, hwfC, hExtC, fun _ u hu hpu => hvwUniq u (hConC rfl u hu) hpu, hmCp⟩

theorem refine_w5ok_deriv_wp {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    {ctx pool zPtr pPtr scrPtr w3 w5 wpArg : BitVec 64} {scrCap : Nat}
    {st5 stC : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mC : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwfC : stC.Wf) (hExtC : st5.Extends stC) (hw3p : w3 = scrPtr + 240#64) (hw5p : w5 = scrPtr +
      400#64)
    (hmCp : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap stC P allocP dP vz vw vw5f R mC)
    (hOk : ∀ stD vw3' mD, stD.Wf → st5.Extends stD →
      (∀ u, vw5f.contains u → vw3'.contains (evalZPolyC (zPolyDeriv P) u)) →
      (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt stD scrPtr vw ⋆
       region (scrPtr + 80#64) 160 ⋆ AcbAt stD (scrPtr + 240#64) vw3' ⋆
       region (scrPtr + 320#64) 80 ⋆ AcbAt stD (scrPtr + 400#64) vw5f ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt stD zPtr vz ⋆
       WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) mD →
      wp Γ Q X (k (1#64, ())) mD)
    (hFail : ∀ mD,
      RefineW5OkInv ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f z0 R 0#64 mD →
      wp Γ Q X (k (0#64, ())) mD) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var ctx, Arg.var w3, Arg.var pPtr, Arg.var w5, Arg.var wpArg, ()) k) mC := by
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 528#64, scrCap - 528, stC, P, allocP, dP, vw5f, _, hwfC,
    by unfold RefineW5Mem at hmCp; rw [hw3p, hw5p]; framecalc using hmCp,
    fun rcD2 stD vw3' mD _ hwfD hExtD => ⟨fun h1 hD3' hmD => ?_, fun h0 hmD => ?_⟩⟩
  · subst h1; rw [hw3p, hw5p] at hmD
    exact hOk stD vw3' mD hwfD (PoolState.Extends.trans hExtC hExtD) hD3'
      (refine_w5ok_deriv_ok_pack hExtD (mD := mD) (by framecalc using hmD))
  · subst h0; rw [hw3p, hw5p] at hmD
    exact hFail mD ⟨stD, hwfD, PoolState.Extends.trans hExtC hExtD, fun h => absurd rfl h,
      refine_w5ok_deriv_fail_pack hExtD (mD := mD) (by framecalc using hmD)⟩

theorem refine_w5ok_con0_wp {rs : List Ty} {Γ : Env}
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctx pool zPtr pPtr scrPtr w3 : BitVec 64} {scrCap : Nat}
    {st5 stD : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3' vw5f : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mD : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwfD : stD.Wf) (hExt5D : st5.Extends stD) (hw3p : w3 = scrPtr + 240#64)
    (hD3' : ∀ u, vw5f.contains u → vw3'.contains (evalZPolyC (zPolyDeriv P) u))
    (h5fCon : vw5f.contains z0) (_hroot : evalZPolyC P z0 = (0, 0))
    (hmDa : (ArbCtxPtrs ctx pool stD (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt stD scrPtr vw ⋆
      region (scrPtr + 80#64) 160 ⋆ AcbAt stD (scrPtr + 240#64) vw3' ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbAt stD (scrPtr + 400#64) vw5f ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt stD zPtr vz ⋆
      WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ R) mD)
    (hCont : ∀ rcZ2, RefineW5OkInv ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f z0 R
      (if rcZ2 = 0#64 then 1#64 else 0#64) mD → wp Γ Q X (k (rcZ2, ())) mD) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
      (Arg.var pool, Arg.var w3, ()) k) mD := by
  obtain ⟨_, _, _, hmDaC⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hmDa : (ArbCtxPtrs ctx pool stD _ _ ⋆ _) mD)
  unfold AcbCtxPtrs at hmDaC
  refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
  refine ⟨stD, vw3', _, hwfD, by rw [hw3p]; framecalc using hmDaC, fun rcZ2 h01Z hNoZ2 => ?_⟩
  have hw3d :=
    q_acbAt_to_slot_sep (by framecalc using hmDa : (AcbAt stD (scrPtr + 240#64) vw3' ⋆ _) mD)
  rcases h01Z with rfl | rfl
  · refine hCont 0#64 ⟨stD, hwfD, hExt5D, fun _ u hu hpu => ?_, by
      unfold RefineW5Mem; framecalc using hw3d⟩
    exact qqbar_unique_root_of_any_deriv_encl (fun x hx => by
      rw [← evalZPolyC_eq_evalZPolyComplex]; exact hD3' x hx)
      (hNoZ2 rfl) u z0 hu h5fCon
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])
  · exact hCont 1#64 ⟨stD, hwfD, hExt5D, fun h => absurd rfl h, by
      unfold RefineW5Mem; framecalc using hw3d⟩

theorem refine_mag_cmp_wp {rs : List Ty} {Γ : Env}
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    {p1 p2 : BitVec 64} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (am ae bm be : BitVec 64)
    (ha0 : loadVal m i64 p1 = some am) (ha1 : loadVal m i64 (p1 + 8#64) = some ae)
    (hb0 : loadVal m i64 p2 = some bm) (hb1 : loadVal m i64 (p2 + 8#64) = some be)
    (hwa : MagWord.Wf am ae) (hwb : MagWord.Wf bm be)
    (hCont : ∀ rc, wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "mag_cmp"
      (Arg.var p1, Arg.var p2, ()) k) m := by
  refine wp_call_spec hMagCmp ?_; dsimp only [vals, Arg.val]
  exact ⟨am, ae, bm, be, ha0, ha1, hb0, hb1, hwa, hwb, hCont _⟩

theorem refine_shrunk_cmp0_wp {rs : List Ty} {Γ : Env}
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    {ctx pool zPtr pPtr scrPtr p5r p0r : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {m15 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hp5 : p5r = scrPtr + 400#64 + 24#64) (hp0 : p0r = scrPtr + 24#64)
    (hm15 : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f R m15)
    (hCont : ∀ rc, wp Γ Q X (k (rc, ())) m15) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "mag_cmp"
      (Arg.var p5r, Arg.var p0r, ()) k) m15 := by
  unfold RefineW5Mem at hm15
  obtain ⟨a1m, a1e, b1m, b1e, _, _, _, _, _, _, _, _, hla10, hla11, hlb10, hlb11, _, _, _, _,
    hwa1, hwb1, _, _⟩ := refine_shrunk_unpack (m15 := m15) hm15
  refine refine_mag_cmp_wp hMagCmp a1m a1e b1m b1e ?_ ?_ ?_ ?_ hwa1 hwb1 hCont
  · rw [hp5]; exact hla10
  · rw [hp5]; exact hla11
  · rw [hp0]; exact hlb10
  · rw [hp0]; exact hlb11

theorem refine_shrunk_cmp1_wp {rs : List Ty} {Γ : Env}
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    {ctx pool zPtr pPtr scrPtr p5i p0i : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {m15 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hp5 : p5i = scrPtr + 400#64 + 40#64 + 24#64) (hp0 : p0i = scrPtr + 40#64 + 24#64)
    (hm15 : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw vw5f R m15)
    (hCont : ∀ rc, wp Γ Q X (k (rc, ())) m15) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "mag_cmp"
      (Arg.var p5i, Arg.var p0i, ()) k) m15 := by
  unfold RefineW5Mem at hm15
  obtain ⟨_, _, _, _, a2m, a2e, b2m, b2e, _, _, _, _, _, _, _, _, hla20, hla21, hlb20, hlb21,
    _, _, hwa2, hwb2⟩ := refine_shrunk_unpack (m15 := m15) hm15
  refine refine_mag_cmp_wp hMagCmp a2m a2e b2m b2e ?_ ?_ ?_ ?_ hwa2 hwb2 hCont
  · rw [hp5]; exact hla20
  · rw [hp5]; exact hla21
  · rw [hp0]; exact hlb20
  · rw [hp0]; exact hlb21

theorem refine_stop_brk {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hwf1 : st1.Wf) (hExtL1 : st.Extends st1)
    (hvwCon : vw.contains z0) (hvwUniq : ∀ u, vw.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hm8c : (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m8) :
    RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 1#64 m8 := by
  have hw3d :=
    q_acbAt_to_slot_sep (by framecalc using hm8c : (AcbAt st1 (scrPtr + 240#64) vw3 ⋆ _) m8)
  have hr448 := refine_collapse_w35 (p := scrPtr) (m := m8) (by framecalc using hw3d)
  exact ⟨st1, vw, Or.inr rfl, hwf1, hExtL1, fun _ => ⟨hvwCon, hvwUniq, by framecalc using hr448⟩,
    fun h => by cases h⟩

theorem refine_midpt_step_wp {rs : List Ty} {Γ : Env}
    (hMidPt : Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec)
    {ctx pool zPtr pPtr scrPtr w1 w : BitVec 64} {scrCap : Nat}
    {st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw3 : AcbVal} {R : Mem 64 → Prop} {m8 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf1 : st1.Wf) (hw1p : w1 = scrPtr + 80#64) (hwEq : w = scrPtr) (isReal : BitVec 64)
    (hm8c : (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st1 scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbAt st1 (scrPtr + 240#64) vw3 ⋆
      region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m8)
    (hCont : ∀ vw1 m9, (∀ br bi : RatBall, vw = (.ball br, .ball bi) →
        vw1 = (.ball (RatBall.point br.mid),
          if isReal = 0#64 then .ball (RatBall.point bi.mid) else .ball (RatBall.point 0))) →
      (ArbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆
       AcbAt st1 scrPtr vw ⋆ AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbAt st1 (scrPtr + 240#64) vw3 ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆
       region (scrPtr + 480#64) 48 ⋆ AcbAt st1 zPtr vz ⋆
       WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m9 → wp Γ Q X k m9) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "qqbar_set_mid_point"
      (Arg.var w1, Arg.var w, Arg.var isReal, ()) (fun _ => k)) m8 := by
  have hm8w := refine_split_w124 (p := scrPtr) (m := m8)
    (by framecalc using hm8c : (region (scrPtr + 80#64) 160 ⋆ region (scrPtr + 320#64) 80 ⋆ _) m8)
  refine wp_call_spec hMidPt ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, vw, _, hwf1, by rw [hw1p, hwEq]; framecalc using hm8w, fun vw1 m9 hMid hm9 => ?_⟩
  rw [hw1p, hwEq] at hm9; exact hCont vw1 m9 hMid (by framecalc using hm9)

theorem refine_w5_set_loop_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctx pool zPtr pPtr scrPtr w w5 : BitVec 64} {scrCap : Nat}
    {st stW : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mW : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    {it : BitVec 64} (hwfW : stW.Wf) (hExtLW : st.Extends stW) (hitLe : it.toNat ≤ 40)
    (hw5p : w5 = scrPtr + 400#64) (hwEq : w = scrPtr)
    (h5fFin : vw5f.isFinite = true) (h5fCon : vw5f.contains z0)
    (h5fUniq : ∀ u, vw5f.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hmW : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap stW P allocP dP vz vw vw5f R mW)
    (hCont : ∀ m16,
      RefineLoopInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R it 1#64 m16 →
      wp Γ Q X k m16) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var w, Arg.var w5, ()) (fun _ => k)) mW := by
  unfold RefineW5Mem at hmW
  have hw0d := q_acbAt_to_slot_sep (by framecalc using hmW : (AcbAt stW scrPtr vw ⋆ _) mW)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨stW, vw5f, _, hwfW, by rw [hw5p, hwEq]; framecalc using hw0d, fun m16 hm16 => ?_⟩
  rw [hw5p, hwEq] at hm16
  have hw5d :=
    q_acbAt_to_slot_sep (by framecalc using hm16 : (AcbAt stW (scrPtr + 400#64) vw5f ⋆ _) m16)
  have hr448 := refine_collapse_w35 (p := scrPtr) (m := m16) (by framecalc using hw5d)
  exact hCont m16 ⟨stW, vw5f, hwfW, hExtLW, rfl, hitLe, h5fFin, h5fCon, h5fUniq, by
    framecalc using hr448⟩

theorem refine_brk_set_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctx pool zPtr pPtr scrPtr w : BitVec 64} {scrCap : Nat}
    {st stB : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwB : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mB : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwfB : stB.Wf) (hExtB : st.Extends stB) (h528Le : 528 ≤ scrCap) (hwEq : w = scrPtr)
    (hcB : vwB.contains z0) (huB : ∀ u, vwB.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hmB : (ArbCtxPtrs ctx pool stB (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt stB scrPtr vwB ⋆ region (scrPtr + 80#64) 448 ⋆ AcbAt stB zPtr vz ⋆
      WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB)
    (hCont : ∀ mF, RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 1#64 mF →
      wp Γ Q X k mF) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var zPtr, Arg.var w, ()) (fun _ => k)) mB := by
  have hzDrop := q_acbAt_to_slot_sep (by framecalc using hmB : (AcbAt stB zPtr vz ⋆ _) mB)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨stB, vwB, _, hwfB, by rw [hwEq]; framecalc using hzDrop, fun mF hmF => ?_⟩
  rw [hwEq] at hmF
  exact hCont mF (refine_brk1_to_join hwfB hExtB h528Le hcB huB (mF := mF) (by framecalc using hmF))

theorem refine_lin_bineg_wp {rs : List Ty} {Γ : Env}
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool zPtr pPtr scrPtr ch0 : BitVec 64} {scrCap : Nat}
    {st : PoolState} {c0 c1 : Int} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf : st.Wf) (h16Le : 16 ≤ scrCap) (hDen0 : BigInt.Denotes st ch0 c0)
    (hrSlot : (ArbCtxPtrs ctx pool st (scrPtr + 16#64) (scrCap - 16) ⋆ BigRat.Slot scrPtr ⋆
      AcbAt st zPtr vz ⋆ WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R) m1)
    (hOk : ∀ numH st1 m2, st1.Wf → st.Extends st1 → BigInt.Denotes st1 numH (-c0) →
      (ArbCtxPtrs ctx pool st1 (scrPtr + 16#64) (scrCap - 16) ⋆ BigRat.Slot scrPtr ⋆
       AcbAt st1 zPtr vz ⋆ WithDom (FmpzPolyAtCap st1 pPtr [c0, c1] allocP) dP ⋆ R) m2 →
      wp Γ Q X (k (numH, ())) m2)
    (hOom : ∀ m2,
      RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st [c0, c1] allocP dP vz z0 R 0#64 m2 →
      wp Γ Q X (k (0#64, ())) m2) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
      (Arg.var pool, Arg.var ch0, ()) k) m1 := by
  obtain ⟨_, _, _, hm1a⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hrSlot : (ArbCtxPtrs ctx pool st _ _ ⋆ _) m1)
  unfold AcbCtxPtrs at hm1a
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, c0, _, hwf, hDen0, by framecalc using hm1a, fun numH st1 m2 hwf1 hExt1 hNum hm2 => ?_⟩
  have hm2c := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
    (by unfold AcbCtxPtrs; framecalc using hm2)
  rcases hNum with rfl | hDenNeg
  · exact hOom m2 (refine_lin_fail_slot hsub1 hwf1 hExt1 hExt1 h16Le (m3 :=
      m2) (by framecalc using hm2c))
  · exact hOk numH st1 m2 hwf1 hExt1 hDenNeg (by
      have hp := q_poly_monoR hExt1 (by framecalc using hm2c :
        (WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ _) m2)
      have hz := sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
        (by framecalc using hp : (AcbAt st zPtr vz ⋆ _) m2)
      framecalc using hz)

theorem refine_w4f_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw4 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hm : (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st4 scrPtr vw ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
      AcbAt st4 (scrPtr + 320#64) (if isReal ≠ 0#64 then (vw4.1,
        .ball (RatBall.point 0)) else vw4) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt st4 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m) :
    RefineW4Mem ctx pool zPtr pPtr scrPtr scrCap st4 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4) R m := by
  unfold RefineW4Mem; framecalc using hm

theorem refine_w5f_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hm : (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st5 scrPtr vw ⋆
      region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
      AcbAt st5 (scrPtr + 400#64) (if isReal ≠ 0#64 then (vw5.1,
        .ball (RatBall.point 0)) else vw5) ⋆
      region (scrPtr + 480#64) 48 ⋆ AcbAt st5 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m) :
    RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw5.1, .ball (RatBall.point 0)) else vw5) R m := by
  unfold RefineW5Mem; framecalc using hm

theorem refine_curp_back_pack {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mU : Mem 64}
    {it : BitVec 64} (hit : it.toNat < 40)
    (hInvU : RefineLoopInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R it 1#64 mU) :
    40 - (it + 1#64).toNat < 40 - it.toNat ∧
    RefineLoopInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R (it + 1#64) 1#64 mU := by
  obtain ⟨_, _, hwfU, hExtU, _, _, hfU, hcU, huU, hmU⟩ := hInvU
  have hle : (it + 1#64).toNat ≤ 40 := by rw [q_bv64_add1_toNat (by omega)]; omega
  exact ⟨by rw [q_bv64_add1_toNat (by omega)]; omega, _, _, hwfU, hExtU, rfl, hle, hfU, hcU, huU,
    hmU⟩

theorem refine_al_consts :
    (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 = 16 ∧
    (((if (6 * 80 : BitVec 64).toNat = 0 then 8 else (6 * 80 : BitVec 64).toNat) + 7) / 8) * 8 =
      480 ∧
    (((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
      48 :=
  ⟨by decide, by decide, by decide⟩

theorem refine_fail_alloc0 {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf : st.Wf)
    (hm1 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ BiPool.At pool st ⋆
      AcbAt st zPtr vz ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m1) :
    RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R 0#64 m1 := by
  refine refine_fail_region hcap58 hscrPos hscrFit hwf 0 m1 (Nat.zero_le _) ?_
  unfold AcbCtxPtrs
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
  framecalc using hm1

theorem refine_init_bits_wp {rs : List Ty} {Γ : Env}
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    {pool pPtr : BitVec 64} {st : PoolState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hm3 : (BiPool.At pool st ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m3)
    (hCont : ∀ b : BitVec 64, loadVal m3 i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) →
      wp Γ Q X (k (b, ())) m3) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_max_bits"
      (Arg.var pool, Arg.var pPtr, ()) k) m3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hL, _, _⟩ := fmpzPolyAtCap_reads (m := m3)
    (by have h1 :=
      withDom_elim (by framecalc using hm3 : (WithDom _ dP ⋆ _) m3); framecalc using h1)
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  exact ⟨st, P, allocP, dP, _, hwf, by framecalc using hm3, fun b => hCont b hL⟩

theorem refine_fallback_re0 {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw5 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m7 : Mem 64}
    {it : BitVec 64} (hwf2 : st2.Wf) (hExtL2 : st.Extends st2) (hitLe : it.toNat ≤ 40)
    (hreZ0 : z0.2 = 0) (hf5 : vw5.isFinite = true) (hc5 : vw5.contains z0)
    (hu5 : ∀ u, vw5.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hw0p : (ArbCtxPtrs ctx pool st2 (scrPtr + 528#64) (scrCap - 528) ⋆
      AcbAt st2 scrPtr (vw5.1, .ball (RatBall.point 0)) ⋆ region (scrPtr + 80#64) 448 ⋆
      AcbAt st2 zPtr vz ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m7) :
    RefineLoopInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R it 1#64 m7 := by
  obtain ⟨hf5', hc5', hu5'⟩ := acbVal_zero_imag_iso hreZ0 hf5 hc5 hu5
  exact ⟨st2, (vw5.1, .ball (RatBall.point 0)), hwf2, hExtL2, rfl, hitLe, hf5', hc5', hu5',
    by framecalc using hw0p⟩

theorem refine_shrunk_offs1 {scrPtr w : BitVec 64} (hwEq : w = scrPtr) :
    w + (5 : BitVec 64) * 80 + 64 = scrPtr + 400#64 + 40#64 + 24#64 ∧
    w + (0 : BitVec 64) * 80 + 64 = scrPtr + 40#64 + 24#64 := by
  rw [hwEq]; constructor <;> (simp only [BitVec.add_assoc]; exact congrArg (scrPtr + ·) (by decide))

theorem refine_stop_offs {scrPtr mw : BitVec 64} (hmwEq : mw = scrPtr + 480#64) :
    scrPtr + 480#64 + BitVec.signExtend 64 (1 : BitVec 32) * 16 = scrPtr + 496#64 ∧
    scrPtr + 480#64 + BitVec.signExtend 64 (2 : BitVec 32) * 16 = scrPtr + 512#64 ∧
    scrPtr + 480#64 + (2 : BitVec 64) * 16 = scrPtr + 512#64 := by
  rw [← hmwEq]; refine ⟨?_, ?_, ?_⟩
  · rw [hmwEq, BitVec.add_assoc, show 480#64 + BitVec.signExtend 64 (1 : BitVec 32) * 16 = 496#64 by
      decide]
  · rw [hmwEq, BitVec.add_assoc, show 480#64 + BitVec.signExtend 64 (2 : BitVec 32) * 16 = 512#64 by
      decide]
  · rw [hmwEq, BitVec.add_assoc, show 480#64 + (2 : BitVec 64) * 16 = 512#64 by decide]

theorem refine_lin_prep {P : FmpzPoly} {z0 : CComplex} (hPlt : P.length < 2 ^ 64)
    (hlin : BitVec.ofNat 64 P.length = 2#64) (hPnorm : zPolyIsNormal P)
    (hroot : evalZPolyC P z0 = (0, 0)) :
    ∃ (c0 c1 : Int), P = [c0, c1] ∧ c1 ≠ 0 ∧ z0 = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0) := by
  have hlen2 : P.length = 2 := by
    have := congrArg BitVec.toNat hlin
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPlt] at this
  rcases P with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlen2
  have hc1Nz : c1 ≠ 0 := by
    have := zPolyIsNormal_last_ne_zero hPnorm (by simp); simpa using this
  have hz0Eq : z0 = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex] at hroot
    exact (evalZPolyComplex_linear_iff hc1Nz z0).mp hroot
  exact ⟨c0, c1, rfl, hc1Nz, hz0Eq⟩

theorem refine_real_zero_cond {vz : AcbVal} {z0 : CComplex} (hcon : vz.contains z0) :
    (if vz.isReal then (1#64 : BitVec 64) else 0#64) ≠ 0#64 → z0.2 = 0 := fun hne => by
  have hR : vz.isReal = true := by cases h : vz.isReal <;> simp_all
  exact acbVal_imag_zero_of_isReal hR hcon

theorem refine_w5_drop_w3 {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stW : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5f : AcbVal} {R : Mem 64 → Prop} {mW : Mem 64}
    (hmW : RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap stW P allocP dP vz vw vw5f R mW) :
    (ArbCtxPtrs ctx pool stW (scrPtr + 528#64) (scrCap - 528) ⋆
     AcbAt stW scrPtr vw ⋆ region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆
     region (scrPtr + 320#64) 80 ⋆ AcbSlot (scrPtr + 400#64) ⋆
     region (scrPtr + 480#64) 48 ⋆ AcbAt stW zPtr vz ⋆
     WithDom (FmpzPolyAtCap stW pPtr P allocP) dP ⋆ R) mW := by
  unfold RefineW5Mem at hmW
  have hw5d := q_acbAt_to_slot_sep
    (by framecalc using hmW : (AcbAt stW (scrPtr + 400#64) vw5f ⋆ _) mW)
  framecalc using hw5d

theorem refine_lin_read0 {pPtr : BitVec 64} {st : PoolState} {c0 c1 : Int} {allocP : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R) m) :
    ∃ (cPtr ch0 : BitVec 64),
      loadVal m i64 pPtr = some cPtr ∧
      loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * 0)) = some ch0 ∧
      BigInt.Denotes st ch0 c0 := by
  obtain ⟨cPtr, hs, _, _, hhsL, _, _, hden, hldC, _, _, hldE⟩ := fmpzPolyAtCap_reads (m := m)
    (by have h1 := withDom_elim (by framecalc using hm : (WithDom _ dP ⋆ _) m); framecalc using h1)
  simp only [List.length_cons, List.length_nil] at hhsL
  exact ⟨cPtr, hs[0]'(by omega), hldC, hldE 0 (by omega),
    by simpa using BigIntListDenotes.getElem hden 0 (by omega) (by simp)⟩

theorem refine_lin_read1 {pPtr : BitVec 64} {st : PoolState} {c0 c1 : Int} {allocP : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R) m) :
    ∃ (cPtr ch1 : BitVec 64),
      loadVal m i64 pPtr = some cPtr ∧
      loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * 1)) = some ch1 ∧
      BigInt.Denotes st ch1 c1 := by
  obtain ⟨cPtr, hs, _, _, hhsL, _, _, hden, hldC, _, _, hldE⟩ := fmpzPolyAtCap_reads (m := m)
    (by have h1 := withDom_elim (by framecalc using hm : (WithDom _ dP ⋆ _) m); framecalc using h1)
  simp only [List.length_cons, List.length_nil] at hhsL
  exact ⟨cPtr, hs[1]'(by omega), hldC, hldE 1 (by omega),
    by simpa using BigIntListDenotes.getElem hden 1 (by omega) (by simp)⟩

theorem refine_w4f_pack_nz {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw4 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hreNz : isReal ≠ 0#64)
    (hm : (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st4 scrPtr vw ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
      AcbAt st4 (scrPtr + 320#64) (vw4.1, .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt st4 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m) :
    RefineW4Mem ctx pool zPtr pPtr scrPtr scrCap st4 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4) R m := by
  unfold RefineW4Mem; simp only [hreNz, ne_eq, not_false_eq_true, ↓reduceIte]; framecalc using hm

theorem refine_w4f_pack_z {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw4 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hreZ : isReal = 0#64)
    (hm : (ArbCtxPtrs ctx pool st4 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st4 scrPtr vw ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
      AcbAt st4 (scrPtr + 320#64) vw4 ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st4 zPtr vz ⋆ WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m) :
    RefineW4Mem ctx pool zPtr pPtr scrPtr scrCap st4 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4) R m := by
  unfold RefineW4Mem; simp only [ite_eq_right (fun h => absurd hreZ h)]; framecalc using hm

theorem refine_w5f_pack_nz {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hreNz : isReal ≠ 0#64)
    (hm : (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st5 scrPtr vw ⋆
      region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
      AcbAt st5 (scrPtr + 400#64) (vw5.1, .ball (RatBall.point 0)) ⋆ region (scrPtr + 480#64) 48 ⋆
      AcbAt st5 zPtr vz ⋆ WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m) :
    RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw5.1, .ball (RatBall.point 0)) else vw5) R m := by
  unfold RefineW5Mem; simp only [hreNz, ne_eq, not_false_eq_true, ↓reduceIte]; framecalc using hm

theorem refine_w5f_pack_z {ctx pool zPtr pPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vw vw5 : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {isReal : BitVec 64}
    (hreZ : isReal = 0#64)
    (hm : (ArbCtxPtrs ctx pool st5 (scrPtr + 528#64) (scrCap - 528) ⋆ AcbAt st5 scrPtr vw ⋆
      region (scrPtr + 80#64) 160 ⋆ AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 80 ⋆
      AcbAt st5 (scrPtr + 400#64) vw5 ⋆ region (scrPtr + 480#64) 48 ⋆ AcbAt st5 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP ⋆ R) m) :
    RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP vz vw
      (if isReal ≠ 0#64 then (vw5.1, .ball (RatBall.point 0)) else vw5) R m := by
  unfold RefineW5Mem; simp only [ite_eq_right (fun h => absurd hreZ h)]; framecalc using hm

end

end LeanQbe.T.Examples.Flint.Proofs
