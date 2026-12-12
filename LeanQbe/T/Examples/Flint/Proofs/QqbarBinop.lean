/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
public import LeanQbe.T.Examples.Flint.Proofs.QqbarUnary
public import LeanQbe.T.Examples.Flint.Proofs.QqbarPowRat
public import LeanQbe.T.Examples.Flint.Proofs.QqbarOps
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 6 Power, Composed, & Derived Binary Ops

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `60`, `63`, `64`, and `67` of `Flint/Src/Qqbar.lean`:
* `qqbar_pow_ui`, `qqbar_composed_op`, `qqbar_binop`, `qqbar_derived_binop`.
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
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Shared Pure Math & Single-Call Step Helpers -/

theorem q_rat_cAdd (qx qy : Rat) :
    CComplex.cAdd (CReal.ofRat qx, 0) (CReal.ofRat qy, 0) = (CReal.ofRat (qx + qy), 0) := by
  unfold CComplex.cAdd; rw [CReal.ofRat_add]; exact Prod.ext rfl (by grind)

theorem q_rat_cMul (qx qy : Rat) :
    CComplex.cMul (CReal.ofRat qx, 0) (CReal.ofRat qy, 0) = (CReal.ofRat (qx * qy), 0) := by
  unfold CComplex.cMul; rw [CReal.ofRat_mul]; exact Prod.ext (by grind) (by grind)

theorem q_cAdd_comm (u v : CComplex) : CComplex.cAdd u v = CComplex.cAdd v u := by
  unfold CComplex.cAdd; exact Prod.ext (by grind) (by grind)

theorem q_cMul_comm (u v : CComplex) : CComplex.cMul u v = CComplex.cMul v u := by
  unfold CComplex.cMul; exact Prod.ext (by grind) (by grind)

theorem q_cAdd_neg_eq_cSub (u v : CComplex) :
    CComplex.cAdd u (-v.1, -v.2) = CComplex.cSub u v := by
  unfold CComplex.cAdd CComplex.cSub; exact Prod.ext (by grind) (by grind)

theorem q_cMul_conj_eq_abs2 (u : CComplex) :
    CComplex.cMul u (u.1, -u.2) = (u.1 * u.1 + u.2 * u.2, 0) := by
  unfold CComplex.cMul; exact Prod.ext (by grind) (by grind)

theorem q_rad_deriv_isolates_rz {Rad Rz : FmpzPoly} {z0 : CComplex} {vBox vD : AcbVal}
    (hRadIff : ∀ w : CComplex, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0))
    (hCon : vBox.contains z0) (hRzRoot : evalZPolyC Rz z0 = (0, 0))
    (hDeriv : ∀ u : CComplex, vBox.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u))
    (hDNe0 : ¬ vD.contains (0, 0)) :
    ∀ w : CComplex, vBox.contains w → evalZPolyC Rz w = (0, 0) → w = z0 := fun w hw hwr =>
  qqbar_unique_root_of_any_deriv_encl
    (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hDeriv u hu) hDNe0 w z0 hw hCon
    (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact (hRadIff w).mpr hwr)
    (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact (hRadIff z0).mpr hRzRoot)

theorem q_scaled_box_isolates_unscaled {scale : Int} {Rz Uf Uf' : FmpzPoly} {zr : CComplex}
    {vUnsc vSc : AcbVal} (hScNe : scale ≠ 0)
    (hMulBox : ∀ u : CComplex, vUnsc.contains u →
      vSc.contains (u.1 * CReal.ofRat (scale : Rat), u.2 * CReal.ofRat (scale : Rat)))
    (hIsoRz : ∀ w : CComplex, vSc.contains w → evalZPolyC Rz w = (0, 0) →
      w = CComplex.cMul (CReal.ofRat (scale : Rat), 0) zr)
    (hUfRoot : evalZPolyC Uf (CComplex.cMul (CReal.ofRat (scale : Rat), 0) zr) = (0, 0))
    (hUfSub : ∀ w : CComplex, evalZPolyC Uf w = (0, 0) → evalZPolyC Rz w = (0, 0))
    (hUnscIff : ∀ w : CComplex, evalZPolyC Uf' w = (0, 0) ↔
      evalZPolyC Uf (CComplex.cMul (CReal.ofRat (scale : Rat), 0) w) = (0, 0)) :
    evalZPolyC Uf' zr = (0, 0) ∧
    (∀ w : CComplex, vUnsc.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) := by
  refine ⟨(hUnscIff zr).mpr hUfRoot, fun w hw hwr => ?_⟩
  have hswCon : vSc.contains (CComplex.cMul (CReal.ofRat (scale : Rat), 0) w) := by
    rw [← q_cComplex_mul_scale (scale : Rat) w]; exact hMulBox w hw
  have hswRz : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scale : Rat), 0) w) = (0, 0) :=
    hUfSub _ ((hUnscIff w).mp hwr)
  exact q_cComplex_mul_scale_cancel hScNe (hIsoRz _ hswCon hswRz)

theorem q_composed_pow_root {Px Mp Rz : FmpzPoly} {zx : CComplex} {sc : Int} {e : Nat}
    (hPxRoot : evalZPolyC Px zx = (0, 0)) (hMpNorm : zPolyIsNormal Mp)
    (hMpLen : 2 ≤ Mp.length) (hMpLead : zPolyLead Mp = 1)
    (hMpIff : ∀ z : CComplex,
      evalZPolyC Mp (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0) ↔
        evalZPolyC Px z = (0, 0))
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (qMatPowSpec (companionMatSpec (Mp.map fun c : Int => (c : Rat))) e)) :
    evalZPolyC Rz (CComplex.cMul (CReal.ofRat (polyIntPow sc e : Rat), 0)
      (cComplexPow zx e)) = (0, 0) := by
  have hα : evalZPolyComplex Mp (CComplex.cMul (CReal.ofRat (sc : Rat), 0) zx) = (0, 0) := by
    rw [← evalZPolyC_eq_evalZPolyComplex]; exact (hMpIff zx).mpr hPxRoot
  have h0 := composed_pow_spec_root hMpNorm hMpLen hMpLead hα hRz
  rw [evalZPolyC_eq_evalZPolyComplex]
  change evalZPolyComplex Rz (CComplex.cMul (CReal.ofRat ((polyIntPow sc e : Int) : Rat), 0)
    (cComplexPow zx e)) = (0, 0)
  rw [← q_cComplexPow_scale_mul sc zx e]; exact h0

theorem q_composed_op_root {PA PB Rz : FmpzPoly} {zx zy : CComplex} {sx sy scRes : Int}
    {isMul : BitVec 64}
    (hANorm : zPolyIsNormal PA) (hALen : 2 ≤ PA.length) (hALead : zPolyLead PA = 1)
    (hBNorm : zPolyIsNormal PB) (hBLen : 2 ≤ PB.length) (hBLead : zPolyLead PB = 1)
    (hARoot : evalZPolyC PA (CComplex.cMul (CReal.ofRat (sx : Rat), 0) zx) = (0, 0))
    (hBRoot : evalZPolyC PB (CComplex.cMul (CReal.ofRat (sy : Rat), 0) zy) = (0, 0))
    (hScRel : if isMul = 0#64 then sx = scRes ∧ sy = scRes else scRes = sx * sy)
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (if isMul = 0#64
        then kroneckerSumSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat)))
        else kroneckerProdSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat))))) :
    evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scRes : Rat), 0)
      (if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy)) = (0, 0) := by
  have hAr : evalZPolyComplex PA (CComplex.cMul (CReal.ofRat (sx : Rat), 0) zx) = (0, 0) := by
    rw [← evalZPolyC_eq_evalZPolyComplex]; exact hARoot
  have hBr : evalZPolyComplex PB (CComplex.cMul (CReal.ofRat (sy : Rat), 0) zy) = (0, 0) := by
    rw [← evalZPolyC_eq_evalZPolyComplex]; exact hBRoot
  rw [evalZPolyC_eq_evalZPolyComplex]
  by_cases hm : isMul = 0#64
  · simp only [hm, ↓reduceIte] at hScRel hRz ⊢
    obtain ⟨hsx, hsy⟩ := hScRel; subst sx sy
    have h0 := composed_op_spec_root (isMul := false) hANorm hALen hALead hBNorm hBLen hBLead
      hAr hBr (by simpa using hRz)
    have heq : CComplex.cMul (CReal.ofRat (scRes : Rat), 0) (CComplex.cAdd zx zy) =
        CComplex.cAdd (CComplex.cMul (CReal.ofRat (scRes : Rat), 0) zx)
          (CComplex.cMul (CReal.ofRat (scRes : Rat), 0) zy) := by
      unfold CComplex.cMul CComplex.cAdd; exact Prod.ext (by grind) (by grind)
    rw [heq]; exact h0
  · simp only [hm, ↓reduceIte] at hScRel hRz ⊢
    subst hScRel
    have h0 := composed_op_spec_root (isMul := true) hANorm hALen hALead hBNorm hBLen hBLead
      hAr hBr (by simpa using hRz)
    have heq : CComplex.cMul (CReal.ofRat ((sx * sy : Int) : Rat), 0) (CComplex.cMul zx zy) =
        CComplex.cMul (CComplex.cMul (CReal.ofRat (sx : Rat), 0) zx)
          (CComplex.cMul (CReal.ofRat (sy : Rat), 0) zy) := by
      rw [Rat.intCast_mul, CReal.ofRat_mul]; unfold CComplex.cMul
      exact Prod.ext (by grind) (by grind)
    rw [heq]; exact h0

theorem q_polyIntPow_dvd_of_dvd {a b : Int} (h : a ∣ b) (k : Nat) :
    polyIntPow a k ∣ polyIntPow b k := by
  induction k with
  | zero => exact ⟨1, by unfold polyIntPow; omega⟩
  | succ m ih =>
    obtain ⟨t1, ht1⟩ := h; obtain ⟨t2, ht2⟩ := ih
    exact ⟨t1 * t2, by simp only [polyIntPow]; rw [ht2, ht1]; grind⟩

private theorem q_natCast_dvd_of_dvd_natAbs {n : Nat} {a : Int} (h : n ∣ a.natAbs) :
    (n : Int) ∣ a := by
  obtain ⟨k, hk⟩ := h
  have hk' : (a.natAbs : Int) = (n : Int) * (k : Int) := by rw [hk, Int.natCast_mul]
  rcases Int.natAbs_eq a with hpos | hneg
  · exact ⟨(k : Int), by rw [← hk']; exact hpos⟩
  · exact ⟨-(k : Int), by rw [Int.mul_neg, ← hk']; omega⟩

theorem q_lcm_scale_div {cx cy : Int} (hcx : cx ≠ 0) (hcy : cy ≠ 0) :
    let g : Int := (Nat.gcd cx.natAbs cy.natAbs : Int)
    let sc : Int := cx.ediv g * cy
    g ≠ 0 ∧ sc ≠ 0 ∧ cx ∣ sc ∧ cy ∣ sc := by
  dsimp only
  have hgnat : 0 < Nat.gcd cx.natAbs cy.natAbs :=
    Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hcx)
  have hgNe : (Nat.gcd cx.natAbs cy.natAbs : Int) ≠ 0 := by omega
  have hgx : (Nat.gcd cx.natAbs cy.natAbs : Int) ∣ cx :=
    q_natCast_dvd_of_dvd_natAbs (Nat.gcd_dvd_left cx.natAbs cy.natAbs)
  have hgy : (Nat.gcd cx.natAbs cy.natAbs : Int) ∣ cy :=
    q_natCast_dvd_of_dvd_natAbs (Nat.gcd_dvd_right cx.natAbs cy.natAbs)
  have hqxg : cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int) * (Nat.gcd cx.natAbs cy.natAbs : Int) =
      cx := Int.ediv_mul_cancel hgx
  have hqxNe : cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int) ≠ 0 := fun h0 => by
    rw [h0, Int.zero_mul] at hqxg; exact hcx hqxg.symm
  have hscNe : cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int) * cy ≠ 0 := Int.mul_ne_zero hqxNe hcy
  obtain ⟨ty, hty⟩ := hgy
  have hcxDvd : cx ∣ cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int) * cy :=
    ⟨ty, by rw [hty, ← hqxg]; grind⟩
  have hcyDvd : cy ∣ cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int) * cy :=
    ⟨cx.ediv (Nat.gcd cx.natAbs cy.natAbs : Int), by grind⟩
  exact ⟨hgNe, hscNe, hcxDvd, hcyDvd⟩

theorem q_dvd_scale_lift {lc c a b : Int} {k : Nat} (h1 : lc ∣ c * polyIntPow a k) (h2 : a ∣ b) :
    lc ∣ c * polyIntPow b k := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := q_polyIntPow_dvd_of_dvd h2 k
  exact ⟨t1 * t2, by rw [ht2]; grind⟩

theorem q_binDom_load_lens {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 Px.length) ∧
    loadVal m i64 (yPtr + 8#64) = some (BitVec.ofNat 64 Py.length) ∧
    2 ≤ Px.length ∧ Px.length < 2 ^ 58 ∧ 2 ≤ Py.length ∧ Py.length < 2 ^ 58 := by
  obtain ⟨Rx, hx⟩ := q_binDom_x_iso hm
  obtain ⟨Ry, hy⟩ := q_binDom_y_iso hm
  obtain ⟨encX, hneX, hevX, _, _, hspX⟩ := qqbarIsoAt_unpack hx
  obtain ⟨encY, hneY, hevY, _, _, hspY⟩ := qqbarIsoAt_unpack hy
  obtain ⟨m1X, m2X, huX0, hdX0, h1X, h2X⟩ := sep_iff.mp (by framecalc using hspX :
    (FmpzPolyAt st xPtr Px ⋆ (AcbAt st (xPtr + 24#64) encX ⋆ Rx)) m)
  obtain ⟨alX, h1X'⟩ := fmpzPolyAt_to_atCap h1X
  have hX : (FmpzPolyAtCap st xPtr Px alX ⋆ (AcbAt st (xPtr + 24#64) encX ⋆ Rx)) m :=
    sep_iff.mpr ⟨m1X, m2X, huX0, hdX0, h1X', h2X⟩
  obtain ⟨m1Y, m2Y, huY0, hdY0, h1Y, h2Y⟩ := sep_iff.mp (by framecalc using hspY :
    (FmpzPolyAt st yPtr Py ⋆ (AcbAt st (yPtr + 24#64) encY ⋆ Ry)) m)
  obtain ⟨alY, h1Y'⟩ := fmpzPolyAt_to_atCap h1Y
  have hY : (FmpzPolyAtCap st yPtr Py alY ⋆ (AcbAt st (yPtr + 24#64) encY ⋆ Ry)) m :=
    sep_iff.mpr ⟨m1Y, m2Y, huY0, hdY0, h1Y', h2Y⟩
  obtain ⟨_, _, _, hnormX, _, _, hltX, _, huX⟩ := fmpzPolyAtCap_unpack hX
  obtain ⟨_, _, _, hnormY, _, _, hltY, _, huY⟩ := fmpzPolyAtCap_unpack hY
  exact ⟨loadVal_cell64 (by framecalc using huX), loadVal_cell64 (by framecalc using huY),
    q_qqbarIsoAt_len_ge2 hnormX hneX hevX, by omega,
    q_qqbarIsoAt_len_ge2 hnormY hneY hevY, by omega⟩

theorem q_region48_to_3rats {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆ R) m := by
  have h1 : (region p 16 ⋆ region (p + 16#64) 32 ⋆ R) m := by
    rw [show (48 : Nat) = 16 + 32 by decide, region_split (by decide)] at hm; framecalc using hm
  have h2 : (region (p + 16#64) 16 ⋆ region ((p + 16#64) + 16#64) 16 ⋆
      region p 16 ⋆ R) m := by
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)] at h1; framecalc using h1
  rw [show (p + 16#64) + 16#64 = p + 32#64 by bv_omega] at h2
  have s0 := sep_mono (P' := BigRat.Slot p) (fun _ h => q_region16_to_bigRatSlot h)
    (by framecalc using h2 : (region p 16 ⋆ _) m)
  have s1 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => q_region16_to_bigRatSlot h)
    (by framecalc using s0 : (region (p + 16#64) 16 ⋆ _) m)
  have s2 := sep_mono (P' := BigRat.Slot (p + 32#64)) (fun _ h => q_region16_to_bigRatSlot h)
    (by framecalc using s1 : (region (p + 32#64) 16 ⋆ _) m)
  framecalc using s2

theorem q_binDomPre_mono {st st' : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY m) :
    QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY m := by
  unfold QqbarBinDomPre at h ⊢
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, q_qqbarIsoAt_withDom_mono hExt h.2.2⟩
    · simp only [h2, ↓reduceIte] at h ⊢
      have h' := sep_mono (P' := WithDom (QqbarIsoAt st' resPtr Px zx) dRes)
        (fun _ hx => q_qqbarIsoAt_withDom_mono hExt hx) h
      have h'' := sep_mono (P' := WithDom (QqbarIsoAt st' yPtr Py zy) dY)
        (fun _ hy => q_qqbarIsoAt_withDom_mono hExt hy)
        (by framecalc using h' : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)
      framecalc using h''
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at h ⊢
      have h' := sep_mono (P' := WithDom (QqbarIsoAt st' resPtr Py zy) dRes)
        (fun _ hy => q_qqbarIsoAt_withDom_mono hExt hy) h
      have h'' := sep_mono (P' := WithDom (QqbarIsoAt st' xPtr Px zx) dX)
        (fun _ hx => q_qqbarIsoAt_withDom_mono hExt hx)
        (by framecalc using h' : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
      framecalc using h''
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at h ⊢
        obtain ⟨hP, hz, hm0⟩ := h; refine ⟨hP, hz, ?_⟩
        have h' := sep_mono (P' := WithDom (QqbarIsoAt st' xPtr Px zx) dX)
          (fun _ hx => q_qqbarIsoAt_withDom_mono hExt hx)
          (by framecalc using hm0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
        framecalc using h'
      · simp only [h3, ↓reduceIte] at h ⊢
        have h' := sep_mono (P' := WithDom (QqbarIsoAt st' xPtr Px zx) dX)
          (fun _ hx => q_qqbarIsoAt_withDom_mono hExt hx)
          (by framecalc using h : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
        have h'' := sep_mono (P' := WithDom (QqbarIsoAt st' yPtr Py zy) dY)
          (fun _ hy => q_qqbarIsoAt_withDom_mono hExt hy)
          (by framecalc using h' : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)
        framecalc using h''

theorem q_3rats_to_region48 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆ R) m) :
    (region p 48 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using hm : (BigRat.Slot p ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 16#64) 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using r0 : (BigRat.Slot (p + 16#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 32#64) 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using r1 : (BigRat.Slot (p + 32#64) ⋆ _) m)
  have h12 : ((region (p + 16#64) 16 ⋆ region ((p + 16#64) + 16#64) 16) ⋆ region p 16 ⋆ R) m := by
    rw [show (p + 16#64) + 16#64 = p + 32#64 by bv_omega]; framecalc using r2
  rw [← region_split (n1 := 16) (n2 := 16) (by decide)] at h12
  have h012 : ((region p 16 ⋆ region (p + 16#64) 32) ⋆ R) m := by framecalc using h12
  rw [← region_split (n1 := 16) (n2 := 32) (by decide)] at h012; framecalc using h012

/-! ## 64. `qqbar_binop_wp` -/

private def BinopScrPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul :
    BitVec 64) (c0 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okE : BitVec 64) (mE : Mem 64) : Prop :=
  let zr := if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy
  ∃ (stE : PoolState) (arE : ArenaState) (dResE : BitVec 64 → Prop) (used : Nat),
    used ≤ c0 ∧ (okE = 0#64 ∨ okE = 1#64) ∧ stE.Wf ∧ st0.Extends stE ∧
    arE.Wf ∧ ar0.Extends arE ∧ ar0.Conserves arE dRes dResE ∧
    (okE = 1#64 → ∃ Pr : FmpzPoly,
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆
       QqbarBinDomPost stE resPtr xPtr yPtr Px Py Pr zx zy zr dResE dX dY ⋆ R) mE) ∧
    (okE = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆
       QqbarBinDomFail stE resPtr xPtr yPtr Px Py zx zy dResE dX dY ⋆ R) mE)

private theorem q_binop_scr_restore {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    isMul okE : BitVec 64} {c0 : Nat} {st0 : PoolState} {ar0 : ArenaState} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64}
    {Q : Post [i64]}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hPost : BinopScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul
      c0 st0 ar0 Px Py zx zy dRes dX dY R okE mE)
    (hQ : let zr := if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf →
        ar0.Extends ar' → ar0.Conserves ar' dRes dRes' →
        (rc = 1#64 → ∀ Pr, (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
          Q (0#64, ()) m')) :
    storeOk mE i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mE i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    Q (okE, ()) (storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64)
      (BitVec.ofNat 64 c0)) := by
  obtain ⟨stE, arE, dResE, used, hle, h01, hwfE, hExtE, hwfArE, hExtArE, hConsE, h1, h0⟩ := hPost
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (by framecalc using hm0 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) mE)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mE) hc0 hs0 hfit hle
      (by framecalc using hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stE s0 c0 ⋆ _) mR0)
    exact (hQ 0#64 stE arE dResE mR0 (Or.inl rfl) hwfE hExtE hwfArE hExtArE hConsE).2 rfl
      (by framecalc using hC)
  · obtain ⟨Pr, hm1⟩ := h1 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (by framecalc using hm1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) mE)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mE) hc0 hs0 hfit hle
      (by framecalc using hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stE s0 c0 ⋆ _) mR0)
    exact (hQ 1#64 stE arE dResE mR0 (Or.inr rfl) hwfE hExtE hwfArE hExtArE hConsE).1 rfl Pr
      (by framecalc using hC)

private theorem q_binop_rat_op_call {rs : List Ty} {Γ : Env} {sym : Sym}
    {f : CComplex → CComplex → CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul aqPtr : BitVec 64}
    {c0 : Nat} {st0 st1 : PoolState} {ar : ArenaState} {Px Py : FmpzPoly}
    {zx zy : CComplex} {qr : Rat} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (qqbarRatBinSpec f))
    (hle16 : 16 ≤ c0) (hwf1 : st1.Wf) (hExt01 : st0.Extends st1) (hwfAr : ar.Wf)
    (hCase : (aqPtr = yPtr ∧ f zy (CReal.ofRat qr, 0) =
                (if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy)) ∨
             (aqPtr = xPtr ∧ f zx (CReal.ofRat qr, 0) =
                (if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy)))
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar (s0 + 16#64) (c0 - 16) ⋆
      BigRat.AtRat st1 s0 qr ⋆ QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ ok m', BinopScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul
      c0 st0 ar Px Py zx zy dRes dX dY R ok m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) sym
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var aqPtr, Arg.var s0, ()) k) m := by
  rcases hCase with ⟨haqY, hEq⟩ | ⟨haqX, hEq⟩
  · subst aqPtr
    obtain ⟨dY', REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_y (by framecalc using hm :
      (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0 + 16#64, c0 - 16, st1, ar, Py, zy, qr,
      dRes, dY', REx st1 ⋆ R, hwf1, hwfAr, by framecalc using hmU,
      fun rc st' ar' dRes' m' h01 hwf' hExt1' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt1' h)
        (by framecalc using hm' : (REx st1 ⋆ _) m')
      have hRg := q_bigRatAtRat_to_region16_sep
        (by framecalc using hE : (BigRat.AtRat st' s0 qr ⋆ _) m')
      have hB := hPost st' Pr (f zy (CReal.ofRat qr, 0)) dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' (s0 + 16#64) (c0 - 16) ⋆
         region s0 16 ⋆ R) m' (by framecalc using hRg)
      rw [hEq] at hB
      exact hK 1#64 m' ⟨st', ar', dRes', 16, hle16, Or.inr rfl, hwf',
        PoolState.Extends.trans hExt01 hExt1', hwfAr', hExtAr', hCons',
        fun _ => ⟨Pr, by framecalc using hB⟩, fun h => absurd h (by decide)⟩
    · subst h0
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt1' h)
        (by framecalc using hm' : (REx st1 ⋆ _) m')
      have hRg := q_bigRatAtRat_to_region16_sep
        (by framecalc using hE : (BigRat.AtRat st' s0 qr ⋆ _) m')
      have hB := hFail st' dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' (s0 + 16#64) (c0 - 16) ⋆
         region s0 16 ⋆ R) m' (by framecalc using hRg)
      exact hK 0#64 m' ⟨st', ar', dRes', 16, hle16, Or.inl rfl, hwf',
        PoolState.Extends.trans hExt01 hExt1', hwfAr', hExtAr', hCons',
        fun h => absurd h (by decide), fun _ => by framecalc using hB⟩
  · subst aqPtr
    obtain ⟨REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_x (by framecalc using hm :
      (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0 + 16#64, c0 - 16, st1, ar, Px, zx, qr,
      dRes, dX, REx st1 ⋆ R, hwf1, hwfAr, by framecalc using hmU,
      fun rc st' ar' dRes' m' h01 hwf' hExt1' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt1' h)
        (by framecalc using hm' : (REx st1 ⋆ _) m')
      have hRg := q_bigRatAtRat_to_region16_sep
        (by framecalc using hE : (BigRat.AtRat st' s0 qr ⋆ _) m')
      have hB := hPost st' Pr (f zx (CReal.ofRat qr, 0)) dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' (s0 + 16#64) (c0 - 16) ⋆
         region s0 16 ⋆ R) m' (by framecalc using hRg)
      rw [hEq] at hB
      exact hK 1#64 m' ⟨st', ar', dRes', 16, hle16, Or.inr rfl, hwf',
        PoolState.Extends.trans hExt01 hExt1', hwfAr', hExtAr', hCons',
        fun _ => ⟨Pr, by framecalc using hB⟩, fun h => absurd h (by decide)⟩
    · subst h0
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt1' h)
        (by framecalc using hm' : (REx st1 ⋆ _) m')
      have hRg := q_bigRatAtRat_to_region16_sep
        (by framecalc using hE : (BigRat.AtRat st' s0 qr ⋆ _) m')
      have hB := hFail st' dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' (s0 + 16#64) (c0 - 16) ⋆
         region s0 16 ⋆ R) m' (by framecalc using hRg)
      exact hK 0#64 m' ⟨st', ar', dRes', 16, hle16, Or.inl rfl, hwf',
        PoolState.Extends.trans hExt01 hExt1', hwfAr', hExtAr', hCons',
        fun h => absurd h (by decide), fun _ => by framecalc using hB⟩

theorem qqbar_binop_wp (Γ : Env)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetQ : Γ.Has "qqbar_get_fmpq" qqbarGetFmpqFullSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomSpec)
    (hSetQ : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    (hMulRat : Γ.Has "qqbar_mul_rat" qqbarMulRatSpec)
    (hAddRat : Γ.Has "qqbar_add_rat" qqbarAddRatSpec)
    (hComposed : Γ.Has "qqbar_composed_op" qqbarBinopTagSpec) :
    ∀ xs m Q X, qqbarBinopTagSpec xs m Q X → Func.wp Γ qqbar_binop.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, isMul, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_binop, qqbar_binop_body]
  obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hldX, hldY, _, _, _, _⟩ := q_binDom_load_lens (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  have hAc0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨_, _, _, hAcb0⟩ := arbCtxPtrs_to_acbCtx hAc0; unfold AcbCtxPtrs at hAcb0
  wp_unfold; refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm), ?_⟩
  let PostB := BinopScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul
    c0 st ar Px Py zx zy dRes dX dY R
  refine wp_join0 (fun mA => m = mA) (fun _ mA hEq => ?_) (fun _ hAfter1 => ?_)
  · subst hEq
    refine wp_join0 (fun mB => m = mB) (fun _ mB hEq2 => ?_) (fun _ hOneRat => ?_)
    · subst hEq2
      fjoin_vars (inv := fun rq mR => m = mR ∧
          ((BitVec.ofNat 64 Px.length = 2#64 ∧ rq = xPtr) ∨
           (BitVec.ofNat 64 Px.length ≠ 2#64 ∧ rq = yPtr)))
      rotate_left
      · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldX, ?_⟩
        fbranch hx2 hxN2
        · exact hJ xPtr m ⟨rfl, Or.inl ⟨hx2, rfl⟩⟩
        · exact hJ yPtr m ⟨rfl, Or.inr ⟨hxN2, rfl⟩⟩
      rintro ⟨rfl, hrq⟩
      fjoin_vars (inv := fun aq mR => m = mR ∧
          ((rq = xPtr ∧ aq = yPtr) ∨ (rq = yPtr ∧ aq = xPtr)))
      rotate_left
      · wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldX, ?_⟩
        fbranch hx2 hxN2
        · rcases hrq with ⟨_, rfl⟩ | ⟨hN, _⟩
          · exact hJ yPtr m ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact absurd hx2 hN
        · rcases hrq with ⟨hE, _⟩ | ⟨_, rfl⟩
          · exact absurd hE hxN2
          · exact hJ xPtr m ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      rintro ⟨rfl, hpair⟩
      wp_unfold; refine ⟨s0, arbCtxPtrs_load_scr hAc0, BitVec.ofNat 64 c0,
        arbCtxPtrs_load_cap hAc0, ?_⟩
      refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, s0, c0, _, hc0, hs0, hfit, by framecalc using hAcb0, fun rPtr m1 hres => ?_⟩
      dsimp only
      fjoin_vars (inv := fun okE mE => PostB okE mE)
      · exact fun hE => by wp_unfold; exact q_binop_scr_restore hc0 hs0 hfit hE hQ
      have hOut := hJ
      rcases hres with ⟨hr0, hm1⟩ | ⟨hrEq, hrNz, hle16, hm1⟩
      · subst hr0; fbranch h0 h0'; · exact absurd rfl h0
        have hm1A := acbCtxPtrs_to_arbCtx (m := m1) hc0 hs0 hfit
          (by unfold AcbCtxPtrs; framecalc using hm1)
        have hm1C := qqbarCtxPtrs_of_arbCtx (by framecalc using hm1A :
          (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆ _) m1)
        have hmF := q_binDom_pre_to_fail (by framecalc using hm1C :
          (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m1)
        exact hOut 0#64 m1 ⟨st, ar, dRes, 0, Nat.zero_le _, Or.inl rfl, hwfSt,
          PoolState.Extends.refl _, hwfAr, ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
          fun h => absurd h (by decide), fun _ => by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            framecalc using hmF⟩
      subst rPtr; fbranch hnz h0'; rotate_left; · exact absurd h0' hrNz
      have hal16 : ((if BitVec.toNat (16 : BitVec 64) = 0 then 8
          else BitVec.toNat (16 : BitVec 64)) + 7) / 8 * 8 = 16 := by decide
      rw [hal16] at hle16 hm1
      obtain ⟨hc16, hs16, hfit16⟩ := arbCtxPtrs_sub_bounds hc0 hs0 hfit hle16
      have hm1A := acbCtxPtrs_to_arbCtx (m := m1) hc16 hs16 hfit16
        (by unfold AcbCtxPtrs; framecalc using hm1)
      have hm1C := qqbarCtxPtrs_of_arbCtx (by framecalc using hm1A :
        (ArbCtxPtrs arbPtr poolPtr st (s0 + 16#64) (c0 - 16) ⋆ _) m1)
      have hSlotR := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_region16_to_bigRatSlot h)
        (by framecalc using hm1C : (region s0 16 ⋆ _) m1)
      rcases hpair with ⟨hrqX, haqY⟩ | ⟨hrqY, haqX⟩
      · subst rq aq
        refine q_bin_get_fmpq_x hGetQ hwfSt hwfAr (by framecalc using hSlotR)
          (fun rc1 st1 m2 _ hwf1 hExt01 => ⟨fun h1 qx hzxQ hm2 => ?_, fun h0 hm2 => ?_⟩)
        · subst h1; dsimp only; fbranch h1Nz h10; rotate_left; · exact absurd h10 (by decide)
          fjoin_vars (inv := fun okI mI => PostB okI mI)
          · exact fun h => hOut okI mI h
          have hIn := hJ; fbranch hmulNz hmul0
          · exact q_binop_rat_op_call (qr := qx) hMulRat hle16 hwf1 hExt01 hwfAr
              (Or.inl ⟨rfl, by simp only [show isMul ≠ 0#64 from hmulNz, ↓reduceIte, hzxQ,
                q_cMul_comm]⟩) (by framecalc using hm2) hIn
          · exact q_binop_rat_op_call (qr := qx) hAddRat hle16 hwf1 hExt01 hwfAr
              (Or.inl ⟨rfl, by simp only [show isMul = 0#64 from hmul0, ↓reduceIte, hzxQ,
                q_cAdd_comm]⟩) (by framecalc using hm2) hIn
        · subst h0; dsimp only; fbranch h1Nz h10; · exact absurd rfl h1Nz
          have hRg := sep_mono (P' := region s0 16) (fun _ h => q_bigRatSlot_to_region16 h)
            (by framecalc using hm2 : (BigRat.Slot s0 ⋆ _) m2)
          have hmF := q_binDom_pre_to_fail (by framecalc using hRg :
            (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m2)
          exact hOut 0#64 m2 ⟨st1, ar, dRes, 16, hle16, Or.inl rfl, hwf1, hExt01, hwfAr,
            ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
            fun h => absurd h (by decide), fun _ => by framecalc using hmF⟩
      · subst rq aq
        refine q_bin_get_fmpq_y hGetQ hwfSt hwfAr (by framecalc using hSlotR)
          (fun rc1 st1 m2 _ hwf1 hExt01 => ⟨fun h1 qy hzyQ hm2 => ?_, fun h0 hm2 => ?_⟩)
        · subst h1; dsimp only; fbranch h1Nz h10; rotate_left; · exact absurd h10 (by decide)
          fjoin_vars (inv := fun okI mI => PostB okI mI)
          · exact fun h => hOut okI mI h
          have hIn := hJ; fbranch hmulNz hmul0
          · exact q_binop_rat_op_call (qr := qy) hMulRat hle16 hwf1 hExt01 hwfAr
              (Or.inr ⟨rfl, by simp only [show isMul ≠ 0#64 from hmulNz, ↓reduceIte, hzyQ]⟩)
              (by framecalc using hm2) hIn
          · exact q_binop_rat_op_call (qr := qy) hAddRat hle16 hwf1 hExt01 hwfAr
              (Or.inr ⟨rfl, by simp only [show isMul = 0#64 from hmul0, ↓reduceIte, hzyQ]⟩)
              (by framecalc using hm2) hIn
        · subst h0; dsimp only; fbranch h1Nz h10; · exact absurd rfl h1Nz
          have hRg := sep_mono (P' := region s0 16) (fun _ h => q_bigRatSlot_to_region16 h)
            (by framecalc using hm2 : (BigRat.Slot s0 ⋆ _) m2)
          have hmF := q_binDom_pre_to_fail (by framecalc using hRg :
            (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m2)
          exact hOut 0#64 m2 ⟨st1, ar, dRes, 16, hle16, Or.inl rfl, hwf1, hExt01, hwfAr,
            ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
            fun h => absurd h (by decide), fun _ => by framecalc using hmF⟩
    · refine ⟨BitVec.ofNat 64 Px.length, hldX, ?_⟩
      fbranch hx2 hxN2; · exact hOneRat m rfl
      refine ⟨BitVec.ofNat 64 Py.length, hldY, ?_⟩
      fbranch hy2 hyN2; · exact hOneRat m rfl
      refine wp_call_spec hComposed ?_; dsimp only [vals, Arg.val]
      exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
        hwfSt, hwfAr, hm, hQ⟩
  · refine ⟨BitVec.ofNat 64 Px.length, hldX, ?_⟩
    fbranch hx2 hxN2; rotate_left; · exact hAfter1 m rfl
    refine ⟨BitVec.ofNat 64 Py.length, hldY, ?_⟩
    fbranch hy2 hyN2; rotate_left; · exact hAfter1 m rfl
    wp_unfold; refine ⟨s0, arbCtxPtrs_load_scr hAc0, BitVec.ofNat 64 c0,
      arbCtxPtrs_load_cap hAc0, ?_⟩
    refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, s0, c0, _, hc0, hs0, hfit, by framecalc using hAcb0, fun rw m1 hres => ?_⟩
    dsimp only
    fjoin_vars (inv := fun okE mE => PostB okE mE)
    · exact fun hE => by wp_unfold; exact q_binop_scr_restore hc0 hs0 hfit hE hQ
    have hOut := hJ
    rcases hres with ⟨hrw0, hm1⟩ | ⟨hrwEq, hrwNz, hle48, hm1⟩
    · subst hrw0; fbranch h0 h0'; · exact absurd rfl h0
      have hm1A := acbCtxPtrs_to_arbCtx (m := m1) hc0 hs0 hfit
        (by unfold AcbCtxPtrs; framecalc using hm1)
      have hm1C := qqbarCtxPtrs_of_arbCtx (by framecalc using hm1A :
        (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆ _) m1)
      have hmF := q_binDom_pre_to_fail (by framecalc using hm1C :
        (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m1)
      exact hOut 0#64 m1 ⟨st, ar, dRes, 0, Nat.zero_le _, Or.inl rfl, hwfSt,
        PoolState.Extends.refl _, hwfAr, ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
        fun h => absurd h (by decide), fun _ => by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
          framecalc using hmF⟩
    subst rw; fbranch hnz h0'; rotate_left; · exact absurd h0' hrwNz
    have hal48 : ((if ((3 : BitVec 64) * 16).toNat = 0 then 8
        else ((3 : BitVec 64) * 16).toNat) + 7) / 8 * 8 = 48 := by decide
    rw [hal48] at hle48 hm1
    obtain ⟨hc48, hs48, hfit48⟩ := arbCtxPtrs_sub_bounds hc0 hs0 hfit hle48
    have hm1A := acbCtxPtrs_to_arbCtx (m := m1) hc48 hs48 hfit48
      (by unfold AcbCtxPtrs; framecalc using hm1)
    have hm1C := qqbarCtxPtrs_of_arbCtx (by framecalc using hm1A :
      (ArbCtxPtrs arbPtr poolPtr st (s0 + 48#64) (c0 - 48) ⋆ _) m1)
    have h3R := q_region48_to_3rats (by framecalc using hm1C : (region s0 48 ⋆ _) m1)
    refine q_bin_get_fmpq_x hGetQ hwfSt hwfAr (by framecalc using h3R)
      (fun rc1 st1 m2 _ hwf1 hExt01 => ⟨fun h1 qx hzxQ hm2 => ?_, fun h0 hm2 => ?_⟩)
    · subst h1; dsimp only; fbranch h1Nz h10; rotate_left; · exact absurd h10 (by decide)
      wp_unfold
      rw [show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 from by decide]
      refine q_bin_get_fmpq_y hGetQ hwf1 hwfAr (by framecalc using hm2)
        (fun rc2 st2 m3 _ hwf2 hExt12 => ⟨fun h2 qy hzyQ hm3 => ?_, fun h0 hm3 => ?_⟩)
      · subst h2; dsimp only; fbranch h2Nz h20; rotate_left; · exact absurd h20 (by decide)
        have hExt02 := PoolState.Extends.trans hExt01 hExt12
        have hqx2 := sep_mono (P' := BigRat.AtRat st2 s0 qx)
          (fun _ h => q_bigRat_atRat_mono hExt12 h)
          (by framecalc using hm3 : (BigRat.AtRat st1 s0 qx ⋆ _) m3)
        fjoin_vars (inv := fun bop mB =>
          ∃ stB : PoolState, (bop = 0#64 ∨ bop = 1#64) ∧ stB.Wf ∧ st2.Extends stB ∧
            (bop = 1#64 →
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar (s0 + 48#64) (c0 - 48) ⋆
               BigRat.AtRat stB s0 qx ⋆ BigRat.AtRat stB (s0 + 16#64) qy ⋆
               BigRat.AtRat stB (s0 + 32#64) (if isMul = 0#64 then qx + qy else qx * qy) ⋆
               QqbarBinDomPre stB resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mB) ∧
            (bop = 0#64 →
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar (s0 + 48#64) (c0 - 48) ⋆
               BigRat.AtRat stB s0 qx ⋆ BigRat.AtRat stB (s0 + 16#64) qy ⋆
               BigRat.Slot (s0 + 32#64) ⋆
               QqbarBinDomPre stB resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mB))
        rotate_left
        · have hBopExit := hJ
          obtain ⟨hc48', hs48', hfit48', hu3⟩ := qqbarCtxPtrs_unpack (by framecalc using hqx2 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar (s0 + 48#64) (c0 - 48) ⋆
              _) m3)
          have hldP := q_qqbarCtxPtrs_load_poly (m := m3) (by framecalc using hqx2)
          have hldPool := q_qqbarCtxPtrs_load_pool (m := m3) (by framecalc using hqx2)
          fbranch hmulNz hmul0
          · wp_unfold
            rw [show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 from by decide,
              show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 from by decide]
            refine ⟨polyPtr, hldP, poolPtr, hldPool, ?_⟩
            refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, qx, qy, _, hwf2, by framecalc using hu3,
              fun rc3 st3 m4 h013 hwf3 hExt23 => ⟨fun h13 hm4 => ?_, fun h03 hm4 => ?_⟩⟩
            · subst h13
              have hC4 := qqbarCtxPtrs_pack (m := m4) hc48' hs48' hfit48' (by framecalc using hm4)
              have hB4 := sep_mono
                (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
                (fun _ h => q_binDomPre_mono hExt23 h)
                (by framecalc using hC4 : (QqbarBinDomPre st2 _ _ _ _ _ _ _ _ _ _ ⋆ _) m4)
              exact hBopExit 1#64 m4 ⟨st3, Or.inr rfl, hwf3, hExt23,
                fun _ => by
                  simp only [show isMul ≠ 0#64 from hmulNz, ↓reduceIte]; framecalc using hB4,
                fun h => absurd h (by decide)⟩
            · subst h03
              have hC4 := qqbarCtxPtrs_pack (m := m4) hc48' hs48' hfit48' (by framecalc using hm4)
              have hB4 := sep_mono
                (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
                (fun _ h => q_binDomPre_mono hExt23 h)
                (by framecalc using hC4 : (QqbarBinDomPre st2 _ _ _ _ _ _ _ _ _ _ ⋆ _) m4)
              exact hBopExit 0#64 m4 ⟨st3, Or.inl rfl, hwf3, hExt23,
                fun h => absurd h (by decide), fun _ => by framecalc using hB4⟩
          · wp_unfold
            rw [show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 from by decide,
              show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 from by decide]
            refine ⟨polyPtr, hldP, poolPtr, hldPool, ?_⟩
            refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, qx, qy, _, hwf2, by framecalc using hu3,
              fun rc3 st3 m4 h013 hwf3 hExt23 => ⟨fun h13 hm4 => ?_, fun h03 hm4 => ?_⟩⟩
            · subst h13
              have hC4 := qqbarCtxPtrs_pack (m := m4) hc48' hs48' hfit48' (by framecalc using hm4)
              have hB4 := sep_mono
                (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
                (fun _ h => q_binDomPre_mono hExt23 h)
                (by framecalc using hC4 : (QqbarBinDomPre st2 _ _ _ _ _ _ _ _ _ _ ⋆ _) m4)
              exact hBopExit 1#64 m4 ⟨st3, Or.inr rfl, hwf3, hExt23,
                fun _ => by
                  simp only [show isMul = 0#64 from hmul0, ↓reduceIte]; framecalc using hB4,
                fun h => absurd h (by decide)⟩
            · subst h03
              have hC4 := qqbarCtxPtrs_pack (m := m4) hc48' hs48' hfit48' (by framecalc using hm4)
              have hB4 := sep_mono
                (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
                (fun _ h => q_binDomPre_mono hExt23 h)
                (by framecalc using hC4 : (QqbarBinDomPre st2 _ _ _ _ _ _ _ _ _ _ ⋆ _) m4)
              exact hBopExit 0#64 m4 ⟨st3, Or.inl rfl, hwf3, hExt23,
                fun h => absurd h (by decide), fun _ => by framecalc using hB4⟩
        rintro ⟨stB, hbop01, hwfB, hExt2B, hB1, hB0⟩
        have hExt0B := PoolState.Extends.trans hExt02 hExt2B
        fjoin_vars (inv := fun okI mI => PostB okI mI)
        · exact fun h => hOut okI mI h
        have hBOut := hJ; fbranch hbopNz hbop0; rotate_left
        · have hmB0 := hB0 hbop0
          have hs0' := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hmB0 : (BigRat.AtRat stB s0 qx ⋆ _) mB)
          have hs1' := sep_mono (P' := BigRat.Slot (s0 + 16#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hs0' : (BigRat.AtRat stB (s0 + 16#64) qy ⋆ _) mB)
          have hRg := q_3rats_to_region48 (by framecalc using hs1' :
            (BigRat.Slot s0 ⋆ BigRat.Slot (s0 + 16#64) ⋆ BigRat.Slot (s0 + 32#64) ⋆ _) mB)
          have hmF := q_binDom_pre_to_fail (by framecalc using hRg :
            (QqbarBinDomPre stB resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mB)
          exact hBOut 0#64 mB ⟨stB, ar, dRes, 48, hle48, Or.inl rfl, hwfB, hExt0B, hwfAr,
            ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
            fun h => absurd h (by decide), fun _ => by framecalc using hmF⟩
        have hmB1 := hB1 (hbop01.resolve_left hbopNz)
        have hFailB := q_binDom_pre_to_fail (by framecalc using hmB1 :
          (QqbarBinDomPre stB resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mB)
        unfold QqbarBinDomFail at hFailB
        wp_unfold
        rw [show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 from by decide]
        refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0 + 48#64, c0 - 48, stB, ar,
          (if isMul = 0#64 then qx + qy else qx * qy), dRes, _, hwfB, hwfAr,
          by framecalc using hFailB,
          fun rc4 st4 ar4 dRes4 m4 h014 hwf4 hExtB4 hwfAr4 hExtAr4 hCons4 =>
            ⟨fun h14 Pr hm4 => ?_, fun h04 hm4 => ?_⟩⟩
        · subst h14
          have hRest4 := sep_mono (P' := QqbarBinDomRest st4 resPtr xPtr yPtr Px Py zx zy dX dY)
            (fun _ h => QqbarBinDomRest.mono hExtB4 h)
            (by framecalc using hm4 : (QqbarBinDomRest stB _ _ _ _ _ _ _ _ _ ⋆ _) m4)
          have hs0' := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hRest4 : (BigRat.AtRat stB s0 qx ⋆ _) m4)
          have hs1' := sep_mono (P' := BigRat.Slot (s0 + 16#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hs0' : (BigRat.AtRat stB (s0 + 16#64) qy ⋆ _) m4)
          have hs2' := sep_mono (P' := BigRat.Slot (s0 + 32#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hs1' : (BigRat.AtRat st4 (s0 + 32#64) _ ⋆ _) m4)
          have hRg := q_3rats_to_region48 (by framecalc using hs2' :
            (BigRat.Slot s0 ⋆ BigRat.Slot (s0 + 16#64) ⋆ BigRat.Slot (s0 + 32#64) ⋆ _) m4)
          have hEqR : (CReal.ofRat (if isMul = 0#64 then qx + qy else qx * qy), (0 : CReal)) =
              (if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy) := by
            rw [hzxQ, hzyQ]; by_cases hm0 : isMul = 0#64
            · simp only [hm0, ↓reduceIte]; exact (q_rat_cAdd qx qy).symm
            · simp only [hm0, ↓reduceIte]; exact (q_rat_cMul qx qy).symm
          rw [hEqR] at hRg
          exact hBOut 1#64 m4 ⟨st4, ar4, dRes4, 48, hle48, Or.inr rfl, hwf4,
            PoolState.Extends.trans hExt0B hExtB4, hwfAr4, hExtAr4, hCons4,
            fun _ => ⟨Pr, by unfold QqbarBinDomPost; framecalc using hRg⟩,
            fun h => absurd h (by decide)⟩
        · subst h04
          have hRest4 := sep_mono (P' := QqbarBinDomRest st4 resPtr xPtr yPtr Px Py zx zy dX dY)
            (fun _ h => QqbarBinDomRest.mono hExtB4 h)
            (by framecalc using hm4 : (QqbarBinDomRest stB _ _ _ _ _ _ _ _ _ ⋆ _) m4)
          have hs0' := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hRest4 : (BigRat.AtRat stB s0 qx ⋆ _) m4)
          have hs1' := sep_mono (P' := BigRat.Slot (s0 + 16#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hs0' : (BigRat.AtRat stB (s0 + 16#64) qy ⋆ _) m4)
          have hs2' := sep_mono (P' := BigRat.Slot (s0 + 32#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hs1' : (BigRat.AtRat st4 (s0 + 32#64) _ ⋆ _) m4)
          have hRg := q_3rats_to_region48 (by framecalc using hs2' :
            (BigRat.Slot s0 ⋆ BigRat.Slot (s0 + 16#64) ⋆ BigRat.Slot (s0 + 32#64) ⋆ _) m4)
          exact hBOut 0#64 m4 ⟨st4, ar4, dRes4, 48, hle48, Or.inl rfl, hwf4,
            PoolState.Extends.trans hExt0B hExtB4, hwfAr4, hExtAr4, hCons4,
            fun h => absurd h (by decide),
            fun _ => by unfold QqbarBinDomFail; framecalc using hRg⟩
      · subst h0; dsimp only; fbranch h2Nz h20; · exact absurd rfl h2Nz
        have hs0' := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hm3 : (BigRat.AtRat st1 s0 qx ⋆ _) m3)
        have hRg := q_3rats_to_region48 (by framecalc using hs0' :
          (BigRat.Slot s0 ⋆ BigRat.Slot (s0 + 16#64) ⋆ BigRat.Slot (s0 + 32#64) ⋆ _) m3)
        have hmF := q_binDom_pre_to_fail (by framecalc using hRg :
          (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m3)
        exact hOut 0#64 m3 ⟨st2, ar, dRes, 48, hle48, Or.inl rfl, hwf2,
          PoolState.Extends.trans hExt01 hExt12, hwfAr, ArenaState.Extends.refl _,
          ArenaState.Conserves.refl _ _, fun h => absurd h (by decide),
          fun _ => by framecalc using hmF⟩
    · subst h0; dsimp only; fbranch h1Nz h10; · exact absurd rfl h1Nz
      have hRg := q_3rats_to_region48 (by framecalc using hm2 :
        (BigRat.Slot s0 ⋆ BigRat.Slot (s0 + 16#64) ⋆ BigRat.Slot (s0 + 32#64) ⋆ _) m2)
      have hmF := q_binDom_pre_to_fail (by framecalc using hRg :
        (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m2)
      exact hOut 0#64 m2 ⟨st1, ar, dRes, 48, hle48, Or.inl rfl, hwf1, hExt01, hwfAr,
        ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
        fun h => absurd h (by decide), fun _ => by framecalc using hmF⟩

/-! ## 67. `qqbar_derived_binop_wp` -/

private theorem q_qqbarEmptySlot_withDom {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (QqbarSlot p) (inRange p 104) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hE, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨qqbarEmptySlot_to_slot hE, ?_⟩, hR⟩
  obtain ⟨mP, mA, rfl, hPA, hP, hA⟩ := sep_iff.mp hE
  have hPreg : region p 24 mP := by
    obtain ⟨cPtr, hP'⟩ := hP
    have h3 : array64 p [cPtr, 0#64, 0#64] mP := by unfold array64; framecalc using hP'
    simpa using array64_to_region (by simp) h3
  have hAreg : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hA
  have h104 : region p 104 (mP ∪ mA) := by
    rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨mP, mA, rfl, hPA, hPreg, hAreg⟩
  exact region_to_memDom (by decide) h104

private theorem q_region208_to_2hdrs {t : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region t 208 ⋆ R) m) :
    (QqbarHdrSlot t ⋆ QqbarHdrSlot (t + 104#64) ⋆ R) m := by
  have h1 : (region t 104 ⋆ region (t + 104#64) 104 ⋆ R) m := by
    rw [show (208 : Nat) = 104 + 104 by decide, region_split (by decide)] at hm; framecalc using hm
  have s0 := sep_mono (P' := QqbarHdrSlot t) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using h1 : (region t 104 ⋆ _) m)
  have s1 := sep_mono (P' := QqbarHdrSlot (t + 104#64)) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using s0 : (region (t + 104#64) 104 ⋆ _) m)
  framecalc using s1

private theorem q_inRange208_iff {t : BitVec 64} (j : BitVec 64) :
    (inRange t 104 j ∨ inRange (t + 104#64) 104 j) ↔ inRange t 208 j := by
  unfold inRange
  have hsub : j - (t + 104#64) = (j - t) - 104#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsubNat : (j - (t + 104#64)).toNat = (2 ^ 64 - 104 + (j - t).toNat) % 2 ^ 64 := by
    rw [hsub, BitVec.toNat_sub]; rfl
  rw [hsubNat]; have hd : (j - t).toNat < 2 ^ 64 := (j - t).isLt
  by_cases hlt : (j - t).toNat < 104
  · exact ⟨fun _ => by omega, fun _ => Or.inl hlt⟩
  · rw [show (2 ^ 64 - 104 + (j - t).toNat) % 2 ^ 64 = (j - t).toNat - 104 by
      rw [show 2 ^ 64 - 104 + (j - t).toNat = 2 ^ 64 + ((j - t).toNat - 104) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
    exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inr (by omega)⟩

private def DerivedUokPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr t opTag :
    BitVec 64) (c0 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (uok : BitVec 64) (mU : Mem 64) : Prop :=
  let zu := if opTag = 0#64 then (-zy.1, -zy.2)
            else if opTag = 1#64 then caComplexInv zy else (zx.1, -zx.2)
  ∃ (st1 : PoolState) (ar1 : ArenaState) (dT0 : BitVec 64 → Prop),
    (uok = 0#64 ∨ uok = 1#64) ∧ st1.Wf ∧ st0.Extends st1 ∧
    ar1.Wf ∧ ar0.clearRetired.Extends ar1 ∧
    (∀ k, (dT0 k ∨ inRange (t + 104#64) 104 k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k) ∧
    (uok = 1#64 → ∃ Pt0 : FmpzPoly,
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
       QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
       WithDom (QqbarIsoAt st1 t Pt0 zu) dT0 ⋆
       WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
       MemDom ar0.retired ⋆ R) mU) ∧
    (uok = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
       QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
       WithDom (QqbarSlot t) dT0 ⋆
       WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
       MemDom ar0.retired ⋆ R) mU)

private def DerivedBokPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr t opTag :
    BitVec 64) (c0 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (bok : BitVec 64) (mB : Mem 64) : Prop :=
  let zr := if opTag = 0#64 then CComplex.cSub zx zy
            else if opTag = 1#64 then caComplexDiv zx zy
            else (zx.1 * zx.1 + zx.2 * zx.2, 0)
  ∃ (st2 : PoolState) (ar2 : ArenaState) (dT0 dT1 : BitVec 64 → Prop),
    (bok = 0#64 ∨ bok = 1#64) ∧ st2.Wf ∧ st0.Extends st2 ∧
    ar2.Wf ∧ ar0.clearRetired.Extends ar2 ∧
    (∀ k, (dT0 k ∨ dT1 k ∨ ar2.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) k) ∧
    (bok = 1#64 → ∃ Pt1 : FmpzPoly,
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
       QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
       MemDom dT0 ⋆ WithDom (QqbarIsoAt st2 (t + 104#64) Pt1 zr) dT1 ⋆
       MemDom ar0.retired ⋆ R) mB) ∧
    (bok = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
       QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
       MemDom dT0 ⋆ MemDom dT1 ⋆ MemDom ar0.retired ⋆ R) mB)

private theorem q_derived_unary_y {rs : List Ty} {Γ : Env} {sym : Sym}
    {P : CComplex → Prop} {f : CComplex → CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr t opTag : BitVec 64}
    {c0 : Nat} {st0 : PoolState} {ar0 ar1 : ArenaState} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (qqbarUnaryFullSpec P f)) (hP : P zy)
    (hf : f zy = (if opTag = 0#64 then (-zy.1, -zy.2)
                  else if opTag = 1#64 then caComplexInv zy else (zx.1, -zx.2)))
    (hwf0 : st0.Wf) (hwfAr0 : ar0.Wf) (hwfAr1 : ar1.Wf) (hExt01 : ar0.clearRetired.Extends ar1)
    (hcov1 : ∀ j, (inRange t 104 j ∨ inRange (t + 104#64) 104 j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st0 ar1 s0 c0 ⋆
      QqbarBinDomPre st0 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
      WithDom (QqbarSlot t) (inRange t 104) ⋆
      WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
      MemDom ar0.retired ⋆ R) m)
    (hK : ∀ uok m', DerivedUokPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
      t opTag c0 st0 ar0 Px Py zx zy dRes dX dY R uok m' → wp Γ Q X (k (uok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) sym
      (Arg.var ctxPtr, Arg.var t, Arg.var yPtr, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmY, hPack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st0 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨hty, hPre⟩ := qqbarUnaryDomPre_disj (by framecalc using hmY :
    (WithDom (QqbarSlot t) (inRange t 104) ⋆ WithDom (QqbarIsoAt st0 yPtr Py zy) d0 ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st0, ar1, Py, zy, inRange t 104, d0,
    RF st0 ⋆ WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆ MemDom ar0.retired ⋆ R,
    hwf0, hwfAr1, hP, by framecalc using hPre,
    fun rc st1 ar2 dT0 m' h01 hwf1 hExtS hwfAr2 hExtA hCons =>
      ⟨fun h1 Pt0 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hcov2 := q_arena_frame_conserve (dRest := inRange (t + 104#64) 104) hwfAr0 hExt01 hExtA
      hwfAr2 hCons (fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcov1 j)
    have hcov2' : ∀ j, (dT0 j ∨ inRange (t + 104#64) 104 j ∨ ar2.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) j := fun j => by
      simpa [or_left_comm, or_comm, or_assoc] using hcov2 j
    unfold QqbarUnaryDomPost QqbarUnaryDomRest at hm'; simp only [hty, ↓reduceIte] at hm'
    have hE := sep_mono (P' := RF st1) (fun _ h => hMono hExtS h)
      (by framecalc using hm' : (RF st0 ⋆ _) m')
    have hB := hPack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar2 s0 c0 ⋆
      WithDom (QqbarIsoAt st1 t Pt0 (f zy)) dT0 ⋆
      WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆ MemDom ar0.retired ⋆ R) m'
      (by framecalc using hE)
    rw [hf] at hB
    exact hK 1#64 m' ⟨st1, ar2, dT0, Or.inr rfl, hwf1, hExtS, hwfAr2,
      ArenaState.Extends.trans hExt01 hExtA, hcov2',
      fun _ => ⟨Pt0, by framecalc using hB⟩, fun h => absurd h (by decide)⟩
  · subst h0
    have hcov2 := q_arena_frame_conserve (dRest := inRange (t + 104#64) 104) hwfAr0 hExt01 hExtA
      hwfAr2 hCons (fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcov1 j)
    have hcov2' : ∀ j, (dT0 j ∨ inRange (t + 104#64) 104 j ∨ ar2.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) j := fun j => by
      simpa [or_left_comm, or_comm, or_assoc] using hcov2 j
    unfold QqbarUnaryDomFail QqbarUnaryDomRest at hm'; simp only [hty, ↓reduceIte] at hm'
    have hE := sep_mono (P' := RF st1) (fun _ h => hMono hExtS h)
      (by framecalc using hm' : (RF st0 ⋆ _) m')
    have hB := hPack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar2 s0 c0 ⋆
      WithDom (QqbarSlot t) dT0 ⋆
      WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆ MemDom ar0.retired ⋆ R) m'
      (by framecalc using hE)
    exact hK 0#64 m' ⟨st1, ar2, dT0, Or.inl rfl, hwf1, hExtS, hwfAr2,
      ArenaState.Extends.trans hExt01 hExtA, hcov2',
      fun h => absurd h (by decide), fun _ => by framecalc using hB⟩

private theorem q_derived_bin_call {rs : List Ty} {Γ : Env} {sym : Sym}
    {f : CComplex → CComplex → CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr t opTag : BitVec 64}
    {c0 : Nat} {st0 st1 : PoolState} {ar0 ar1 : ArenaState} {Px Py Pt0 : FmpzPoly}
    {zx zy zu : CComplex} {dRes dX dY dT0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (qqbarBinaryFullSpec (fun _ _ => True) f))
    (hf : f zx zu = (if opTag = 0#64 then CComplex.cSub zx zy
                     else if opTag = 1#64 then caComplexDiv zx zy
                     else (zx.1 * zx.1 + zx.2 * zx.2, 0)))
    (hwf1 : st1.Wf) (hExt01S : st0.Extends st1) (hwfAr0 : ar0.Wf) (hwfAr1 : ar1.Wf)
    (hExt01A : ar0.clearRetired.Extends ar1)
    (hcov1 : ∀ j, (dT0 j ∨ inRange (t + 104#64) 104 j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
      QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
      WithDom (QqbarIsoAt st1 t Pt0 zu) dT0 ⋆
      WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
      MemDom ar0.retired ⋆ R) m)
    (hK : ∀ bok m', DerivedBokPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
      t opTag c0 st0 ar0 Px Py zx zy dRes dX dY R bok m' → wp Γ Q X (k (bok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) sym
      (Arg.var ctxPtr, Arg.var (t + 104#64), Arg.var xPtr, Arg.var t, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmX, hPack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨htx, htt, hxt, hPre⟩ := qqbarBinDomPre_disj (by framecalc using hmX :
    (WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
     WithDom (QqbarIsoAt st1 xPtr Px zx) d0 ⋆ WithDom (QqbarIsoAt st1 t Pt0 zu) dT0 ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar1, Px, Pt0, zx, zu,
    inRange (t + 104#64) 104, d0, dT0, RF st1 ⋆ MemDom ar0.retired ⋆ R,
    hwf1, hwfAr1, trivial, by framecalc using hPre,
    fun rc st2 ar2 dT1 m' h01 hwf2 hExt12S hwfAr2 hExt12A hCons =>
      ⟨fun h1 Pt1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hcov2 := q_arena_frame_conserve hwfAr0 hExt01A hExt12A hwfAr2 hCons hcov1
    unfold QqbarBinDomPost QqbarBinDomRest at hm'; simp only [htx, htt, hxt, ↓reduceIte] at hm'
    have hE := sep_mono (P' := RF st2) (fun _ h => hMono hExt12S h)
      (by framecalc using hm' : (RF st1 ⋆ _) m')
    have hMD0 := sep_mono (P' := MemDom dT0) (fun _ h => h.2)
      (by framecalc using hE : (WithDom (QqbarIsoAt st2 t Pt0 zu) dT0 ⋆ _) m')
    have hB := hPack st2 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
      MemDom dT0 ⋆ WithDom (QqbarIsoAt st2 (t + 104#64) Pt1 (f zx zu)) dT1 ⋆
      MemDom ar0.retired ⋆ R) m' (by framecalc using hMD0)
    rw [hf] at hB
    exact hK 1#64 m' ⟨st2, ar2, dT0, dT1, Or.inr rfl, hwf2, PoolState.Extends.trans hExt01S hExt12S,
      hwfAr2, ArenaState.Extends.trans hExt01A hExt12A, hcov2,
      fun _ => ⟨Pt1, by framecalc using hB⟩, fun h => absurd h (by decide)⟩
  · subst h0
    have hcov2 := q_arena_frame_conserve hwfAr0 hExt01A hExt12A hwfAr2 hCons hcov1
    unfold QqbarBinDomFail QqbarBinDomRest at hm'; simp only [htx, htt, hxt, ↓reduceIte] at hm'
    have hE := sep_mono (P' := RF st2) (fun _ h => hMono hExt12S h)
      (by framecalc using hm' : (RF st1 ⋆ _) m')
    have hMD0 := sep_mono (P' := MemDom dT0) (fun _ h => h.2)
      (by framecalc using hE : (WithDom (QqbarIsoAt st2 t Pt0 zu) dT0 ⋆ _) m')
    have hMD1 := sep_mono (P' := MemDom dT1) (fun _ h => h.2)
      (by framecalc using hMD0 : (WithDom (QqbarSlot (t + 104#64)) dT1 ⋆ _) m')
    have hB := hPack st2 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
      MemDom dT0 ⋆ MemDom dT1 ⋆ MemDom ar0.retired ⋆ R) m' (by framecalc using hMD1)
    exact hK 0#64 m' ⟨st2, ar2, dT0, dT1, Or.inl rfl, hwf2, PoolState.Extends.trans hExt01S hExt12S,
      hwfAr2, ArenaState.Extends.trans hExt01A hExt12A, hcov2,
      fun h => absurd h (by decide), fun _ => by framecalc using hB⟩

theorem qqbar_derived_binop_wp (Γ : Env)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hNeg : Γ.Has "qqbar_neg" qqbarNegFullSpec)
    (hInv : Γ.Has "qqbar_inv" qqbarInvFullSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hAdd : Γ.Has "qqbar_add" qqbarAddFullSpec)
    (hMul : Γ.Has "qqbar_mul" qqbarMulFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarDerivedBinopSpec xs m Q X → Func.wp Γ qqbar_derived_binop.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, opTag, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, hzyNe, hm, hQ⟩
  dsimp only [Func.wp, qqbar_derived_binop, qqbar_derived_binop_body]
  obtain ⟨hc0, hs0, hfit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hu0; exact loadVal_cell64 (by framecalc using hu0)
  wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hm), BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hwfAr, by framecalc using hu0, fun tPtr m1 hres => ?_⟩
  dsimp only
  rcases hres with ⟨ht0, hm1⟩ | ⟨htEq, htNz, hle208, hwfAr1, hExt01A, hm1⟩
  · subst ht0; fbranch h0 h0'; rotate_left; · exact absurd rfl h0'
    have hC1 := qqbarCtxPtrs_pack (m := m1) hc0 hs0 hfit (by framecalc using hm1)
    have hF1 := q_binDom_pre_to_fail (by framecalc using hC1 :
      (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m1)
    exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl _) hwfAr
      (ArenaState.Extends.refl _) (ArenaState.Conserves.refl _ _)).2 rfl (by framecalc using hF1)
  fbranch h0 hnz; · exact absurd h0 htNz
  have hal208 : ((if ((2 : BitVec 64) * 104).toNat = 0 then 8
      else ((2 : BitVec 64) * 104).toNat) + 7) / 8 * 8 = 208 := by decide
  rw [hal208] at hle208 hwfAr1 hExt01A hm1
  have hC1 := qqbarCtxPtrs_pack (m := m1) hc0 hs0 hfit (by framecalc using hm1)
  have hEnt1 := qqbarCtxPtrs_enter_frame (by framecalc using hC1 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st (ar.bump 208) s0 c0 ⋆ _) m1)
  have h2H := q_region208_to_2hdrs (by framecalc using hEnt1 : (region tPtr 208 ⋆ _) m1)
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using h2H, fun m2 hm2 => ?_⟩
  dsimp only
  have hS0 := q_qqbarEmptySlot_withDom (by framecalc using hm2 : (QqbarEmptySlot tPtr ⋆ _) m2)
  wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hS0, fun m3 hm3 => ?_⟩
  dsimp only
  have hS1 := q_qqbarEmptySlot_withDom
    (by framecalc using hm3 : (QqbarEmptySlot (tPtr + 104#64) ⋆ _) m3)
  let ar1 := (ar.bump 208).clearRetired
  have hwfAr1c : ar1.Wf := ArenaState.Wf.clearRetired hwfAr1
  have hExt01c : ar.clearRetired.Extends ar1 := by
    refine ⟨rfl, rfl, by simp [ar1, ArenaState.bump, ArenaState.clearRetired], fun _ h => h.elim⟩
  have hcov1 : ∀ j, (inRange tPtr 104 j ∨ inRange (tPtr + 104#64) 104 j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j := fun j => by
    have ht1 : ar1.top - ar.top = 208 := by simp [ar1, ArenaState.bump, ArenaState.clearRetired]
    rw [ht1, ← htEq]
    simpa [ar1, ArenaState.clearRetired] using q_inRange208_iff (t := tPtr) j
  have hretEq : (ar.bump 208).retired = ar.retired := rfl
  rw [hretEq] at hS1
  let UPost := DerivedUokPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    tPtr opTag c0 st ar Px Py zx zy dRes dX dY R
  let BPost := DerivedBokPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    tPtr opTag c0 st ar Px Py zx zy dRes dX dY R
  fjoin_vars (inv := fun uok mU => UPost uok mU)
  rotate_left
  · have hUOut := hJ; fbranch hop0 hopN0
    · exact q_derived_unary_y hNeg trivial (by simp only [show opTag = 0#64 from hop0, ↓reduceIte])
        hwfSt hwfAr hwfAr1c hExt01c hcov1 (by framecalc using hS1) hUOut
    fjoin_vars (inv := fun uok' mU' => UPost uok' mU')
    · exact fun h => hUOut uok' mU' h
    have hUIn := hJ; fbranch hop1 hopN1
    · exact q_derived_unary_y hInv (hzyNe hop1)
        (by simp only [show opTag = 1#64 from hop1, show (1#64 : BitVec 64) ≠ 0#64 by decide,
              ↓reduceIte])
        hwfSt hwfAr hwfAr1c hExt01c hcov1 (by framecalc using hS1) hUIn
    obtain ⟨d0, RF, hMono, hmX, hPack⟩ := q_binDom_extract_x (by framecalc using hS1 :
      (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m3)
    obtain ⟨htx, hPre⟩ := qqbarUnaryDomPre_disj (by framecalc using hmX :
      (WithDom (QqbarSlot tPtr) (inRange tPtr 104) ⋆ WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ _) m3)
    refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar1, Px, zx, inRange tPtr 104, d0,
      RF st ⋆ WithDom (QqbarSlot (tPtr + 104#64)) (inRange (tPtr + 104#64) 104) ⋆
      MemDom ar.retired ⋆ R, hwfSt, hwfAr1c, trivial, by framecalc using hPre,
      fun rc st1 ar2 dT0 m' h01 hwf1 hExtS hwfAr2 hExtA hCons =>
        ⟨fun h1 Pt0 hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1
      have hcov2 := q_arena_frame_conserve (dRest := inRange (tPtr + 104#64) 104) hwfAr hExt01c
        hExtA hwfAr2 hCons (fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcov1 j)
      have hcov2' : ∀ j, (dT0 j ∨ inRange (tPtr + 104#64) 104 j ∨ ar2.retired j) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) j := fun j => by
        simpa [or_left_comm, or_comm, or_assoc] using hcov2 j
      unfold QqbarUnaryDomPost QqbarUnaryDomRest at hm'; simp only [htx, ↓reduceIte] at hm'
      have hE := sep_mono (P' := RF st1) (fun _ h => hMono hExtS h)
        (by framecalc using hm' : (RF st ⋆ _) m')
      have hB := hPack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar2 s0 c0 ⋆
        WithDom (QqbarIsoAt st1 tPtr Pt0 (zx.1, -zx.2)) dT0 ⋆
        WithDom (QqbarSlot (tPtr + 104#64)) (inRange (tPtr + 104#64) 104) ⋆
        MemDom ar.retired ⋆ R) m' (by framecalc using hE)
      exact hUIn 1#64 m' ⟨st1, ar2, dT0, Or.inr rfl, hwf1, hExtS, hwfAr2,
        ArenaState.Extends.trans hExt01c hExtA, hcov2',
        fun _ => ⟨Pt0, by simp only [show opTag ≠ 0#64 from hopN0,
          show opTag ≠ 1#64 from hopN1, ↓reduceIte]; framecalc using hB⟩,
        fun h => absurd h (by decide)⟩
    · subst h0
      have hcov2 := q_arena_frame_conserve (dRest := inRange (tPtr + 104#64) 104) hwfAr hExt01c
        hExtA hwfAr2 hCons (fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcov1 j)
      have hcov2' : ∀ j, (dT0 j ∨ inRange (tPtr + 104#64) 104 j ∨ ar2.retired j) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) j := fun j => by
        simpa [or_left_comm, or_comm, or_assoc] using hcov2 j
      unfold QqbarUnaryDomFail QqbarUnaryDomRest at hm'; simp only [htx, ↓reduceIte] at hm'
      have hE := sep_mono (P' := RF st1) (fun _ h => hMono hExtS h)
        (by framecalc using hm' : (RF st ⋆ _) m')
      have hB := hPack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar2 s0 c0 ⋆
        WithDom (QqbarSlot tPtr) dT0 ⋆
        WithDom (QqbarSlot (tPtr + 104#64)) (inRange (tPtr + 104#64) 104) ⋆
        MemDom ar.retired ⋆ R) m' (by framecalc using hE)
      exact hUIn 0#64 m' ⟨st1, ar2, dT0, Or.inl rfl, hwf1, hExtS, hwfAr2,
        ArenaState.Extends.trans hExt01c hExtA, hcov2',
        fun h => absurd h (by decide), fun _ => by framecalc using hB⟩
  rintro ⟨st1, ar1U, dT0, hu01, hwf1, hExt01S, hwfAr1U, hExt01U, hcovU, hU1, hU0⟩
  fjoin_vars (inv := fun bok mB => BPost bok mB)
  rotate_left
  · have hBOut := hJ; fbranch huNz hu0; rotate_left
    · have hmU0 := hU0 hu0
      have hMD0 := sep_mono (P' := MemDom dT0) (fun _ h => h.2)
        (by framecalc using hmU0 : (WithDom (QqbarSlot tPtr) dT0 ⋆ _) mU)
      have hMD1 := sep_mono (P' := MemDom (inRange (tPtr + 104#64) 104)) (fun _ h => h.2)
        (by framecalc using hMD0 : (WithDom (QqbarSlot (tPtr + 104#64)) _ ⋆ _) mU)
      exact hBOut 0#64 mU ⟨st1, ar1U, dT0, inRange (tPtr + 104#64) 104, Or.inl rfl, hwf1,
        hExt01S, hwfAr1U, hExt01U, hcovU, fun h => absurd h (by decide),
        fun _ => by framecalc using hMD1⟩
    obtain ⟨Pt0, hmU1⟩ := hU1 (hu01.resolve_left huNz)
    fjoin_vars (inv := fun bok' mB' => BPost bok' mB')
    · exact fun h => hBOut bok' mB' h
    have hBIn := hJ; fbranch hop0 hopN0
    · simp only [show opTag = 0#64 from hop0, ↓reduceIte] at hmU1
      wp_unfold
      rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
      exact q_derived_bin_call hAdd
        (by simp only [show opTag = 0#64 from hop0, ↓reduceIte]; exact q_cAdd_neg_eq_cSub zx zy)
        hwf1 hExt01S hwfAr hwfAr1U hExt01U hcovU (by framecalc using hmU1) hBIn
    · simp only [show opTag ≠ 0#64 from hopN0, ↓reduceIte] at hmU1
      wp_unfold
      rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
      exact q_derived_bin_call (zu := if opTag = 1#64 then caComplexInv zy else (zx.1, -zx.2)) hMul
        (by simp only [show opTag ≠ 0#64 from hopN0, ↓reduceIte]
            by_cases h1 : opTag = 1#64
            · simp only [h1, ↓reduceIte]; rfl
            · simp only [h1, ↓reduceIte]; exact q_cMul_conj_eq_abs2 zx)
        hwf1 hExt01S hwfAr hwfAr1U hExt01U hcovU (by framecalc using hmU1) hBIn
  rintro ⟨st2, ar2, dT0, dT1, hb01, hwf2, hExt02S, hwfAr2, hExt02A, hcovB, hB1, hB0⟩
  fbranch hb0 hbNz
  · have hmB0 := hB0 hb0
    have hMD01 := q_memDom_or_sep (by framecalc using hmB0 : (MemDom dT0 ⋆ MemDom dT1 ⋆ _) mB)
    obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) (m := mB) hwfAr2 hExt02A.1
      hExt02A.2.1 hExt02A.2.2.1 (fun k => by simpa [or_assoc] using hcovB k)
      (by framecalc using hMD01 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2
        s0 c0 ⋆ MemDom (fun k => dT0 k ∨ dT1 k) ⋆ MemDom ar.retired ⋆ _) mB)
    wp_unfold; refine ⟨hokRel, ?_⟩
    generalize hmR0 : storeMem mB i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mR0 at hmRel ⊢
    have hmF := q_binDom_pre_to_fail (by framecalc using hmRel :
      (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mR0)
    exact (hQ 0#64 st2 ar dRes mR0 (Or.inl rfl) hwf2 hExt02S hwfAr (ArenaState.Extends.refl _)
      (ArenaState.Conserves.refl _ _)).2 rfl (by framecalc using hmF)
  obtain ⟨Pt1, hmB1⟩ := hB1 (hb01.resolve_left hbNz)
  let zr := if opTag = 0#64 then CComplex.cSub zx zy
            else if opTag = 1#64 then caComplexDiv zx zy
            else (zx.1 * zx.1 + zx.2 * zx.2, 0)
  obtain ⟨enc1, allocT1, dPT1, dET1, hPt1Ne, hPt1Ev, hCon1, hUniq1, hdT1, hmSp1⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hmB1 :
      (WithDom (QqbarIsoAt st2 (tPtr + 104#64) Pt1 zr) dT1 ⋆ _) mB)
  obtain ⟨hdET1, hmE1⟩ := q_withDom_acbAt_dom (by framecalc using hmSp1 :
    (WithDom (AcbAt st2 ((tPtr + 104#64) + 24#64) enc1) dET1 ⋆ _) mB)
  refine wp_join0 (fun mZ => ∃ enc2 : AcbVal, enc2.contains zr ∧
      (∀ w, enc2.contains w → evalZPolyC Pt1 w = (0, 0) → w = zr) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 s0 c0 ⋆
       QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆
       MemDom dT0 ⋆ WithDom (FmpzPolyAtCap st2 (tPtr + 104#64) Pt1 allocT1) dPT1 ⋆
       AcbAt st2 ((tPtr + 104#64) + 24#64) enc2 ⋆ MemDom ar.retired ⋆ R) mZ)
    (fun _ mZ ⟨enc2, hCon2, hUniq2, hmZ⟩ => by
      have hmFailZ := q_binDom_pre_to_fail (by framecalc using hmZ :
        (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mZ)
      unfold QqbarBinDomFail at hmFailZ
      obtain ⟨allocR, dPR, dER, hdRes, hmRSp⟩ := qqbarSlot_withDom_unpack
        (by framecalc using hmFailZ : (WithDom (QqbarSlot resPtr) dRes ⋆ _) mZ)
      wp_unfold; rw [show (1 : BitVec 64) * 104 = 104#64 by decide]
      refine q_unary_acb_set_res hAcbSet hwf2 (by framecalc using hmRSp) (fun m4 hm4 => ?_)
      have hMD_E := sep_mono (P' := MemDom dET1)
        (fun _ h => by
          intro j; rw [hdET1 j]
          exact region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot h)) j)
        (by framecalc using hm4 : (AcbAt st2 ((tPtr + 104#64) + 24#64) enc2 ⋆ _) m4)
      have hMD_Fr := q_memDom_or_sep (by framecalc using hMD_E : (MemDom dT0 ⋆ MemDom dET1 ⋆ _) m4)
      have hSrcAt := withDom_mono_pred (P' := FmpzPolyAt st2 (tPtr + 104#64) Pt1)
        (fun _ h => fmpzPolyAtCap_to_at h)
        (by framecalc using hMD_Fr :
          (WithDom (FmpzPolyAtCap st2 (tPtr + 104#64) Pt1 allocT1) dPT1 ⋆ _) m4)
      have hcovC : ∀ k, (dPT1 k ∨ (dT0 k ∨ dET1 k) ∨ ar2.retired k) ↔
          inRange (ar2.bufPtr + BitVec.ofNat 64 (BitVec.ofNat 64 ar.top).toNat)
            (ar2.top - (BitVec.ofNat 64 ar.top).toNat) k := fun k => by
        have htLt : ar.top < 2 ^ 64 := by have := hwfAr.1; have := hwfAr.2.1; omega
        have htNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htLt]
        rw [htNat, hExt02A.1]; dsimp only [ArenaState.clearRetired]
        rw [← hcovB k, hdT1 k]
        constructor
        · rintro (h | (h | h) | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
        · rintro (h | (h | h) | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
      wp_unfold; rw [show (1 : BitVec 64) * 104 = 104#64 by decide]
      refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
      have htNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
        have := hwfAr.1; have := hwfAr.2.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hArS : ArenaState.mk ar2.bufPtr (BitVec.ofNat 64 ar.top).toNat ar2.cap
          (fun _ => False) = ar.clearRetired := by
        simp only [ArenaState.clearRetired, hExt02A.1, hExt02A.2.1, htNat]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar2, Pt1, allocR, dPR,
        (fun k => dT0 k ∨ dET1 k),
        WithDom (AcbAt st2 (resPtr + 24#64) enc2) dER ⋆
        QqbarBinDomRest st2 resPtr xPtr yPtr Px Py zx zy dX dY ⋆ MemDom ar.retired ⋆ R,
        hwf2, hwfAr2, by rw [htNat]; exact hExt02A.2.2.1, by rw [htNat]; exact hwfAr.2.2.1,
        Or.inl ⟨dPT1, hcovC, by framecalc using hSrcAt⟩,
        fun rc ar3 allocR' dPR' m5 h01 hwfAr3 hExtS3 hConsS3 _ =>
          ⟨fun h1 hm5 => ?_, fun h0 hAr3Eq hDPR3Eq hm5 => ?_⟩⟩
      · subst h1; rw [hArS] at hExtS3 hConsS3
        obtain ⟨arOut, hwf3R, hExt03R, hCons03R, hm5R⟩ :=
          q_qqbarCtxPtrs_reattach_retired hwfAr3 hExtS3 hConsS3
            (by framecalc using hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar3
              s0 c0 ⋆ MemDom ar.retired ⋆ _) m5)
        have hIso5 := qqbarIsoAt_withDom_pack hPt1Ne hPt1Ev hCon2 hUniq2 (by framecalc using hm5R :
          (WithDom (FmpzPolyAtCap st2 resPtr Pt1 allocR') dPR' ⋆
           WithDom (AcbAt st2 (resPtr + 24#64) enc2) dER ⋆ _) m5)
        have hConsRes : ar.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
          ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
            (q_conserves_or_right hCons03R)
        exact (hQ 1#64 st2 arOut (fun j => dPR' j ∨ dER j) m5 h01
          hwf2 hExt02S hwf3R hExt03R hConsRes).1 rfl Pt1
          (by unfold QqbarBinDomPost; framecalc using hIso5)
      · subst h0; rw [hArS] at hm5
        obtain ⟨arOut, hwf0R, hExt0R, hCons0R, hm5R⟩ :=
          q_qqbarCtxPtrs_reattach_retired (ArenaState.Wf.clearRetired hwfAr)
            (ArenaState.Extends.refl _) (ArenaState.Conserves.refl _ _)
            (by framecalc using hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2
              ar.clearRetired s0 c0 ⋆ MemDom ar.retired ⋆ _) m5)
        have hEslot := q_withDom_acbSlot_of_at (by framecalc using hm5R :
          (WithDom (AcbAt st2 (resPtr + 24#64) enc2) dER ⋆ _) m5)
        have hS5 := qqbarSlot_withDom_pack (by framecalc using hEslot :
          (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
           WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m5)
        rw [withDom_congr (fun k => (hdRes k).symm)] at hS5
        have hConsRes : ar.Conserves arOut dRes dRes :=
          ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun j => (hdRes j).symm)
            (q_conserves_or_right hCons0R)
        exact (hQ 0#64 st2 arOut dRes m5 h01 hwf2 hExt02S hwf0R hExt0R hConsRes).2 rfl
          (by unfold QqbarBinDomFail; framecalc using hS5))
    (fun _ hGoZ => by
      fbranch hop2 hopN2; rotate_left
      · exact hGoZ mB ⟨enc1, hCon1, hUniq1, by framecalc using hmE1⟩
      have hzr2 : zr.2 = 0 := by
        dsimp only [zr]
        simp only [show opTag ≠ 0#64 by intro h; rw [h] at hop2; exact absurd hop2 (by decide),
          show opTag ≠ 1#64 by intro h; rw [h] at hop2; exact absurd hop2 (by decide), ↓reduceIte]
      have hUnp1 := q_acbAt_unpack (by framecalc using hmE1 :
        (AcbAt st2 ((tPtr + 104#64) + 24#64) enc1 ⋆ _) mB)
      have hImS := q_arbAt_to_slot_sep (by framecalc using hUnp1 :
        (ArbAt st2 (((tPtr + 104#64) + 24#64) + 40#64) enc1.2 ⋆ _) mB)
      wp_unfold; rw [show (1 : BitVec 64) * 104 = 104#64 by decide]
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, _, hwf2, by framecalc using hImS, fun mZ hmZ => ?_⟩
      have hPack2 := q_acbAt_pack (p := (tPtr + 104#64) + 24#64) (by framecalc using hmZ :
        (ArbAt st2 ((tPtr + 104#64) + 24#64) enc1.1 ⋆
         ArbAt st2 (((tPtr + 104#64) + 24#64) + 40#64) (.ball (RatBall.point 0)) ⋆ _) mZ)
      have hCon2 : AcbVal.contains zr (enc1.1, .ball (RatBall.point 0)) := by
        refine ⟨hCon1.1, ?_⟩
        rw [hzr2]; unfold ArbVal.contains RatBall.point CReal.inBall; dsimp only
        rw [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat) + 0 = 0 by grind]
        exact ⟨CReal.le_refl _, CReal.le_refl _⟩
      have hUniq2 : ∀ w, AcbVal.contains w (enc1.1, .ball (RatBall.point 0)) →
          evalZPolyC Pt1 w = (0, 0) → w = zr := fun w ⟨hw1, hw2⟩ hwr => by
        have hw2eq : w.2 = 0 := q_arbVal_point_eq hw2
        exact hUniq1 w ⟨hw1, by rw [hw2eq, ← hzr2]; exact hCon1.2⟩ hwr
      exact hGoZ mZ ⟨(enc1.1, .ball (RatBall.point 0)), hCon2, hUniq2, by framecalc using hPack2⟩)

/-! ## 1. Shared Step Wrappers for `qqbar_pow_ui` & `qqbar_composed_op` -/

theorem q_smart_scale_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 pPtr : BitVec 64} {c0 allocP : Nat}
    {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hScale : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hGe2 : 2 ≤ P.length)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m)
    (hK : ∀ (scH : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (scH = 0#64 ∨ ∃ sc : Int, sc ≠ 0 ∧ BigInt.Denotes st' scH sc ∧
        ∀ j : Nat, 1 ≤ j → j ≤ P.length - 1 →
          P.getD (P.length - 1) 0 ∣ P.getD (P.length - 1 - j) 0 * polyIntPow sc j) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
        WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → wp Γ Q X (k (scH, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_smart_scale"
      (Arg.var polyPtr, Arg.var pPtr, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, allocP, dP, _, hwf, hwfAr, hGe2, by framecalc using hPoly,
    fun scH st' m' hwf' hExt hsc hm' => ?_⟩
  have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
  exact hK scH st' m' hwf' hExt hsc (by framecalc using hC)

theorem q_make_monic_scaled_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 outPtr pPtr scH : BitVec 64}
    {c0 allocOut allocP : Nat} {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {sc : Int}
    {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMon : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hGe2 : 2 ≤ P.length) (hFit : P.length ≤ allocOut)
    (hScNe : sc ≠ 0) (hScD : BigInt.Denotes st scH sc)
    (hDvd : ∀ j : Nat, 1 ≤ j → j ≤ P.length - 1 →
      P.getD (P.length - 1) 0 ∣ P.getD (P.length - 1 - j) 0 * polyIntPow sc j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Out : FmpzPoly, Out.length = P.length → zPolyLead Out = 1 →
        (∀ z, evalZPolyC Out (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0) ↔
          evalZPolyC P z = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' outPtr Out allocOut) dOut ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_make_monic_scaled"
      (Arg.var polyPtr, Arg.var outPtr, Arg.var pPtr, Arg.var scH, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hMon ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, sc, allocOut, allocP, dOut, dP, _, hwf, hwfAr, hGe2,
    hScNe, hScD, hDvd, by framecalc using hPoly,
    fun rc st' ar' allocOut' dOut' m' h01 hwf' hExt _ _ _ hNoRe =>
      ⟨fun h1 Out hL hLd hIff hm' => ?_,
      fun h0 hm' => ?_⟩⟩
  · subst h1; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe hFit; rw [hArE, hDE, hAlE] at hm'
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Out hL hLd hIff (by framecalc using hC)
  · subst h0; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe hFit; rw [hArE, hDE, hAlE] at hm'
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hC)

theorem q_composed_pow_monic_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 rzPtr mpPtr e : BitVec 64} {c0 cap allocM : Nat}
    {st : PoolState} {ar : ArenaState} {M : FmpzPoly} {dRz dM : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hPow : Γ.Has "fmpz_poly_composed_pow_monic" fmpzPolyComposedPowMonicPtrsSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hGe2 : 2 ≤ M.length) (hLd : zPolyLead M = 1)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
      WithDom (FmpzPolyAtCap st mpPtr M allocM) dM ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, Rz.length = M.length → zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e.toNat) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz cap) dRz ⋆
         WithDom (FmpzPolyAtCap st' mpPtr M allocM) dM ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
         WithDom (FmpzPolyAtCap st' mpPtr M allocM) dM ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_composed_pow_monic"
      (Arg.var polyPtr, Arg.var rzPtr, Arg.var mpPtr, Arg.var e, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, M, cap, allocM, dRz, dM, _, hwf, hwfAr, hGe2, hLd,
    by framecalc using hPoly, fun rc st' m' h01 hwf' hExt =>
      ⟨fun h1 Rz _ hL hLdR hCh hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Rz hL hLdR hCh (by framecalc using hC)
  · subst h0
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hC)

theorem q_rz_to_rad_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 radPtr rzPtr : BitVec 64} {c0 allocRad allocRz : Nat}
    {st : PoolState} {ar : ArenaState} {Rz : FmpzPoly} {dRad dRz : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRad : Γ.Has "qqbar_rz_to_rad" qqbarRzToRadSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hNe : Rz ≠ []) (hFit : Rz.length ≤ allocRad)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
      WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rad : FmpzPoly, Rad ≠ [] →
        (∀ z, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' radPtr Rad allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_rz_to_rad"
      (Arg.var polyPtr, Arg.var radPtr, Arg.var rzPtr, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hRad ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, Rz, allocRad, allocRz, dRad, dRz, _, hwf, hwfAr, hNe, hFit,
    by framecalc using hPoly, fun rc st' m' h01 hwf' hExt => ⟨fun h1 Rad hRne hIff hm' => ?_,
      fun h0 hm' => ?_⟩⟩
  · subst h1
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Rad hRne hIff (by framecalc using hC)
  · subst h0
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hC)

theorem q_acb_pow_ui_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr dstPtr zPtr e : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {wpArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPow : Γ.Has "acb_pow_ui" acbPowUiFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ w, vz.contains w → vr.contains (cComplexPow w e.toNat)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vr ⋆
         AcbAt st' zPtr vz ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
         AcbAt st' zPtr vz ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_pow_ui"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var zPtr, Arg.var e, wpArg, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hPow.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vz, R, hwf, hc, hs, hfit, by framecalc using hAcb,
    fun rc st' vr m' h01 hwf' hExt => ⟨fun h1 hc' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hA := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vr m' h01 hwf' hExt).1 rfl hc' (by framecalc using hA)
  · subst h0
    have hA := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vr m' h01 hwf' hExt).2 rfl (by framecalc using hA)

theorem q_acb_mul_arb_disj_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr dstPtr xPtr cPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx : AcbVal} {vc : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {wpArg : Arg Val i64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMul : Γ.Has "acb_mul_arb" acbMulArbFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
      AcbAt st xPtr vx ⋆ ArbAt st cPtr vc ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u r, vx.contains u → vc.contains r → vr.contains (u.1 * r, u.2 * r)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vr ⋆
         AcbAt st' xPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
         AcbAt st' xPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_mul_arb"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var xPtr, Arg.var cPtr, wpArg, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vc, R, hwf, hc, hs, hfit, by framecalc using hAcb,
    fun rc st' vr m' h01 hwf' hExt => ⟨fun h1 hc' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hA := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vr m' h01 hwf' hExt).1 rfl hc' (by framecalc using hA)
  · subst h0
    have hA := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vr m' h01 hwf' hExt).2 rfl (by framecalc using hA)

theorem q_select_sqfree_disj_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 ufPtr zPtr rzPtr : BitVec 64}
    {c0 allocUf allocRz : Nat} {st : PoolState} {ar : ArenaState} {Rz : FmpzPoly}
    {dUf dRz : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSel : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hNe : Rz ≠ []) (hRoot : evalZPolyC Rz z0 = (0, 0))
    (hCon : vz.contains z0) (hUniq : ∀ w, vz.contains w → evalZPolyC Rz w = (0, 0) → w = z0)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap ufPtr allocUf) dUf ⋆
      WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocUf' : Nat)
      (dUf' : BitVec 64 → Prop) (vz' : AcbVal) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dUf dUf' →
      (rc = 1#64 → ∀ Uf : FmpzPoly, Uf ≠ [] → evalZPolyC Uf z0 = (0, 0) →
        (∀ w, evalZPolyC Uf w = (0, 0) → evalZPolyC Rz w = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' ufPtr Uf allocUf') dUf' ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ AcbAt st' zPtr vz' ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
         WithDom (FmpzPolySlotCap ufPtr allocUf') dUf' ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ AcbSlot zPtr ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_select_sqfree_factor"
      (Arg.var ctxPtr, Arg.var ufPtr, Arg.var zPtr, Arg.var rzPtr, ()) k) m := by
  have hne : ufPtr ≠ rzPtr := by
    intro heq; subst heq
    have h1 := withDom_elim (by framecalc using hm :
      (WithDom (FmpzPolySlotCap ufPtr allocUf) dUf ⋆ _) m)
    have h2 := withDom_elim (by framecalc using h1 :
      (WithDom (FmpzPolyAtCap st ufPtr Rz allocRz) dRz ⋆ _) m)
    obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack (by framecalc using h2 :
      (FmpzPolySlotCap ufPtr allocUf ⋆ _) m)
    obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack (by framecalc using hu1 :
      (FmpzPolyAtCap st ufPtr Rz allocRz ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 ufPtr c1 ⋆ cell64 ufPtr c2 ⋆ _) m) rfl
  refine wp_call_spec hSel ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Rz, allocUf, allocRz, dUf, dRz,
    vz, z0, R, hwf, hwfAr, hNe, hRoot, hCon, hUniq,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' allocUf' dUf' vz' m' h01 hwf' hExt hwfAr' hExtAr' hCons =>
      ⟨fun h1 Uf hUne hUrt hUsub _ _ hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    exact (hK 1#64 st' ar' allocUf' dUf' vz' m' h01 hwf' hExt hwfAr' hExtAr' hCons).1
      rfl Uf hUne hUrt hUsub (by framecalc using hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    exact (hK 0#64 st' ar' allocUf' dUf' vz' m' h01 hwf' hExt hwfAr' hExtAr' hCons).2
      rfl (by framecalc using hm')

theorem q_poly_unscale_inplace_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 ufPtr scH : BitVec 64} {c0 allocUf : Nat}
    {st : PoolState} {ar : ArenaState} {F : FmpzPoly} {sc : Int} {dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hUnsc : Γ.Has "qqbar_poly_unscale" qqbarPolyUnscaleSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hScNe : sc ≠ 0) (hScD : BigInt.Denotes st scH sc)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolyAtCap st ufPtr F allocUf) dUf ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocUf' : Nat)
      (dUf' : BitVec 64 → Prop) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dUf dUf' →
      (rc = 1#64 → ∀ Out : FmpzPoly, (F ≠ [] → Out ≠ []) →
        (∀ z, evalZPolyC Out z = (0, 0) ↔
          evalZPolyC F (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' ufPtr Out allocUf') dUf' ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
         WithDom (FmpzPolySlotCap ufPtr allocUf') dUf' ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_unscale"
      (Arg.var polyPtr, Arg.var ufPtr, Arg.var ufPtr, Arg.var scH, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hUnsc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, F, sc, allocUf, allocUf, dUf, dUf, _, hwf, hwfAr, hScNe, hScD,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hPoly,
    fun rc st' ar' allocUf' dUf' m' h01 hwf' hExt hwfAr' hExtAr' hCons _ =>
      ⟨fun h1 Out hNe hIff hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆ _) m')
    exact (hK 1#64 st' ar' allocUf' dUf' m' h01 hwf' hExt hwfAr' hExtAr' hCons).1
      rfl Out hNe hIff (by framecalc using hC)
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆ _) m')
    exact (hK 0#64 st' ar' allocUf' dUf' m' h01 hwf' hExt hwfAr' hExtAr' hCons).2
      rfl (by framecalc using hC)

theorem q_composed_op_monic_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 rzPtr paPtr pbPtr isMul : BitVec 64}
    {c0 cap allocA allocB : Nat} {st : PoolState} {ar : ArenaState} {PA PB : FmpzPoly}
    {dRz dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has "fmpz_poly_composed_op_monic" fmpzPolyComposedOpMonicPtrsSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hA2 : 2 ≤ PA.length) (hB2 : 2 ≤ PB.length)
    (hALd : zPolyLead PA = 1) (hBLd : zPolyLead PB = 1)
    (hProdLt : (PA.length - 1) * (PB.length - 1) < 2 ^ 56)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
      WithDom (FmpzPolyAtCap st paPtr PA allocA) dA ⋆
      WithDom (FmpzPolyAtCap st pbPtr PB allocB) dB ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, Rz.length = (PA.length - 1) * (PB.length - 1) + 1 →
        zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (if isMul = 0#64
            then kroneckerSumSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
              (companionMatSpec (PB.map fun c : Int => (c : Rat)))
            else kroneckerProdSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
              (companionMatSpec (PB.map fun c : Int => (c : Rat)))) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' rzPtr Rz cap) dRz ⋆
         WithDom (FmpzPolyAtCap st' paPtr PA allocA) dA ⋆
         WithDom (FmpzPolyAtCap st' pbPtr PB allocB) dB ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
         WithDom (FmpzPolyAtCap st' paPtr PA allocA) dA ⋆
         WithDom (FmpzPolyAtCap st' pbPtr PB allocB) dB ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "fmpz_poly_composed_op_monic"
      (Arg.var polyPtr, Arg.var rzPtr, Arg.var paPtr, Arg.var pbPtr, Arg.var isMul, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, PA, PB, cap, allocA, allocB, dRz, dA, dB, _,
    hwf, hwfAr, hA2, hB2, hALd, hBLd, hProdLt, by framecalc using hPoly,
    fun rc st' m' h01 hwf' hExt => ⟨fun h1 Rz hL hLd hCh hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Rz hL hLd hCh (by framecalc using hC)
  · subst h0
    have hC := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hC)

theorem q_bi_gcd_step {rs : List Ty} {Γ : Env} {poolPtr aH bH : BitVec 64} {st : PoolState}
    {za zb : Int} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hwf : st.Wf)
    (hA : BigInt.Denotes st aH za) (hB : BigInt.Denotes st bH zb)
    (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int)) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_gcd"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, ()) k) m := by
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
  exact ⟨st, za, zb, R, hwf, hA, hB, hm, fun res st' m' hwf' hExt hres hm' =>
    hK res st' m' hwf' hExt hres hm'⟩

theorem q_bi_divmod_null_step {rs : List Ty} {Γ : Env} {poolPtr aH bH : BitVec 64} {st : PoolState}
    {za zb : Int} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) (hwf : st.Wf)
    (hA : BigInt.Denotes st aH za) (hB : BigInt.Denotes st bH zb)
    (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (qh : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (qh = 0#64 ∨ (zb ≠ 0 ∧ BigInt.Denotes st' qh (za.ediv zb))) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (qh, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, Arg.imm 0, ()) k) m := by
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  have hm0 : (BiPool.At poolPtr st ⋆ optCell64 0#64 0#64 ⋆ R) m := by
    unfold optCell64; simp only [↓reduceIte]; framecalc using hm
  refine ⟨st, za, zb, 0#64, R, hwf, hA, hB, hm0, fun qh rh st' m' hwf' hExt hres hm' => ?_⟩
  unfold optCell64 at hm'; simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm'
  exact hK qh st' m' hwf' hExt
    (hres.imp_right fun ⟨hzb, hq, _⟩ => ⟨hzb, hq⟩) (by framecalc using hm')

/-! ## 2. Composed-Op `QqbarBinDom` Helpers -/

theorem q_carve_acb5_arb1 {s0 zwPtr scPtr : BitVec 64} {u2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hm : (region s0 u2 ⋆ R) m) :
    (AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆ ArbSlot scPtr ⋆ R) m := by
  subst u2 zwPtr scPtr
  have h0 : (region s0 320 ⋆ region (s0 + 320#64) 120 ⋆ R) m := by
    rw [show (440 : Nat) = 320 + 120 by decide, region_split (by decide)] at hm; framecalc using hm
  have h4 := q_carve_acb4 (p := s0) (m := m) (by framecalc using h0)
  have h1 : (region (s0 + 320#64) 80 ⋆ region ((s0 + 320#64) + 80#64) 40 ⋆
      AcbSlot s0 ⋆ AcbSlot (s0 + 80#64) ⋆ AcbSlot (s0 + 160#64) ⋆ AcbSlot (s0 + 240#64) ⋆ R) m := by
    rw [show (120 : Nat) = 80 + 40 by decide, region_split (by decide)] at h4; framecalc using h4
  rw [show (s0 + 320#64) + 80#64 = s0 + 400#64 by bv_omega] at h1
  have ha4 := sep_mono (P' := AcbSlot (s0 + 320#64)) (fun _ h => q_region80_to_acbSlot h)
    (by framecalc using h1 : (region (s0 + 320#64) 80 ⋆ _) m)
  have hsc := sep_mono (P' := ArbSlot (s0 + 400#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using ha4 : (region (s0 + 400#64) 40 ⋆ _) m)
  framecalc using hsc

theorem q_rejoin_acb5_arb1 {s0 zwPtr scPtr : BitVec 64} {u2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hm : (AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆ ArbSlot scPtr ⋆ R) m) :
    (region s0 u2 ⋆ R) m := by
  subst u2 zwPtr scPtr
  have h4 := q_rejoin_acb4 (p := s0) (m := m) (by framecalc using hm)
  have hr4 := sep_mono (P' := region (s0 + 320#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using h4 : (AcbSlot (s0 + 320#64) ⋆ _) m)
  have hrS := sep_mono (P' := region (s0 + 400#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using hr4 : (ArbSlot (s0 + 400#64) ⋆ _) m)
  have h120 : (region (s0 + 320#64) 120 ⋆ region s0 320 ⋆ R) m := by
    rw [show (120 : Nat) = 80 + 40 by decide, region_split (by decide),
      show (s0 + 320#64) + 80#64 = s0 + 400#64 by bv_omega]; framecalc using hrS
  rw [show (440 : Nat) = 320 + 120 by decide, region_split (by decide)]; framecalc using h120

theorem q_cov5 {ar0 ar1 ar2 ar3 ar4 ar5 : ArenaState}
    {dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    (hwf0 : ar0.Wf) (hE1 : ar0.clearRetired.Extends ar1) (hE2 : ar1.Extends ar2)
    (hE3 : ar2.Extends ar3) (hE4 : ar3.Extends ar4) (hE5 : ar4.Extends ar5)
    (hwf2 : ar2.Wf) (hwf3 : ar3.Wf) (hwf4 : ar4.Wf) (hwf5 : ar5.Wf)
    (hC1 : ar0.clearRetired.Conserves ar1 (fun _ => False) dPa)
    (hC2 : ar1.Conserves ar2 (fun _ => False) dPb)
    (hC3 : ar2.Conserves ar3 (fun _ => False) dRz)
    (hC4 : ar3.Conserves ar4 (fun _ => False) dRad)
    (hC5 : ar4.Conserves ar5 (fun _ => False) dUf) :
    ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j := by
  have hc1 : ∀ j, (dPa j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j := fun j => by
    simpa [ArenaState.Delta, ArenaState.clearRetired] using hC1 j
  have hc2 := q_arena_frame_conserve_new hwf0 hE1 hE2 hwf2 hC2 hc1
  have hc3 := q_arena_frame_conserve_new hwf0 (ArenaState.Extends.trans hE1 hE2) hE3 hwf3 hC3 hc2
  have hc4 := q_arena_frame_conserve_new hwf0
    (ArenaState.Extends.trans (ArenaState.Extends.trans hE1 hE2) hE3) hE4 hwf4 hC4 hc3
  have hc5 := q_arena_frame_conserve_new hwf0
    (ArenaState.Extends.trans (ArenaState.Extends.trans (ArenaState.Extends.trans hE1 hE2) hE3) hE4)
    hE5 hwf5 hC5 hc4
  intro j; simpa [or_left_comm, or_comm, or_assoc] using hc5 j

theorem q_bufs5_to_slots {paPtr pbPtr rzPtr radPtr ufPtr : BitVec 64} {nA nB nMN : Nat}
    {wsA wsB wsZ wsR wsU : List (BitVec 64)} {dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hA : wsA.length = nA) (hB : wsB.length = nB) (hZ : wsZ.length = nMN)
    (hR : wsR.length = nMN) (hU : wsU.length = nMN)
    (hm : (WithDom (FmpzPolyBufAt paPtr 0 wsA) dPa ⋆ WithDom (FmpzPolyBufAt pbPtr 0 wsB) dPb ⋆
      WithDom (FmpzPolyBufAt rzPtr 0 wsZ) dRz ⋆ WithDom (FmpzPolyBufAt radPtr 0 wsR) dRad ⋆
      WithDom (FmpzPolyBufAt ufPtr 0 wsU) dUf ⋆ R) m) :
    (WithDom (FmpzPolySlotCap paPtr nA) dPa ⋆ WithDom (FmpzPolySlotCap pbPtr nB) dPb ⋆
      WithDom (FmpzPolySlotCap rzPtr nMN) dRz ⋆ WithDom (FmpzPolySlotCap radPtr nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆ R) m := by
  have sA := withDom_mono_pred (P' := FmpzPolySlotCap paPtr nA)
    (fun _ h => hA ▸ fmpzPolyBufAt_to_slotCap h)
    (by framecalc using hm : (WithDom (FmpzPolyBufAt paPtr 0 wsA) dPa ⋆ _) m)
  have sB := withDom_mono_pred (P' := FmpzPolySlotCap pbPtr nB)
    (fun _ h => hB ▸ fmpzPolyBufAt_to_slotCap h)
    (by framecalc using sA : (WithDom (FmpzPolyBufAt pbPtr 0 wsB) dPb ⋆ _) m)
  have sZ := withDom_mono_pred (P' := FmpzPolySlotCap rzPtr nMN)
    (fun _ h => hZ ▸ fmpzPolyBufAt_to_slotCap h)
    (by framecalc using sB : (WithDom (FmpzPolyBufAt rzPtr 0 wsZ) dRz ⋆ _) m)
  have sR := withDom_mono_pred (P' := FmpzPolySlotCap radPtr nMN)
    (fun _ h => hR ▸ fmpzPolyBufAt_to_slotCap h)
    (by framecalc using sZ : (WithDom (FmpzPolyBufAt radPtr 0 wsR) dRad ⋆ _) m)
  have sU := withDom_mono_pred (P' := FmpzPolySlotCap ufPtr nMN)
    (fun _ h => hU ▸ fmpzPolyBufAt_to_slotCap h)
    (by framecalc using sR : (WithDom (FmpzPolyBufAt ufPtr 0 wsU) dUf ⋆ _) m)
  framecalc using sU

theorem q_bin_smart_scale_x {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSS : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hPxGe2 : 2 ≤ Px.length)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (scH : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (scH = 0#64 ∨ ∃ sc : Int, sc ≠ 0 ∧ BigInt.Denotes st' scH sc ∧
        (∀ j, 1 ≤ j → j ≤ Px.length - 1 →
          Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow sc j)) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
      wp Γ Q X (k (scH, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_smart_scale"
      (Arg.var polyPtr, Arg.var xPtr, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ _) m)
  refine q_smart_scale_step hSS hwf hwfAr hPxGe2 (by framecalc using hmSp)
    (fun scH st' m' hwf' hExt hsc hm' => ?_)
  have hE' := withDom_mono_pred (P' := AcbAt st' (xPtr + 24#64) encX)
    (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
  have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
    (by framecalc using hE' : (RF st ⋆ _) m')
  have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
    (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
  have hIso' := q_withDom_congr (fun j => (hd0 j).symm) hIso
  have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆ R) m'
    (by framecalc using hIso')
  exact hK scH st' m' hwf' hExt hsc (by framecalc using hPre)

theorem q_bin_smart_scale_y {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSS : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hPyGe2 : 2 ≤ Py.length)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (scH : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (scH = 0#64 ∨ ∃ sc : Int, sc ≠ 0 ∧ BigInt.Denotes st' scH sc ∧
        (∀ j, 1 ≤ j → j ≤ Py.length - 1 →
          Py.getD (Py.length - 1) 0 ∣ Py.getD (Py.length - 1 - j) 0 * polyIntPow sc j)) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
       QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
      wp Γ Q X (k (scH, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_smart_scale"
      (Arg.var polyPtr, Arg.var yPtr, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st yPtr Py zy) d0 ⋆ _) m)
  refine q_smart_scale_step hSS hwf hwfAr hPyGe2 (by framecalc using hmSp)
    (fun scH st' m' hwf' hExt hsc hm' => ?_)
  have hE' := withDom_mono_pred (P' := AcbAt st' (yPtr + 24#64) encY)
    (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
  have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
    (by framecalc using hE' : (RF st ⋆ _) m')
  have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
    (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
  have hIso' := q_withDom_congr (fun j => (hd0 j).symm) hIso
  have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆ R) m'
    (by framecalc using hIso')
  exact hK scH st' m' hwf' hExt hsc (by framecalc using hPre)

theorem q_bin_make_monic_x {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr dstPtr scH : BitVec 64}
    {c0 cap : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {sc : Int} {dRes dX dY dDst : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMM : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hPxGe2 : 2 ≤ Px.length) (hCap : Px.length ≤ cap)
    (hScNe : sc ≠ 0) (hScD : BigInt.Denotes st scH sc)
    (hDvd : ∀ j, 1 ≤ j → j ≤ Px.length - 1 →
      Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow sc j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Mp : FmpzPoly, zPolyIsNormal Mp → Mp.length = Px.length → zPolyLead Mp = 1 →
        (evalZPolyC Mp (CComplex.cMul (CReal.ofRat (sc : Rat), 0) zx) = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_make_monic_scaled"
      (Arg.var polyPtr, Arg.var dstPtr, Arg.var xPtr, Arg.var scH, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ _) m)
  refine q_make_monic_scaled_step hMM hwf hwfAr hPxGe2 hCap hScNe hScD hDvd
    (by framecalc using hmSp)
    (fun rc st' m' h01 hwf' hExt => ⟨fun h1 Mp hL hLd hIff hm' => ?_, fun h0 hm' => ?_⟩)
  · subst h1
    have hNorm : zPolyIsNormal Mp := by
      obtain ⟨_, _, _, hn, _, _, _, _, _⟩ := fmpzPolyAtCap_unpack (withDom_elim
        (by framecalc using hm' : (WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆ _) m'))
      exact hn
    have hE' := withDom_mono_pred (P' := AcbAt st' (xPtr + 24#64) encX)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
      WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Mp hNorm hL hLd ((hIff zx).mpr hev)
      (by framecalc using hPre)
  · subst h0
    have hE' := withDom_mono_pred (P' := AcbAt st' (xPtr + 24#64) encX)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hPre)

theorem q_bin_make_monic_y {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr dstPtr scH : BitVec 64}
    {c0 cap : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {sc : Int} {dRes dX dY dDst : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMM : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hPyGe2 : 2 ≤ Py.length) (hCap : Py.length ≤ cap)
    (hScNe : sc ≠ 0) (hScD : BigInt.Denotes st scH sc)
    (hDvd : ∀ j, 1 ≤ j → j ≤ Py.length - 1 →
      Py.getD (Py.length - 1) 0 ∣ Py.getD (Py.length - 1 - j) 0 * polyIntPow sc j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Mp : FmpzPoly, zPolyIsNormal Mp → Mp.length = Py.length → zPolyLead Mp = 1 →
        (evalZPolyC Mp (CComplex.cMul (CReal.ofRat (sc : Rat), 0) zy) = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_make_monic_scaled"
      (Arg.var polyPtr, Arg.var dstPtr, Arg.var yPtr, Arg.var scH, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st yPtr Py zy) d0 ⋆ _) m)
  refine q_make_monic_scaled_step hMM hwf hwfAr hPyGe2 hCap hScNe hScD hDvd
    (by framecalc using hmSp)
    (fun rc st' m' h01 hwf' hExt => ⟨fun h1 Mp hL hLd hIff hm' => ?_, fun h0 hm' => ?_⟩)
  · subst h1
    have hNorm : zPolyIsNormal Mp := by
      obtain ⟨_, _, _, hn, _, _, _, _, _⟩ := fmpzPolyAtCap_unpack (withDom_elim
        (by framecalc using hm' : (WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆ _) m'))
      exact hn
    have hE' := withDom_mono_pred (P' := AcbAt st' (yPtr + 24#64) encY)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
      WithDom (FmpzPolyAtCap st' dstPtr Mp cap) dDst ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl Mp hNorm hL hLd ((hIff zy).mpr hev)
      (by framecalc using hPre)
  · subst h0
    have hE' := withDom_mono_pred (P' := AcbAt st' (yPtr + 24#64) encY)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hPre := hRepack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap dstPtr cap) dDst ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by framecalc using hPre)

theorem q_bin_acb_set_x {rs : List Ty} {Γ : Env}
    {resPtr xPtr yPtr dstPtr : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hwf : st.Wf)
    (hm : (AcbSlot dstPtr ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (encX : AcbVal) (m' : Mem 64), Px ≠ [] → evalZPolyC Px zx = (0, 0) →
      encX.contains zx → (∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
      (AcbAt st dstPtr encX ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dstPtr, Arg.var (xPtr + 24#64), ()) k) m := by
  obtain ⟨d0, RF, _, hmE, hRepack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ _) m)
  obtain ⟨hdEX, hmAc⟩ := q_withDom_acbAt_dom (by framecalc using hmSp :
    (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, encX, _, hwf, by framecalc using hmAc, fun m' hm' => ?_⟩
  have hEX' := q_acbAt_to_withDom hdEX
    (by framecalc using hm' : (AcbAt st (xPtr + 24#64) encX ⋆ _) m')
  have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hEX' :
    (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
  have hPre := hRepack st (AcbAt st dstPtr encX ⋆ R) m'
    (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
  exact hK encX m' hne hev hcon huniq (by framecalc using hPre)

theorem q_bin_acb_set_y {rs : List Ty} {Γ : Env}
    {resPtr xPtr yPtr dstPtr : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hwf : st.Wf)
    (hm : (AcbSlot dstPtr ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (encY : AcbVal) (m' : Mem 64), Py ≠ [] → evalZPolyC Py zy = (0, 0) →
      encY.contains zy → (∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy) →
      (AcbAt st dstPtr encY ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dstPtr, Arg.var (yPtr + 24#64), ()) k) m := by
  obtain ⟨d0, RF, _, hmE, hRepack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hne, hev, hcon, huniq, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st yPtr Py zy) d0 ⋆ _) m)
  obtain ⟨hdEY, hmAc⟩ := q_withDom_acbAt_dom (by framecalc using hmSp :
    (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, encY, _, hwf, by framecalc using hmAc, fun m' hm' => ?_⟩
  have hEY' := q_acbAt_to_withDom hdEY
    (by framecalc using hm' : (AcbAt st (yPtr + 24#64) encY ⋆ _) m')
  have hIso := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hEY' :
    (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
  have hPre := hRepack st (AcbAt st dstPtr encY ⋆ R) m'
    (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
  exact hK encY m' hne hev hcon huniq (by framecalc using hPre)

theorem q_bin_refine_x {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr resPtr xPtr yPtr zPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex} {enc : AcbVal}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hRef : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwf : st.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hCon : enc.contains zx) (hUniq : ∀ w, enc.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr enc ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (enc' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → enc'.contains zx → (∀ w, enc'.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr enc' ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zPtr, Arg.var xPtr, precArg, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hne, hev, hconX, huniqX, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ _) m)
  refine wp_call_spec hRef ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, enc, zx, _,
    hwf, hPxNe, hPxEv, hCon, hUniq, by framecalc using hmSp,
    fun rc st' enc' m' h01 hwf' hExt => ⟨fun h1 hCon' hUniq' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE' := withDom_mono_pred (P' := AcbAt st' (xPtr + 24#64) encX)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hconX huniqX (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hPre := hRepack st'
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr enc' ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 1#64 st' enc' m' h01 hwf' hExt).1 rfl hCon' hUniq' (by framecalc using hPre)
  · subst h0
    have hE' := withDom_mono_pred (P' := AcbAt st' (xPtr + 24#64) encX)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hconX huniqX (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hPre := hRepack st' (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 0#64 st' enc' m' h01 hwf' hExt).2 rfl (by framecalc using hPre)

theorem q_bin_refine_y {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr resPtr xPtr yPtr zPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex} {enc : AcbVal}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hRef : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwf : st.Wf) (hPyNe : Py ≠ []) (hPyEv : evalZPolyC Py zy = (0, 0))
    (hCon : enc.contains zy) (hUniq : ∀ w, enc.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr enc ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (enc' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → enc'.contains zy → (∀ w, enc'.contains w → evalZPolyC Py w = (0, 0) → w = zy) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr enc' ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zPtr, Arg.var yPtr, precArg, ()) k) m := by
  obtain ⟨d0, RF, hMono, hmE, hRepack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hne, hev, hconY, huniqY, hd0, hmSp⟩ := qqbarIsoAt_withDom_unpack
    (by framecalc using hmE : (WithDom (QqbarIsoAt st yPtr Py zy) d0 ⋆ _) m)
  refine wp_call_spec hRef ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Py, allocY, dPY, enc, zy, _,
    hwf, hPyNe, hPyEv, hCon, hUniq, by framecalc using hmSp,
    fun rc st' enc' m' h01 hwf' hExt => ⟨fun h1 hCon' hUniq' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE' := withDom_mono_pred (P' := AcbAt st' (yPtr + 24#64) encY)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hconY huniqY (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hPre := hRepack st'
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr enc' ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 1#64 st' enc' m' h01 hwf' hExt).1 rfl hCon' hUniq' (by framecalc using hPre)
  · subst h0
    have hE' := withDom_mono_pred (P' := AcbAt st' (yPtr + 24#64) encY)
      (fun _ h => q_acbAt_mono hExt h)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRF' := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hE' : (RF st ⋆ _) m')
    have hIso := qqbarIsoAt_withDom_pack hne hev hconY huniqY (by framecalc using hRF' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hPre := hRepack st' (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆ R) m'
      (by have h' := q_withDom_congr (fun j => (hd0 j).symm) hIso; framecalc using h')
    exact (hK 0#64 st' enc' m' h01 hwf' hExt).2 rfl (by framecalc using hPre)

theorem q_bin_frame_fail_release
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st0 stF : PoolState} {ar0 arF : ArenaState} {Px Py : FmpzPoly} {zx zy zr : CComplex}
    {dRes dX dY dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfAr : ar0.Wf) (hwfArF : arF.Wf)
    (hExtArF : ar0.clearRetired.Extends arF)
    (hcov : ∀ j, (dDead j ∨ arF.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j)
    (hm0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
      MemDom dDead ⋆ QqbarBinDomPre stF resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
          Q (0#64, ()) m')) :
    storeOk mF i64 (arenaPtr + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar0) (m := mF)
    hwfArF hExtArF.1 hExtArF.2.1 hExtArF.2.2.1 hcov (by framecalc using hm0)
  refine ⟨hokRel, ?_⟩
  generalize hmR : storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top) = mR at hmRel ⊢
  have hF := q_binDom_pre_to_fail (by framecalc using hmRel :
    (QqbarBinDomPre stF resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mR)
  exact (hQ 0#64 stF ar0 dRes mR (Or.inl rfl) hwfF hExt0F hwfAr
    (ArenaState.Extends.refl ar0) (ArenaState.Conserves.refl ar0 dRes)).2 rfl
    (by framecalc using hF)

theorem q_bin_commit_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr srcPtr : BitVec 64}
    {scrCap allocR : Nat} {st : PoolState} {ar arF : ArenaState} {Pr : FmpzPoly}
    {dPR dSrc dFrame : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hwfSt : st.Wf) (hwfArF : arF.Wf) (hwfAr : ar.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hcov : ∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
      WithDom (FmpzPolyAt st srcPtr Pr) dSrc ⋆ MemDom dFrame ⋆ MemDom ar.retired ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (arOut : ArenaState) (allocR' : Nat) (dPR' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → arOut.Wf → ar.Extends arOut → ar.Conserves arOut dPR dPR' →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arOut scrPtr scrCap ⋆
         WithDom (FmpzPolyAtCap st resPtr Pr allocR') dPR' ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ MemDom ar.retired ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var srcPtr,
       Arg.var (BitVec.ofNat 64 ar.top), ()) k) m := by
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    have h1 := hwfAr.1; have h2 := hwfAr.2.1; have h3 := hwfAr.2.2.2.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have harSavedEq : ArenaState.mk arF.bufPtr (BitVec.ofNat 64 ar.top).toNat arF.cap
      (fun _ => False) = ar.clearRetired := by
    simp only [ArenaState.clearRetired, hExtF.1, hExtF.2.1, htopNat]
  refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, arF, Pr, allocR, dPR, dFrame,
    MemDom ar.retired ⋆ R, hwfSt, hwfArF, by rw [htopNat]; exact hExtF.2.2.1,
    by rw [htopNat]; exact hwfAr.2.2.1,
    Or.inl ⟨dSrc, fun j => by rw [hExtF.1, htopNat]; exact hcov j, by framecalc using hm⟩,
    fun rc ar1 alloc1 dPR1 m1 h01 hwf1 hExt1 hCons1 _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hEq1 hEqD hm1 => ?_⟩⟩
  · subst h1; rw [harSavedEq] at hExt1 hCons1
    obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := q_qqbarCtxPtrs_reattach_retired hwf1 hExt1 hCons1
      (by framecalc using hm1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m1)
    exact (hK 1#64 arOut alloc1 dPR1 m1 h01).1 rfl hwfO hExtO hConsO (by framecalc using hmO)
  · subst h0; rw [harSavedEq] at hEq1 hm1
    exact (hK 0#64 ar.clearRetired allocR dPR m1 h01).2 rfl (by framecalc using hm1)

theorem q_bin_tail_simplify {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 allocR' : Nat}
    {st0 stF : PoolState} {ar0 arOut : ArenaState} {Px Py Pr : FmpzPoly} {zx zy zr : CComplex}
    {vRes : AcbVal} {dRes dPR dPR' dER dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSimp : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfO : arOut.Wf) (hExtO : ar0.Extends arOut)
    (hConsO : ar0.Conserves arOut dPR dPR')
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConR : vRes.contains zr)
    (hUniqR : ∀ w, vRes.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j)
    (hmC : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
      QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R) m1)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_simplify_poly"
      (Arg.var ctxPtr, Arg.var resPtr, ()) k) m1 := by
  have hConsRes : ar0.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  have hiso := qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR (by framecalc using hmC :
    (WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ _) m1)
  refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stF, arOut, Pr, zr,
    fun j => dPR' j ∨ dER j, QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R,
    hwfF, hwfO, by framecalc using hiso,
    fun rcS stS arS dResS mS _ hwfS hExtFS hwfArS hExtArS hConsS =>
      ⟨fun h1S PrS hmS => ?_, fun h0S hmS => ?_⟩⟩
  · subst h1S
    have hRestS := sep_mono (P' := QqbarBinDomRest stS resPtr xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarBinDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ _) mS)
    exact hK 1#64 mS ((hQ 1#64 stS arS dResS mS (Or.inr rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS (ArenaState.Extends.trans hExtO hExtArS)
      (ArenaState.Conserves.trans hExtO hExtArS hwfArS hConsRes hConsS)).1 rfl PrS
      (by unfold QqbarBinDomPost; framecalc using hRestS))
  · subst h0S
    have hRestS := sep_mono (P' := QqbarBinDomRest stS resPtr xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarBinDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ _) mS)
    exact hK 0#64 mS ((hQ 0#64 stS arS dResS mS (Or.inl rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS (ArenaState.Extends.trans hExtO hExtArS)
      (ArenaState.Conserves.trans hExtO hExtArS hwfArS hConsRes hConsS)).2 rfl
      (by unfold QqbarBinDomFail; framecalc using hRestS))

theorem q_bin_commit0_fail
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 allocR : Nat}
    {st0 stF : PoolState} {ar0 : ArenaState} {Px Py : FmpzPoly} {zx zy zr : CComplex}
    {vRes : AcbVal} {dRes dPR dER dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]}
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfAr : ar0.Wf)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j)
    (hmC : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar0.clearRetired s0 c0 ⋆
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ MemDom ar0.retired ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
      QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
          Q (0#64, ()) m')) : Q (0#64, ()) m1 := by
  obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := q_qqbarCtxPtrs_reattach_retired
    (ArenaState.Wf.clearRetired hwfAr) (ArenaState.Extends.refl ar0.clearRetired)
    (ArenaState.Conserves.refl ar0.clearRetired dPR)
    (by framecalc using hmC :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar0.clearRetired s0 c0 ⋆
        MemDom ar0.retired ⋆ _) m1)
  have hSlotE := q_withDom_acbSlot_of_at (by framecalc using hmO :
    (WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ _) m1)
  have hQslot := qqbarSlot_withDom_pack (by framecalc using hSlotE :
    (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m1)
  have hQslot' := q_withDom_congr (fun j => (hdRes j).symm) hQslot
  have hConsRes : ar0.Conserves arOut dRes dRes :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun j => (hdRes j).symm)
      (q_conserves_or_right hConsO)
  exact (hQ 0#64 stF arOut dRes m1 (Or.inl rfl) hwfF hExt0F hwfO hExtO hConsRes).2 rfl
    (by unfold QqbarBinDomFail; framecalc using hQslot')

theorem q_comp_op_loop_cert {Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {encX encY vOp vSc vD : AcbVal} {isMul : BitVec 64}
    (hzr : zr = if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy)
    (hConX : encX.contains zx) (hConY : encY.contains zy)
    (hvOp : ∀ u v, encX.contains u → encY.contains v →
      vOp.contains (if isMul = 0#64 then CComplex.cAdd u v else CComplex.cMul u v))
    (hvSc : ∀ u y, vOp.contains u → ArbVal.contains y (.ball (RatBall.point (scZ : Rat))) →
      vSc.contains (u.1 * y, u.2 * y))
    (hvD : ∀ u, vSc.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u))
    (hDNe0 : ¬ vD.contains (0, 0))
    (hRadIff : ∀ z, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0))
    (hRzRoot : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0)) :
    vOp.contains zr ∧
    (∀ u, vOp.contains u →
      vSc.contains (u.1 * CReal.ofRat (scZ : Rat), u.2 * CReal.ofRat (scZ : Rat))) ∧
    vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
    (∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
      w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) := by
  have hConOp : vOp.contains zr := by rw [hzr]; exact hvOp zx zy hConX hConY
  have hPtSc : ArbVal.contains (CReal.ofRat (scZ : Rat)) (.ball (RatBall.point (scZ : Rat))) := by
    unfold ArbVal.contains RatBall.point CReal.inBall; dsimp only
    rw [show (scZ : Rat) - 0 = (scZ : Rat) by grind, show (scZ : Rat) + 0 = (scZ : Rat) by grind]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  have hMulBox : ∀ u, vOp.contains u →
      vSc.contains (u.1 * CReal.ofRat (scZ : Rat), u.2 * CReal.ofRat (scZ : Rat)) :=
    fun u hu => hvSc u _ hu hPtSc
  have hConSc : vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) := by
    rw [← q_cComplex_mul_scale (scZ : Rat) zr]; exact hMulBox zr hConOp
  exact ⟨hConOp, hMulBox, hConSc,
    q_rad_deriv_isolates_rz hRadIff hConSc hRzRoot hvD hDNe0⟩

theorem q_bin_acb_set_res {rs : List Ty} {Γ : Env}
    {resPtr xPtr yPtr srcPtr : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {vRes : AcbVal} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hwf : st.Wf)
    (hm : (AcbAt st srcPtr vRes ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (allocR : Nat) (dPR dER : BitVec 64 → Prop) (m' : Mem 64),
      (∀ j, dRes j ↔ dPR j ∨ dER j) →
      (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ WithDom (AcbAt st (resPtr + 24#64) vRes) dER ⋆
       AcbAt st srcPtr vRes ⋆ QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var (resPtr + 24#64), Arg.var srcPtr, ()) k) m := by
  have hF := q_binDom_pre_to_fail (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  unfold QqbarBinDomFail at hF
  obtain ⟨allocR, dPR, dER, hdRes, hmSp⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hF : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  refine q_unary_acb_set_res hAcbSet hwf (by framecalc using hmSp) (fun m' hm' =>
    hK allocR dPR dER m' hdRes (by framecalc using hm'))

theorem q_4dom_merge {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ R) m) :
    (MemDom (fun j => d1 j ∨ d2 j ∨ d3 j ∨ d4 j) ⋆ R) m := by
  have h1 := q_memDom_or_sep (by framecalc using hm : (MemDom d3 ⋆ MemDom d4 ⋆ _) m)
  have h2 := q_memDom_or_sep (by framecalc using h1 :
    (MemDom d2 ⋆ MemDom (fun j => d3 j ∨ d4 j) ⋆ _) m)
  have h3 := q_memDom_or_sep (by framecalc using h2 :
    (MemDom d1 ⋆ MemDom (fun j => d2 j ∨ d3 j ∨ d4 j) ⋆ _) m)
  framecalc using h3

theorem q_5dom_merge {d1 d2 d3 d4 d5 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ MemDom d5 ⋆ R) m) :
    (MemDom (fun j => d1 j ∨ d2 j ∨ d3 j ∨ d4 j ∨ d5 j) ⋆ R) m := by
  have h1 := q_4dom_merge (by framecalc using hm :
    (MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ MemDom d5 ⋆ _) m)
  have h2 := q_memDom_or_sep (by framecalc using h1 :
    (MemDom d1 ⋆ MemDom (fun j => d2 j ∨ d3 j ∨ d4 j ∨ d5 j) ⋆ _) m)
  framecalc using h2

end

#assert_std3 qqbar_binop_wp
#assert_std3 qqbar_derived_binop_wp

end LeanQbe.T.Examples.Flint.Proofs
