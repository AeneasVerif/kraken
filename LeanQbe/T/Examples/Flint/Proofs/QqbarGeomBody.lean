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
# Helper Definitions & Lemmas for `Proofs/QqbarGeom.lean`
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

theorem region_carve_hull_frame {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ region (p + 48#64) 64 ⋆ R) m) :
    (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆
     MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ MagSlot (p + 80#64) ⋆ MagSlot (p + 96#64) ⋆ R) m :=
       by
  have hm' : (region p (24 + 24) ⋆ region (p + 48#64) (32 + 32) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have ha0 := sep_mono (P' := ArfSlot p) (fun _ h => region24_to_arfSlot h)
    (by framecalc using hm' : (region p 24 ⋆ _) m)
  have ha1 := sep_mono (P' := ArfSlot (p + 24#64)) (fun _ h => region24_to_arfSlot h)
    (by framecalc using ha0 : (region (p + 24#64) 24 ⋆ _) m)
  have ha2 : (region (p + 48#64) (32 + 32) ⋆ (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ R)) m := by
    framecalc using ha1
  rw [region_split (by decide)] at ha2
  have hm0 := region_split_two_mag (by framecalc using ha2 : (region (p + 48#64) 32 ⋆ _) m)
  have hm1 := region_split_two_mag
    (by rw [show p + 48#64 + 32#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl] at hm0
        framecalc using hm0 : (region (p + 80#64) 32 ⋆ _) m)
  rw [show p + 48#64 + 16#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
      show p + 80#64 + 16#64 = p + 96#64 by rw [BitVec.add_assoc]; rfl] at hm1
  framecalc using hm1

theorem region_collapse_hull_frame {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ MagSlot (p + 80#64) ⋆ MagSlot (p + 96#64) ⋆
        R) m) :
    (region p 112 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 24) (fun _ h => arfSlot_to_region24 h)
    (by framecalc using hm : (ArfSlot p ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 24#64) 24) (fun _ h => arfSlot_to_region24 h)
    (by framecalc using r0 : (ArfSlot (p + 24#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 48#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using r1 : (MagSlot (p + 48#64) ⋆ _) m)
  have r3 := sep_mono (P' := region (p + 64#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using r2 : (MagSlot (p + 64#64) ⋆ _) m)
  have r4 := sep_mono (P' := region (p + 80#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using r3 : (MagSlot (p + 80#64) ⋆ _) m)
  have r5 := sep_mono (P' := region (p + 96#64) 16) (fun _ h => magSlot_to_region16 h)
    (by framecalc using r4 : (MagSlot (p + 96#64) ⋆ _) m)
  have m1 := region_merge_step (m := m) (a := 24) (b := 24) (by decide)
    (by framecalc using r5 : (region p 24 ⋆ region (p + 24#64) 24 ⋆ _) m)
  have hp64 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hp96 : p + 80#64 + 16#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  have hp80 : p + 48#64 + 32#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  rw [← hp64] at m1
  have m2 := region_merge_step (m := m) (a := 16) (b := 16) (by decide)
    (by framecalc using m1 : (region (p + 48#64) 16 ⋆ region (p + 48#64 + 16#64) 16 ⋆ _) m)
  rw [← hp96] at m2
  have m3 := region_merge_step (m := m) (a := 16) (b := 16) (by decide)
    (by framecalc using m2 : (region (p + 80#64) 16 ⋆ region (p + 80#64 + 16#64) 16 ⋆ _) m)
  rw [← hp80] at m3
  have m4 := region_merge_step (m := m) (a := 32) (b := 32) (by decide)
    (by framecalc using m3 : (region (p + 48#64) 32 ⋆ region (p + 48#64 + 32#64) 32 ⋆ _) m)
  have m5 := region_merge_step (m := m) (a := 48) (b := 64) (by decide)
    (by framecalc using m4 : (region p 48 ⋆ region (p + 48#64) 64 ⋆ _) m)
  framecalc using m5

theorem arb_hull_finish_sound {bx by_ : RatBall} {sm dm : ArfVal}
    {es ed v1 v2 v3 es2 m0 m1 m2 : Option Rat} {br1 br2 : RatBall}
    (hSum : ArfRatErrCovers (bx.mid + by_.mid) sm es)
    (hDiff : ArfRatErrCovers (bx.mid - by_.mid) dm ed)
    (hv1 : magLe dm.absMagOpt v1)
    (hv2 : magLe (magAddOpt v1 ed) v2)
    (hv3 : magLe (magMul2ExpOpt v2 (BitVec.ofInt 64 (-1)).toInt) v3)
    (hes2 : magLe (magMul2ExpOpt es (BitVec.ofInt 64 (-1)).toInt) es2)
    (hm0x : magLe (some bx.rad) m0) (hm0y : magLe (some by_.rad) m0)
    (hm1 : magLe (magAddOpt m0 v3) m1)
    (hm2 : magLe (magAddOpt m1 es2) m2)
    (hMulFin : (ArbVal.ball br1).isFinite = true →
      (match sm with | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet).isFinite = true)
    (hMulMid : ∀ bx0 : RatBall,
      (match sm with | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet) = .ball bx0 →
      br1.mid = bx0.mid * dyadicVal 1 (BitVec.ofInt 64 (-1)).toInt)
    (hmidEq : br2.mid = br1.mid) (hm2Eq : m2 = some br2.rad) :
    (∀ r : CReal, CReal.inBall r bx → CReal.inBall r br2) ∧
    (∀ r : CReal, CReal.inBall r by_ → CReal.inBall r br2) := by
  rw [hm2Eq] at hm2
  obtain ⟨m1v, es2v, hm1Eq, hes2Eq, hm2Le⟩ := magAddOpt_some_le hm2
  rw [hm1Eq] at hm1; rw [hes2Eq] at hes2
  obtain ⟨m0v, v3v, hm0Eq, hv3Eq, hm1Le⟩ := magAddOpt_some_le hm1
  obtain ⟨esv, hesEq, hes2Le⟩ := magMul2Exp_neg1_le hes2
  rw [hm0Eq] at hm0x hm0y; rw [hv3Eq] at hv3
  obtain ⟨v2v, hv2Eq, hv3Le⟩ := magMul2Exp_neg1_le hv3
  rw [hv2Eq] at hv2
  obtain ⟨v1v, edv, hv1Eq, hedEq, hv2Le⟩ := magAddOpt_some_le hv2
  rw [hv1Eq] at hv1
  have hv1d : ∃ dVal : Rat, dm = .finite dVal ∧ dVal.abs ≤ v1v := by
    cases dm with
    | finite d => exact ⟨d, rfl, by simpa [ArfVal.absMagOpt, magLe] using hv1⟩
    | posInf | negInf | nan => simp [ArfVal.absMagOpt, magLe] at hv1
  obtain ⟨dVal, hdmEq, hdLe⟩ := hv1d
  have hsmFin := hMulFin rfl
  cases hsm : sm with
  | posInf | negInf | nan => simp [hsm, ArbVal.isFinite] at hsmFin
  | finite sVal =>
    simp only [hsm] at hMulMid
    have hbr2mid : br2.mid = sVal * (1 / 2) := by
      rw [hmidEq, hMulMid (RatBall.point sVal) rfl, dyadicVal_1_neg1]; rfl
    rw [hsm, hesEq] at hSum; rw [hdmEq, hedEq] at hDiff
    have hrad : max bx.rad by_.rad + (dVal.abs + edv) * (1 / 2) + esv * (1 / 2) ≤ br2.rad := by
      have hmx : bx.rad ≤ m0v := by simpa [magLe] using hm0x
      have hmy : by_.rad ≤ m0v := by simpa [magLe] using hm0y
      grind
    have hres := qqbar_arb_hull_sound hSum hDiff hrad br2.rad_nonneg
    have hbEq : br2 = ⟨sVal * (1 / 2), br2.rad, br2.rad_nonneg⟩ := by
      cases br2; simp only [RatBall.mk.injEq]; exact ⟨hbr2mid, trivial⟩
    rw [hbEq]; exact hres

theorem arb_intersect_finish_sound {bx by_ : RatBall}
    {vLx vLy vHx vHy vLo vHi vSum vDif : ArfVal} {loM hiM : Rat}
    {eLx eLy eHx eHy eLo eHi eSum eDif v0 v1 v2 v3 v4 v5 vRad : Option Rat}
    {bc1 bc2 : RatBall}
    (hLx : ArfRatErrCovers (bx.mid - bx.rad) vLx eLx)
    (hLy : ArfRatErrCovers (by_.mid - by_.rad) vLy eLy)
    (hHx : ArfRatErrCovers (bx.mid + bx.rad) vHx eHx)
    (hHy : ArfRatErrCovers (by_.mid + by_.rad) vHy eHy)
    (hLoCh : vLo = vLx ∨ vLo = vLy) (hHiCh : vHi = vHx ∨ vHi = vHy)
    (hvLoEq : vLo = .finite loM) (hvHiEq : vHi = .finite hiM)
    (heLo1 : magLe eLx eLo) (heLo2 : magLe eLy eLo)
    (heHi1 : magLe eHx eHi) (heHi2 : magLe eHy eHi)
    (hSum : ArfRatErrCovers (loM + hiM) vSum eSum)
    (hDif : ArfRatErrCovers (hiM - loM) vDif eDif)
    (hv0 : magLe vDif.absMagOpt v0)
    (hv1 : magLe (magAddOpt v0 eDif) v1)
    (hv2 : magLe (magMul2ExpOpt v1 (BitVec.ofInt 64 (-1)).toInt) v2)
    (hv3 : magLe (magMul2ExpOpt eSum (BitVec.ofInt 64 (-1)).toInt) v3)
    (hv4 : magLe (magAddOpt v2 eLo) v4)
    (hv5 : magLe (magAddOpt v4 eHi) v5)
    (hvRad : magLe (magAddOpt v5 v3) vRad)
    (hMulFin : (ArbVal.ball bc1).isFinite = true →
      (match vSum with | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet).isFinite = true)
    (hMulMid : ∀ bx0 : RatBall,
      (match vSum with | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet) = .ball bx0 →
      bc1.mid = bx0.mid * dyadicVal 1 (BitVec.ofInt 64 (-1)).toInt)
    (hmidEq : bc2.mid = bc1.mid) (hradEq : vRad = some bc2.rad) :
    ∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → CReal.inBall r bc2 := by
  rw [hradEq] at hvRad
  obtain ⟨v5v, v3v, hv5Eq, hv3Eq, hradLe⟩ := magAddOpt_some_le hvRad
  rw [hv5Eq] at hv5; rw [hv3Eq] at hv3
  obtain ⟨v4v, eHiv, hv4Eq, heHiEq, hv5Le⟩ := magAddOpt_some_le hv5
  obtain ⟨eSumv, heSumEq, hv3Le⟩ := magMul2Exp_neg1_le hv3
  rw [hv4Eq] at hv4; rw [heHiEq] at heHi1 heHi2
  obtain ⟨v2v, eLov, hv2Eq, heLoEq, hv4Le⟩ := magAddOpt_some_le hv4
  rw [hv2Eq] at hv2; rw [heLoEq] at heLo1 heLo2
  obtain ⟨v1v, hv1Eq, hv2Le⟩ := magMul2Exp_neg1_le hv2
  rw [hv1Eq] at hv1
  obtain ⟨v0v, eDifv, hv0Eq, heDifEq, hv1Le⟩ := magAddOpt_some_le hv1
  rw [hv0Eq] at hv0
  obtain ⟨eLxv, heLxEq, heLxLe⟩ := magLe_some_imp heLo1
  obtain ⟨eLyv, heLyEq, heLyLe⟩ := magLe_some_imp heLo2
  obtain ⟨eHxv, heHxEq, heHxLe⟩ := magLe_some_imp heHi1
  obtain ⟨eHyv, heHyEq, heHyLe⟩ := magLe_some_imp heHi2
  have hvDifFin : ∃ dif2 : Rat, vDif = .finite dif2 ∧ dif2.abs ≤ v0v := by
    cases vDif with
    | finite d => exact ⟨d, rfl, by simpa [ArfVal.absMagOpt, magLe] using hv0⟩
    | posInf | negInf | nan => simp [ArfVal.absMagOpt, magLe] at hv0
  obtain ⟨dif2, hvDifEq, hdifAbs⟩ := hvDifFin
  have hloBound : (loM - eLov ≤ bx.mid - bx.rad ∨ loM - eLov ≤ by_.mid - by_.rad) ∧ 0 ≤ eLov := by
    rcases hLoCh with h | h
    · rw [hvLoEq] at h; rw [← h, heLxEq] at hLx
      obtain ⟨hnn, _, hhi⟩ := hLx; exact ⟨Or.inl (by grind), by grind⟩
    · rw [hvLoEq] at h; rw [← h, heLyEq] at hLy
      obtain ⟨hnn, _, hhi⟩ := hLy; exact ⟨Or.inr (by grind), by grind⟩
  have hhiBound : (bx.mid + bx.rad ≤ hiM + eHiv ∨ by_.mid + by_.rad ≤ hiM + eHiv) ∧ 0 ≤ eHiv := by
    rcases hHiCh with h | h
    · rw [hvHiEq] at h; rw [← h, heHxEq] at hHx
      obtain ⟨hnn, hlo, _⟩ := hHx; exact ⟨Or.inl (by grind), by grind⟩
    · rw [hvHiEq] at h; rw [← h, heHyEq] at hHy
      obtain ⟨hnn, hlo, _⟩ := hHy; exact ⟨Or.inr (by grind), by grind⟩
  have hsmFin := hMulFin rfl
  cases hsm : vSum with
  | posInf | negInf | nan => simp [hsm, ArbVal.isFinite] at hsmFin
  | finite mid2 =>
    simp only [hsm] at hMulMid
    have hbc2mid : bc2.mid = mid2 * (1 / 2) := by
      rw [hmidEq, hMulMid (RatBall.point mid2) rfl, dyadicVal_1_neg1]; rfl
    rw [hsm, heSumEq] at hSum; rw [hvDifEq, heDifEq] at hDif
    have hradBound : (dif2.abs + eDifv) * (1 / 2) + eLov + eHiv + eSumv * (1 / 2) ≤ bc2.rad := by
      grind
    have hres := qqbar_arb_intersect_sound hloBound.1 hhiBound.1 hloBound.2 hhiBound.2
      hSum hDif hradBound bc2.rad_nonneg
    have hbEq : bc2 = ⟨mid2 * (1 / 2), bc2.rad, bc2.rad_nonneg⟩ := by
      cases bc2; simp only [RatBall.mk.injEq]; exact ⟨hbc2mid, trivial⟩
    rw [hbEq]; exact hres

theorem dyadicVal_nonneg_of_nat (n : Nat) (e : Int) :
    0 ≤ dyadicVal (n : Int) e := by
  unfold dyadicVal
  have hmR : (0 : Rat) ≤ ((n : Int) : Rat) := by
    rw [Rat.intCast_natCast]; exact @Rat.natCast_nonneg n
  split
  · exact Rat.mul_nonneg hmR (@Rat.pow_nonneg 2 e.toNat (by decide))
  · rw [Rat.div_def]
    exact Rat.mul_nonneg hmR (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

theorem magWord_val_nonneg {man exp : BitVec 64} {r : Rat}
    (hval : MagWord.val man exp = some r) : 0 ≤ r := by
  unfold MagWord.val at hval
  split at hval
  · simp at hval
  · split at hval
    · cases hval; decide
    · cases hval; exact dyadicVal_nonneg_of_nat man.toNat (exp.toInt - 30)

theorem magAt_val_nonneg {p : BitVec 64} {r : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (MagAt p (some r) ⋆ R) m) : 0 ≤ r := by
  obtain ⟨_, _, _, hval, _⟩ := q_magAt_unpack h
  exact magWord_val_nonneg hval

theorem arb_pack_mid_mag {st : PoolState} {p : BitVec 64} {q : Rat} {vRad : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnn : ∀ r : Rat, vRad = some r → 0 ≤ r)
    (hm : (ArfAt st p (.finite q) ⋆ MagAt (p + 24#64) vRad ⋆ R) m) :
    ∃ v : ArbVal,
      (∀ b : RatBall, v = .ball b → b.mid = q ∧ vRad = some b.rad) ∧
      (ArbAt st p v ⋆ R) m := by
  cases hvr : vRad with
  | none =>
    rw [hvr] at hm
    exact ⟨.indet, (fun _ h => by cases h),
      q_arbAt_pack (v := .indet) (Or.inr rfl) hm⟩
  | some r =>
    rw [hvr] at hm
    refine ⟨.ball ⟨q, r, hnn r hvr⟩, fun b hb => ?_,
      q_arbAt_pack (v := .ball ⟨q, r, hnn r hvr⟩) ⟨rfl, rfl⟩ hm⟩
    cases hb; exact ⟨rfl, rfl⟩

theorem arb_pack_mid_mag_auto {st : PoolState} {p : BitVec 64} {q : Rat} {vRad : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p (.finite q) ⋆ MagAt (p + 24#64) vRad ⋆ R) m) :
    ∃ v : ArbVal,
      (∀ b : RatBall, v = .ball b → b.mid = q ∧ vRad = some b.rad) ∧
      (ArbAt st p v ⋆ R) m :=
  arb_pack_mid_mag (fun r hr =>
    magAt_val_nonneg (p := p + 24#64) (m := m) (R := ArfAt st p (.finite q) ⋆ R)
    (by rw [← hr]; framecalc using hm)) hm

theorem arfAt_load_special_finite {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (ArfAt st p v ⋆ R) m) :
    ∃ spec : BitVec 64, loadVal m i64 (p + 16#64) = some spec ∧
      (spec = 0#64 → ∃ q : Rat, v = .finite q) := by
  obtain ⟨mant, exp, spec, hwf, hc⟩ := arfAt_unpack h
  refine ⟨spec, loadVal_cell64 (by framecalc using hc), fun h0 => ?_⟩
  subst h0
  cases v with
  | finite q => exact ⟨q, rfl⟩
  | posInf => exact absurd hwf.1 (by decide)
  | negInf => exact absurd hwf.1 (by decide)
  | nan => exact absurd hwf.1 (by decide)

theorem arf_ne_arf_arf {st : PoolState} {p q : BitVec 64} {vp vq : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (ArfAt st p vp ⋆ ArfAt st q vq ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨_, _, _, _, h1⟩ := arfAt_unpack (by framecalc using h : (ArfAt st p vp ⋆ _) m)
  obtain ⟨_, _, _, _, h2⟩ :=
    arfAt_unpack (by framecalc using h1 : (ArfAt st p vq ⋆ (cell64 p _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p _ ⋆ cell64 p _ ⋆ _) m) rfl

theorem arf_ne_slot_arf {st : PoolState} {p q : BitVec 64} {vq : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (ArfSlot p ⋆ ArfAt st q vq ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨_, _, _, h1⟩ := arfSlot_unpack (by framecalc using h : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, h2⟩ :=
    arfAt_unpack (by framecalc using h1 : (ArfAt st p vq ⋆ (cell64 p _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p _ ⋆ cell64 p _ ⋆ _) m) rfl

theorem arf_ne_arbSlot_arfSlot {p q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArbSlot p ⋆ ArfSlot q ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have h0 := q_arbSlot_unpack (by framecalc using h : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, h1⟩ := arfSlot_unpack (by framecalc using h0 : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, h2⟩ := arfSlot_unpack (by framecalc using h1 : (ArfSlot p ⋆ (cell64 p _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p _ ⋆ cell64 p _ ⋆ _) m) rfl

theorem arf_ne_slot_slot {p q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfSlot p ⋆ ArfSlot q ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨_, _, _, h1⟩ := arfSlot_unpack (by framecalc using h : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, h2⟩ := arfSlot_unpack (by framecalc using h1 : (ArfSlot p ⋆ (cell64 p _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p _ ⋆ cell64 p _ ⋆ _) m) rfl

theorem arfCmpPair_of_disj {st : PoolState} {p q : BitVec 64} {vp vq : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (ArfAt st p vp ⋆ ArfAt st q vq ⋆ R) m) :
    p ≠ q ∧ (ArfCmpPair st p q vp vq ⋆ R) m := by
  have hne := arf_ne_arf_arf h
  refine ⟨hne, ?_⟩
  unfold ArfCmpPair; simp only [hne, ↓reduceIte]; framecalc using h

theorem arfCmpPair_to_disj {st : PoolState} {p q : BitVec 64} {vp vq : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : p ≠ q) (h : (ArfCmpPair st p q vp vq ⋆ R) m) :
    (ArfAt st p vp ⋆ ArfAt st q vq ⋆ R) m := by
  unfold ArfCmpPair at h; simp only [hne, ↓reduceIte] at h; framecalc using h


@[expose] def IntersectJoinInv (ctx pool resPtr xPtr yPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st3 : PoolState) (bx by_ : RatBall) (R : Mem 64 → Prop) (okJ : BitVec 64)
    (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (vJ : ArbVal),
    (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st3.Extends stJ ∧ used ≤ scrCap ∧
    (okJ = 1#64 →
      (∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → vJ.contains r) ∧
      vJ.isFinite = true ∧
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ ArbAt stJ resPtr vJ ⋆
       ArbAt stJ xPtr (.ball bx) ⋆ ArbAt stJ yPtr (.ball by_) ⋆ R) mJ) ∧
    (okJ = 0#64 →
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ ArbSlot resPtr ⋆
       ArbAt stJ xPtr (.ball bx) ⋆ ArbAt stJ yPtr (.ball by_) ⋆ R) mJ)

theorem intersect_mk_fail0 {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf3 : st3.Wf)
    (used : Nat) (mF : Mem 64) (hle : used ≤ scrCap)
    (hmF : (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
      region scrPtr used ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) mF) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 mF := by
  have hsb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
  refine ⟨st3, used, .indet, Or.inl rfl, hwf3, PoolState.Extends.refl st3, hle,
    fun h => absurd h (by decide), fun _ => ?_⟩
  have ha := acbCtxPtrs_to_arbCtx (m := mF) hsb.1 hsb.2.1 hsb.2.2
    (by framecalc using hmF :
      (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ _) mF)
  framecalc using ha

theorem intersect_ptr_offsets {aw mw scrPtr : BitVec 64}
    (haw : aw = scrPtr) (hmw : mw = scrPtr + 192#64) :
    (aw + BitVec.signExtend 64 (1 : BitVec 32) * 24 = scrPtr + 24#64) ∧
    (aw + BitVec.signExtend 64 (2 : BitVec 32) * 24 = scrPtr + 48#64) ∧
    (aw + BitVec.signExtend 64 (3 : BitVec 32) * 24 = scrPtr + 72#64) ∧
    (aw + BitVec.signExtend 64 (4 : BitVec 32) * 24 = scrPtr + 96#64) ∧
    (aw + BitVec.signExtend 64 (5 : BitVec 32) * 24 = scrPtr + 120#64) ∧
    (aw + BitVec.signExtend 64 (6 : BitVec 32) * 24 = scrPtr + 144#64) ∧
    (aw + BitVec.signExtend 64 (7 : BitVec 32) * 24 = scrPtr + 168#64) ∧
    (mw + BitVec.signExtend 64 (1 : BitVec 32) * 16 = scrPtr + 208#64) ∧
    (mw + BitVec.signExtend 64 (2 : BitVec 32) * 16 = scrPtr + 224#64) ∧
    (mw + BitVec.signExtend 64 (3 : BitVec 32) * 16 = scrPtr + 240#64) ∧
    (mw + BitVec.signExtend 64 (4 : BitVec 32) * 16 = scrPtr + 256#64) ∧
    (mw + BitVec.signExtend 64 (5 : BitVec 32) * 16 = scrPtr + 272#64) ∧
    (mw + BitVec.signExtend 64 (6 : BitVec 32) * 16 = scrPtr + 288#64) ∧
    (mw + BitVec.signExtend 64 (7 : BitVec 32) * 16 = scrPtr + 304#64) := by
  subst haw; subst hmw
  refine ⟨by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 24 = 24#64 by decide],
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 24 = 48#64 by decide],
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 24 = 72#64 by decide],
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 24 = 96#64 by decide],
    by rw [show BitVec.signExtend 64 (5 : BitVec 32) * 24 = 120#64 by decide],
    by rw [show BitVec.signExtend 64 (6 : BitVec 32) * 24 = 144#64 by decide],
    by rw [show BitVec.signExtend 64 (7 : BitVec 32) * 24 = 168#64 by decide],
    by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 16 = 64#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (5 : BitVec 32) * 16 = 80#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (6 : BitVec 32) * 16 = 96#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (7 : BitVec 32) * 16 = 112#64 by
      decide, BitVec.add_assoc]; rfl⟩

theorem intersect_merge360 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 192 ⋆ region (p + 192#64) 128 ⋆ region (p + 320#64) 40 ⋆ R) m) :
    (region p 360 ⋆ R) m := by
  have h1 := region_merge_step (m := m) (a := 192) (b := 128) (by decide)
    (by framecalc using h : (region p 192 ⋆ region (p + 192#64) 128 ⋆ _) m)
  have h2 := region_merge_step (m := m) (a := 320) (b := 40) (by decide)
    (by framecalc using h1 : (region p 320 ⋆ region (p + 320#64) 40 ⋆ _) m)
  framecalc using h2

theorem intersect_split_a01 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 360 ⋆ R) m) :
    (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ region (p + 48#64) 312 ⋆ R) m := by
  have h1 : (region p (48 + 312) ⋆ R) m := h
  rw [region_split (by decide)] at h1
  have h2 : (region p (24 + 24) ⋆ (region (p + 48#64) 312 ⋆ R)) m := by framecalc using h1
  rw [region_split (by decide)] at h2
  have s0 := sep_mono (P' := ArfSlot p) (fun _ x => region24_to_arfSlot x)
    (by framecalc using h2 : (region p 24 ⋆ _) m)
  have s1 := sep_mono (P' := ArfSlot (p + 24#64)) (fun _ x => region24_to_arfSlot x)
    (by framecalc using s0 : (region (p + 24#64) 24 ⋆ _) m)
  framecalc using s1

theorem intersect_merge_a01 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ R) m) : (region p 48 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 24) (fun _ x => arfSlot_to_region24 x)
    (by framecalc using h : (ArfSlot p ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 24#64) 24) (fun _ x => arfSlot_to_region24 x)
    (by framecalc using r0 : (ArfSlot (p + 24#64) ⋆ _) m)
  have m1 := region_merge_step (m := m) (a := 24) (b := 24) (by decide)
    (by framecalc using r1 : (region p 24 ⋆ region (p + 24#64) 24 ⋆ _) m)
  framecalc using m1

theorem intersect_merge_a01_312 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ region (p + 48#64) 312 ⋆ R) m) :
    (region p 360 ⋆ R) m := by
  have h1 := intersect_merge_a01 (by framecalc using h : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ _) m)
  have h2 := region_merge_step (m := m) (a := 48) (b := 312) (by decide)
    (by framecalc using h1 : (region p 48 ⋆ region (p + 48#64) 312 ⋆ _) m)
  framecalc using h2

theorem intersect_split_b {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 48#64) 312 ⋆ R) m) :
    (ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆ ArfSlot (p + 96#64) ⋆ ArfSlot (p + 120#64) ⋆
     region (p + 144#64) 48 ⋆
     MagSlot (p + 192#64) ⋆ MagSlot (p + 208#64) ⋆ MagSlot (p + 224#64) ⋆ MagSlot (p + 240#64) ⋆
     region (p + 256#64) 104 ⋆ R) m := by
  have h1 : (region (p + 48#64) (96 + 216) ⋆ R) m := h
  rw [region_split (by decide),
      show p + 48#64 + 96#64 = p + 144#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 : (region (p + 144#64) (48 + 168) ⋆ (region (p + 48#64) 96 ⋆ R)) m := by
    framecalc using h1
  rw [region_split (by decide),
      show p + 144#64 + 48#64 = p + 192#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h3 :
    (region (p + 192#64) (64 + 104) ⋆ (region (p + 48#64) 96 ⋆ region (p + 144#64) 48 ⋆ R)) m := by
    framecalc using h2
  rw [region_split (by decide),
      show p + 192#64 + 64#64 = p + 256#64 by rw [BitVec.add_assoc]; rfl] at h3
  have ha : (region (p + 48#64) (48 + 48) ⋆ (region (p + 144#64) 48 ⋆ region (p + 192#64) 64 ⋆
      region (p + 256#64) 104 ⋆ R)) m := by framecalc using h3
  rw [region_split (by decide),
      show p + 48#64 + 48#64 = p + 96#64 by rw [BitVec.add_assoc]; rfl] at ha
  have ha0 : (region (p + 48#64) (24 + 24) ⋆ (region (p + 96#64) 48 ⋆ region (p + 144#64) 48 ⋆
      region (p + 192#64) 64 ⋆ region (p + 256#64) 104 ⋆ R)) m := by framecalc using ha
  rw [region_split (by decide),
      show p + 48#64 + 24#64 = p + 72#64 by rw [BitVec.add_assoc]; rfl] at ha0
  have ha1 : (region (p + 96#64) (24 + 24) ⋆ (region (p + 48#64) 24 ⋆ region (p + 72#64) 24 ⋆
      region (p + 144#64) 48 ⋆ region (p + 192#64) 64 ⋆ region (p + 256#64) 104 ⋆ R)) m := by
        framecalc using ha0
  rw [region_split (by decide),
      show p + 96#64 + 24#64 = p + 120#64 by rw [BitVec.add_assoc]; rfl] at ha1
  have a2 :=
    sep_mono (P' := ArfSlot (p + 48#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using ha1 : (region (p + 48#64) 24 ⋆ _) m)
  have a3 :=
    sep_mono (P' := ArfSlot (p + 72#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using a2 : (region (p + 72#64) 24 ⋆ _) m)
  have a4 :=
    sep_mono (P' := ArfSlot (p + 96#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using a3 : (region (p + 96#64) 24 ⋆ _) m)
  have a5 :=
    sep_mono (P' := ArfSlot (p + 120#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using a4 : (region (p + 120#64) 24 ⋆ _) m)
  have hm : (region (p + 192#64) (32 + 32) ⋆ (ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆
      ArfSlot (p + 96#64) ⋆ ArfSlot (p + 120#64) ⋆ region (p + 144#64) 48 ⋆
      region (p + 256#64) 104 ⋆ R)) m := by framecalc using a5
  rw [region_split (by decide),
      show p + 192#64 + 32#64 = p + 224#64 by rw [BitVec.add_assoc]; rfl] at hm
  have m0 := region_split_two_mag (by framecalc using hm : (region (p + 192#64) 32 ⋆ _) m)
  have m1 := region_split_two_mag (by framecalc using m0 : (region (p + 224#64) 32 ⋆ _) m)
  rw [show p + 192#64 + 16#64 = p + 208#64 by rw [BitVec.add_assoc]; rfl,
      show p + 224#64 + 16#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl] at m1
  framecalc using m1

theorem intersect_merge_a05 {p loM loO hiM hiO : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : (loM = p + 48#64 ∧ loO = p + 72#64) ∨ (loM = p + 72#64 ∧ loO = p + 48#64))
    (hHi : (hiM = p + 96#64 ∧ hiO = p + 120#64) ∨ (hiM = p + 120#64 ∧ hiO = p + 96#64))
    (h : (region p 48 ⋆ ArfSlot loM ⋆ ArfSlot loO ⋆ ArfSlot hiM ⋆ ArfSlot hiO ⋆ R) m) :
    (region p 144 ⋆ R) m := by
  have hs : (region p 48 ⋆ ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆
      ArfSlot (p + 96#64) ⋆ ArfSlot (p + 120#64) ⋆ R) m := by
    rcases hLo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hHi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      framecalc using h
  have r2 :=
    sep_mono (P' := region (p + 48#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using hs : (ArfSlot (p + 48#64) ⋆ _) m)
  have r3 :=
    sep_mono (P' := region (p + 72#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using r2 : (ArfSlot (p + 72#64) ⋆ _) m)
  have r4 :=
    sep_mono (P' := region (p + 96#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using r3 : (ArfSlot (p + 96#64) ⋆ _) m)
  have r5 :=
    sep_mono (P' := region (p + 120#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using r4 : (ArfSlot (p + 120#64) ⋆ _) m)
  have u1 :=
    region_merge_step (m := m) (a := 48) (b :=
      24) (by decide) (by framecalc using r5 : (region p 48 ⋆ region (p + 48#64) 24 ⋆ _) m)
  have u2 :=
    region_merge_step (m := m) (a := 72) (b :=
      24) (by decide) (by framecalc using u1 : (region p 72 ⋆ region (p + 72#64) 24 ⋆ _) m)
  have u3 :=
    region_merge_step (m := m) (a := 96) (b :=
      24) (by decide) (by framecalc using u2 : (region p 96 ⋆ region (p + 96#64) 24 ⋆ _) m)
  have u4 :=
    region_merge_step (m := m) (a := 120) (b :=
      24) (by decide) (by framecalc using u3 : (region p 120 ⋆ region (p + 120#64) 24 ⋆ _) m)
  framecalc using u4

theorem intersect_collapse_b {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆
      ArfSlot (p + 96#64) ⋆ ArfSlot (p + 120#64) ⋆ region (p + 144#64) 48 ⋆
      MagSlot (p + 192#64) ⋆ MagSlot (p + 208#64) ⋆ MagSlot (p + 224#64) ⋆ MagSlot (p + 240#64) ⋆
      region (p + 256#64) 104 ⋆ R) m) : (region p 360 ⋆ R) m := by
  have a01 := intersect_merge_a01 (by framecalc using h : (ArfSlot p ⋆ ArfSlot (p + 24#64) ⋆ _) m)
  have a05 := intersect_merge_a05 (p := p) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (by framecalc using a01 : (region p 48 ⋆ ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆
      ArfSlot (p + 96#64) ⋆ ArfSlot (p + 120#64) ⋆ _) m)
  have a192 := region_merge_step (m := m) (a := 144) (b := 48) (by decide)
    (by framecalc using a05 : (region p 144 ⋆ region (p + 144#64) 48 ⋆ _) m)
  have m0 :=
    sep_mono (P' := region (p + 192#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using a192 : (MagSlot (p + 192#64) ⋆ _) m)
  have m1 :=
    sep_mono (P' := region (p + 208#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m0 : (MagSlot (p + 208#64) ⋆ _) m)
  have m2 :=
    sep_mono (P' := region (p + 224#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m1 : (MagSlot (p + 224#64) ⋆ _) m)
  have m3 :=
    sep_mono (P' := region (p + 240#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m2 : (MagSlot (p + 240#64) ⋆ _) m)
  have u1 :=
    region_merge_step (m := m) (a := 192) (b :=
      16) (by decide) (by framecalc using m3 : (region p 192 ⋆ region (p + 192#64) 16 ⋆ _) m)
  have u2 :=
    region_merge_step (m := m) (a := 208) (b :=
      16) (by decide) (by framecalc using u1 : (region p 208 ⋆ region (p + 208#64) 16 ⋆ _) m)
  have u3 :=
    region_merge_step (m := m) (a := 224) (b :=
      16) (by decide) (by framecalc using u2 : (region p 224 ⋆ region (p + 224#64) 16 ⋆ _) m)
  have u4 :=
    region_merge_step (m := m) (a := 240) (b :=
      16) (by decide) (by framecalc using u3 : (region p 240 ⋆ region (p + 240#64) 16 ⋆ _) m)
  have u5 :=
    region_merge_step (m := m) (a := 256) (b :=
      104) (by decide) (by framecalc using u4 : (region p 256 ⋆ region (p + 256#64) 104 ⋆ _) m)
  framecalc using u5

theorem intersect_split_m45 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 256#64) 104 ⋆ R) m) :
    (MagSlot (p + 256#64) ⋆ MagSlot (p + 272#64) ⋆ region (p + 288#64) 72 ⋆ R) m := by
  have h1 : (region (p + 256#64) (32 + 72) ⋆ R) m := h
  rw [region_split (by decide),
      show p + 256#64 + 32#64 = p + 288#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 := region_split_two_mag (by framecalc using h1 : (region (p + 256#64) 32 ⋆ _) m)
  rw [show p + 256#64 + 16#64 = p + 272#64 by rw [BitVec.add_assoc]; rfl] at h2
  framecalc using h2

theorem intersect_merge_m123 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (MagSlot (p + 208#64) ⋆ MagSlot (p + 224#64) ⋆ MagSlot (p + 240#64) ⋆ R) m) :
    (region (p + 208#64) 48 ⋆ R) m := by
  have r1 :=
    sep_mono (P' := region (p + 208#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using h : (MagSlot (p + 208#64) ⋆ _) m)
  have r2 :=
    sep_mono (P' := region (p + 224#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using r1 : (MagSlot (p + 224#64) ⋆ _) m)
  have r3 :=
    sep_mono (P' := region (p + 240#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using r2 : (MagSlot (p + 240#64) ⋆ _) m)
  have h224 : p + 208#64 + 16#64 = p + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h240 : p + 208#64 + 32#64 = p + 240#64 := by rw [BitVec.add_assoc]; rfl
  rw [← h224] at r3
  have u1 :=
    region_merge_step (m := m) (a := 16) (b :=
      16) (by decide) (by framecalc using r3 :
        (region (p + 208#64) 16 ⋆ region (p + 208#64 + 16#64) 16 ⋆ _) m)
  rw [← h240] at u1
  have u2 :=
    region_merge_step (m := m) (a := 32) (b :=
      16) (by decide) (by framecalc using u1 :
        (region (p + 208#64) 32 ⋆ region (p + 208#64 + 32#64) 16 ⋆ _) m)
  framecalc using u2

theorem intersect_split_c {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 144#64) 48 ⋆ region (p + 288#64) 72 ⋆ R) m) :
    (ArfSlot (p + 144#64) ⋆ ArfSlot (p + 168#64) ⋆
     MagSlot (p + 288#64) ⋆ MagSlot (p + 304#64) ⋆ ArbSlot (p + 320#64) ⋆ R) m := by
  have ha : (region (p + 144#64) (24 + 24) ⋆ region (p + 288#64) 72 ⋆ R) m := h
  rw [region_split (by decide),
      show p + 144#64 + 24#64 = p + 168#64 by rw [BitVec.add_assoc]; rfl] at ha
  have a6 :=
    sep_mono (P' := ArfSlot (p + 144#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using ha : (region (p + 144#64) 24 ⋆ _) m)
  have a7 :=
    sep_mono (P' := ArfSlot (p + 168#64)) (fun _ x =>
      region24_to_arfSlot x) (by framecalc using a6 : (region (p + 168#64) 24 ⋆ _) m)
  have hm : (region (p + 288#64) (32 + 40) ⋆ (ArfSlot (p + 144#64) ⋆ ArfSlot (p + 168#64) ⋆ R)) m :=
    by
    framecalc using a7
  rw [region_split (by decide),
      show p + 288#64 + 32#64 = p + 320#64 by rw [BitVec.add_assoc]; rfl] at hm
  have m67 := region_split_two_mag (by framecalc using hm : (region (p + 288#64) 32 ⋆ _) m)
  rw [show p + 288#64 + 16#64 = p + 304#64 by rw [BitVec.add_assoc]; rfl] at m67
  have c :=
    sep_mono (P' := ArbSlot (p + 320#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using m67 : (region (p + 320#64) 40 ⋆ _) m)
  framecalc using c

theorem intersect_collapse_d {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 144 ⋆ ArfSlot (p + 144#64) ⋆ ArfSlot (p + 168#64) ⋆
      MagSlot (p + 192#64) ⋆ region (p + 208#64) 48 ⋆ MagSlot (p + 256#64) ⋆
      MagSlot (p + 272#64) ⋆ MagSlot (p + 288#64) ⋆ MagSlot (p + 304#64) ⋆ R) m) :
    (region p 320 ⋆ R) m := by
  have r6 :=
    sep_mono (P' := region (p + 144#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using h : (ArfSlot (p + 144#64) ⋆ _) m)
  have r7 :=
    sep_mono (P' := region (p + 168#64) 24) (fun _ x =>
      arfSlot_to_region24 x) (by framecalc using r6 : (ArfSlot (p + 168#64) ⋆ _) m)
  have m0 :=
    sep_mono (P' := region (p + 192#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using r7 : (MagSlot (p + 192#64) ⋆ _) m)
  have m4 :=
    sep_mono (P' := region (p + 256#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m0 : (MagSlot (p + 256#64) ⋆ _) m)
  have m5 :=
    sep_mono (P' := region (p + 272#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m4 : (MagSlot (p + 272#64) ⋆ _) m)
  have m6 :=
    sep_mono (P' := region (p + 288#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m5 : (MagSlot (p + 288#64) ⋆ _) m)
  have m7 :=
    sep_mono (P' := region (p + 304#64) 16) (fun _ x =>
      magSlot_to_region16 x) (by framecalc using m6 : (MagSlot (p + 304#64) ⋆ _) m)
  have u1 :=
    region_merge_step (m := m) (a := 144) (b :=
      24) (by decide) (by framecalc using m7 : (region p 144 ⋆ region (p + 144#64) 24 ⋆ _) m)
  have u2 :=
    region_merge_step (m := m) (a := 168) (b :=
      24) (by decide) (by framecalc using u1 : (region p 168 ⋆ region (p + 168#64) 24 ⋆ _) m)
  have u3 :=
    region_merge_step (m := m) (a := 192) (b :=
      16) (by decide) (by framecalc using u2 : (region p 192 ⋆ region (p + 192#64) 16 ⋆ _) m)
  have u4 :=
    region_merge_step (m := m) (a := 208) (b :=
      48) (by decide) (by framecalc using u3 : (region p 208 ⋆ region (p + 208#64) 48 ⋆ _) m)
  have u5 :=
    region_merge_step (m := m) (a := 256) (b :=
      16) (by decide) (by framecalc using u4 : (region p 256 ⋆ region (p + 256#64) 16 ⋆ _) m)
  have u6 :=
    region_merge_step (m := m) (a := 272) (b :=
      16) (by decide) (by framecalc using u5 : (region p 272 ⋆ region (p + 272#64) 16 ⋆ _) m)
  have u7 :=
    region_merge_step (m := m) (a := 288) (b :=
      16) (by decide) (by framecalc using u6 : (region p 288 ⋆ region (p + 288#64) 16 ⋆ _) m)
  have u8 :=
    region_merge_step (m := m) (a := 304) (b :=
      16) (by decide) (by framecalc using u7 : (region p 304 ⋆ region (p + 304#64) 16 ⋆ _) m)
  framecalc using u8

theorem intersect_merge_320_40 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 320 ⋆ ArbSlot (p + 320#64) ⋆ R) m) : (region p 360 ⋆ R) m := by
  have r := sep_mono (P' := region (p + 320#64) 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using h : (ArbSlot (p + 320#64) ⋆ _) m)
  have u := region_merge_step (m := m) (a := 320) (b := 40) (by decide)
    (by framecalc using r : (region p 320 ⋆ region (p + 320#64) 40 ⋆ _) m)
  framecalc using u

theorem intersect_collapse_c0 {p loM loO hiM hiO : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : (loM = p + 48#64 ∧ loO = p + 72#64) ∨ (loM = p + 72#64 ∧ loO = p + 48#64))
    (hHi : (hiM = p + 96#64 ∧ hiO = p + 120#64) ∨ (hiM = p + 120#64 ∧ hiO = p + 96#64))
    (h : (region p 48 ⋆ ArfSlot loM ⋆ ArfSlot loO ⋆ ArfSlot hiM ⋆ ArfSlot hiO ⋆
      region (p + 144#64) 48 ⋆ MagSlot (p + 192#64) ⋆ region (p + 208#64) 48 ⋆
      MagSlot (p + 256#64) ⋆ MagSlot (p + 272#64) ⋆ region (p + 288#64) 72 ⋆ R) m) :
    (region p 360 ⋆ R) m := by
  have h1 := intersect_merge_a05 hLo hHi
    (by framecalc using h :
      (region p 48 ⋆ ArfSlot loM ⋆ ArfSlot loO ⋆ ArfSlot hiM ⋆ ArfSlot hiO ⋆ _) m)
  have h2 :=
    intersect_split_c (by framecalc using h1 :
      (region (p + 144#64) 48 ⋆ region (p + 288#64) 72 ⋆ _) m)
  have h3 := intersect_collapse_d (by framecalc using h2 :
    (region p 144 ⋆ ArfSlot (p + 144#64) ⋆ ArfSlot (p + 168#64) ⋆ MagSlot (p + 192#64) ⋆
     region (p + 208#64) 48 ⋆ MagSlot (p + 256#64) ⋆ MagSlot (p + 272#64) ⋆
     MagSlot (p + 288#64) ⋆ MagSlot (p + 304#64) ⋆ _) m)
  exact intersect_merge_320_40 (by framecalc using h3 : (region p 320 ⋆ ArbSlot (p + 320#64) ⋆ _) m)

theorem intersect_repack_xy {st : PoolState} {xPtr yPtr : BitVec 64} {bx by_ : RatBall}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfAt st xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m) :
    (ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R) m := by
  have hx := q_arbAt_pack (v := .ball bx) ⟨rfl, rfl⟩
    (by framecalc using h :
      (ArfAt st xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) m)
  have hy := q_arbAt_pack (v := .ball by_) ⟨rfl, rfl⟩
    (by framecalc using hx :
      (ArfAt st yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) m)
  framecalc using hy

theorem intersect_b_ne {st : PoolState} {p xPtr yPtr : BitVec 64} {bx by_ : RatBall}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfAt st xPtr (.finite bx.mid) ⋆ ArfAt st yPtr (.finite by_.mid) ⋆
      ArfAt st p (.finite bx.rad) ⋆ ArfAt st (p + 24#64) (.finite by_.rad) ⋆
      ArfSlot (p + 48#64) ⋆ ArfSlot (p + 72#64) ⋆ ArfSlot (p + 96#64) ⋆
      ArfSlot (p + 120#64) ⋆ R) m) :
    (p + 48#64 ≠ xPtr) ∧ (p + 48#64 ≠ p) ∧ (xPtr ≠ p) ∧
    (p + 72#64 ≠ yPtr) ∧ (p + 72#64 ≠ p + 24#64) ∧ (yPtr ≠ p + 24#64) ∧
    (p + 96#64 ≠ xPtr) ∧ (p + 96#64 ≠ p) ∧
    (p + 120#64 ≠ yPtr) ∧ (p + 120#64 ≠ p + 24#64) :=
  ⟨arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 48#64) ⋆ ArfAt st xPtr _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 48#64) ⋆ ArfAt st p _ ⋆ _) m),
   arf_ne_arf_arf (by framecalc using h : (ArfAt st xPtr _ ⋆ ArfAt st p _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 72#64) ⋆ ArfAt st yPtr _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 72#64) ⋆ ArfAt st (p + 24#64) _ ⋆ _) m),
   arf_ne_arf_arf (by framecalc using h : (ArfAt st yPtr _ ⋆ ArfAt st (p + 24#64) _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 96#64) ⋆ ArfAt st xPtr _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 96#64) ⋆ ArfAt st p _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 120#64) ⋆ ArfAt st yPtr _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 120#64) ⋆ ArfAt st (p + 24#64) _ ⋆ _) m)⟩

theorem intersect_c_ne {st : PoolState} {p loM hiM : BitVec 64} {vLo vHi : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArfAt st loM vLo ⋆ ArfAt st hiM vHi ⋆
      ArfSlot (p + 144#64) ⋆ ArfSlot (p + 168#64) ⋆ R) m) :
    (p + 144#64 ≠ loM) ∧ (p + 144#64 ≠ hiM) ∧ (loM ≠ hiM) ∧
    (p + 168#64 ≠ hiM) ∧ (p + 168#64 ≠ loM) :=
  ⟨arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 144#64) ⋆ ArfAt st loM _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 144#64) ⋆ ArfAt st hiM _ ⋆ _) m),
   arf_ne_arf_arf (by framecalc using h : (ArfAt st loM _ ⋆ ArfAt st hiM _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 168#64) ⋆ ArfAt st hiM _ ⋆ _) m),
   arf_ne_slot_arf (by framecalc using h : (ArfSlot (p + 168#64) ⋆ ArfAt st loM _ ⋆ _) m)⟩

theorem intersect_best_mag {st : PoolState} {bestP xPtr yPtr : BitVec 64}
    {bx by_ : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hBest : bestP = xPtr ∨ bestP = yPtr)
    (hm : (ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R) m) :
    ∃ bm be, MagWord.Wf bm be ∧ loadVal m i64 (bestP + 24#64) = some bm ∧
      loadVal m i64 (bestP + 24#64 + 8#64) = some be := by
  rcases hBest with h | h <;> rw [h]
  · obtain ⟨_, _, _, hU⟩ :=
      q_arbAt_unpack (by framecalc using hm : (ArbAt st xPtr (.ball bx) ⋆ _) m)
    obtain ⟨bm, be, hw, _, h0, h1⟩ :=
      magAt_load_pair (by framecalc using hU : (MagAt (xPtr + 24#64) _ ⋆ _) m)
    exact ⟨bm, be, hw, h0, h1⟩
  · obtain ⟨_, _, _, hU⟩ :=
      q_arbAt_unpack (by framecalc using hm : (ArbAt st yPtr (.ball by_) ⋆ _) m)
    obtain ⟨bm, be, hw, _, h0, h1⟩ :=
      magAt_load_pair (by framecalc using hU : (MagAt (yPtr + 24#64) _ ⋆ _) m)
    exact ⟨bm, be, hw, h0, h1⟩

@[expose] def IntersectLoInv (ctx pool resPtr xPtr yPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st9 : PoolState) (bx by_ : RatBall) (vLx vLy vHx vHy : ArfVal)
    (eLx eLy eHx eHy : Option Rat) (R : Mem 64 → Prop) (loM : BitVec 64) (mLo : Mem 64) : Prop :=
  ∃ (stLo : PoolState) (loO : BitVec 64) (vLo : ArfVal),
    stLo.Wf ∧ st9.Extends stLo ∧
    ((loM = scrPtr + 48#64 ∧ loO = scrPtr + 72#64 ∧ vLo = vLx) ∨
     (loM = scrPtr + 72#64 ∧ loO = scrPtr + 48#64 ∧ vLo = vLy)) ∧
    (ArbCtxPtrs ctx pool stLo (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
     ArfAt stLo xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
     ArfAt stLo yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
     region scrPtr 48 ⋆ ArfAt stLo loM vLo ⋆ ArfSlot loO ⋆
     ArfAt stLo (scrPtr + 96#64) vHx ⋆ ArfAt stLo (scrPtr + 120#64) vHy ⋆
     region (scrPtr + 144#64) 48 ⋆ MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
     MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆
     region (scrPtr + 256#64) 104 ⋆ R) mLo

@[expose] def IntersectHiInv (ctx pool resPtr xPtr yPtr scrPtr loM loO : BitVec 64) (scrCap : Nat)
    (stLo : PoolState) (bx by_ : RatBall) (vLo vHx vHy : ArfVal)
    (eLx eLy eHx eHy : Option Rat) (R : Mem 64 → Prop) (hiM : BitVec 64) (mHi : Mem 64) : Prop :=
  ∃ (stHi : PoolState) (hiO : BitVec 64) (vHi : ArfVal),
    stHi.Wf ∧ stLo.Extends stHi ∧
    ((hiM = scrPtr + 96#64 ∧ hiO = scrPtr + 120#64 ∧ vHi = vHx) ∨
     (hiM = scrPtr + 120#64 ∧ hiO = scrPtr + 96#64 ∧ vHi = vHy)) ∧
    (ArbCtxPtrs ctx pool stHi (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
     ArfAt stHi xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
     ArfAt stHi yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
     region scrPtr 48 ⋆ ArfAt stHi loM vLo ⋆ ArfSlot loO ⋆
     ArfAt stHi hiM vHi ⋆ ArfSlot hiO ⋆ region (scrPtr + 144#64) 48 ⋆
     MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
     MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆
     region (scrPtr + 256#64) 104 ⋆ R) mHi

theorem intersect_m25_drop {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st11 : PoolState} {bx by_ : RatBall} {vSum vDif : ArfVal} {v5 eLo eHi v3 eDif : Option Rat}
    {vC : ArbVal} {R : Mem 64 → Prop} {mD : Mem 64}
    (hD : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArbAt st11 (scrPtr + 320#64) vC ⋆
      ArfAt st11 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st11 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      region scrPtr 144 ⋆ ArfAt st11 (scrPtr + 144#64) vSum ⋆ ArfAt st11 (scrPtr + 168#64) vDif ⋆
      MagAt (scrPtr + 192#64) v5 ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆
      MagAt (scrPtr + 256#64) eLo ⋆ MagAt (scrPtr + 272#64) eHi ⋆
      MagAt (scrPtr + 288#64) v3 ⋆ MagAt (scrPtr + 304#64) eDif ⋆ R) mD) :
    (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
     ArbAt st11 xPtr (.ball bx) ⋆ ArbAt st11 yPtr (.ball by_) ⋆
     ArbAt st11 (scrPtr + 320#64) vC ⋆ region scrPtr 320 ⋆ R) mD := by
  have hm := intersect_merge_m123 (p := scrPtr) (m := mD) (by framecalc using hD)
  have h1 := intersect_repack_xy (m := mD) (by framecalc using hm)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st11 (scrPtr + 144#64) vSum ⋆ _) mD)
  have h3 := arfAt_to_slot_sepQ (by framecalc using h2 : (ArfAt st11 (scrPtr + 168#64) vDif ⋆ _) mD)
  have h4 := magAt_to_slot_sepQ (by framecalc using h3 : (MagAt (scrPtr + 192#64) v5 ⋆ _) mD)
  have h5 := magAt_to_slot_sepQ (by framecalc using h4 : (MagAt (scrPtr + 256#64) eLo ⋆ _) mD)
  have h6 := magAt_to_slot_sepQ (by framecalc using h5 : (MagAt (scrPtr + 272#64) eHi ⋆ _) mD)
  have h7 := magAt_to_slot_sepQ (by framecalc using h6 : (MagAt (scrPtr + 288#64) v3 ⋆ _) mD)
  have h8 := magAt_to_slot_sepQ (by framecalc using h7 : (MagAt (scrPtr + 304#64) eDif ⋆ _) mD)
  have h9 := intersect_collapse_d (p := scrPtr) (m := mD) (by framecalc using h8)
  framecalc using h9

@[expose] def HullJoinInv (ctx pool resPtr xPtr yPtr scrPtr : BitVec 64) (scrCap : Nat) (st :
  PoolState)
    (bx by_ : RatBall) (R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
  ∃ (stJ : PoolState) (used : Nat) (vJ : ArbVal),
    (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (okJ = 1#64 →
      (∀ r : CReal, CReal.inBall r bx → vJ.contains r) ∧
      (∀ r : CReal, CReal.inBall r by_ → vJ.contains r) ∧
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ ArbAt stJ resPtr vJ ⋆
       ArbAt stJ xPtr (.ball bx) ⋆ ArbAt stJ yPtr (.ball by_) ⋆ R) mJ) ∧
    (okJ = 0#64 →
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ ArbSlot resPtr ⋆
       ArbAt stJ xPtr (.ball bx) ⋆ ArbAt stJ yPtr (.ball by_) ⋆ R) mJ)

theorem hull_join_body {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : ArbVal} {bx by_ : RatBall} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hvx : vx = .ball bx) (hvy : vy = .ball by_)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vRes : ArbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ r : CReal, vx.contains r → vRes.contains r) →
        (∀ r : CReal, vy.contains r → vRes.contains r) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbAt st' resPtr vRes ⋆
          ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
          ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m'))
    (okJ : BitVec 64) (mJ : Mem 64)
    (hInv : HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R okJ mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (okJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ .indet _ (Or.inl rfl) hwfJ hExtJ).2 rfl
      (by rw [hvx, hvy]; framecalc using hmR)⟩
  · obtain ⟨hbx, hby, hmJ⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hmJ)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl
      (by rw [hvx]; exact hbx) (by rw [hvy]; exact hby) (by rw [hvx, hvy]; framecalc using hmR)⟩

theorem hull_mw_oom0_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf : st.Wf)
    (hm2 : (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
      ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R) m2) :
    HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R 0#64 m2 :=
  ⟨st, 0, .indet, Or.inl rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
    fun h => absurd h (by decide), fun _ => by
      have h0 := acbCtxPtrs_to_arbCtx (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      framecalc using h0⟩

theorem hull_mw_oom_sub_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap used : Nat}
    {st : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf : st.Wf) (hle : used ≤ scrCap)
    (hm2 : (AcbCtxPtrs ctx pool st (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
      region scrPtr used ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr (.ball bx) ⋆
      ArbAt st yPtr (.ball by_) ⋆ R) m2) :
    HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R 0#64 m2 := by
  have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
  refine ⟨st, used, .indet, Or.inl rfl, hwf, PoolState.Extends.refl st, hle,
    fun h => absurd h (by decide), fun _ => by
      have h0 := acbCtxPtrs_to_arbCtx (m := m2) hb.1 hb.2.1 hb.2.2 (by framecalc using hm2)
      framecalc using h0⟩

theorem hull_post_collapse {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 : PoolState} {bx by_ : RatBall} {vB : ArbVal} {sm dm : ArfVal}
    {es2 ed v3 m2v : Option Rat} {R : Mem 64 → Prop} {mB : Mem 64}
    (h112Le : 112 ≤ scrCap) (hwf2 : st2.Wf) (hExt12 : st.Extends st2)
    (hbxB : ∀ r : CReal, CReal.inBall r bx → vB.contains r)
    (hbyB : ∀ r : CReal, CReal.inBall r by_ → vB.contains r)
    (hmB : (ArbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ ArbAt st2 resPtr vB ⋆
      ArfAt st2 scrPtr sm ⋆ ArfAt st2 (scrPtr + 24#64) dm ⋆ MagAt (scrPtr + 48#64) es2 ⋆
      MagAt (scrPtr + 64#64) ed ⋆ MagAt (scrPtr + 80#64) v3 ⋆ MagAt (scrPtr + 96#64) m2v ⋆
      ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) mB) :
    HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R 1#64 mB := by
  have hxP := q_arbAt_pack (v := .ball bx) ⟨rfl, rfl⟩
    (by framecalc using hmB :
      (ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) mB)
  have hyP := q_arbAt_pack (v := .ball by_) ⟨rfl, rfl⟩
    (by framecalc using hxP :
      (ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) mB)
  have hreg112 := region_collapse_hull_frame (p := scrPtr) (m := mB)
    (by have s0 := arfAt_to_slot_sepQ (by framecalc using hyP : (ArfAt st2 scrPtr sm ⋆ _) mB)
        have s1 := arfAt_to_slot_sepQ
          (by framecalc using s0 : (ArfAt st2 (scrPtr + 24#64) dm ⋆ _) mB)
        have s2 := magAt_to_slot_sepQ
          (by framecalc using s1 : (MagAt (scrPtr + 48#64) es2 ⋆ _) mB)
        have s3 := magAt_to_slot_sepQ
          (by framecalc using s2 : (MagAt (scrPtr + 64#64) ed ⋆ _) mB)
        have s4 := magAt_to_slot_sepQ
          (by framecalc using s3 : (MagAt (scrPtr + 80#64) v3 ⋆ _) mB)
        have s5 := magAt_to_slot_sepQ
          (by framecalc using s4 : (MagAt (scrPtr + 96#64) m2v ⋆ _) mB)
        framecalc using s5)
  exact ⟨st2, 112, vB, Or.inr rfl, hwf2, hExt12, h112Le, fun _ => ⟨hbxB, hbyB,
    by framecalc using hreg112⟩, fun h => absurd h (by decide)⟩

theorem hull_arf_fail2_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {bx by_ : RatBall} {sm : ArfVal} {es : Option Rat}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (h112Le : 112 ≤ scrCap) (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (hExt2 : st1.Extends st2)
    (hm4 : (ArbCtxPtrs ctx pool st2 (scrPtr + 112#64) (scrCap - 112) ⋆ ArbSlot resPtr ⋆
      ArfAt st1 scrPtr sm ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagAt (scrPtr + 48#64) es ⋆
      MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m4) :
    HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R 0#64 m4 := by
  have hxP := q_arbAt_pack (v := .ball bx) ⟨rfl, rfl⟩
    (by framecalc using hm4 :
      (ArfAt st2 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) m4)
  have hyP := q_arbAt_pack (v := .ball by_) ⟨rfl, rfl⟩
    (by framecalc using hxP :
      (ArfAt st2 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) m4)
  have hreg112 := region_collapse_hull_frame (m := m4)
    (by have s0a := sep_mono (P' := ArfAt st2 scrPtr sm) (fun _ h => ArfAt.mono hExt2 h)
          (by framecalc using hyP : (ArfAt st1 scrPtr sm ⋆ _) m4)
        have s0 := arfAt_to_slot_sepQ (by framecalc using s0a : (ArfAt st2 scrPtr sm ⋆ _) m4)
        have s2 := magAt_to_slot_sepQ
          (by framecalc using s0 : (MagAt (scrPtr + 48#64) es ⋆ _) m4)
        framecalc using s2)
  exact ⟨st2, 112, .indet, Or.inl rfl, hwf2, hExt12, h112Le, fun h => absurd h (by decide),
    fun _ => by framecalc using hreg112⟩

theorem hull_arf_fail1_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m3 : Mem 64}
    (h112Le : 112 ≤ scrCap) (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hm3 : (ArbCtxPtrs ctx pool st1 (scrPtr + 112#64) (scrCap - 112) ⋆ ArbSlot resPtr ⋆
      ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfAt st1 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st1 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m3) :
    HullJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st bx by_ R 0#64 m3 := by
  have hxP := q_arbAt_pack (v := .ball bx) ⟨rfl, rfl⟩
    (by framecalc using hm3 :
      (ArfAt st1 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) m3)
  have hyP := q_arbAt_pack (v := .ball by_) ⟨rfl, rfl⟩
    (by framecalc using hxP :
      (ArfAt st1 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) m3)
  have hreg112 := region_collapse_hull_frame (m := m3) (by framecalc using hyP)
  exact ⟨st1, 112, .indet, Or.inl rfl, hwf1, hExt1, h112Le, fun h => absurd h (by decide),
    fun _ => by framecalc using hreg112⟩

theorem intersect_join_body {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st3 : PoolState} {vx vy : ArbVal} {bx by_ : RatBall} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hvx : vx = .ball bx) (hvy : vy = .ball by_)
    (hExt13 : st.Extends st3)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vRes : ArbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ r : CReal, vx.contains r → vy.contains r → vRes.contains r) →
        (vy.isFinite = true → vRes.isFinite = true) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbAt st' resPtr vRes ⋆
          ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
          ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m'))
    (okJ : BitVec 64) (mJ : Mem 64)
    (hInv : IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R okJ mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (okJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  have hExtF := PoolState.Extends.trans hExt13 hExtJ
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ .indet _ (Or.inl rfl) hwfJ hExtF).2 rfl
      (by rw [hvx, hvy]; framecalc using hmR)⟩
  · obtain ⟨hSnd, hFinJ, hmJ⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hmJ)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vJ _ (Or.inr rfl) hwfJ hExtF).1 rfl
      (by intro r hrx hry; rw [hvx] at hrx; rw [hvy] at hry; exact hSnd r hrx hry)
      (fun _ => hFinJ) (by rw [hvx, hvy]; framecalc using hmR)⟩

theorem intersect_oom_step {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64}
    {scrCap u1 u2 : Nat} {st3 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m6 : Mem 64}
    (_hcap58 : scrCap < 2 ^ 58) (_hscrPos : 0 < scrPtr.toNat)
    (_hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (_hwf3 : st3.Wf)
    (hle : u1 + u2 ≤ scrCap) (h40 : u2 = 40)
    (hFail : ∀ used mF, used ≤ scrCap →
      (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
        region scrPtr used ⋆ ArbSlot resPtr ⋆ ArbAt st3 xPtr (.ball bx) ⋆
        ArbAt st3 yPtr (.ball by_) ⋆ R) mF →
      IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 mF)
    (hm6 : (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64 u2)
        (scrCap - u1 - u2) ⋆ region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
        ArbSlot resPtr ⋆ ArbAt st3 xPtr (.ball bx) ⋆
        ArbAt st3 yPtr (.ball by_) ⋆ R) m6) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m6 := by
  have hm' : (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
      region scrPtr (u1 + u2) ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) m6 := by
    have hadd : scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64 u2 =
        scrPtr + BitVec.ofNat 64 (u1 + u2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsub : scrCap - u1 - u2 = scrCap - (u1 + u2) := by omega
    have hreg := region_merge_step (m := m6) (a := u1) (b := u2) (by omega)
      (by framecalc using hm6 : (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) m6)
    rw [hadd, hsub] at hreg; framecalc using hreg
  exact hFail (u1 + u2) m6 hle (by framecalc using hm')

theorem intersect_fb_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st4 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m7 : Mem 64}
    (hs3 : scrCap - 360 < 2 ^ 58 ∧ 0 < (scrPtr + 360#64).toNat ∧
      (scrPtr + 360#64).toNat + (scrCap - 360) < 2 ^ 64)
    (hExt4 : st3.Extends st4)
    (hm7 : (AcbCtxPtrs ctx pool st4 (scrPtr + 360#64) (scrCap - 360) ⋆
      ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ region (scrPtr + 48#64) 312 ⋆
      ArbSlot resPtr ⋆ ArfAt st3 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st3 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m7) :
    (ArbCtxPtrs ctx pool st4 (scrPtr + 360#64) (scrCap - 360) ⋆ region scrPtr 360 ⋆
      ArbSlot resPtr ⋆ ArbAt st4 xPtr (.ball bx) ⋆ ArbAt st4 yPtr (.ball by_) ⋆ R) m7 := by
  have h1 := intersect_merge_a01_312 (p := scrPtr) (m := m7) (by framecalc using hm7)
  have hx := sep_mono (P' := ArfAt st4 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt4 h)
    (by framecalc using h1 : (ArfAt st3 xPtr (.finite bx.mid) ⋆ _) m7)
  have hy := sep_mono (P' := ArfAt st4 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExt4 h)
    (by framecalc using hx : (ArfAt st3 yPtr (.finite by_.mid) ⋆ _) m7)
  have hxy := intersect_repack_xy (m := m7) (by framecalc using hy)
  unfold AcbCtxPtrs at hxy
  have hctx := acbCtxPtrs_to_arbCtx (m := m7) hs3.1 hs3.2.1 hs3.2.2
    (by unfold AcbCtxPtrs; framecalc using hxy :
      (AcbCtxPtrs ctx pool st4 (scrPtr + 360#64) (scrCap - 360) ⋆ _) m7)
  framecalc using hctx

theorem intersect_fail_6_pack {ctx pool resPtr xPtr yPtr scrPtr loM loO hiM hiO : BitVec 64}
    {scrCap : Nat} {st3 stHi st10 st11 : PoolState} {bx by_ : RatBall}
    {vLo vHi vSum : ArfVal} {eLo eHi eSum : Option Rat} {R : Mem 64 → Prop} {m16 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf11 : st11.Wf) (hExt3Hi : st3.Extends stHi)
    (hExtHi11 : stHi.Extends st11) (_hExt11 : st10.Extends st11)
    (hLoSlots : (loM = scrPtr + 48#64 ∧ loO = scrPtr + 72#64) ∨
      (loM = scrPtr + 72#64 ∧ loO = scrPtr + 48#64))
    (hHiSlots : (hiM = scrPtr + 96#64 ∧ hiO = scrPtr + 120#64) ∨
      (hiM = scrPtr + 120#64 ∧ hiO = scrPtr + 96#64))
    (hm16 : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      region scrPtr 48 ⋆ ArfAt st11 loM vLo ⋆ ArfSlot loO ⋆ ArfAt st11 hiM vHi ⋆ ArfSlot hiO ⋆
      ArfAt st10 (scrPtr + 144#64) vSum ⋆ ArfSlot (scrPtr + 168#64) ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ MagAt (scrPtr + 256#64) eLo ⋆ MagAt (scrPtr + 272#64) eHi ⋆
      MagAt (scrPtr + 288#64) eSum ⋆ MagSlot (scrPtr + 304#64) ⋆ ArbSlot (scrPtr + 320#64) ⋆
      ArfAt stHi xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt stHi yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m16) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m16 := by
  have h1 := arfAt_to_slot_sepQ (by framecalc using hm16 : (ArfAt st11 loM vLo ⋆ _) m16)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st11 hiM vHi ⋆ _) m16)
  have h3 := intersect_merge_a05 (p := scrPtr) (m := m16) hLoSlots hHiSlots (by framecalc using h2)
  have h4 := arfAt_to_slot_sepQ
    (by framecalc using h3 : (ArfAt st10 (scrPtr + 144#64) vSum ⋆ _) m16)
  have h5 := magAt_to_slot_sepQ (by framecalc using h4 : (MagAt (scrPtr + 256#64) eLo ⋆ _) m16)
  have h6 := magAt_to_slot_sepQ (by framecalc using h5 : (MagAt (scrPtr + 272#64) eHi ⋆ _) m16)
  have h7 := magAt_to_slot_sepQ (by framecalc using h6 : (MagAt (scrPtr + 288#64) eSum ⋆ _) m16)
  have hm123 := intersect_merge_m123 (p := scrPtr) (m := m16)
    (by framecalc using h7 : (MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ _) m16)
  have h8 := intersect_collapse_d (p := scrPtr) (m := m16) (by framecalc using hm123)
  have h9 := intersect_merge_320_40 (p := scrPtr) (m := m16) (by framecalc using h8)
  have hx := sep_mono (P' := ArfAt st11 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExtHi11 h)
    (by framecalc using h9 : (ArfAt stHi xPtr (.finite bx.mid) ⋆ _) m16)
  have hy := sep_mono (P' := ArfAt st11 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExtHi11 h)
    (by framecalc using hx : (ArfAt stHi yPtr (.finite by_.mid) ⋆ _) m16)
  have hxy := intersect_repack_xy (m := m16) (by framecalc using hy)
  exact ⟨st11, 360, .indet, Or.inl rfl, hwf11, PoolState.Extends.trans hExt3Hi hExtHi11, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_5_pack {ctx pool resPtr xPtr yPtr scrPtr loM loO hiM hiO : BitVec 64}
    {scrCap : Nat} {st3 stHi st10 : PoolState} {bx by_ : RatBall} {vLo vHi : ArfVal}
    {eLo eHi : Option Rat} {R : Mem 64 → Prop} {m15 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf10 : st10.Wf) (hExt3Hi : st3.Extends stHi)
    (hExt10 : stHi.Extends st10)
    (hLoSlots : (loM = scrPtr + 48#64 ∧ loO = scrPtr + 72#64) ∨
      (loM = scrPtr + 72#64 ∧ loO = scrPtr + 48#64))
    (hHiSlots : (hiM = scrPtr + 96#64 ∧ hiO = scrPtr + 120#64) ∨
      (hiM = scrPtr + 120#64 ∧ hiO = scrPtr + 96#64))
    (hm15 : (ArbCtxPtrs ctx pool st10 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      region scrPtr 48 ⋆ ArfAt st10 loM vLo ⋆ ArfSlot loO ⋆ ArfAt st10 hiM vHi ⋆ ArfSlot hiO ⋆
      ArfSlot (scrPtr + 144#64) ⋆ ArfSlot (scrPtr + 168#64) ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ MagAt (scrPtr + 256#64) eLo ⋆ MagAt (scrPtr + 272#64) eHi ⋆
      MagSlot (scrPtr + 288#64) ⋆ MagSlot (scrPtr + 304#64) ⋆ ArbSlot (scrPtr + 320#64) ⋆
      ArfAt stHi xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt stHi yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m15) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m15 := by
  have h1 := arfAt_to_slot_sepQ (by framecalc using hm15 : (ArfAt st10 loM vLo ⋆ _) m15)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st10 hiM vHi ⋆ _) m15)
  have h3 := intersect_merge_a05 (p := scrPtr) (m := m15) hLoSlots hHiSlots (by framecalc using h2)
  have h4 := magAt_to_slot_sepQ (by framecalc using h3 : (MagAt (scrPtr + 256#64) eLo ⋆ _) m15)
  have h5 := magAt_to_slot_sepQ (by framecalc using h4 : (MagAt (scrPtr + 272#64) eHi ⋆ _) m15)
  have hm123 := intersect_merge_m123 (p := scrPtr) (m := m15)
    (by framecalc using h5 : (MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ _) m15)
  have h6 := intersect_collapse_d (p := scrPtr) (m := m15) (by framecalc using hm123)
  have h7 := intersect_merge_320_40 (p := scrPtr) (m := m15) (by framecalc using h6)
  have hx := sep_mono (P' := ArfAt st10 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt10 h)
    (by framecalc using h7 : (ArfAt stHi xPtr (.finite bx.mid) ⋆ _) m15)
  have hy := sep_mono (P' := ArfAt st10 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExt10 h)
    (by framecalc using hx : (ArfAt stHi yPtr (.finite by_.mid) ⋆ _) m15)
  have hxy := intersect_repack_xy (m := m15) (by framecalc using hy)
  exact ⟨st10, 360, .indet, Or.inl rfl, hwf10, PoolState.Extends.trans hExt3Hi hExt10, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_c0_pack {ctx pool resPtr xPtr yPtr scrPtr loM loO hiM hiO : BitVec 64}
    {scrCap : Nat} {st3 stHi : PoolState} {bx by_ : RatBall} {vLo vHi : ArfVal}
    {eLo eHi : Option Rat} {R : Mem 64 → Prop} {m14 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwfHi : stHi.Wf) (hExt3Hi : st3.Extends stHi)
    (hLoSlots : (loM = scrPtr + 48#64 ∧ loO = scrPtr + 72#64) ∨
      (loM = scrPtr + 72#64 ∧ loO = scrPtr + 48#64))
    (hHiSlots : (hiM = scrPtr + 96#64 ∧ hiO = scrPtr + 120#64) ∨
      (hiM = scrPtr + 120#64 ∧ hiO = scrPtr + 96#64))
    (hm14 : (ArbCtxPtrs ctx pool stHi (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      region scrPtr 48 ⋆ ArfAt stHi loM vLo ⋆ ArfSlot loO ⋆ ArfAt stHi hiM vHi ⋆ ArfSlot hiO ⋆
      region (scrPtr + 144#64) 48 ⋆ MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆
      MagSlot (scrPtr + 224#64) ⋆ MagSlot (scrPtr + 240#64) ⋆ MagAt (scrPtr + 256#64) eLo ⋆
      MagAt (scrPtr + 272#64) eHi ⋆ region (scrPtr + 288#64) 72 ⋆
      ArfAt stHi xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt stHi yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m14) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m14 := by
  have h1 := arfAt_to_slot_sepQ (by framecalc using hm14 : (ArfAt stHi loM vLo ⋆ _) m14)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt stHi hiM vHi ⋆ _) m14)
  have h3 := magAt_to_slot_sepQ (by framecalc using h2 : (MagAt (scrPtr + 256#64) eLo ⋆ _) m14)
  have h4 := magAt_to_slot_sepQ (by framecalc using h3 : (MagAt (scrPtr + 272#64) eHi ⋆ _) m14)
  have hm123 := intersect_merge_m123 (p := scrPtr) (m := m14)
    (by framecalc using h4 : (MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ _) m14)
  have h5 := intersect_collapse_c0 (p := scrPtr) (m := m14) hLoSlots hHiSlots
    (by framecalc using hm123)
  have hxy := intersect_repack_xy (m := m14) (by framecalc using h5)
  exact ⟨stHi, 360, .indet, Or.inl rfl, hwfHi, hExt3Hi, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_4_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st6 st7 st8 st9 : PoolState} {bx by_ : RatBall} {vLx vLy vHx : ArfVal}
    {eLx eLy eHx : Option Rat} {R : Mem 64 → Prop} {m12 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf9 : st9.Wf) (hExt39 : st3.Extends st9) (hExt9 : st8.Extends st9)
    (hm12 : (ArbCtxPtrs ctx pool st9 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st8 scrPtr (.finite bx.rad) ⋆ ArfAt st9 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfAt st6 (scrPtr + 48#64) vLx ⋆ ArfAt st7 (scrPtr + 72#64) vLy ⋆
      ArfAt st8 (scrPtr + 96#64) vHx ⋆ ArfSlot (scrPtr + 120#64) ⋆ region (scrPtr + 144#64) 48 ⋆
      MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆ MagAt (scrPtr + 224#64) eHx ⋆
      MagSlot (scrPtr + 240#64) ⋆ region (scrPtr + 256#64) 104 ⋆
      ArfAt st8 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st9 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m12) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m12 := by
  have h0 :=
    arfAt_to_slot_sepQ (by framecalc using hm12 : (ArfAt st8 scrPtr (.finite bx.rad) ⋆ _) m12)
  have h1 := arfAt_to_slot_sepQ
    (by framecalc using h0 : (ArfAt st9 (scrPtr + 24#64) (.finite by_.rad) ⋆ _) m12)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st6 (scrPtr + 48#64) vLx ⋆ _) m12)
  have h3 := arfAt_to_slot_sepQ (by framecalc using h2 : (ArfAt st7 (scrPtr + 72#64) vLy ⋆ _) m12)
  have h4 := arfAt_to_slot_sepQ (by framecalc using h3 : (ArfAt st8 (scrPtr + 96#64) vHx ⋆ _) m12)
  have h5 := magAt_to_slot_sepQ (by framecalc using h4 : (MagAt (scrPtr + 192#64) eLx ⋆ _) m12)
  have h6 := magAt_to_slot_sepQ (by framecalc using h5 : (MagAt (scrPtr + 208#64) eLy ⋆ _) m12)
  have h7 := magAt_to_slot_sepQ (by framecalc using h6 : (MagAt (scrPtr + 224#64) eHx ⋆ _) m12)
  have h8 := intersect_collapse_b (p := scrPtr) (m := m12) (by framecalc using h7)
  have hx := sep_mono (P' := ArfAt st9 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt9 h)
    (by framecalc using h8 : (ArfAt st8 xPtr (.finite bx.mid) ⋆ _) m12)
  have hxy := intersect_repack_xy (m := m12) (by framecalc using hx)
  exact ⟨st9, 360, .indet, Or.inl rfl, hwf9, hExt39, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_3_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st6 st7 st8 : PoolState} {bx by_ : RatBall} {vLx vLy : ArfVal}
    {eLx eLy : Option Rat} {R : Mem 64 → Prop} {m11 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf8 : st8.Wf) (hExt38 : st3.Extends st8) (hExt8 : st7.Extends st8)
    (hm11 : (ArbCtxPtrs ctx pool st8 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st8 scrPtr (.finite bx.rad) ⋆ ArfAt st7 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfAt st6 (scrPtr + 48#64) vLx ⋆ ArfAt st7 (scrPtr + 72#64) vLy ⋆
      ArfSlot (scrPtr + 96#64) ⋆ ArfSlot (scrPtr + 120#64) ⋆ region (scrPtr + 144#64) 48 ⋆
      MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ region (scrPtr + 256#64) 104 ⋆
      ArfAt st8 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st7 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m11) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m11 := by
  have h0 :=
    arfAt_to_slot_sepQ (by framecalc using hm11 : (ArfAt st8 scrPtr (.finite bx.rad) ⋆ _) m11)
  have h1 := arfAt_to_slot_sepQ
    (by framecalc using h0 : (ArfAt st7 (scrPtr + 24#64) (.finite by_.rad) ⋆ _) m11)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st6 (scrPtr + 48#64) vLx ⋆ _) m11)
  have h3 := arfAt_to_slot_sepQ (by framecalc using h2 : (ArfAt st7 (scrPtr + 72#64) vLy ⋆ _) m11)
  have h4 := magAt_to_slot_sepQ (by framecalc using h3 : (MagAt (scrPtr + 192#64) eLx ⋆ _) m11)
  have h5 := magAt_to_slot_sepQ (by framecalc using h4 : (MagAt (scrPtr + 208#64) eLy ⋆ _) m11)
  have h6 := intersect_collapse_b (p := scrPtr) (m := m11) (by framecalc using h5)
  have hy := sep_mono (P' := ArfAt st8 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExt8 h)
    (by framecalc using h6 : (ArfAt st7 yPtr (.finite by_.mid) ⋆ _) m11)
  have hxy := intersect_repack_xy (m := m11) (by framecalc using hy)
  exact ⟨st8, 360, .indet, Or.inl rfl, hwf8, hExt38, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_2_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st6 st7 : PoolState} {bx by_ : RatBall} {vLx : ArfVal} {eLx : Option Rat}
    {R : Mem 64 → Prop} {m10 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf7 : st7.Wf) (hExt37 : st3.Extends st7) (hExt7 : st6.Extends st7)
    (hm10 : (ArbCtxPtrs ctx pool st7 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st6 scrPtr (.finite bx.rad) ⋆ ArfAt st7 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfAt st6 (scrPtr + 48#64) vLx ⋆ ArfSlot (scrPtr + 72#64) ⋆
      ArfSlot (scrPtr + 96#64) ⋆ ArfSlot (scrPtr + 120#64) ⋆ region (scrPtr + 144#64) 48 ⋆
      MagAt (scrPtr + 192#64) eLx ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ region (scrPtr + 256#64) 104 ⋆
      ArfAt st6 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st7 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m10) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m10 := by
  have h0 :=
    arfAt_to_slot_sepQ (by framecalc using hm10 : (ArfAt st6 scrPtr (.finite bx.rad) ⋆ _) m10)
  have h1 := arfAt_to_slot_sepQ
    (by framecalc using h0 : (ArfAt st7 (scrPtr + 24#64) (.finite by_.rad) ⋆ _) m10)
  have h2 := arfAt_to_slot_sepQ (by framecalc using h1 : (ArfAt st6 (scrPtr + 48#64) vLx ⋆ _) m10)
  have h3 := magAt_to_slot_sepQ (by framecalc using h2 : (MagAt (scrPtr + 192#64) eLx ⋆ _) m10)
  have h4 := intersect_collapse_b (p := scrPtr) (m := m10) (by framecalc using h3)
  have hx := sep_mono (P' := ArfAt st7 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt7 h)
    (by framecalc using h4 : (ArfAt st6 xPtr (.finite bx.mid) ⋆ _) m10)
  have hxy := intersect_repack_xy (m := m10) (by framecalc using hx)
  exact ⟨st7, 360, .indet, Or.inl rfl, hwf7, hExt37, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_fail_1_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st5 st6 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m9 : Mem 64}
    (h360Le : 360 ≤ scrCap) (hwf6 : st6.Wf) (hExt36 : st3.Extends st6) (hExt6 : st5.Extends st6)
    (hm9 : (ArbCtxPtrs ctx pool st6 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st6 scrPtr (.finite bx.rad) ⋆ ArfAt st5 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfSlot (scrPtr + 48#64) ⋆ ArfSlot (scrPtr + 72#64) ⋆
      ArfSlot (scrPtr + 96#64) ⋆ ArfSlot (scrPtr + 120#64) ⋆ region (scrPtr + 144#64) 48 ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ region (scrPtr + 256#64) 104 ⋆
      ArfAt st6 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st5 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m9) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m9 := by
  have h0 := arfAt_to_slot_sepQ
    (by framecalc using hm9 : (ArfAt st6 scrPtr (.finite bx.rad) ⋆ _) m9)
  have h1 := arfAt_to_slot_sepQ
    (by framecalc using h0 : (ArfAt st5 (scrPtr + 24#64) (.finite by_.rad) ⋆ _) m9)
  have h2 := intersect_collapse_b (p := scrPtr) (m := m9) (by framecalc using h1)
  have hy := sep_mono (P' := ArfAt st6 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExt6 h)
    (by framecalc using h2 : (ArfAt st5 yPtr (.finite by_.mid) ⋆ _) m9)
  have hxy := intersect_repack_xy (m := m9) (by framecalc using hy)
  exact ⟨st6, 360, .indet, Or.inl rfl, hwf6, hExt36, h360Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hxy⟩

theorem intersect_lo_cmp_wp {rs : List Ty} {Γ : Env}
    (hArfCmp : Γ.Has "arf_cmp" arfCmpOomSpec)
    {ctx pool resPtr xPtr yPtr scrPtr a2 a3 : BitVec 64} {scrCap : Nat}
    {st9 : PoolState} {bx by_ : RatBall} {vLx vLy vHx vHy : ArfVal}
    {eLx eLy eHx eHy : Option Rat} {R : Mem 64 → Prop} {m12 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hs3 : scrCap - 360 < 2 ^ 58 ∧ 0 < (scrPtr + 360#64).toNat ∧
      (scrPtr + 360#64).toNat + (scrCap - 360) < 2 ^ 64)
    (hwf9 : st9.Wf) (ha2 : a2 = scrPtr + 48#64) (ha3 : a3 = scrPtr + 72#64)
    (hm12 : (ArbCtxPtrs ctx pool st9 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st9 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st9 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆
      ArfAt st9 (scrPtr + 48#64) vLx ⋆ ArfAt st9 (scrPtr + 72#64) vLy ⋆
      ArfAt st9 (scrPtr + 96#64) vHx ⋆ ArfAt st9 (scrPtr + 120#64) vHy ⋆
      region (scrPtr + 144#64) 48 ⋆ MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
      MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆
      region (scrPtr + 256#64) 104 ⋆ R) m12)
    (hCont : ∀ (rcC : BitVec 64) (_stLo : PoolState) (loM _loO : BitVec 64) (_vLo : ArfVal)
      (mLo : Mem 64),
      IntersectLoInv ctx pool resPtr xPtr yPtr scrPtr scrCap st9 bx by_ vLx vLy vHx vHy eLx eLy
        eHx eHy R loM mLo →
      (rcC.toInt ≥ 0 → loM = a2) → (rcC.toInt < 0 → loM = a3) →
      wp Γ Q X (k (rcC, ())) mLo) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_cmp"
      (Arg.var pool, Arg.var a2, Arg.var a3, ()) k) m12 := by
  obtain ⟨_, _, _, ha12⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm12 : (ArbCtxPtrs ctx pool st9 _ _ ⋆ _) m12)
  have h23 := arfCmpPair_of_disj (by unfold AcbCtxPtrs at ha12; framecalc using ha12 :
    (ArfAt st9 (scrPtr + 48#64) vLx ⋆ ArfAt st9 (scrPtr + 72#64) vLy ⋆ _) m12)
  have hcmp23 := h23.2
  refine wp_call_spec hArfCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st9, vLx, vLy, _, hwf9, by rw [ha2, ha3]; framecalc using hcmp23,
    fun rcC stLo mLo hwfLo hExtLo _ hmLo => ?_⟩
  have hmLoD := arfCmpPair_to_disj h23.1 (by rw [ha2, ha3] at hmLo; framecalc using hmLo :
    (ArfCmpPair stLo (scrPtr + 48#64) (scrPtr + 72#64) vLx vLy ⋆ _) mLo)
  have hA := acbCtxPtrs_to_arbCtx (m := mLo) hs3.1 hs3.2.1 hs3.2.2
    (by unfold AcbCtxPtrs; framecalc using hmLoD :
      (AcbCtxPtrs ctx pool stLo (scrPtr + 360#64) (scrCap - 360) ⋆ _) mLo)
  have hB := sep_mono (P' := ArfAt stLo xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExtLo h)
    (by framecalc using hA : (ArfAt st9 xPtr (.finite bx.mid) ⋆ _) mLo)
  have hC := sep_mono (P' := ArfAt stLo yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExtLo h)
    (by framecalc using hB : (ArfAt st9 yPtr (.finite by_.mid) ⋆ _) mLo)
  have hD := sep_mono (P' := ArfAt stLo (scrPtr + 96#64) vHx) (fun _ h => ArfAt.mono hExtLo h)
    (by framecalc using hC : (ArfAt st9 (scrPtr + 96#64) vHx ⋆ _) mLo)
  have hE := sep_mono (P' := ArfAt stLo (scrPtr + 120#64) vHy) (fun _ h => ArfAt.mono hExtLo h)
    (by framecalc using hD : (ArfAt st9 (scrPtr + 120#64) vHy ⋆ _) mLo)
  by_cases hge : rcC.toInt ≥ 0
  · have hDrop := arfAt_to_slot_sepQ
      (by framecalc using hE : (ArfAt stLo (scrPtr + 72#64) vLy ⋆ _) mLo)
    have h48 := intersect_merge_a01 (p := scrPtr) (m := mLo)
      (by framecalc using hDrop : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ _) mLo)
    exact hCont rcC stLo a2 (scrPtr + 72#64) vLx mLo
      ⟨stLo, scrPtr + 72#64, vLx, hwfLo, hExtLo, Or.inl ⟨ha2, rfl, rfl⟩,
        by rw [ha2]; framecalc using h48⟩
      (fun _ => rfl) (fun hlt => absurd hge (by omega))
  · have hlt : rcC.toInt < 0 := by omega
    have hDrop := arfAt_to_slot_sepQ
      (by framecalc using hE : (ArfAt stLo (scrPtr + 48#64) vLx ⋆ _) mLo)
    have h48 := intersect_merge_a01 (p := scrPtr) (m := mLo)
      (by framecalc using hDrop : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ _) mLo)
    exact hCont rcC stLo a3 (scrPtr + 48#64) vLy mLo
      ⟨stLo, scrPtr + 48#64, vLy, hwfLo, hExtLo, Or.inr ⟨ha3, rfl, rfl⟩,
        by rw [ha3]; framecalc using h48⟩
      (fun h => absurd h (by omega)) (fun _ => rfl)

theorem intersect_hi_cmp_wp {rs : List Ty} {Γ : Env}
    (hArfCmp : Γ.Has "arf_cmp" arfCmpOomSpec)
    {ctx pool resPtr xPtr yPtr scrPtr loM loO a4 a5 : BitVec 64} {scrCap : Nat}
    {stLo : PoolState} {bx by_ : RatBall} {vLo vHx vHy : ArfVal}
    {eLx eLy eHx eHy : Option Rat} {R : Mem 64 → Prop} {mLo : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hs3 : scrCap - 360 < 2 ^ 58 ∧ 0 < (scrPtr + 360#64).toNat ∧
      (scrPtr + 360#64).toNat + (scrCap - 360) < 2 ^ 64)
    (hwfLo : stLo.Wf) (ha4 : a4 = scrPtr + 96#64) (ha5 : a5 = scrPtr + 120#64)
    (hmLo : (ArbCtxPtrs ctx pool stLo (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt stLo xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt stLo yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      region scrPtr 48 ⋆ ArfAt stLo loM vLo ⋆ ArfSlot loO ⋆
      ArfAt stLo (scrPtr + 96#64) vHx ⋆ ArfAt stLo (scrPtr + 120#64) vHy ⋆
      region (scrPtr + 144#64) 48 ⋆ MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
      MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆
      region (scrPtr + 256#64) 104 ⋆ R) mLo)
    (hCont : ∀ (rcC : BitVec 64) (_stHi : PoolState) (hiM _hiO : BitVec 64) (_vHi : ArfVal)
      (mHi : Mem 64),
      IntersectHiInv ctx pool resPtr xPtr yPtr scrPtr loM loO scrCap stLo bx by_ vLo vHx vHy eLx
        eLy eHx eHy R hiM mHi →
      (rcC.toInt ≤ 0 → hiM = a4) → (rcC.toInt > 0 → hiM = a5) →
      wp Γ Q X (k (rcC, ())) mHi) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_cmp"
      (Arg.var pool, Arg.var a4, Arg.var a5, ()) k) mLo := by
  obtain ⟨_, _, _, haLo⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hmLo : (ArbCtxPtrs ctx pool stLo _ _ ⋆ _) mLo)
  have h45 := arfCmpPair_of_disj (by unfold AcbCtxPtrs at haLo; framecalc using haLo :
    (ArfAt stLo (scrPtr + 96#64) vHx ⋆ ArfAt stLo (scrPtr + 120#64) vHy ⋆ _) mLo)
  have hcmp45 := h45.2
  refine wp_call_spec hArfCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨stLo, vHx, vHy, _, hwfLo, by rw [ha4, ha5]; framecalc using hcmp45,
    fun rcC stHi mHi hwfHi hExtHi _ hmHi => ?_⟩
  have hmHiD := arfCmpPair_to_disj h45.1 (by rw [ha4, ha5] at hmHi; framecalc using hmHi :
    (ArfCmpPair stHi (scrPtr + 96#64) (scrPtr + 120#64) vHx vHy ⋆ _) mHi)
  have hA := acbCtxPtrs_to_arbCtx (m := mHi) hs3.1 hs3.2.1 hs3.2.2
    (by unfold AcbCtxPtrs; framecalc using hmHiD :
      (AcbCtxPtrs ctx pool stHi (scrPtr + 360#64) (scrCap - 360) ⋆ _) mHi)
  have hB := sep_mono (P' := ArfAt stHi xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExtHi h)
    (by framecalc using hA : (ArfAt stLo xPtr (.finite bx.mid) ⋆ _) mHi)
  have hC := sep_mono (P' := ArfAt stHi yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExtHi h)
    (by framecalc using hB : (ArfAt stLo yPtr (.finite by_.mid) ⋆ _) mHi)
  have hD := sep_mono (P' := ArfAt stHi loM vLo) (fun _ h => ArfAt.mono hExtHi h)
    (by framecalc using hC : (ArfAt stLo loM vLo ⋆ _) mHi)
  by_cases hle : rcC.toInt ≤ 0
  · have hDrop := arfAt_to_slot_sepQ
      (by framecalc using hD : (ArfAt stHi (scrPtr + 120#64) vHy ⋆ _) mHi)
    exact hCont rcC stHi a4 (scrPtr + 120#64) vHx mHi
      ⟨stHi, scrPtr + 120#64, vHx, hwfHi, hExtHi, Or.inl ⟨ha4, rfl, rfl⟩,
        by rw [ha4]; framecalc using hDrop⟩
      (fun _ => rfl) (fun hgt => absurd hle (by omega))
  · have hgt : rcC.toInt > 0 := by omega
    have hDrop := arfAt_to_slot_sepQ
      (by framecalc using hD : (ArfAt stHi (scrPtr + 96#64) vHx ⋆ _) mHi)
    exact hCont rcC stHi a5 (scrPtr + 96#64) vHy mHi
      ⟨stHi, scrPtr + 96#64, vHy, hwfHi, hExtHi, Or.inr ⟨ha5, rfl, rfl⟩,
        by rw [ha5]; framecalc using hDrop⟩
      (fun h => absurd h (by omega)) (fun _ => rfl)

theorem intersect_phase_b_prep {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st4 st5 : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hs3 : scrCap - 360 < 2 ^ 58 ∧ 0 < (scrPtr + 360#64).toNat ∧
      (scrPtr + 360#64).toNat + (scrCap - 360) < 2 ^ 64)
    (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5)
    (hm8 : (AcbCtxPtrs ctx pool st5 (scrPtr + 360#64) (scrCap - 360) ⋆
      ArfAt st4 scrPtr (.finite bx.rad) ⋆ ArfAt st5 (scrPtr + 24#64) (.finite by_.rad) ⋆
      region (scrPtr + 48#64) 312 ⋆ ArbSlot resPtr ⋆
      ArfAt st3 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st3 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m8) :
    (ArbCtxPtrs ctx pool st5 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st5 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st5 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      ArfAt st5 scrPtr (.finite bx.rad) ⋆ ArfAt st5 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfSlot (scrPtr + 48#64) ⋆ ArfSlot (scrPtr + 72#64) ⋆
      ArfSlot (scrPtr + 96#64) ⋆ ArfSlot (scrPtr + 120#64) ⋆ region (scrPtr + 144#64) 48 ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆
      MagSlot (scrPtr + 224#64) ⋆ MagSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 256#64) 104 ⋆ R) m8 ∧
    ((scrPtr + 48#64 ≠ xPtr) ∧ (scrPtr + 48#64 ≠ scrPtr) ∧ (xPtr ≠ scrPtr) ∧
     (scrPtr + 72#64 ≠ yPtr) ∧ (scrPtr + 72#64 ≠ scrPtr + 24#64) ∧ (yPtr ≠ scrPtr + 24#64) ∧
     (scrPtr + 96#64 ≠ xPtr) ∧ (scrPtr + 96#64 ≠ scrPtr) ∧
     (scrPtr + 120#64 ≠ yPtr) ∧ (scrPtr + 120#64 ≠ scrPtr + 24#64)) := by
  have hExt35 := PoolState.Extends.trans hExt4 hExt5
  have hm8a := sep_mono (P' := ArfAt st5 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt35 h)
    (by framecalc using hm8 : (ArfAt st3 xPtr (.finite bx.mid) ⋆ _) m8)
  have hm8b := sep_mono (P' := ArfAt st5 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExt35 h)
    (by framecalc using hm8a : (ArfAt st3 yPtr (.finite by_.mid) ⋆ _) m8)
  have hm8c := sep_mono (P' := ArfAt st5 scrPtr (.finite bx.rad)) (fun _ h => ArfAt.mono hExt5 h)
    (by framecalc using hm8b : (ArfAt st4 scrPtr (.finite bx.rad) ⋆ _) m8)
  have hm8s := intersect_split_b (p := scrPtr) (m := m8)
    (by framecalc using hm8c : (region (scrPtr + 48#64) 312 ⋆ _) m8)
  unfold AcbCtxPtrs at hm8s
  have hm8ctx := acbCtxPtrs_to_arbCtx (m := m8) hs3.1 hs3.2.1 hs3.2.2
    (by unfold AcbCtxPtrs; framecalc using hm8s :
      (AcbCtxPtrs ctx pool st5 (scrPtr + 360#64) (scrCap - 360) ⋆ _) m8)
  exact ⟨by framecalc using hm8ctx, intersect_b_ne (p := scrPtr) (m :=
    m8) (by framecalc using hm8ctx)⟩

theorem intersect_choose_set_cand {rs : List Ty} {Γ : Env}
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    {ctx pool resPtr xPtr yPtr scrPtr cand : BitVec 64} {scrCap : Nat}
    {st3 st11 : PoolState} {bx by_ : RatBall} {vCand2 : ArbVal} {R : Mem 64 → Prop}
    {mC : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (h360Le : 360 ≤ scrCap) (hwf11 : st11.Wf) (hExt311 : st3.Extends st11)
    (hcandEq : cand = scrPtr + 320#64) (hC2Fin : vCand2.isFinite = true)
    (hSndC : ∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → vCand2.contains r)
    (hneRC : resPtr ≠ scrPtr + 320#64)
    (hmC : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArbAt st11 xPtr (.ball bx) ⋆ ArbAt st11 yPtr (.ball by_) ⋆
      ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ region scrPtr 320 ⋆ R) mC)
    (hAfter : ∀ mF,
      IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 1#64 mF →
      wp Γ Q X k mF) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var resPtr, Arg.var cand, ()) (fun _ => k)) mC := by
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st11, vCand2, _, hwf11, by
    rw [hcandEq]
    exact (q_arbUnaryPre_of_disj (by framecalc using hmC :
      (ArbSlot resPtr ⋆ ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mC)).2,
    fun mF hmF => ?_⟩
  rw [hcandEq] at hmF
  have hR := q_arbUnaryRest_of_disj hneRC
    (by framecalc using hmF : (ArbUnaryRest st11 resPtr (scrPtr + 320#64) vCand2 ⋆ _) mF)
  have hS := intersect_merge_320_40 (p := scrPtr) (m := mF) (by
    have s := q_arbAt_to_slot_sep
      (by framecalc using hR : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mF)
    framecalc using s)
  exact hAfter mF ⟨st11, 360, vCand2, Or.inr rfl, hwf11, hExt311, h360Le,
    fun _ => ⟨hSndC, hC2Fin, by framecalc using hS⟩, fun h => absurd h (by decide)⟩

theorem intersect_choose_set_ball {rs : List Ty} {Γ : Env}
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    {ctx pool resPtr pPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st11 : PoolState} {bp bx by_ : RatBall} {vCand2 : ArbVal} {R : Mem 64 → Prop}
    {mC : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (h360Le : 360 ≤ scrCap) (hwf11 : st11.Wf) (hExt311 : st3.Extends st11)
    (hdisjRP : resPtr ≠ pPtr)
    (hBest : (pPtr = xPtr ∧ bp = bx) ∨ (pPtr = yPtr ∧ bp = by_))
    (hSndB : ∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → (ArbVal.ball bp).contains r)
    (hmC : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ region scrPtr 320 ⋆
      ArbAt st11 xPtr (.ball bx) ⋆ ArbAt st11 yPtr (.ball by_) ⋆ R) mC)
    (hAfter : ∀ mF,
      IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 1#64 mF →
      wp Γ Q X k mF) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var resPtr, Arg.var pPtr, ()) (fun _ => k)) mC := by
  rcases hBest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st11, .ball bp, _, hwf11,
      (q_arbUnaryPre_of_disj (by framecalc using hmC :
        (ArbSlot resPtr ⋆ ArbAt st11 pPtr (.ball bp) ⋆ _) mC)).2,
      fun mF hmF => ?_⟩
    have hR := q_arbUnaryRest_of_disj hdisjRP
      (by framecalc using hmF : (ArbUnaryRest st11 resPtr pPtr (.ball bp) ⋆ _) mF)
    have hS := intersect_merge_320_40 (p := scrPtr) (m := mF) (by
      have s := q_arbAt_to_slot_sep
        (by framecalc using hR : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mF)
      framecalc using s)
    exact hAfter mF ⟨st11, 360, .ball bp, Or.inr rfl, hwf11, hExt311, h360Le,
      fun _ => ⟨hSndB, rfl, by framecalc using hS⟩, fun h => absurd h (by decide)⟩
  · refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st11, .ball bp, _, hwf11,
      (q_arbUnaryPre_of_disj (by framecalc using hmC :
        (ArbSlot resPtr ⋆ ArbAt st11 pPtr (.ball bp) ⋆ _) mC)).2,
      fun mF hmF => ?_⟩
    have hR := q_arbUnaryRest_of_disj hdisjRP
      (by framecalc using hmF : (ArbUnaryRest st11 resPtr pPtr (.ball bp) ⋆ _) mF)
    have hS := intersect_merge_320_40 (p := scrPtr) (m := mF) (by
      have s := q_arbAt_to_slot_sep
        (by framecalc using hR : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mF)
      framecalc using s)
    exact hAfter mF ⟨st11, 360, .ball bp, Or.inr rfl, hwf11, hExt311, h360Le,
      fun _ => ⟨hSndB, rfl, by framecalc using hS⟩, fun h => absurd h (by decide)⟩

theorem intersect_ret_arb_set {rs : List Ty} {Γ : Env}
    (hArbSet : Γ.Has "arb_set" arbSetFullSpec)
    {ctx pool resPtr srcPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vsrc : ArbVal} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf : st.Wf) (hdisj : resPtr ≠ srcPtr)
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt st srcPtr vsrc ⋆ R) m)
    (hAfter : ∀ m1,
      (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbAt st resPtr vsrc ⋆ ArbAt st srcPtr vsrc ⋆ R) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var resPtr, Arg.var srcPtr, ()) (fun _ => k)) m := by
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vsrc, _, hwf,
    (q_arbUnaryPre_of_disj (by framecalc using hm :
      (ArbSlot resPtr ⋆ ArbAt st srcPtr vsrc ⋆ _) m)).2,
    fun m1 hm1 => ?_⟩
  have h := q_arbUnaryRest_of_disj hdisj
    (by framecalc using hm1 : (ArbUnaryRest st resPtr srcPtr vsrc ⋆ _) m1)
  exact hAfter m1 (by framecalc using h)

theorem intersect_fb_prep {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stF : PoolState} {bx by_ : RatBall} {R : Mem 64 → Prop} {mF : Mem 64}
    (hmF : (ArbCtxPtrs ctx pool stF (scrPtr + 360#64) (scrCap - 360) ⋆ region scrPtr 360 ⋆
      ArbSlot resPtr ⋆ ArbAt stF xPtr (.ball bx) ⋆ ArbAt stF yPtr (.ball by_) ⋆ R) mF) :
    ∃ rxm rxe rym rye, MagWord.Wf rxm rxe ∧ MagWord.Wf rym rye ∧
      loadVal mF i64 (xPtr + 24#64) = some rxm ∧ loadVal mF i64 (xPtr + 24#64 + 8#64) = some rxe ∧
      loadVal mF i64 (yPtr + 24#64) = some rym ∧ loadVal mF i64 (yPtr + 24#64 + 8#64) = some rye ∧
      (some rxe ≠ none) := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, hxF⟩ := q_arbAt_unpack
    (by framecalc using hmF : (ArbAt stF xPtr (.ball bx) ⋆ _) mF)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hyF⟩ := q_arbAt_unpack
    (by framecalc using hxF : (ArbAt stF yPtr (.ball by_) ⋆ _) mF)
  obtain ⟨rxm, rxe, hwrx, _, hlx0, hlx1⟩ := magAt_load_pair
    (by framecalc using hyF : (MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) mF)
  obtain ⟨rym, rye, hwry, _, hly0, hly1⟩ := magAt_load_pair
    (by framecalc using hyF : (MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) mF)
  exact ⟨rxm, rxe, rym, rye, hwrx, hwry, hlx0, hlx1, hly0, hly1, by simp⟩

theorem intersect_b4_to_cmp_prep {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st5 st6 st7 st8 st9 : PoolState} {bx by_ : RatBall} {vLx vLy vHx vHy : ArfVal}
    {eLx eLy eHx eHy : Option Rat} {R : Mem 64 → Prop} {m12 : Mem 64}
    (hExt6 : st5.Extends st6) (hExt7 : st6.Extends st7) (hExt8 : st7.Extends st8)
    (hExt9 : st8.Extends st9)
    (hm12 : (ArbCtxPtrs ctx pool st9 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st8 scrPtr (.finite bx.rad) ⋆ ArfAt st9 (scrPtr + 24#64) (.finite by_.rad) ⋆
      ArfAt st6 (scrPtr + 48#64) vLx ⋆ ArfAt st7 (scrPtr + 72#64) vLy ⋆
      ArfAt st8 (scrPtr + 96#64) vHx ⋆ ArfAt st9 (scrPtr + 120#64) vHy ⋆
      region (scrPtr + 144#64) 48 ⋆ MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
      MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆ region (scrPtr + 256#64) 104 ⋆
      ArfAt st8 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st9 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m12) :
    st5.Extends st9 ∧
    (ArbCtxPtrs ctx pool st9 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st9 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st9 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆
      ArfAt st9 (scrPtr + 48#64) vLx ⋆ ArfAt st9 (scrPtr + 72#64) vLy ⋆
      ArfAt st9 (scrPtr + 96#64) vHx ⋆ ArfAt st9 (scrPtr + 120#64) vHy ⋆
      region (scrPtr + 144#64) 48 ⋆ MagAt (scrPtr + 192#64) eLx ⋆ MagAt (scrPtr + 208#64) eLy ⋆
      MagAt (scrPtr + 224#64) eHx ⋆ MagAt (scrPtr + 240#64) eHy ⋆
      region (scrPtr + 256#64) 104 ⋆ R) m12 := by
  have hExt59 := PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7
    (PoolState.Extends.trans hExt8 hExt9))
  have h12s0 := arfAt_to_slot_sepQ
    (by framecalc using hm12 : (ArfAt st8 scrPtr (.finite bx.rad) ⋆ _) m12)
  have h12s1 := arfAt_to_slot_sepQ
    (by framecalc using h12s0 : (ArfAt st9 (scrPtr + 24#64) (.finite by_.rad) ⋆ _) m12)
  have h12x := sep_mono (P' := ArfAt st9 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExt9 h)
    (by framecalc using h12s1 : (ArfAt st8 xPtr (.finite bx.mid) ⋆ _) m12)
  have h12a2 := sep_mono (P' := ArfAt st9 (scrPtr + 48#64) vLx)
    (fun _ h => ArfAt.mono (PoolState.Extends.trans hExt7 (PoolState.Extends.trans hExt8 hExt9)) h)
    (by framecalc using h12x : (ArfAt st6 (scrPtr + 48#64) vLx ⋆ _) m12)
  have h12a3 := sep_mono (P' := ArfAt st9 (scrPtr + 72#64) vLy)
    (fun _ h => ArfAt.mono (PoolState.Extends.trans hExt8 hExt9) h)
    (by framecalc using h12a2 : (ArfAt st7 (scrPtr + 72#64) vLy ⋆ _) m12)
  have h12a4 := sep_mono (P' := ArfAt st9 (scrPtr + 96#64) vHx) (fun _ h => ArfAt.mono hExt9 h)
    (by framecalc using h12a3 : (ArfAt st8 (scrPtr + 96#64) vHx ⋆ _) m12)
  exact ⟨hExt59, by framecalc using h12a4⟩

theorem intersect_c_finish_prep {ctx pool resPtr xPtr yPtr scrPtr loM loO hiM hiO : BitVec 64}
    {scrCap : Nat} {st3 stHi st10 st11 : PoolState} {bx by_ : RatBall}
    {vLo vHi vSum vDif : ArfVal} {eLo eHi eSum eDif : Option Rat}
    {R : Mem 64 → Prop} {m16 : Mem 64}
    (hExt3Hi : st3.Extends stHi) (hExt10 : stHi.Extends st10) (hExt11 : st10.Extends st11)
    (hLoSlots : (loM = scrPtr + 48#64 ∧ loO = scrPtr + 72#64) ∨
      (loM = scrPtr + 72#64 ∧ loO = scrPtr + 48#64))
    (hHiSlots : (hiM = scrPtr + 96#64 ∧ hiO = scrPtr + 120#64) ∨
      (hiM = scrPtr + 120#64 ∧ hiO = scrPtr + 96#64))
    (hm16 : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      region scrPtr 48 ⋆ ArfAt st11 loM vLo ⋆ ArfSlot loO ⋆ ArfAt st11 hiM vHi ⋆ ArfSlot hiO ⋆
      ArfAt st10 (scrPtr + 144#64) vSum ⋆ ArfAt st11 (scrPtr + 168#64) vDif ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ MagAt (scrPtr + 256#64) eLo ⋆ MagAt (scrPtr + 272#64) eHi ⋆
      MagAt (scrPtr + 288#64) eSum ⋆ MagAt (scrPtr + 304#64) eDif ⋆ ArbSlot (scrPtr + 320#64) ⋆
      ArfAt stHi xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt stHi yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆ R) m16) :
    st3.Extends st11 ∧ scrPtr + 320#64 ≠ scrPtr + 144#64 ∧
    (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ ArbSlot resPtr ⋆
      ArfAt st11 xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆
      ArfAt st11 yPtr (.finite by_.mid) ⋆ MagAt (yPtr + 24#64) (some by_.rad) ⋆
      region scrPtr 144 ⋆ ArfAt st11 (scrPtr + 144#64) vSum ⋆ ArfAt st11 (scrPtr + 168#64) vDif ⋆
      MagSlot (scrPtr + 192#64) ⋆ MagSlot (scrPtr + 208#64) ⋆ MagSlot (scrPtr + 224#64) ⋆
      MagSlot (scrPtr + 240#64) ⋆ MagAt (scrPtr + 256#64) eLo ⋆ MagAt (scrPtr + 272#64) eHi ⋆
      MagAt (scrPtr + 288#64) eSum ⋆ MagAt (scrPtr + 304#64) eDif ⋆
      ArfSlot (scrPtr + 320#64) ⋆ MagSlot (scrPtr + 320#64 + 24#64) ⋆ R) m16 := by
  have hExtHi11 := PoolState.Extends.trans hExt10 hExt11
  have hExt311 := PoolState.Extends.trans hExt3Hi hExtHi11
  have hm16a := arfAt_to_slot_sepQ (by framecalc using hm16 : (ArfAt st11 loM vLo ⋆ _) m16)
  have hm16b := arfAt_to_slot_sepQ (by framecalc using hm16a : (ArfAt st11 hiM vHi ⋆ _) m16)
  have hm16c := intersect_merge_a05 (p := scrPtr) (m := m16) hLoSlots hHiSlots
    (by framecalc using hm16b)
  have hm16x := sep_mono (P' := ArfAt st11 xPtr (.finite bx.mid)) (fun _ h => ArfAt.mono hExtHi11 h)
    (by framecalc using hm16c : (ArfAt stHi xPtr (.finite bx.mid) ⋆ _) m16)
  have hm16y :=
    sep_mono (P' := ArfAt st11 yPtr (.finite by_.mid)) (fun _ h => ArfAt.mono hExtHi11 h)
    (by framecalc using hm16x : (ArfAt stHi yPtr (.finite by_.mid) ⋆ _) m16)
  have hm16s := sep_mono (P' := ArfAt st11 (scrPtr + 144#64) vSum)
    (fun _ h => ArfAt.mono hExt11 h)
    (by framecalc using hm16y : (ArfAt st10 (scrPtr + 144#64) vSum ⋆ _) m16)
  have hcandU := q_arbSlot_unpack (by framecalc using hm16s : (ArbSlot (scrPtr + 320#64) ⋆ _) m16)
  have hneCA6 := arf_ne_slot_arf (by framecalc using hcandU :
    (ArfSlot (scrPtr + 320#64) ⋆ ArfAt st11 (scrPtr + 144#64) vSum ⋆ _) m16)
  exact ⟨hExt311, hneCA6, by framecalc using hcandU⟩

theorem intersect_mag_max_wp {rs : List Ty} {Γ : Env}
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {dst a b : BitVec 64} {va vb : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt a va ⋆ MagAt b vb ⋆ MagSlot dst ⋆ R) m)
    (hCont : ∀ res m', magLe va res → magLe vb res →
      (MagAt dst res ⋆ MagAt a va ⋆ MagAt b vb ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max"
      (Arg.var dst, Arg.var a, Arg.var b, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt a va ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt b vb ⋆ _) m)
  refine wp_call_spec hMagMax ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    by framecalc using hm, fun res m' h1 h2 _ hm' => ?_⟩
  rw [hva] at h1; rw [hvb] at h2
  exact hCont res m' h1 h2 (by framecalc using hm')

theorem intersect_mag_add_self_wp {rs : List Ty} {Γ : Env}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    {dst b : BitVec 64} {va vb : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt dst va ⋆ MagAt b vb ⋆ R) m)
    (hCont : ∀ res m', magLe (magAddOpt va vb) res →
      (MagAt dst res ⋆ MagAt b vb ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var dst, Arg.var dst, Arg.var b, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst va ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt b vb ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst va ⋆ _) m), fun res m' h1 hm' => ?_⟩
  rw [hva, hvb] at h1
  exact hCont res m' h1 (by framecalc using hm')

theorem intersect_mag_add_dst_wp {rs : List Ty} {Γ : Env}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    {dst a b : BitVec 64} {va vb : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagSlot dst ⋆ MagAt a va ⋆ MagAt b vb ⋆ R) m)
    (hCont : ∀ res m', magLe (magAddOpt va vb) res →
      (MagAt dst res ⋆ MagAt a va ⋆ MagAt b vb ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var dst, Arg.var a, Arg.var b, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt a va ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt b vb ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    by framecalc using hm, fun res m' h1 hm' => ?_⟩
  rw [hva, hvb] at h1
  exact hCont res m' h1 (by framecalc using hm')

theorem intersect_mag_mul2_wp {rs : List Ty} {Γ : Env}
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    {dst : BitVec 64} {va : Option Rat} {e : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt dst va ⋆ R) m)
    (hCont : ∀ res m', magLe (magMul2ExpOpt va e.toInt) res →
      (MagAt dst res ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul_2exp_si"
      (Arg.var dst, Arg.var dst, Arg.imm e, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst va ⋆ _) m)
  refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, _, ha0, ha1, hwa,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst va ⋆ _) m), fun res m' h1 hm' => ?_⟩
  rw [hva] at h1
  exact hCont res m' h1 (by framecalc using hm')

theorem intersect_arf_sub_wp {rs : List Ty} {Γ : Env}
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec)
    {ctx pool scrPtr dst magDst a b : BitVec 64} {scrCap : Nat}
    {st : PoolState} {va vb : ArfVal} {qa qb : Rat} {wpArg : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hqa : va = .finite qa) (hqb : vb = .finite qb)
    (hne : dst ≠ a ∧ dst ≠ b ∧ a ≠ b)
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArfSlot dst ⋆ MagSlot magDst ⋆
      ArfAt st a va ⋆ ArfAt st b vb ⋆ R) m)
    (hCont : ∀ rc st' vRes eRes m',
      st'.Wf → st.Extends st' →
      (rc ≠ 0#64 → ArfRatErrCovers (qa - qb) vRes eRes ∧
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArfAt st' dst vRes ⋆ MagAt magDst eRes ⋆
          ArfAt st' a va ⋆ ArfAt st' b vb ⋆ R) m') →
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArfSlot dst ⋆ MagSlot magDst ⋆
          ArfAt st' a va ⋆ ArfAt st' b vb ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "arf_sub_err"
      (Arg.var ctx, Arg.var dst, Arg.var magDst, Arg.var a, Arg.var b, wpArg, ()) k) m := by
  refine wp_call_spec hArfSub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, st, scrCap, va, vb, _, hwf,
    by unfold ArfBinPre; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]; framecalc using hm,
    fun rc st' vRes eRes m' h01 hwf' hExt' => ⟨fun h1 hDif hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold ArfBinRest at hm'; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at hm'
    exact hCont 1#64 st' vRes eRes m' hwf' hExt'
      (fun _ => ⟨hDif qa qb hqa hqb trivial, by framecalc using hm'⟩)
      (fun h => absurd h (by decide))
  · subst h0; unfold ArfBinRest at hm'; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at hm'
    exact hCont 0#64 st' vRes eRes m' hwf' hExt'
      (fun h => absurd rfl h) (fun _ => by framecalc using hm')

theorem intersect_arf_add_wp {rs : List Ty} {Γ : Env}
    (hArfAdd : Γ.Has "arf_add_err" arfAddErrOomSpec)
    {ctx pool scrPtr dst magDst a b : BitVec 64} {scrCap : Nat}
    {st : PoolState} {va vb : ArfVal} {qa qb : Rat} {wpArg : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hqa : va = .finite qa) (hqb : vb = .finite qb)
    (hne : dst ≠ a ∧ dst ≠ b ∧ a ≠ b)
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArfSlot dst ⋆ MagSlot magDst ⋆
      ArfAt st a va ⋆ ArfAt st b vb ⋆ R) m)
    (hCont : ∀ rc st' vRes eRes m',
      st'.Wf → st.Extends st' →
      (rc ≠ 0#64 → ArfRatErrCovers (qa + qb) vRes eRes ∧
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArfAt st' dst vRes ⋆ MagAt magDst eRes ⋆
          ArfAt st' a va ⋆ ArfAt st' b vb ⋆ R) m') →
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArfSlot dst ⋆ MagSlot magDst ⋆
          ArfAt st' a va ⋆ ArfAt st' b vb ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "arf_add_err"
      (Arg.var ctx, Arg.var dst, Arg.var magDst, Arg.var a, Arg.var b, wpArg, ()) k) m := by
  refine wp_call_spec hArfAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, st, scrCap, va, vb, _, hwf,
    by unfold ArfBinPre; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]; framecalc using hm,
    fun rc st' vRes eRes m' h01 hwf' hExt' => ⟨fun h1 hSum hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold ArfBinRest at hm'; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at hm'
    exact hCont 1#64 st' vRes eRes m' hwf' hExt'
      (fun _ => ⟨hSum qa qb hqa hqb trivial, by framecalc using hm'⟩)
      (fun h => absurd h (by decide))
  · subst h0; unfold ArfBinRest at hm'; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at hm'
    exact hCont 0#64 st' vRes eRes m' hwf' hExt'
      (fun h => absurd rfl h) (fun _ => by framecalc using hm')

theorem intersect_choose_ne {st : PoolState} {resPtr scrPtr : BitVec 64} {vCand2 : ArbVal}
    {R : Mem 64 → Prop} {mC : Mem 64}
    (hmC : (ArbSlot resPtr ⋆ ArbAt st (scrPtr + 320#64) vCand2 ⋆ R) mC) :
    resPtr ≠ scrPtr + 320#64 := by
  have h :=
    q_arbAt_to_slot_sep (by framecalc using hmC : (ArbAt st (scrPtr + 320#64) vCand2 ⋆ _) mC)
  have h' := q_arbSlot_unpack (by framecalc using h : (ArbSlot (scrPtr + 320#64) ⋆ _) mC)
  exact arf_ne_arbSlot_arfSlot (by framecalc using h' :
    (ArbSlot resPtr ⋆ ArfSlot (scrPtr + 320#64) ⋆ _) mC)

theorem intersect_choose_best_cmp_wp {rs : List Ty} {Γ : Env}
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    {xPtr yPtr rxPtr ryPtr : BitVec 64} {st : PoolState} {bx by_ : RatBall}
    {R : Mem 64 → Prop} {mC : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hrx : rxPtr = xPtr + 24#64) (hry : ryPtr = yPtr + 24#64)
    (hmC : (ArbAt st xPtr (.ball bx) ⋆ ArbAt st yPtr (.ball by_) ⋆ R) mC)
    (hCont : ∀ rc, wp Γ Q X (k (rc, ())) mC) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "mag_cmp"
      (Arg.var rxPtr, Arg.var ryPtr, ()) k) mC := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, hxC⟩ := q_arbAt_unpack
    (by framecalc using hmC : (ArbAt st xPtr (.ball bx) ⋆ _) mC)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hyC⟩ := q_arbAt_unpack
    (by framecalc using hxC : (ArbAt st yPtr (.ball by_) ⋆ _) mC)
  obtain ⟨rxm, rxe, hwrx, _, hlx0, hlx1⟩ := magAt_load_pair
    (by framecalc using hyC : (MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) mC)
  obtain ⟨rym, rye, hwry, _, hly0, hly1⟩ := magAt_load_pair
    (by framecalc using hyC : (MagAt (yPtr + 24#64) (some by_.rad) ⋆ _) mC)
  refine wp_call_spec hMagCmp ?_; dsimp only [vals, Arg.val]
  exact ⟨rxm, rxe, rym, rye, by rw [hrx]; exact hlx0, by rw [hrx]; exact hlx1,
    by rw [hry]; exact hly0, by rw [hry]; exact hly1, hwrx, hwry, hCont _⟩

theorem intersect_choose_cand_cmp_wp {rs : List Ty} {Γ : Env}
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    {cand scrPtr : BitVec 64} {st11 : PoolState} {vCand2 : ArbVal}
    {R : Mem 64 → Prop} {mC : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf11 : st11.Wf) (hcandEq : cand = scrPtr + 320#64)
    (hmC : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ R) mC)
    (hCont : wp Γ Q X (k (if vCand2.isFinite = true then 1#64 else 0#64, ())) mC) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "arb_is_finite" (Arg.var cand, ()) k) mC := by
  refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
  exact ⟨st11, vCand2, hwf11, q_arbReads_of_arbAt (by rw [hcandEq]; framecalc using hmC), hCont⟩

theorem intersect_cand_cmp_rad_wp {rs : List Ty} {Γ : Env}
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    {cand scrPtr bestP xPtr yPtr cRad bRad : BitVec 64}
    {st11 : PoolState} {bx by_ : RatBall} {vCand2 : ArbVal} {R : Mem 64 → Prop}
    {mC : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hcandEq : cand = scrPtr + 320#64) (hcRad : cRad = cand + 24#64) (hbRad : bRad = bestP + 24#64)
    (hBestXY : bestP = xPtr ∨ bestP = yPtr)
    (hmC : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ ArbAt st11 xPtr (.ball bx) ⋆
      ArbAt st11 yPtr (.ball by_) ⋆ R) mC)
    (hCont : ∀ rc, wp Γ Q X (k (rc, ())) mC) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "mag_cmp"
      (Arg.var cRad, Arg.var bRad, ()) k) mC := by
  obtain ⟨_, rvC, _, hCU⟩ := q_arbAt_unpack
    (by framecalc using hmC : (ArbAt st11 (scrPtr + 320#64) vCand2 ⋆ _) mC)
  obtain ⟨cm, ce, hwc, _, hlc0, hlc1⟩ := magAt_load_pair
    (by framecalc using hCU : (MagAt (scrPtr + 320#64 + 24#64) rvC ⋆ _) mC)
  obtain ⟨bm, be, hwb, hlb0, hlb1⟩ := intersect_best_mag (m := mC) hBestXY (by framecalc using hmC)
  refine wp_call_spec hMagCmp ?_; dsimp only [vals, Arg.val]
  exact ⟨cm, ce, bm, be, by rw [hcRad, hcandEq]; exact hlc0, by rw [hcRad, hcandEq]; exact hlc1,
    by rw [hbRad]; exact hlb0, by rw [hbRad]; exact hlb1, hwc, hwb, hCont _⟩

theorem intersect_cand_mul2_wp {rs : List Ty} {Γ : Env}
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiPointSpec)
    {cand scrPtr : BitVec 64} {st11 : PoolState} {vSum : ArfVal} {e : BitVec 64}
    {R : Mem 64 → Prop} {m18 : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf11 : st11.Wf) (hcandEq : cand = scrPtr + 320#64)
    (hm18 : (ArfAt st11 (scrPtr + 320#64) vSum ⋆ MagAt (scrPtr + 320#64 + 24#64) (some 0) ⋆ R) m18)
    (hCont : ∀ vCand1 m19,
      (vCand1.isFinite = true →
        (match (generalizing := false) vSum with
          | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet).isFinite = true) →
      (∀ bx0 : RatBall,
        (match (generalizing := false) vSum with
          | .finite q => ArbVal.ball (RatBall.point q) | _ => .indet) = .ball bx0 →
        ∀ bc1 : RatBall, vCand1 = .ball bc1 → bc1.mid = bx0.mid * dyadicVal 1 e.toInt) →
      (ArbAt st11 (scrPtr + 320#64) vCand1 ⋆ R) m19 → wp Γ Q X k m19) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
      (Arg.var cand, Arg.var cand, Arg.imm e, ()) (fun _ => k)) m18 := by
  let vCand0 : ArbVal := match (generalizing := false) vSum with
    | .finite q => .ball (RatBall.point q) | _ => .indet
  have hrelC0 : match vCand0 with
      | .ball b => vSum = .finite b.mid ∧ some (0 : Rat) = some b.rad
      | .indet => (∀ q, vSum ≠ .finite q) ∨ some (0 : Rat) = none := by
    cases vSum with
    | finite _ => exact ⟨rfl, rfl⟩
    | posInf | negInf | nan => exact Or.inl (fun _ h => by cases h)
  have hm18p := q_arbAt_pack (m := m18) (v := vCand0) hrelC0 (by framecalc using hm18)
  refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st11, vCand0, _, hwf11,
    by rw [hcandEq]; unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm18p,
    fun vCand1 m19 _ hMulFin hMulMid hm19 => ?_⟩
  unfold ArbUnaryRest at hm19; simp only [↓reduceIte] at hm19; rw [hcandEq] at hm19
  exact hCont vCand1 m19 hMulFin (fun bx0 hb bc1 hbc => hMulMid bx0 bc1 hb hbc)
    (by framecalc using hm19)

theorem intersect_phase_b_mono2 {st st' : PoolState} {p1 p2 : BitVec 64} {v1 v2 : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArfAt st p1 v1 ⋆ ArfAt st p2 v2 ⋆ R) m) :
    (ArfAt st' p1 v1 ⋆ ArfAt st' p2 v2 ⋆ R) m := by
  have ha := sep_mono (P' := ArfAt st' p1 v1) (fun _ h => ArfAt.mono hExt h)
    (by framecalc using hm : (ArfAt st p1 v1 ⋆ _) m)
  have hb := sep_mono (P' := ArfAt st' p2 v2) (fun _ h => ArfAt.mono hExt h)
    (by framecalc using ha : (ArfAt st p2 v2 ⋆ _) m)
  framecalc using hb

theorem intersect_oom_cand_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} (cand : BitVec 64)
    {scrCap u1 : Nat} {st3 : PoolState} {bx by_ : RatBall} {R R' : Mem 64 → Prop} {m6 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf3 : st3.Wf) (hu1 : u1 ≤ scrCap)
    (h40Al : (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 =
      40)
    (hFail : ∀ used mF, used ≤ scrCap →
      (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
        region scrPtr used ⋆ ArbSlot resPtr ⋆ ArbAt st3 xPtr (.ball bx) ⋆
        ArbAt st3 yPtr (.ball by_) ⋆ R) mF →
      IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 mF)
    (hcandRes :
      (cand = 0#64 ∧ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 u1) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - u1)) ⋆
        region (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ R') m6) ∨
      (cand = scrPtr + BitVec.ofNat 64 u1 ∧ cand ≠ 0#64 ∧
        (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap - u1 ∧
        (cell64 ctx pool ⋆
          cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8)) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - u1 -
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))) ⋆
          region (scrPtr + BitVec.ofNat 64 u1)
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8) ⋆
          region (scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))
            (scrCap - u1 -
              ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) +
                7) / 8) * 8)) ⋆
          R') m6))
    (hR' : ∀ m, R' m → (region scrPtr u1 ⋆ BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) m) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m6 := by
  rcases hcandRes with ⟨_, hm6⟩ | ⟨_, _, h40Le, hm6⟩
  · have hm6' := sep_mono (P' := region scrPtr u1 ⋆ BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) hR'
      ((congrFun (sep_comm _ R') m6).mp hm6)
    exact hFail u1 m6 hu1 (by unfold AcbCtxPtrs; framecalc using hm6')
  · rw [h40Al] at h40Le hm6
    have hm6' := sep_mono (P' := region scrPtr u1 ⋆ BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) hR'
      ((congrFun (sep_comm _ R') m6).mp hm6)
    exact intersect_oom_step (u1 := u1) (u2 := 40) hcap58 hscrPos hscrFit hwf3
      (by omega) rfl hFail (by unfold AcbCtxPtrs; framecalc using hm6')

theorem intersect_oom_cand0_pack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} (cand : BitVec 64)
    {scrCap : Nat} {st3 : PoolState} {bx by_ : RatBall} {R R' : Mem 64 → Prop} {m6 : Mem 64}
    (_hcap58 : scrCap < 2 ^ 58) (_hscrPos : 0 < scrPtr.toNat)
    (_hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (_hwf3 : st3.Wf)
    (h40Al : (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 =
      40)
    (hFail : ∀ used mF, used ≤ scrCap →
      (AcbCtxPtrs ctx pool st3 (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
        region scrPtr used ⋆ ArbSlot resPtr ⋆ ArbAt st3 xPtr (.ball bx) ⋆
        ArbAt st3 yPtr (.ball by_) ⋆ R) mF →
      IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 mF)
    (hcandRes :
      (cand = 0#64 ∧ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R') m6) ∨
      (cand = scrPtr ∧ cand ≠ 0#64 ∧
        (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap ∧
        (cell64 ctx pool ⋆
          cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8)) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap -
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))) ⋆
          region scrPtr
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8) ⋆
          region (scrPtr + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))
            (scrCap -
              ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) +
                7) / 8) * 8)) ⋆
          R') m6))
    (hR' : ∀ m, R' m → (BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) m) :
    IntersectJoinInv ctx pool resPtr xPtr yPtr scrPtr scrCap st3 bx by_ R 0#64 m6 := by
  rcases hcandRes with ⟨_, hm6⟩ | ⟨_, _, h40Le, hm6⟩
  · have hm6' := sep_mono (P' := BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) hR'
      ((congrFun (sep_comm _ R') m6).mp hm6)
    exact hFail 0 m6 (Nat.zero_le _) (by
      unfold AcbCtxPtrs
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      framecalc using hm6')
  · rw [h40Al] at h40Le hm6
    have hm6' := sep_mono (P' := BiPool.At pool st3 ⋆ ArbSlot resPtr ⋆
      ArbAt st3 xPtr (.ball bx) ⋆ ArbAt st3 yPtr (.ball by_) ⋆ R) hR'
      ((congrFun (sep_comm _ R') m6).mp hm6)
    exact hFail 40 m6 h40Le (by unfold AcbCtxPtrs; framecalc using hm6')

theorem intersect_arb_con_wp {rs : List Ty} {Γ : Env}
    (hArbCon : Γ.Has "qqbar_arb_contains" qqbarArbContainsSpec)
    {ctx pool scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hne : xPtr ≠ yPtr)
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m)
    (hCont : ∀ rc st' m', st'.Wf → st.Extends st' →
      (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_arb_contains"
      (Arg.var ctx, Arg.var xPtr, Arg.var yPtr, ()) k) m := by
  have hc := q_arbCmpPair_of_disj
    (by framecalc using hm : (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  refine wp_call_spec hArbCon ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, scrCap, st, vx, vy, _, hwf, by framecalc using hc,
    fun rc st' m' _ hwf' hExt' _ hm' => ?_⟩
  have hmd := q_arbCmpPair_to_disj hne
    (by framecalc using hm' : (ArbCmpPair st' xPtr yPtr vx vy ⋆ _) m')
  exact hCont rc st' m' hwf' hExt' (by framecalc using hmd)

theorem intersect_arb_ovl_wp {rs : List Ty} {Γ : Env}
    (hArbOvl : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    {ctx pool scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hne : xPtr ≠ yPtr)
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m)
    (hCont : ∀ rc st' m', st'.Wf → st.Extends st' →
      (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_overlaps"
      (Arg.var ctx, Arg.var xPtr, Arg.var yPtr, ()) k) m := by
  have hc := q_arbCmpPair_of_disj
    (by framecalc using hm : (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  refine wp_call_spec hArbOvl ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, st, scrCap, vx, vy, _, hwf, by framecalc using hc,
    fun rc st' m' _ hwf' hExt' _ hm' => ?_⟩
  have hmd := q_arbCmpPair_to_disj hne
    (by framecalc using hm' : (ArbCmpPair st' xPtr yPtr vx vy ⋆ _) m')
  exact hCont rc st' m' hwf' hExt' (by framecalc using hmd)

theorem intersect_arf_set_mag_wp {rs : List Ty} {Γ : Env}
    (hArfSetMag : Γ.Has "qqbar_arf_set_mag" qqbarArfSetMagSpec)
    {pool dst src : BitVec 64} {st : PoolState} {rad : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hm : (BiPool.At pool st ⋆ ArfSlot dst ⋆ MagAt src (some rad) ⋆ R) m)
    (hCont : ∀ rc st' m', st'.Wf → st.Extends st' →
      (rc ≠ 0#64 → (BiPool.At pool st' ⋆ ArfAt st' dst (.finite rad) ⋆
        MagAt src (some rad) ⋆ R) m') →
      (rc = 0#64 → (BiPool.At pool st' ⋆ ArfSlot dst ⋆ MagAt src (some rad) ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_arf_set_mag"
      (Arg.var pool, Arg.var dst, Arg.var src, ()) k) m := by
  refine wp_call_spec hArfSetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, some rad, _, hwf, by framecalc using hm,
    fun rc st' m' _ hwf' hExt' => ⟨fun h1 r hr hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; cases hr
    exact hCont 1#64 st' m' hwf' hExt' (fun _ => by framecalc using hm')
      (fun h => absurd h (by decide))
  · subst h0
    exact hCont 0#64 st' m' hwf' hExt' (fun h => absurd rfl h)
      (fun _ => by framecalc using hm')

theorem intersect_al_consts :
    ((((if (8 * 24 : BitVec 64).toNat = 0 then 8 else (8 * 24 : BitVec 64).toNat) + 7) / 8) * 8 =
      192) ∧
    ((((if (8 * 16 : BitVec 64).toNat = 0 then 8 else (8 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
      128) ∧
    ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 = 40) :=
  ⟨by decide, by decide, by decide⟩

theorem intersect_init_unpack {ctx pool resPtr xPtr yPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
      ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m) :
    (resPtr ≠ xPtr) ∧ (resPtr ≠ yPtr) ∧ (xPtr ≠ yPtr) := by
  have h1 :=
    (q_arbUnaryPre_of_disj (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)).1
  have h2 :=
    (q_arbUnaryPre_of_disj (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st yPtr vy ⋆ _) m)).1
  obtain ⟨_, _, _, ha⟩ := q_arbAt_unpack (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
  obtain ⟨_, _, _, hb⟩ := q_arbAt_unpack (by framecalc using ha : (ArbAt st yPtr vy ⋆ _) m)
  exact ⟨h1, h2, arf_ne_arf_arf (by framecalc using hb : (ArfAt st xPtr _ ⋆ ArfAt st yPtr _ ⋆ _) m)⟩

theorem intersect_m14_collapse {p : BitVec 64} {eLx eLy eHx eHy : Option Rat}
    {R : Mem 64 → Prop} {m14 : Mem 64}
    (hm14 : (MagAt (p + 192#64) eLx ⋆ MagAt (p + 208#64) eLy ⋆
      MagAt (p + 224#64) eHx ⋆ MagAt (p + 240#64) eHy ⋆ R) m14) :
    (MagSlot (p + 192#64) ⋆ MagSlot (p + 208#64) ⋆ MagSlot (p + 224#64) ⋆
      MagSlot (p + 240#64) ⋆ R) m14 := by
  have s := magAt_to_slot_sepQ (by framecalc using hm14 : (MagAt (p + 192#64) eLx ⋆ _) m14)
  have s := magAt_to_slot_sepQ (by framecalc using s : (MagAt (p + 208#64) eLy ⋆ _) m14)
  have s := magAt_to_slot_sepQ (by framecalc using s : (MagAt (p + 224#64) eHx ⋆ _) m14)
  have s := magAt_to_slot_sepQ (by framecalc using s : (MagAt (p + 240#64) eHy ⋆ _) m14)
  framecalc using s

theorem intersect_cand_arf_set_wp {rs : List Ty} {Γ : Env}
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    {cand scrPtr a6 : BitVec 64} {st11 : PoolState} {vSum : ArfVal} {R : Mem 64 → Prop}
    {m16 : Mem 64} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf11 : st11.Wf) (hcandEq : cand = scrPtr + 320#64) (ha6 : a6 = scrPtr + 144#64)
    (hneCA6 : scrPtr + 320#64 ≠ scrPtr + 144#64)
    (hm16 : (ArfSlot (scrPtr + 320#64) ⋆ ArfAt st11 (scrPtr + 144#64) vSum ⋆ R) m16)
    (hCont : ∀ m17,
      (ArfAt st11 (scrPtr + 320#64) vSum ⋆ ArfAt st11 (scrPtr + 144#64) vSum ⋆ R) m17 →
      wp Γ Q X k m17) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arf_set"
      (Arg.var cand, Arg.var a6, ()) (fun _ => k)) m16 := by
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st11, vSum, _, hwf11,
    by rw [hcandEq, ha6]; unfold ArfUnaryPre; simp only [hneCA6, ↓reduceIte]; framecalc using hm16,
    fun m17 hm17 => ?_⟩
  unfold ArfUnaryRest at hm17; rw [hcandEq, ha6] at hm17; simp only [hneCA6, ↓reduceIte] at hm17
  exact hCont m17 (by framecalc using hm17)

theorem intersect_arf_get_mag_wp {rs : List Ty} {Γ : Env}
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    {ctx pool mw a7 scrPtr : BitVec 64} {scrCap : Nat}
    {st11 : PoolState} {vDif : ArfVal} {R : Mem 64 → Prop} {m19 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hs3 : scrCap - 360 < 2 ^ 58 ∧ 0 < (scrPtr + 360#64).toNat ∧
      (scrPtr + 360#64).toNat + (scrCap - 360) < 2 ^ 64)
    (hwf11 : st11.Wf) (hmwEq : mw = scrPtr + 192#64) (ha7 : a7 = scrPtr + 168#64)
    (hm19 : (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆
      ArfAt st11 (scrPtr + 168#64) vDif ⋆ MagSlot (scrPtr + 192#64) ⋆ R) m19)
    (hCont : ∀ v0 m20, magLe vDif.absMagOpt v0 →
      (ArbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆
        ArfAt st11 (scrPtr + 168#64) vDif ⋆ MagAt (scrPtr + 192#64) v0 ⋆ R) m20 →
      wp Γ Q X k m20) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var pool, Arg.var mw, Arg.var a7, ()) (fun _ => k)) m19 := by
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st11, vDif, _, hwf11, arfReads_of_arfAt (by rw [ha7]; framecalc using hm19),
    by obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx
         (by framecalc using hm19 : (ArbCtxPtrs ctx pool st11 _ _ ⋆ _) m19)
       unfold AcbCtxPtrs at ha; rw [hmwEq]; framecalc using ha,
    fun v0 m20 hv0 _ hm20 => ?_⟩
  rw [hmwEq] at hm20
  have hctx := acbCtxPtrs_to_arbCtx (m := m20) hs3.1 hs3.2.1 hs3.2.2
    (by unfold AcbCtxPtrs; framecalc using hm20 :
      (AcbCtxPtrs ctx pool st11 (scrPtr + 360#64) (scrCap - 360) ⋆ _) m20)
  exact hCont v0 m20 hv0 (by framecalc using hctx)

theorem intersect_cand_unpack_rad {scrPtr : BitVec 64} {st11 : PoolState} {bc1 : RatBall}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st11 (scrPtr + 320#64) (.ball bc1) ⋆ R) m) :
    (ArfAt st11 (scrPtr + 320#64) (.finite bc1.mid) ⋆ MagSlot (scrPtr + 320#64 + 24#64) ⋆ R) m := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, hU⟩ :=
    q_arbAt_unpack (by framecalc using hm : (ArbAt st11 (scrPtr + 320#64) (.ball bc1) ⋆ _) m)
  have hS := magAt_to_slot_sepQ
    (by framecalc using hU : (MagAt (scrPtr + 320#64 + 24#64) (some bc1.rad) ⋆ _) m)
  framecalc using hS

end

end LeanQbe.T.Examples.Flint.Proofs
