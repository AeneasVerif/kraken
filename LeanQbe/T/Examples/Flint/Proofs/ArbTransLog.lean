/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransAtan
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# FrameCalc WP Proofs for `arb_atanh_small`, `arb_const_log2`, & `arb_log` (`3` Fns)
(`Proofs/ArbTransLog.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_atanh_small`, `arb_const_log2`, and `arb_log`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.Arb LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private `atanh` & `log` Pure Bounds Helpers -/

private abbrev toArbSlotL := @arbTrans_arbAt_to_slot_sep
private abbrev toMagSlotL := @arbTrans_magAt_to_slot_sep
private abbrev monoArbL := @arbTrans_arbAt_mono_sep
private abbrev monoRestL := @arbTrans_arbUnaryRest_mono_sep
private abbrev restDisjL := @arbTrans_arbUnaryRest_disj_sep
private abbrev restEqL := @arbTrans_arbUnaryRest_eq_sep
private abbrev binDisjL := @arbTrans_arbBinRest_disj_sep
private abbrev binLeftL := @arbTrans_arbBinRest_self_left_sep

private theorem arbSlot_ne_arbAt_l {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arb_slot_unpack (by framecalc using hm : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (by framecalc using hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p _ ⋆ _) m)
  exact arbTrans_sep_cell64_disjoint (by framecalc using hv : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)

private theorem arbAt_ne_arbAt_l {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  have h := toArbSlotL (by framecalc using hm : (ArbAt st p vp ⋆ _) m)
  exact arbSlot_ne_arbAt_l (by framecalc using h : (ArbSlot p ⋆ ArbAt st q vq ⋆ _) m)

private theorem atanhPartialSum_one (m : Rat) : atanhPartialSum m 1 = m := by
  unfold atanhPartialSum; simp only [ratSum, Nat.mul_zero, Nat.zero_add, Rat.pow_one]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.zero_add, Rat.div_def]
  have h1 : (1 : Rat)⁻¹ = 1 := by grind
  rw [h1, Rat.mul_one]

private theorem atanhPartialSum_succ (m : Rat) (k : Nat) :
    atanhPartialSum m (k + 1) =
      atanhPartialSum m k + m ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := by
  unfold atanhPartialSum; simp [ratSum]

private theorem rat_pow_add_two_l (m : Rat) {k : Nat} (hk : 1 ≤ k) :
    m ^ (2 * k - 1) * (m * m) = m ^ (2 * k + 1) := by
  rw [← Rat.mul_assoc, ← Rat.pow_succ, ← Rat.pow_succ]; congr 1; omega

private theorem atanh_small_dom_and_lip {bx : RatBall} {qam : Rat}
    {vbhi vb2 vgs0 vrprop : Option Rat}
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hbhi : magLe (magAddOpt (some qam) (some bx.rad)) vbhi)
    (hb2 : magLe (magMulOpt vbhi vbhi) vb2)
    (hgs0 : magLe (magGeomOpt vb2 0) vgs0)
    (hrprop : magLe (magMulOpt (some bx.rad) vgs0) vrprop)
    (hbhiNn : ∀ q, vbhi = some q → 0 ≤ q)
    {qr : Rat} (hqr : vrprop = some qr) (hqrNn : 0 ≤ qr) :
    (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
    (∀ r : CReal, CReal.inBall r bx →
      CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
      cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr) := by
  by_cases hrad0 : bx.rad = 0
  · have hEq : ∀ r : CReal, CReal.inBall r bx → r = CReal.ofRat bx.mid := fun r hr => by
      obtain ⟨h1, h2⟩ := hr; rw [hrad0] at h1 h2
      rw [show bx.mid - 0 = bx.mid by grind] at h1; rw [Rat.add_zero] at h2
      exact CReal.le_antisymm h2 h1
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [hEq r hr]
      have hlo : (-1 : Rat) < bx.mid := by unfold Rat.abs at hmidHalf; split at hmidHalf <;> grind
      have hhi : bx.mid < 1 := by unfold Rat.abs at hmidHalf; split at hmidHalf <;> grind
      exact ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]; exact (CReal.ofRat_lt_iff _ _).mpr hlo,
        by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr hhi⟩
    · rw [hEq r hr, CReal.sub_self, ← CReal.ofRat_zero]
      exact ⟨(CReal.ofRat_le_iff _ 0).mpr (by grind), (CReal.ofRat_le_iff 0 _).mpr hqrNn⟩
  · subst hqr
    cases vgs0 with
    | none => simp [magMulOpt, hrad0, magLe] at hrprop
    | some qgs =>
      cases vb2 with
      | none => simp [magGeomOpt, magLe] at hgs0
      | some qb2 =>
        have hqb2Lt : qb2 < 1 := by
          by_cases h : qb2 < 1; · exact h
          · have hq0 : qb2 ≠ 0 := by grind
            simp [magGeomOpt, h, hq0, magLe] at hgs0
        cases vbhi with
        | none => simp [magMulOpt, magLe] at hb2
        | some qbhi =>
          simp only [magAddOpt, magMulOpt, magLe] at hbhi hb2
          simp only [magGeomOpt, hqb2Lt, ↓reduceIte, magLe] at hgs0
          simp only [magMulOpt, magLe] at hrprop
          have hgs0' : 1 / (1 - qb2) ≤ qgs := by
            by_cases h0 : qb2 = 0
            · simp only [h0, ↓reduceIte] at hgs0; rw [h0]; grind
            · simp only [h0, ↓reduceIte, Rat.pow_zero] at hgs0; exact hgs0
          have hBnn : 0 ≤ qbhi := hbhiNn qbhi rfl
          have hBLt : qbhi < 1 := by
            by_cases h : qbhi < 1; · exact h
            · exfalso; have h1 : (1 : Rat) ≤ qbhi := by grind
              have := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 1)
              have := Rat.mul_le_mul_of_nonneg_right h1 hBnn; grind
          have hdom : ∀ r : CReal, CReal.inBall r bx →
              CReal.ofRat (-qbhi) ≤ r ∧ r ≤ CReal.ofRat qbhi := fun r hr => by
            obtain ⟨h1, h2⟩ := hr
            have hlo : -qbhi ≤ bx.mid - bx.rad := by
              clear hgs0 hgs0' hrprop hb2 hqb2Lt hBnn hBLt
              unfold Rat.abs at ham; split at ham <;> grind
            have hhi : bx.mid + bx.rad ≤ qbhi := by
              clear hgs0 hgs0' hrprop hb2 hqb2Lt hBnn hBLt
              unfold Rat.abs at ham; split at ham <;> grind
            exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hlo) h1,
              CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hhi)⟩
          have hmidB : CReal.ofRat (-qbhi) ≤ CReal.ofRat bx.mid ∧
              CReal.ofRat bx.mid ≤ CReal.ofRat qbhi :=
            hdom (CReal.ofRat bx.mid) (CReal.inBall_ofRat.mpr ⟨by have := bx.rad_nonneg; grind,
              by have := bx.rad_nonneg; grind⟩)
          refine ⟨fun r hr => ?_, fun r hr => ?_⟩
          · obtain ⟨h1, h2⟩ := hdom r hr
            have hlo : -(1 : CReal) < CReal.ofRat (-qbhi) := by
              rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
              exact (CReal.ofRat_lt_iff _ _).mpr (by grind)
            have hhi : CReal.ofRat qbhi < (1 : CReal) := by
              rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr hBLt
            exact ⟨⟨CReal.le_trans hlo.1 h1, fun he => hlo.2 (CReal.le_antisymm hlo.1 (he ▸ h1))⟩,
              ⟨CReal.le_trans h2 hhi.1, fun he => hhi.2 (CReal.le_antisymm hhi.1 (he ▸ h2))⟩⟩
          · have hlip := cAtanh_lipschitz_staged hBnn hBLt bx.rad_nonneg (hdom r hr) hmidB (by
              clear hgs0 hgs0' hrprop hb2 hqb2Lt hBnn hBLt hdom hmidB
              obtain ⟨h1, h2⟩ := hr; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
              exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
            have h1mbPos : 0 < 1 - qbhi * qbhi := by
              have hsq : qbhi * qbhi < 1 := by
                have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hBLt) hBnn; grind
              grind
            have h1mb2Pos : 0 < 1 - qb2 := by grind
            have hinvLe : (1 - qbhi * qbhi)⁻¹ ≤ (1 - qb2)⁻¹ := by
              have hle : 1 - qb2 ≤ 1 - qbhi * qbhi := by grind
              have h1 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr h1mb2Pos))
              rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h1mb2Pos)] at h1
              have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr h1mbPos))
              rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h1mbPos),
                Rat.mul_one] at h2
              exact h2
            rw [Rat.div_def, Rat.one_mul] at hgs0'
            have hbound : bx.rad / (1 - qbhi * qbhi) ≤ qr := by
              rw [Rat.div_def]
              exact Rat.le_trans
                (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinvLe hgs0') bx.rad_nonneg) hrprop
            exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hlip.1,
              CReal.le_trans hlip.2 ((CReal.ofRat_le_iff _ _).mpr hbound)⟩

private theorem atanh_tail_mag_ge {m qam : Rat} {k : Nat}
    {vm2 vgs1 vgs2 vden vgs3 : Option Rat}
    (hmHalf : m.abs ≤ 1 / 2) (ham : m.abs ≤ qam)
    (hm2 : magLe (magMulOpt (some qam) (some qam)) vm2)
    (hgs1 : magLe (magGeomOpt vm2 k) vgs1)
    (hgs2 : magLe (magMulOpt (some qam) vgs1) vgs2)
    (hden : magLe vden (some ((2 * k + 1 : Nat) : Rat)))
    (hdenNn : ∀ q, vden = some q → 0 ≤ q)
    (hgs3 : magLe (magDivOpt vgs2 vden) vgs3) :
    magLe (some (m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat))) vgs3 := by
  have hm2Le : m * m ≤ 1 / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hmHalf (Rat.abs_nonneg (x := m))
    have h2 := Rat.mul_le_mul_of_nonneg_right hmHalf (by grind : (0 : Rat) ≤ 1 / 2)
    have hsq : m.abs * m.abs = m * m := by unfold Rat.abs; split <;> grind
    rw [hsq] at h1; grind
  have hm2Nn : 0 ≤ m * m := by
    have hsq : m.abs * m.abs = m * m := by unfold Rat.abs; split <;> grind
    rw [← hsq]; exact Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg
  have hnumGe : magLe (some (m.abs * ((m * m) ^ k / (1 - m * m)))) vgs2 := by
    cases vgs2 with
    | none => trivial
    | some q2 =>
      cases vgs1 with
      | none =>
        by_cases h0 : qam = 0
        · have hm0 : m = 0 := by unfold Rat.abs at ham; split at ham <;> grind
          rw [hm0, Rat.abs_zero, Rat.zero_mul]
          simp only [magMulOpt, h0, ↓reduceIte, magLe] at hgs2; exact hgs2
        · simp [magMulOpt, h0, magLe] at hgs2
      | some q1 =>
        cases vm2 with
        | none => simp [magGeomOpt, magLe] at hgs1
        | some qm2 =>
          have hqm2Lt : qm2 < 1 := by
            by_cases h : qm2 < 1
            · exact h
            · have hq0 : qm2 ≠ 0 := by grind
              simp [magGeomOpt, h, hq0, magLe] at hgs1
          simp only [magMulOpt, magGeomOpt, hqm2Lt, ↓reduceIte, magLe] at hm2 hgs1 hgs2
          have hmmLe : m * m ≤ qm2 := by
            have hsq : m.abs * m.abs = m * m := by unfold Rat.abs; split <;> grind
            have h1 := Rat.mul_le_mul_of_nonneg_left ham (Rat.abs_nonneg (x := m))
            have h2 := Rat.mul_le_mul_of_nonneg_right ham (Rat.le_trans Rat.abs_nonneg ham)
            rw [hsq] at h1; exact Rat.le_trans (Rat.le_trans h1 h2) hm2
          have hpowLe : (m * m) ^ k ≤ qm2 ^ k := by
            clear hden hgs1
            induction k with
            | zero => simp [Rat.pow_zero]
            | succ n ih =>
              rw [Rat.pow_succ, Rat.pow_succ]
              exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hm2Nn)
                (Rat.mul_le_mul_of_nonneg_left hmmLe (Rat.pow_nonneg (Rat.le_trans hm2Nn hmmLe)))
          have h1mPos : 0 < 1 - m * m := by grind
          have h1qPos : 0 < 1 - qm2 := by grind
          have hinv : (1 - m * m)⁻¹ ≤ (1 - qm2)⁻¹ := by
            have hle : 1 - qm2 ≤ 1 - m * m := by grind
            have h1 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr h1qPos))
            rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h1qPos)] at h1
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos))
            rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h1mPos),
              Rat.mul_one] at h2
            exact h2
          have hgs1' : qm2 ^ k / (1 - qm2) ≤ q1 := by
            by_cases h0 : qm2 = 0
            · simp only [h0, ↓reduceIte] at hgs1
              rw [h0]; cases k with
              | zero => simp only [↓reduceIte] at hgs1; rw [Rat.pow_zero]; grind
              | succ n =>
                simp only [Nat.add_one_ne_zero, ↓reduceIte] at hgs1
                rw [Rat.pow_succ, Rat.mul_zero]; grind
            · simp only [h0, ↓reduceIte] at hgs1; exact hgs1
          have hfracLe : (m * m) ^ k / (1 - m * m) ≤ q1 := by
            rw [Rat.div_def] at hgs1' ⊢
            exact Rat.le_trans (Rat.le_trans
              (Rat.mul_le_mul_of_nonneg_right hpowLe (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos)))
              (Rat.mul_le_mul_of_nonneg_left hinv (Rat.pow_nonneg (Rat.le_trans hm2Nn hmmLe))))
              hgs1'
          have hfracNn : 0 ≤ (m * m) ^ k / (1 - m * m) := by
            rw [Rat.div_def]
            exact Rat.mul_nonneg (Rat.pow_nonneg hm2Nn) (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos))
          exact Rat.le_trans (Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_right ham hfracNn)
            (Rat.mul_le_mul_of_nonneg_left hfracLe (Rat.le_trans Rat.abs_nonneg ham))) hgs2
  have hnumNn : 0 ≤ m.abs * ((m * m) ^ k / (1 - m * m)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.abs_nonneg
      (Rat.mul_nonneg (Rat.pow_nonneg hm2Nn) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind))))
  exact magLe_div_ui_lower hnumNn (by omega) hnumGe hden hdenNn hgs3

private theorem atanhSmallSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      MagSlot (mw + 64#64) ⋆ MagSlot (mw + 80#64) ⋆ MagSlot (mw + 96#64) ⋆
      MagSlot (mw + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ P) m') :
    (region mw 128 ⋆ region w 200 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 8 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc]; framecalc using hm' :
      (arbTrans_magSlots mw 8 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 5 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 5 ⋆ _) m')
  framecalc using h2

private abbrev AtanhSmallPost (Q : Post [i64]) (ctx poolPtr scrPtr res x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      (∀ r : CReal, ArbVal.contains r (.ball bx) → (-(1 : CReal) < r ∧ r < 1) →
        vres.contains (cAtanh r)) →
      (true = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) →
        -(1 : CReal) < r ∧ r < 1) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')

private abbrev AtanhSmallBreak (ctx poolPtr scrPtr w res x : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (vrprop : Option Rat) (R : Mem 64 → Prop)
    (okB : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (stB : PoolState) (vsum : ArbVal),
    stB.Wf ∧ st0.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧
    (okB = 1#64 → vsum.contains (cAtanh (CReal.ofRat bx.mid))) ∧
    ((if okB = 1#64 then
        ArbAt stB (w + 160#64) vsum ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
      else region scrPtr 128 ⋆ region w 200) ⋆
      ArbCtxPtrs ctx poolPtr stB (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stB res x (.ball bx) ⋆ R) mB

private abbrev AtanhSmallLoop (ctx poolPtr scrPtr w res x maxK : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (qam : Rat) (vrprop vm2 : Option Rat) (vx2 : ArbVal)
    (R : Mem 64 → Prop) (meas : Nat) (vs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  ∃ (stL : PoolState) (vpwr vsum : ArbVal),
    stL.Wf ∧ st0.Extends stL ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧
    1 ≤ vs.2.1.toNat ∧ vs.2.1.toNat ≤ maxK.toNat + 1 ∧ meas = maxK.toNat + 1 - vs.2.1.toNat ∧
    (vs.1 = 1#64 → vx2.contains (CReal.ofRat (bx.mid * bx.mid)) ∧
      vpwr.contains (CReal.ofRat (bx.mid ^ (2 * vs.2.1.toNat - 1))) ∧
      vsum.contains (CReal.ofRat (atanhPartialSum bx.mid vs.2.1.toNat))) ∧
    ((if vs.1 = 1#64 then
        ArbAt stL (w + 40#64) vx2 ⋆ ArbAt stL (w + 80#64) vpwr ⋆
        ArbAt stL (w + 160#64) vsum ⋆ MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
        MagAt (scrPtr + 64#64) vm2 ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
        ArbSlot w ⋆ ArbSlot (w + 120#64)
      else region scrPtr 128 ⋆ region w 200) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml

private theorem atanh_small_mul_fail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr w res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vrprop : Option Rat} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hw : w = scrPtr + 128#64)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h328Le : 128 + 200 ≤ scrCap)
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hm9 : (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot (w + 40#64) ⋆ ArbAt st0 w (.ball (RatBall.point bx.mid)) ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
      MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 64#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) m9)
    {eLoop : Tup Cont [[i64, i64]] → Tup Cont [[i64, i64]] →
      Tup Val [i64, i64] → Expr Val Cont [i64]}
    {eExit : Tup Cont [[i64]] → Tup Val [i64, i64] → Expr Val Cont [i64]}
    {eStart k1 k2 k3 : Expr Val Cont [i64]}
    (heStart : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
      (Arg.var (scrPtr + 64#64), Arg.var scrPtr, Arg.var scrPtr, ()) fun _ => k1) m' →
      wp Γ Q X eStart m')
    (hk1 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var (w + 160#64), Arg.var w, ()) fun _ => k2) m' → wp Γ Q X k1 m')
    (hk2 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var (w + 80#64), Arg.var w, ()) fun _ => k3) m' → wp Γ Q X k2 m')
    (hk3 : ∀ m',
      wp Γ Q X (.group (sig := [[i64, i64]])
        (fun _ => .cons (fun r => .group (sig := [[i64]])
          (fun _ => .cons (fun rF =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
            Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
              Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
                (.ret (Arg.var rF.1, ())))) .nil)
          (fun Js =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
              (Arg.var r.1) (Arg.imm 0#64)) fun c =>
            Expr.jnz (Arg.var c.1) (eExit Js r) (.jump Js.1 (Arg.var r.1, ())))) .nil)
        (fun Jb => .group (sig := [[i64, i64]])
          (fun L => .cons (fun vs =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
              (Arg.var vs.1) (Arg.imm 0#64)) fun c =>
            Expr.jnz (Arg.var c.1) (eLoop Jb L vs)
              (.jump Jb.1 (Arg.var vs.1, Arg.var vs.2.1, ()))) .nil)
          (fun L => .jump L.1 (Arg.var 0#64, Arg.imm 1#64, ())))) m' →
      wp Γ Q X k3 m')
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X eStart m9 := by
  refine heStart m9 ?_
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm9))
    (MagReads.of_magAt (by framecalc using hm9)) (by framecalc using hm9) fun vm2 m10 _ hm10 => ?_
  refine hk1 m10 ?_
  have hw40 : w + 160#64 ≠ w :=
    arbSlot_ne_arbAt_l (by framecalc using hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
  have hm10S := arbUnaryPre_of_disj hw40
    (by framecalc using hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm10S, fun m11 hm11 => ?_⟩
  dsimp only; refine hk2 m11 ?_
  have hm11u := restDisjL hw40 (by framecalc using hm11 :
    (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m11)
  have hw20 : w + 80#64 ≠ w :=
    arbSlot_ne_arbAt_l (by framecalc using hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
  have hm11S := arbUnaryPre_of_disj hw20
    (by framecalc using hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm11S, fun m12 hm12 => ?_⟩
  dsimp only; refine hk3 m12 ?_
  have h := restDisjL hw20 (by framecalc using hm12 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m12)
  have h := toMagSlotL (by framecalc using h : (MagAt scrPtr _ ⋆ _) m12)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) m12)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) m12)
  have h := toArbSlotL (by framecalc using h : (ArbAt st0 w _ ⋆ _) m12)
  have h := toArbSlotL (by framecalc using h : (ArbAt st0 (w + 80#64) _ ⋆ _) m12)
  have h := toArbSlotL (by framecalc using h : (ArbAt st0 (w + 160#64) _ ⋆ _) m12)
  have hm12R := atanhSmallSlots_to_region scrPtr w m12 (by framecalc using h)
  refine wp_join_vars2 (fun okB _ mB => okB = 0#64 ∧
      (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region w 200 ⋆ ArbSlot res ⋆
        ArbUnaryRest st0 res x (.ball bx) ⋆ R) mB) ?_ ?_; rotate_left
  · intro Jbrk hJbrk
    refine wp_loop_group (fun _ vs ml => vs.1 = 0#64 ∧
        (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
          region scrPtr 128 ⋆ region w 200 ⋆ ArbSlot res ⋆
          ArbUnaryRest st0 res x (.ball bx) ⋆ R) ml) ?_ ?_
    · rintro _ _ ⟨ok, k, ⟨⟩⟩ ml _ ⟨hok0, hml⟩; subst hok0; dsimp only [Blocks.get_here]
      fbranch h0' hne; · exact absurd rfl h0'
      wp_unfold; exact hJbrk 0#64 k ml ⟨rfl, hml⟩
    · intro _ hL; wp_unfold; exact hL 0 (0#64, 1#64, ()) m12 ⟨rfl, by framecalc using hm12R⟩
  intro _ okB _ mB ⟨hokB0, hmB⟩; subst hokB0; dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun okF mF => okF = 0#64 ∧
      (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region w 200 ⋆ ArbSlot res ⋆
        ArbUnaryRest st0 res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨hokF0, hmF⟩ => by
      subst hokF0; dsimp only [Blocks.get_here]
      rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
        hcap58 hscrPos hscrFit h328Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
            region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) mF)
      wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st0 .indet _ (Or.inl rfl) hwf0 hExt0).2
        rfl (by framecalc using hctxF)⟩) ?_
  intro _ hJf; fbranch h0' hne; · exact absurd rfl h0'
  wp_unfold; exact hJf 0#64 mB ⟨rfl, hmB⟩

private theorem atanh_small_cont_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st0 stL st1 : PoolState} {ctx poolPtr scrPtr w res x wp_ k maxK d : BitVec 64}
    {scrCap prec_toNat : Nat} {bx : RatBall} {qam : Rat} {vrprop vm2 vtb : Option Rat}
    {vx2 vpwr1 vsum : ArbVal} {R : Mem 64 → Prop} {mL2 : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hk1 : 1 ≤ k.toNat) (hkLt : k.toNat < maxK.toNat)
    (hmaxKN : maxK.toNat = 2 * prec_toNat + 32) (hprecB : prec_toNat ≤ 2 ^ 28)
    (hdI : d.toInt = (2 * k.toNat + 1 : Int)) (hwf1 : st1.Wf) (hExtL : st0.Extends stL)
    (hExt1 : stL.Extends st1) (hx2In : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))))
    (hsumIn : vsum.contains (CReal.ofRat (atanhPartialSum bx.mid k.toNat)))
    (hmL2C : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st1 (w + 40#64) vx2 ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ ArbAt st1 (w + 160#64) vsum ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
      MagAt (scrPtr + 80#64) vtb ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2)
    {L : Cont [i64, i64]}
    (hBack : ∀ meas' vs ml, meas' < maxK.toNat + 1 - k.toNat →
      AtanhSmallLoop ctx poolPtr scrPtr w res x maxK st0 scrCap bx qam vrprop vm2 vx2 R
        meas' vs ml → L vs ml)
    {eCont : Expr Val Cont rs} {eDiv eAdd : Tup Cont [[i64]] → Expr Val Cont rs}
    (heCont : ∀ m',
      wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun r2 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var k) (Arg.imm 1#64)) fun kn =>
          .jump L (Arg.var r2.1, Arg.var kn.1, ())) .nil)
        (fun Js => eDiv Js)) m' → wp Γ Q X eCont m')
    (heDiv : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
        (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 80#64), Arg.var d, Arg.var wp_, ())
        fun r1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
          fun c1 => Expr.jnz (Arg.var c1.1) (.jump Js.1 (Arg.imm 0#64, ())) (eAdd Js)) m' →
      wp Γ Q X (eDiv Js) m')
    (heAdd : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 160#64), Arg.var (w + 160#64),
          Arg.var (w + 120#64), Arg.var wp_, ()) fun r2 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.1) (Arg.imm 0#64))
          fun c2 => Expr.jnz (Arg.var c2.1) (.jump Js.1 (Arg.imm 0#64, ()))
            (.jump Js.1 (Arg.imm 1#64, ()))) m' → wp Γ Q X (eAdd Js) m') :
    wp Γ Q X eCont mL2 := by
  refine heCont mL2 ?_
  have hk1Lt : (k + 1#64).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_vars1 (fun okN mN => ∃ (stN : PoolState) (vsum' : ArbVal),
      stN.Wf ∧ st1.Extends stN ∧ (okN = 0#64 ∨ okN = 1#64) ∧
      (okN = 1#64 → vsum'.contains (CReal.ofRat (atanhPartialSum bx.mid (k.toNat + 1)))) ∧
      ((if okN = 1#64 then
          ArbAt stN (w + 40#64) vx2 ⋆ ArbAt stN (w + 80#64) vpwr1 ⋆ ArbAt stN (w + 160#64) vsum' ⋆
          MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
          MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 80#64) ⋆
          MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 120#64)
        else region scrPtr 128 ⋆ region w 200) ⋆
        ArbCtxPtrs ctx poolPtr stN (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stN res x (.ball bx) ⋆ R) mN)
    (fun _ okN mN ⟨stN, vsum', hwfN, hExtN, hokN01, hsum'In, hmN⟩ => by
      dsimp only [Blocks.get_here]; wp_unfold
      refine hBack (maxK.toNat + 1 - (k + 1#64).toNat) (okN, k + 1#64, ()) mN
        (by rw [hk1Lt]; omega) ⟨stN, vpwr1, vsum', hwfN,
          PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1 hExtN), hokN01,
          by dsimp only; rw [hk1Lt]; omega, by dsimp only; rw [hk1Lt]; omega, rfl,
          fun h1 => ⟨hx2In,
            by dsimp only; rw [hk1Lt, show 2 * (k.toNat + 1) - 1 = 2 * k.toNat + 1 by omega]
               exact hpwr1In,
            by dsimp only; rw [hk1Lt]; exact hsum'In h1⟩, hmN⟩) ?_
  intro Js hJn; refine heDiv (Js, ()) mL2 ?_
  have hw32 : w + 120#64 ≠ w + 80#64 := arbSlot_ne_arbAt_l
    (by framecalc using hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  have hmDivU := arbUnaryPre_of_disj hw32
    (by framecalc using hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st1, scrCap - 328, vpwr1, _, hwf1,
    by framecalc using hmDivU, fun ok2 st2 vterm mL3 _ hwf2 hExt2 => ?_⟩
  constructor
  · intro h1 hdiv hmL3; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := restDisjL hw32
      (by framecalc using hmL3 : (ArbUnaryRest st2 (w + 120#64) (w + 80#64) vpwr1 ⋆ _) mL3)
    have h := monoArbL hExt2 (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL3)
    have h := monoArbL hExt2 (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) mL3)
    have hmL3r := monoRestL hExt2 (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mL3)
    have htermIn : vterm.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1) /
        ((2 * k.toNat + 1 : Nat) : Rat))) := by
      have h := hdiv _ hpwr1In (by omega)
      have hdN' : d.toInt = ((2 * k.toNat + 1 : Nat) : Int) := by omega
      rw [hdN', Rat.intCast_natCast, ← CReal.ofRat_div] at h; exact h
    have hw43 : w + 160#64 ≠ w + 120#64 := arbAt_ne_arbAt_l
      (by framecalc using hmL3r :
        (ArbAt st2 (w + 160#64) vsum ⋆ ArbAt st2 (w + 120#64) vterm ⋆ _) mL3)
    have hmBin : (ArbBinPre st2 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbAt st2 (w + 40#64) vx2 ⋆ ArbAt st2 (w + 80#64) vpwr1 ⋆
        MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
        MagAt (scrPtr + 80#64) vtb ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mL3 := by
      unfold ArbBinPre; simp only [↓reduceIte, hw43]; framecalc using hmL3r
    refine heAdd (Js, ()) mL3 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st2, scrCap - 328, vsum, vterm, _, hwf2,
      by framecalc using hmBin, fun ok3 st3 vsum' mL4 _ hwf3 hExt3 => ?_⟩
    have hExt13 := PoolState.Extends.trans hExt2 hExt3
    constructor
    · intro h1 hadd _ hmL4; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := binLeftL hw43 (by framecalc using hmL4 :
        (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
      have h := monoArbL hExt3 (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mL4)
      have h := monoArbL hExt3 (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL4)
      have h := monoRestL hExt3 (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mL4)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 80#64) _ ⋆ _) mL4)
      have h := toArbSlotL (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mL4)
      wp_unfold; refine hJn 1#64 mL4 ⟨st3, vsum', hwf3, hExt13, Or.inr rfl, fun _ => ?_,
        by simp only [↓reduceIte]; framecalc using h⟩
      rw [atanhPartialSum_succ, CReal.ofRat_add]; exact hadd _ _ hsumIn htermIn trivial
    · intro h0 hmL4; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := binLeftL hw43 (by framecalc using hmL4 :
        (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
      have h := monoRestL hExt3 (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mL4)
      have h := toMagSlotL (by framecalc using h : (MagAt scrPtr _ ⋆ _) mL4)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) mL4)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) mL4)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 80#64) _ ⋆ _) mL4)
      have h := toArbSlotL (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mL4)
      have h := toArbSlotL (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL4)
      have h := toArbSlotL (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mL4)
      wp_unfold; exact hJn 0#64 mL4 ⟨st3, .indet, hwf3, hExt13, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
          have hc := atanhSmallSlots_to_region scrPtr w mL4 (by framecalc using h)
          framecalc using hc⟩
  · intro h0 hmL3; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := restDisjL hw32
      (by framecalc using hmL3 : (ArbUnaryRest st2 (w + 120#64) (w + 80#64) vpwr1 ⋆ _) mL3)
    have h := monoRestL hExt2 (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mL3)
    have h := toMagSlotL (by framecalc using h : (MagAt scrPtr _ ⋆ _) mL3)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) mL3)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) mL3)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 80#64) _ ⋆ _) mL3)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL3)
    have h := toArbSlotL (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL3)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) mL3)
    wp_unfold; exact hJn 0#64 mL3 ⟨st2, .indet, hwf2, hExt2, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := atanhSmallSlots_to_region scrPtr w mL3 (by framecalc using h)
        framecalc using hc⟩

private theorem atanh_small_loop_iter {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st0 stL : PoolState} {ctx poolPtr scrPtr w res x prec wp_ k maxK stopExp : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {qam : Rat} {vrprop vm2 : Option Rat}
    {vx2 vpwr vsum : ArbVal} {R : Mem 64 → Prop} {ml : Mem 64}
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hm2 : magLe (magMulOpt (some qam) (some qam)) vm2)
    (hprec : prec.toNat ≤ 2 ^ 28) (hcap2 : scrCap - 328 < 2 ^ 58)
    (hpos2 : 0 < (scrPtr + 328#64).toNat)
    (hfit2 : (scrPtr + 328#64).toNat + (scrCap - 328) < 2 ^ 64)
    (hmaxKN : maxK.toNat = 2 * prec.toNat + 32) (hwfL : stL.Wf) (hExtL : st0.Extends stL)
    (hk1 : 1 ≤ k.toNat) (hkLe : k.toNat ≤ maxK.toNat + 1)
    (hx2In : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hpwrIn : vpwr.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat - 1))))
    (hsumIn : vsum.contains (CReal.ofRat (atanhPartialSum bx.mid k.toNat)))
    (hml : (ArbAt stL (w + 40#64) vx2 ⋆ ArbAt stL (w + 80#64) vpwr ⋆
      ArbAt stL (w + 160#64) vsum ⋆ MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
      MagAt (scrPtr + 64#64) vm2 ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 120#64) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml)
    {Jbrk : Cont [i64, i64]}
    (hJbrk : ∀ okB kB mB, AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB →
      Jbrk (okB, kB, ()) mB)
    {eIter eStop eCont : Expr Val Cont [i64]}
    {eAfterMul : Tup Val [i64] → Expr Val Cont [i64]}
    {kAfterLoad : BitVec 64 → Expr Val Cont [i64]}
    {kMid kAfterMag kSt1 kSt2 kSt3 kSt4 : Tup Val [] → Expr Val Cont [i64]}
    {eCheck : Tup Cont [[]] → Expr Val Cont [i64]}
    (heIter : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var ctx, Arg.var (w + 80#64), Arg.var (w + 80#64), Arg.var (w + 40#64), Arg.var wp_, ())
      fun r => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump Jbrk (Arg.var r.1, Arg.var k, ())) (eAfterMul r)) m' →
      wp Γ Q X eIter m')
    (heAfterMul : ∀ m',
      wp Γ Q X (Expr.load i64 (Arg.var ctx) kAfterLoad) m' → wp Γ Q X (eAfterMul (1#64, ())) m')
    (hkAfterLoad : ∀ ld m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
        (Arg.var ld, Arg.var (scrPtr + 80#64), Arg.var (w + 80#64), ()) kMid) m' →
      wp Γ Q X (kAfterLoad ld) m')
    (hkMid : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 80#64), Arg.var (scrPtr + 80#64),
          Arg.var (w + 80#64 + 24#64), ()) kAfterMag) m' →
      wp Γ Q X (kMid ()) m')
    (hkAfterMag : ∀ m', wp Γ Q X (.group (sig := [[]])
      (fun _ => .cons (fun _ => eStop) .nil) (fun J => eCheck J)) m' → wp Γ Q X (kAfterMag ()) m')
    (heCheck : ∀ (Js : Tup Cont [[]]) m',
      (∃ v, loadVal m' i64 (scrPtr + 80#64) = some v ∧ (v = 0#64 → Js.1 () m') ∧
        (v ≠ 0#64 → ∃ v', loadVal m' i64 (scrPtr + 80#64 + 8#64) = some v' ∧
          (BitVec.sle v' stopExp = true → Js.1 () m') ∧
          (BitVec.sle v' stopExp = false → (maxK.ule k = true → Js.1 () m') ∧
            (maxK.ule k = false → wp Γ Q X eCont m')))) →
      wp Γ Q X (eCheck Js) m')
    (heStop : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_geom_series"
      (Arg.var (scrPtr + 96#64), Arg.var (scrPtr + 64#64), Arg.var k, ()) kSt1) m' →
      wp Γ Q X eStop m')
    (hkSt1 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
      (Arg.var (scrPtr + 96#64), Arg.var scrPtr, Arg.var (scrPtr + 96#64), ()) kSt2) m' →
      wp Γ Q X (kSt1 ()) m')
    (hkSt2 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set_ui_lower"
      (Arg.var (scrPtr + 112#64), Arg.var (2#64 * k + 1#64), ()) kSt3) m' →
      wp Γ Q X (kSt2 ()) m')
    (hkSt3 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_div"
      (Arg.var (scrPtr + 96#64), Arg.var (scrPtr + 96#64),
        Arg.var (scrPtr + 112#64), ()) kSt4) m' → wp Γ Q X (kSt3 ()) m')
    (hkSt4 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var (w + 160#64 + 24#64), Arg.var (w + 160#64 + 24#64),
        Arg.var (scrPtr + 96#64), ()) fun _ => .jump Jbrk (Arg.var 1#64, Arg.var k, ())) m' →
      wp Γ Q X (kSt4 ()) m')
    (hCont : ∀ (st1 : PoolState) (vpwr1 : ArbVal) (vtb : Option Rat) (mL2 : Mem 64),
      k.toNat < maxK.toNat → (2#64 * k + 1#64).toInt = (2 * k.toNat + 1 : Int) →
      st1.Wf → stL.Extends st1 →
      vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))) →
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbAt st1 (w + 40#64) vx2 ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ ArbAt st1 (w + 160#64) vsum ⋆
        MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
        MagAt (scrPtr + 80#64) vtb ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2 →
      wp Γ Q X eCont mL2) :
    wp Γ Q X eIter ml := by
  refine heIter ml ?_
  have hpwNeX2 : w + 80#64 ≠ w + 40#64 := arbAt_ne_arbAt_l
    (by framecalc using hml : (ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 40#64) vx2 ⋆ _) ml)
  have hmMul : (ArbBinPre stL (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt stL (w + 160#64) vsum ⋆ MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
      MagAt (scrPtr + 64#64) vm2 ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆
      ArbUnaryRest stL res x (.ball bx) ⋆ R) ml := by
    unfold ArbBinPre; simp only [↓reduceIte, hpwNeX2]; framecalc using hml
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, stL, scrCap - 328, vpwr, vx2, _, hwfL,
    by framecalc using hmMul, fun ok1 st1 vpwr1 mL1 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hmulP _ hmL1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := binLeftL hpwNeX2 (by framecalc using hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    have h := monoArbL hExt1 (by framecalc using h : (ArbAt stL (w + 160#64) _ ⋆ _) mL1)
    have hmL1r := monoRestL hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))) := by
      have h := hmulP _ _ hpwrIn hx2In trivial; dsimp only at h
      rw [← CReal.ofRat_mul, rat_pow_add_two_l bx.mid hk1] at h; exact h
    obtain ⟨_, _, _, hmL1U⟩ := arbCtxPtrs_unpack (by framecalc using hmL1r :
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆ _) mL1)
    refine heAfterMul mL1 ?_; wp_unfold
    refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmL1U), hkAfterLoad poolPtr mL1 ?_⟩
    refine wp_arb_bound_abs hGetMag hMagAdd hwf1 hpwr1In (by framecalc using hmL1U)
      hkMid fun vtb mL2 _ _ hmL2 => ?_
    have hmL2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmL2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) mL2)
    have hdN : (2#64 * k + 1#64).toNat = 2 * k.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hdI : (2#64 * k + 1#64).toInt = (2 * k.toNat + 1 : Int) := by
      rw [bv64_toInt_eq_toNat_of_lt (by omega), hdN]; omega
    obtain ⟨tbm, tbe, _, _, hldTb0, hldTb1⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hmL2C : (MagAt (scrPtr + 80#64) vtb ⋆ _) mL2))
    refine hkAfterMag mL2 ?_; refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; refine heStop mL2 ?_
      obtain ⟨m2m, m2e, hwfM2, hvalM2, hldM20, hldM21⟩ := MagReads.load_pair
        (MagReads.of_magAt (by framecalc using hmL2C : (MagAt (scrPtr + 64#64) vm2 ⋆ _) mL2))
      refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
      refine ⟨m2m, m2e, _, hldM20, hldM21, hwfM2, by framecalc using hmL2C,
        fun vgs1 mL3 hgs1 hmL3 => ?_⟩
      dsimp only; rw [hvalM2] at hgs1; refine hkSt1 mL3 ?_
      refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hmL3))
        (MagReads.of_magAt (by framecalc using hmL3))
        (toMagSlotL (by framecalc using hmL3 : (MagAt (scrPtr + 96#64) vgs1 ⋆ _) mL3))
        fun vgs2 mL4 hgs2 hmL4 => ?_
      refine hkSt2 mL4 ?_; refine wp_call_spec hMagUiLo ?_; dsimp only [vals, Arg.val]
      refine ⟨_, by framecalc using hmL4, fun vden mL5 hden hmL5 => ?_⟩
      dsimp only; refine hkSt3 mL5 ?_
      have hdenNn := magWord_val_nonneg_opt (by framecalc using hmL5 :
        (MagAt (scrPtr + 112#64) vden ⋆ _) mL5)
      refine wp_mag_div_reads hMagDiv (MagReads.of_magAt (by framecalc using hmL5))
        (MagReads.of_magAt (by framecalc using hmL5))
        (toMagSlotL (by framecalc using hmL5 : (MagAt (scrPtr + 96#64) vgs2 ⋆ _) mL5))
        fun vgs3 mL6 hgs3 hmL6 => ?_
      refine hkSt4 mL6 ?_
      refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmL6))
        (by framecalc using hmL6) fun vsum' mL7 hadd hnone hind hmL7 => ?_
      have hremGe := atanh_tail_mag_ge hmidHalf ham hm2 hgs1 hgs2 (by rwa [hdN] at hden) hdenNn hgs3
      have htail := cAtanhHalf_ofRat_tail_staged hmidHalf hk1
      have hsumAtanh : vsum'.contains (cAtanh (CReal.ofRat bx.mid)) := by
        rw [cAtanh_ofRat_half_eq_staged hmidHalf]
        have h := arb_widen_ball_rad hsumIn hadd hnone hind
          (δ := cAtanhHalf (CReal.ofRat bx.mid) - CReal.ofRat (atanhPartialSum bx.mid k.toNat))
          (fun e he => by
            rw [he] at hremGe; simp only [magLe] at hremGe
            obtain ⟨ht1, ht2⟩ := htail; rw [CReal.ofRat_sub] at ht1; rw [CReal.ofRat_add] at ht2
            have hle := (CReal.ofRat_le_iff _ _).mpr hremGe
            exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
        rwa [arbTrans_creal_add_sub] at h
      have h := toMagSlotL (by framecalc using hmL7 : (MagAt scrPtr _ ⋆ _) mL7)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) mL7)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 80#64) _ ⋆ _) mL7)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 96#64) _ ⋆ _) mL7)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 112#64) _ ⋆ _) mL7)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL7)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 80#64) _ ⋆ _) mL7)
      wp_unfold; exact hJbrk 1#64 k mL7 ⟨st1, vsum', hwf1, PoolState.Extends.trans hExtL hExt1,
        Or.inr rfl, fun _ => hsumAtanh, by simp only [↓reduceIte]; framecalc using h⟩
    intro Js hJstop; refine heCheck (Js, ()) mL2 ?_
    refine ⟨tbm, hldTb0, fun _ => hJstop trivial, fun _ =>
      ⟨tbe, hldTb1, fun _ => hJstop trivial, fun _ =>
        ⟨fun _ => hJstop trivial, fun hule => ?_⟩⟩⟩
    have hkLt : k.toNat < maxK.toNat := by
      have hnot : ¬ maxK.toNat ≤ k.toNat := fun hle => by
        rw [BitVec.ule_iff_le.mpr hle] at hule; cases hule
      omega
    exact hCont st1 vpwr1 vtb mL2 hkLt hdI hwf1 hExt1 hpwr1In (by framecalc using hmL2C)
  · intro h0 hmL1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := binLeftL hpwNeX2 (by framecalc using hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    have h := monoRestL hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have h := toMagSlotL (by framecalc using h : (MagAt scrPtr _ ⋆ _) mL1)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) mL1)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) mL1)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL1)
    have h := toArbSlotL (by framecalc using h : (ArbAt stL (w + 160#64) _ ⋆ _) mL1)
    wp_unfold; exact hJbrk 0#64 k mL1 ⟨st1, .indet, hwf1, PoolState.Extends.trans hExtL hExt1,
      Or.inl rfl, fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := atanhSmallSlots_to_region scrPtr w mL1 (by framecalc using h)
        framecalc using hc⟩

private theorem atanh_small_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr w res x prec okB : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vrprop : Option Rat} {R : Mem 64 → Prop} {mB : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 128#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h328Le : 128 + 200 ≤ scrCap)
    (hExt0 : st.Extends st0)
    (hDomLip : ∀ qr, vrprop = some qr →
      (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
      (∀ r : CReal, CReal.inBall r bx →
        CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
        cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr))
    (hBrk : AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB)
    {eThen : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (heThen : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (w + 160#64 + 24#64), Arg.var (w + 160#64 + 24#64),
          Arg.var (scrPtr + 48#64), ()) fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
          (Arg.var ctx, Arg.var res, Arg.var (w + 160#64), Arg.var prec, ()) fun r =>
          .jump Js.1 (Arg.var r.1, ())) m' → wp Γ Q X (eThen Js) m')
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Js =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var okB) (Arg.imm 0#64))
          fun c => Expr.jnz (Arg.var c.1) (eThen Js) (.jump Js.1 (Arg.var okB, ())))) mB := by
  obtain ⟨stB, vsum, hwfB, hExtB, hokB01, hsumAtanh, hmB⟩ := hBrk
  have hExtAll0 := PoolState.Extends.trans hExt0 hExtB
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ stB.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → (∀ r, CReal.inBall r bx → vres.contains (cAtanh r)) ∧
        (vres.isFinite = true → ∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region w 200 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hincDom, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
        hcap58 hscrPos hscrFit h328Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
            region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExtAll0 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => (hincDom rfl).1 r hr) (fun _ hfin r hr => (hincDom rfl).2 hfin r hr)
          (by framecalc using hctxF)) ?_
  intro Js hJf; fbranch hokNz hok0; rotate_left
  · change okB = 0#64 at hok0; subst hok0
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
    wp_unfold; exact hJf 0#64 mB ⟨stB, .indet, hwfB, PoolState.Extends.refl stB, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmB⟩
  have hok1 : okB = 1#64 := hokB01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hmB
  refine heThen (Js, ()) mB ?_
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmB))
    (by framecalc using hmB) fun vsumW mC hadd hnone hind hmC => ?_
  have hresNeS : res ≠ w + 160#64 := arbSlot_ne_arbAt_l
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt stB (w + 160#64) vsumW ⋆ _) mC)
  have hmU := arbUnaryPre_of_disj hresNeS
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt stB (w + 160#64) vsumW ⋆ _) mC)
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, stB, scrCap - 328, vsumW, _, hwfB,
    by framecalc using hmU, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  constructor
  · intro h1 hrnd hfinImp hmF; subst h1; dsimp only
    have h := restDisjL hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res (w + 160#64) vsumW ⋆ _) mF)
    have h := monoRestL hExtF (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) mF)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) mF)
    have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 160#64) _ ⋆ _) mF)
    wp_unfold; refine hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl,
      fun _ => ⟨fun r hr => ?_, fun hfin r hr => ?_⟩, by
        simp only [↓reduceIte]
        have hc := atanhSmallSlots_to_region scrPtr w mF (by framecalc using h)
        framecalc using hc⟩
    · refine hrnd _ ?_
      have h' := arb_widen_ball_rad (hsumAtanh rfl) hadd hnone hind
        (δ := cAtanh r - cAtanh (CReal.ofRat bx.mid)) (fun qr hqr => (hDomLip qr hqr).2 r hr)
      rwa [arbTrans_creal_add_sub] at h'
    · have hwFin : vsumW.isFinite = true := hfinImp hfin
      cases hvr : vrprop with
      | none => rw [hnone hvr] at hwFin; cases hwFin
      | some qr => exact (hDomLip qr hvr).1 r hr
  · intro h0 hmF; subst h0; dsimp only
    have h := restDisjL hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res (w + 160#64) vsumW ⋆ _) mF)
    have h := monoRestL hExtF (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) mF)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) mF)
    have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 160#64) _ ⋆ _) mF)
    wp_unfold; exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := atanhSmallSlots_to_region scrPtr w mF (by framecalc using h)
        framecalc using hc⟩

private theorem atanh_zero_mid_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vbhi vb2 vgs0 vrprop : Option Rat} {R : Mem 64 → Prop}
    {m7 : Mem 64}
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hw : w = scrPtr + 128#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h328Le : 128 + 200 ≤ scrCap)
    (hwf : st.Wf) (hbm0 : bx.mid = 0)
    (hDomLip : ∀ qr, vrprop = some qr →
      (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
      (∀ r : CReal, CReal.inBall r bx →
        CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
        cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr))
    (hm7C : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbUnaryPre st res x (.ball bx) ⋆ MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 16#64) vbhi ⋆
      MagAt (scrPtr + 32#64) vb2 ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 96#64) vgs0 ⋆
      MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ R) m7)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ m8, wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set"
        (Arg.var (res + 24#64), Arg.var (scrPtr + 48#64), ()) fun _ =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.imm 1#64, ())))) m8 → wp Γ Q X (k ()) m8)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var res, ()) k) m7 := by
  have hm7S := (arbUnaryPre_extract (by framecalc using hm7C : (ArbUnaryPre st res x _ ⋆ _) m7)).2
  have hm7Sp := arb_slot_unpack (by framecalc using hm7S : (ArbSlot res ⋆ _) m7)
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm7Sp, fun m8 hm8 => ?_⟩; dsimp only; refine hk m8 ?_
  obtain ⟨rm8, re8, hwf8, hval8, hld80, hld81⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm8 : (MagAt (scrPtr + 48#64) vrprop ⋆ _) m8))
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨rm8, re8, _, hld80, hld81, hwf8, by framecalc using hm8, fun m9 hm9 => ?_⟩
  dsimp only; rw [hval8] at hm9
  obtain ⟨vres, hrel, hm9a⟩ := arbAt_pack_auto (by framecalc using hm9 :
    (ArfAt st res (.finite 0) ⋆ MagAt (res + 24#64) vrprop ⋆ _) m9)
  have h := toMagSlotL (by framecalc using hm9a : (MagAt scrPtr _ ⋆ _) m9)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m9)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) m9)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 48#64) _ ⋆ _) m9)
  have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 96#64) _ ⋆ _) m9)
  have hm9R := atanhSmallSlots_to_region scrPtr w m9 (by framecalc using h)
  rw [hw] at hm9R
  obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
    hcap58 hscrPos hscrFit h328Le (by framecalc using hm9R :
      (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) m9)
  wp_unfold; refine ⟨hok1, hok2, (hQ 1#64 st vres _ (Or.inr rfl) hwf
    (PoolState.Extends.refl st)).1 rfl (fun r hr _ => ?_) (fun _ hfin r hr => ?_)
    (by framecalc using hctxF)⟩
  · cases vres with
    | indet => trivial
    | ball br =>
      obtain ⟨h1, h2⟩ := hrel
      have hbr0 : br.mid = 0 := (ArfVal.finite.inj h1).symm
      have hlip := (hDomLip br.rad h2).2 r hr
      rw [hbm0, CReal.ofRat_zero, cAtanh_zero, CReal.sub_zero] at hlip
      dsimp only [ArbVal.contains, CReal.inBall]; rw [hbr0]; simp only [Rat.zero_add]
      rw [show (0 : Rat) - br.rad = -br.rad by grind]; exact hlip
  · cases vres with
    | indet => cases hfin
    | ball br => exact (hDomLip br.rad hrel.2).1 r hr

private theorem atanh_small_indet_exit {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h328Le : 128 + 200 ≤ scrCap)
    (hcap2 : scrCap - 328 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 328#64).toNat)
    (hfit2 : (scrPtr + 328#64).toNat + (scrCap - 328) < 2 ^ 64) (hwf : st.Wf)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆ BiPool.At poolPtr st ⋆
      region (scrPtr + 328#64) (scrCap - 328) ⋆ ArbUnaryPre st res x (.ball bx) ⋆
      region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ R) m)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arb_indeterminate" (Arg.var res, ()) fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
      Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
        (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
          (.ret (Arg.imm 1#64, ())))) m := by
  have hmC := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m)
  have hmS := (arbUnaryPre_extract (by framecalc using hmC : (ArbUnaryPre st res x _ ⋆ _) m)).2
  refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hmS, fun m4 hm4 => by
    dsimp only
    obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
      hcap58 hscrPos hscrFit h328Le (by framecalc using hm4 :
        (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
          region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) m4)
    wp_unfold; exact ⟨hok1, hok2, (hQ 1#64 st .indet _ (Or.inr rfl) hwf
      (PoolState.Extends.refl st)).1 rfl (fun _ _ _ => trivial) (fun _ h => by cases h)
      (by framecalc using hctxF)⟩⟩

public section

/-! ## 1. `arb_atanh_small_wp` (`38`) -/

theorem arb_atanh_small_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hArfZeroCheck : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec) (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbAtanhSmallFullSpec xs m Q X → Func.wp Γ arb_atanh_small.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 28 := hprec _ rfl
  dsimp only [Func.wp, arb_atanh_small, arb_atanh_small_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]; rw [wp_load]
  dsimp only [Ty.hasFloat, ite_false, Arg.val]
  refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]; rw [wp_load]
  dsimp only [Ty.hasFloat, ite_false, Arg.val]
  refine ⟨BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 128) (sz2 := 200) (n2 := 5#64) ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · decide
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h328Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 128#64
  have hm2M := arbTrans_region_to_magSlots_sep 8 (by decide)
    (by framecalc using hm2 : (region mw 128 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 5 (by decide)
    (by framecalc using hm2M : (region w 200 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆ _) m2)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
  rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
  rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_load]; dsimp only [Ty.hasFloat, ite_false, Arg.val]
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide,
    show BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 by decide]
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx2, by framecalc using hm2U, fun vam m3 ham _ hm3 => ?_⟩
  dsimp only
  obtain ⟨amM, amE, hwfAm, hvalAm, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm3 : (MagAt mw vam ⋆ _) m3))
  refine wp_join0_same (amM = 0#64 ∨ amE.toInt < 0 ∨ (amE.toInt = 0 ∧ amM.toNat ≤ magLimbMin))
    ?_ ?_; rotate_left
  · intro _ hJok; wp_unfold; refine ⟨amM, hldAm0, ?_⟩
    fbranch hmNz hm0; rotate_left; · exact hJok (Or.inl hm0)
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      have hm3s := toMagSlotL (by framecalc using hm3 : (MagAt mw _ ⋆ _) m3)
      have hm3R := atanhSmallSlots_to_region mw w m3 (by framecalc using hm3s)
      exact atanh_small_indet_exit hIndet hcap58 hscrPos hscrFit h328Le hcap2 hpos2 hfit2 hwf
        (by framecalc using hm3R) hQ
    intro _ hJbig1
    have h0sext : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := by decide
    wp_unfold; refine ⟨amE, hldAm1, ?_⟩; fbranch hePos heLe0; · exact hJbig1 trivial
    refine ⟨amE, hldAm1, ?_⟩; fbranch heEq0 heNe0; rotate_left
    · have hne0 : amE.toInt ≠ 0 := fun h => heNe0 (BitVec.eq_of_toInt_eq (h.trans h0sext.symm))
      exact hJok (Or.inr (Or.inl (by omega)))
    refine ⟨amM, hldAm0, ?_⟩; fbranch hmGt hmLe; · exact hJbig1 trivial
    · exact hJok (Or.inr (Or.inr ⟨by rw [heEq0]; exact h0sext, hmLe⟩))
  intro _ hAmHalf; dsimp only [Blocks.get_here]
  obtain ⟨qam, hqamVal, hqamLe⟩ := magWord_le_half_of_check hwfAm hAmHalf
  have hvamEq : vam = some qam := hvalAm.symm.trans hqamVal; subst hvamEq
  have hmidHalf : bx.mid.abs ≤ 1 / 2 := Rat.le_trans ham hqamLe
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx3⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm3 : (ArbUnaryPre st res x _ ⋆ _) m3)
  wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 by decide]
  refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm3)) hrmx3
    (by framecalc using hm3) fun vbhi m4 hbhi hm4 => ?_
  have hbhiNn := magWord_val_nonneg_opt (by framecalc using hm4 : (MagAt (mw + 16#64) vbhi ⋆ _) m4)
  wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 by decide,
    show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 by decide]
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm4))
    (MagReads.of_magAt (by framecalc using hm4)) (by framecalc using hm4) fun vb2 m5 hb2 hm5 => ?_
  obtain ⟨b1m, b1e, _, _, hldb10, hldb11⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm5 : (MagAt (mw + 16#64) vbhi ⋆ _) m5))
  obtain ⟨b2m, b2e, _, _, hldb20, hldb21⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm5 : (MagAt (mw + 32#64) vb2 ⋆ _) m5))
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    have h := toMagSlotL (by framecalc using hm5 : (MagAt mw _ ⋆ _) m5)
    have h := toMagSlotL (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) m5)
    have h := toMagSlotL (by framecalc using h : (MagAt (mw + 32#64) _ ⋆ _) m5)
    have hm5R := atanhSmallSlots_to_region mw w m5 (by framecalc using h)
    exact atanh_small_indet_exit hIndet hcap58 hscrPos hscrFit h328Le hcap2 hpos2 hfit2 hwf
      (by framecalc using hm5R) hQ
  intro _ hJbig2
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJchk2; wp_unfold
    rw [show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 by decide]
    refine ⟨b1m, hldb10, ?_⟩; fbranch hb1Nz hb1Z; rotate_left; · exact hJchk2 trivial
    refine ⟨b1e, hldb11, ?_⟩; fbranch hb1Hi hb1Lo; · exact hJbig2 trivial
    exact hJchk2 trivial
  intro _ _; dsimp only [Blocks.get_here]
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJok2; wp_unfold
    rw [show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 by decide]
    refine ⟨b2m, hldb20, ?_⟩; fbranch hb2Nz hb2Z; rotate_left; · exact hJok2 trivial
    refine ⟨b2e, hldb21, ?_⟩; fbranch hb2Hi hb2Lo; · exact hJbig2 trivial
    exact hJok2 trivial
  intro _ _; dsimp only [Blocks.get_here]
  obtain ⟨b2m', b2e', hwfB2', hvalB2', hldb20', hldb21'⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm5 : (MagAt (mw + 32#64) vb2 ⋆ _) m5))
  wp_unfold; rw [show BitVec.signExtend 64 (6 : BitVec 32) * (16 : BitVec 64) = 96#64 by decide,
    show BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 by decide]
  refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
  refine ⟨b2m', b2e', _, hldb20', hldb21', hwfB2', by framecalc using hm5,
    fun vgs0 m6 hgs0 hm6 => ?_⟩
  dsimp only; rw [hvalB2'] at hgs0
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx6⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm6 : (ArbUnaryPre st res x _ ⋆ _) m6)
  wp_unfold; rw [show BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = 48#64 by decide,
    show BitVec.signExtend 64 (6 : BitVec 32) * (16 : BitVec 64) = 96#64 by decide]
  refine wp_mag_mul_reads hMagMul hrmx6 (MagReads.of_magAt (by framecalc using hm6))
    (by framecalc using hm6) fun vrprop m7 hrprop hm7 => ?_
  have hrpNn := magWord_val_nonneg_opt (by framecalc using hm7 : (MagAt (mw + 48#64) vrprop ⋆ _) m7)
  have hDomLip : ∀ qr, vrprop = some qr →
      (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
      (∀ r : CReal, CReal.inBall r bx →
        CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
        cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr) :=
    fun qr h => atanh_small_dom_and_lip hmidHalf ham hbhi hb2 hgs0 hrprop hbhiNn h (hrpNn qr h)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx7, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm7 : (ArbUnaryPre st res x _ ⋆ _) m7)
  refine wp_call_spec hArfZeroCheck ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, hwf, hrfx7, ?_⟩; dsimp only; fbranch hmid0 hmidNz
  · have hbm0 : bx.mid = 0 := by
      by_cases h : bx.mid = 0; · exact h
      · simp only [ArfVal.finite.injEq, h, ↓reduceIte] at hmid0; exact absurd rfl hmid0
    have hm7C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm7 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
        BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m7)
    exact atanh_zero_mid_wp (w := w) hArfZero hMagSet rfl hcap58 hscrPos hscrFit h328Le
      hwf hbm0 hDomLip (by framecalc using hm7C) (fun _ h => by
        wp_unfold; rw [show BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 by decide]
        exact h) hQ
  -- Non-zero midpoint: Taylor loop with geometric tail bound
  have hm7C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm7 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m7)
  have h := toMagSlotL (by framecalc using hm7C : (MagAt (mw + 16#64) _ ⋆ _) m7)
  have h := toMagSlotL (by framecalc using h : (MagAt (mw + 32#64) _ ⋆ _) m7)
  have hm7d := toMagSlotL (by framecalc using h : (MagAt (mw + 96#64) _ ⋆ _) m7)
  wp_unfold; refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf
    (by framecalc using hm7d) fun m8 hm8 => ?_
  have hw10 : w + 40#64 ≠ w := arbSlot_ne_arbAt_l
    (by framecalc using hm8 : (ArbSlot (w + 40#64) ⋆ ArbAt st w _ ⋆ _) m8)
  have hm8Mul := arbTrans_arbBinPre_self_disj_sep hw10 (by framecalc using hm8 :
    (ArbSlot (w + 40#64) ⋆ ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ _) m8)
  wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st, scrCap - 328, .ball (RatBall.point bx.mid),
    .ball (RatBall.point bx.mid), _, hwf, by framecalc using hm8Mul,
    fun ok0 st0 vx2 m9 _ hwf0 hExt0 => ?_⟩
  constructor
  · intro h1 hmul _ hm9; subst h1; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw10
      (by framecalc using hm9 : (ArbBinRest st0 (w + 40#64) w w _ _ ⋆ _) m9)
    have hm9r := monoRestL hExt0 (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m9)
    have hvx2 : vx2.contains (CReal.ofRat (bx.mid * bx.mid)) := by
      have h := hmul _ _ (CReal.inBall_point bx.mid) (CReal.inBall_point bx.mid) trivial
      dsimp only at h; rwa [← CReal.ofRat_mul] at h
    wp_unfold; rw [show BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = 64#64 by decide]
    refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm9r))
      (MagReads.of_magAt (by framecalc using hm9r)) (by framecalc using hm9r)
      fun vm2 m10 hm2 hm10 => ?_
    have hw40 : w + 160#64 ≠ w := arbSlot_ne_arbAt_l
      (by framecalc using hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
    have hm10S4 := arbUnaryPre_of_disj hw40
      (by framecalc using hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm10S4,
      fun m11 hm11 => ?_⟩; dsimp only
    have hm11u := restDisjL hw40
      (by framecalc using hm11 : (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m11)
    have hw20 : w + 80#64 ≠ w := arbSlot_ne_arbAt_l
      (by framecalc using hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
    have hm11S2 := arbUnaryPre_of_disj hw20
      (by framecalc using hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm11S2,
      fun m12 hm12 => ?_⟩; dsimp only
    have hm12u := restDisjL hw20
      (by framecalc using hm12 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m12)
    let maxK : BitVec 64 := 2#64 * prec + 32#64
    have hmaxKN : maxK.toNat = 2 * prec.toNat + 32 := by
      dsimp only [maxK]; rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (2#64 : BitVec 64).toNat = 2 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
    rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]; rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
    rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
    refine wp_join_vars2 (fun okB _ mB =>
        AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB) ?_ ?_; rotate_left
    · intro Jbrk hJbrk
      refine wp_loop_group (AtanhSmallLoop ctx poolPtr scrPtr w res x maxK st0 scrCap bx qam
          vrprop vm2 vx2 R) ?_ ?_
      · rintro L _ ⟨ok, k, ⟨⟩⟩ ml hBack ⟨stL, vpwr, vsum, hwfL, hExtL, hok01, hk1, hkLe, rfl,
          hinvL, hml⟩
        dsimp only [Blocks.get_here]; fbranch hokNz hok0; rotate_left
        · change ok = 0#64 at hok0; subst hok0
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
          wp_unfold; exact hJbrk 0#64 k ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl,
            fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
        have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hml
        obtain ⟨_, hpwrIn, hsumIn⟩ := hinvL rfl
        have hs1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
        have hs3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
        have hs4_16 : BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = 64#64 := by decide
        have hs5_16 : BitVec.signExtend 64 (5 : BitVec 32) * (16 : BitVec 64) = 80#64 := by decide
        have hs6_16 : BitVec.signExtend 64 (6 : BitVec 32) * (16 : BitVec 64) = 96#64 := by decide
        have hs7_16 : BitVec.signExtend 64 (7 : BitVec 32) * (16 : BitVec 64) = 112#64 := by decide
        refine atanh_small_loop_iter (w := w) (wp_ := prec + 20#64) (k := k)
          (stopExp := BitVec.signExtend 64 (0 : BitVec 32) - (prec + 12#64))
          hMul hGetMag hMagAdd hMagGeom hMagMul hMagUiLo hMagDiv
          hmidHalf ham hm2 hprec hcap2 hpos2 hfit2 hmaxKN hwfL hExtL hk1 hkLe hvx2 hpwrIn hsumIn
          hml hJbrk
          (fun _ h => by wp_unfold; rw [hs1_40]; exact h) (fun _ h => h)
          (fun _ _ h => by wp_unfold; rw [hs5_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs5_16]; exact h) (fun _ h => by wp_unfold; exact h)
          (fun _ _ h => by wp_unfold; rw [hs5_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs6_16, hs4_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs6_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs7_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs6_16, hs7_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs6_16]; exact h)
          (fun st1 vpwr1 vtb mL2 hkLt hdI hwf1 hExt1 hpwr1In hmL2C =>
            atanh_small_cont_step (w := w) (prec_toNat := prec.toNat) hDivSi hAdd
              hk1 hkLt hmaxKN hprec hdI hwf1 hExtL hExt1 hvx2 hpwr1In hsumIn hmL2C hBack
              (fun _ h => h)
              (fun _ _ h => by wp_unfold; rw [hs3_40]; exact h)
              (fun _ _ h => by wp_unfold; rw [hs3_40]; exact h))
      · intro L hL; wp_unfold
        have hm12s := toArbSlotL (by framecalc using hm12u : (ArbAt st0 w _ ⋆ _) m12)
        exact hL maxK.toNat (1#64, 1#64, ()) m12 ⟨st0, .ball (RatBall.point bx.mid),
          .ball (RatBall.point bx.mid), hwf0, PoolState.Extends.refl st0, Or.inr rfl,
          by decide, by dsimp only; rw [hmaxKN, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          fun _ => ⟨hvx2,
            by dsimp only; rw [show 2 * (1#64 : BitVec 64).toNat - 1 = 1 by decide, Rat.pow_one]
               exact CReal.inBall_point _,
            by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, atanhPartialSum_one]
               exact CReal.inBall_point _⟩,
          by simp only [↓reduceIte]; framecalc using hm12s⟩
    intro _ okB _kB mB hBrk; dsimp only [Blocks.get_here]
    exact atanh_small_exit_wp (w := w) hMagAdd hSetRnd rfl hcap58 hscrPos hscrFit h328Le hExt0
      hDomLip hBrk (fun _ _ h => by
        wp_unfold; rw [show BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 by decide]
        exact h) hQ
  · intro h0 hm9; subst h0; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw10
      (by framecalc using hm9 : (ArbBinRest st0 (w + 40#64) w w _ _ ⋆ _) m9)
    have hm9r := monoRestL hExt0 (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m9)
    exact atanh_small_mul_fail_wp (w := w) hMagMul hSet rfl hcap58 hscrPos hscrFit h328Le
      hwf0 hExt0 (by framecalc using hm9r)
      (fun _ h => by
        rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
        rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
        rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
        rw [show BitVec.signExtend 64 (4 : BitVec 32) * 16 = 64#64 by decide]; exact h)
      (fun _ h => h) (fun _ h => h)
      (fun _ h => by
        rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
        rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
        rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]
        rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
        rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]; exact h) hQ

/-! ## 2. `arb_const_log2_wp` (`39`) -/

private theorem log2_machin_term_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr dst d wp_ : BitVec 64} {scrCap : Nat}
    {Rest : PoolState → Mem 64 → Prop} {m : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hwf : st.Wf) (hdLo : 1 < d.toInt) (hwpLe : wp_.toNat ≤ 2 ^ 28)
    (hRestMono : ∀ {st1 st2 m'}, st1.Extends st2 → Rest st1 m' → Rest st2 m')
    (hm : (ArbCtxPtrs ctx poolPtr st (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆ ArbSlot dst ⋆ Rest st) m)
    {J : Cont [i64]} {eDiv eAtanh : Expr Val Cont rs}
    (heDiv : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "arb_div_si" (Arg.var ctx, Arg.var scrPtr, Arg.var scrPtr, Arg.var d, Arg.var wp_, ())
      fun r => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64))
        fun c => Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) eAtanh) m' →
      wp Γ Q X eDiv m')
    (heAtanh : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "arb_atanh_small" (Arg.var ctx, Arg.var dst, Arg.var scrPtr, Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) (.jump J (Arg.imm 1#64, ()))) m' →
      wp Γ Q X eAtanh m')
    (hOk : ∀ (st2 : PoolState) (vt : ArbVal) (m2 : Mem 64), st2.Wf → st.Extends st2 →
      vt.contains (cAtanh (CReal.ofRat (1 / (d.toInt : Rat)))) →
      (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆
        ArbSlot scrPtr ⋆ ArbAt st2 dst vt ⋆ Rest st2) m2 → J (1#64, ()) m2)
    (hFail : ∀ (st2 : PoolState) (m2 : Mem 64), st2.Wf → st.Extends st2 →
      (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆
        ArbSlot scrPtr ⋆ ArbSlot dst ⋆ Rest st2) m2 → J (0#64, ()) m2) :
    wp Γ Q X eDiv m := by
  refine heDiv m ?_
  have hmU0 := arbUnaryPre_of_eq
    (by framecalc using hm : (ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆ _) m)
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 160#64, st, scrCap - 160, .ball (RatBall.point 1), _, hwf,
    by framecalc using hmU0, fun ok0 st0 va m1 _ hwf0 hExt0 => ?_⟩
  constructor
  · intro h1 hdiv hm1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := restEqL (by framecalc using hm1 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m1)
    have hm1m := sep_mono (P' := Rest st0) (fun _ => hRestMono hExt0)
      (by framecalc using h : (Rest st ⋆ _) m1)
    have hne : dst ≠ scrPtr := arbSlot_ne_arbAt_l
      (by framecalc using hm1m : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m1)
    have hmU1 := arbUnaryPre_of_disj hne
      (by framecalc using hm1m : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m1)
    refine heAtanh m1 ?_; refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st0, scrCap - 160, va, _, hwf0,
      (fun _ h => by cases h; exact hwpLe), by framecalc using hmU1,
      fun ok1 st1 vt m2 _ hwf1 hExt1 => ?_⟩
    have hExt01 := PoolState.Extends.trans hExt0 hExt1
    constructor
    · intro h1 hatanh _ hm2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := restDisjL hne (by framecalc using hm2 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m2)
      have h := sep_mono (P' := Rest st1) (fun _ => hRestMono hExt1)
        (by framecalc using h : (Rest st0 ⋆ _) m2)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1 scrPtr va ⋆ _) m2)
      have h1d : va.contains (CReal.ofRat (1 / (d.toInt : Rat))) := by
        have h' := hdiv (CReal.ofRat 1) (CReal.inBall_point 1) (by omega)
        rwa [← CReal.ofRat_div] at h'
      have hdom : -(1 : CReal) < CReal.ofRat (1 / (d.toInt : Rat)) ∧
          CReal.ofRat (1 / (d.toInt : Rat)) < 1 := by
        have hdPos : (0 : Rat) < (d.toInt : Rat) := Rat.intCast_pos.mpr (by omega)
        have hdGt1 : (1 : Rat) < (d.toInt : Rat) := by
          have : (0 : Rat) < ((d.toInt - 1 : Int) : Rat) := Rat.intCast_pos.mpr (by omega)
          rw [Rat.intCast_sub, Rat.intCast_one] at this; grind
        have hqPos : (0 : Rat) < 1 / (d.toInt : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hdPos
        have hqLt1 : (1 : Rat) / (d.toInt : Rat) < 1 := by
          rw [Rat.div_def, Rat.one_mul]
          have h1 := Rat.mul_lt_mul_of_pos_right hdGt1 (Rat.inv_pos.mpr hdPos)
          rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdPos)] at h1; exact h1
        exact ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
                  exact (CReal.ofRat_lt_iff _ _).mpr (by grind),
          by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr hqLt1⟩
      wp_unfold; exact hOk st1 vt m2 hwf1 hExt01 (hatanh _ h1d hdom) (by framecalc using h)
    · intro h0 hm2; subst h0; dsimp only; fbranch h0' hne'; rotate_left; · exact absurd rfl hne'
      have h := restDisjL hne (by framecalc using hm2 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m2)
      have h := sep_mono (P' := Rest st1) (fun _ => hRestMono hExt1)
        (by framecalc using h : (Rest st0 ⋆ _) m2)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1 scrPtr va ⋆ _) m2)
      wp_unfold; exact hFail st1 m2 hwf1 hExt01 (by framecalc using h)
  · intro h0 hm1; subst h0; dsimp only; fbranch h0' hne'; rotate_left; · exact absurd rfl hne'
    have h := restEqL (by framecalc using hm1 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m1)
    have h := sep_mono (P' := Rest st0) (fun _ => hRestMono hExt0)
      (by framecalc using h : (Rest st ⋆ _) m1)
    wp_unfold; exact hFail st0 m1 hwf0 hExt0 (by framecalc using h)

private theorem log2Slots_to_region (w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ P) m') : (region w 160 ⋆ P) m' :=
  arbTrans_arbSlots_to_region_sep 4 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using hm' :
      (arbTrans_arbSlots w 4 ⋆ _) m')

theorem arb_const_log2_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec) :
    ∀ xs m Q X, arbConstLog2FullSpec xs m Q X → Func.wp Γ arb_const_log2.body xs m Q X := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, R, hwf, hprec, hm, hQ⟩
  dsimp only [Func.wp, arb_const_log2, arb_const_log2_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arbTrans_ctx_alloc_one_wp hAlloc (sz := 160) (by decide) (by decide)
    (by decide) (by decide) (by framecalc using hm)
    (fun mF hmF => by
      fbranch h0 hne; rotate_left; · exact absurd rfl hne
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmF))
    fun m1 _ _ _ h160Le hscrNz hm1 => ?_
  fbranch h0 hne; · exact absurd h0 hscrNz
  let w := scrPtr
  have hm1A := arbTrans_region_to_arbSlots_sep 4 (by decide)
    (by framecalc using hm1 : (region w 160 ⋆ _) m1)
  simp only [arbTrans_arbSlots, BitVec.add_assoc] at hm1A
  have hwpLe : (prec + 24#64).toNat ≤ 2 ^ 28 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs1 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
  have hs2 : BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide
  have hs3 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
  wp_unfold; rw [hs1, hs2, hs3]; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1A, fun m2 hm2 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 mA => ∃ (st1 : PoolState) (vt1 : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26)))) ∧
      ((if ok1 = 1#64 then ArbSlot w ⋆ ArbAt st1 (w + 40#64) vt1 ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
        else region w 160) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mA)
    ?_ ?_; rotate_left
  · intro _ hJ1
    have hFail1 : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
        (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mF →
        _ := fun stF mF hwfF hExtF hmF =>
      hJ1 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl, fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := log2Slots_to_region w mF (by framecalc using hmF); framecalc using hc⟩
    have hm2U := arbUnaryPre_of_eq (by framecalc using hm2 : (ArbAt st w _ ⋆ _) m2)
    wp_unfold; refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st, scrCap - 160, .ball (RatBall.point 1), _, hwf,
      by framecalc using hm2U, fun ok0 st0 va m3 _ hwf0 hExt0 => ?_⟩
    constructor
    · intro h1 hdiv hm3; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have hm3u := restEqL (by framecalc using hm3 : (ArbUnaryRest st0 w w _ ⋆ _) m3)
      have hw10 : w + 40#64 ≠ w := arbSlot_ne_arbAt_l
        (by framecalc using hm3u : (ArbSlot (w + 40#64) ⋆ ArbAt st0 w va ⋆ _) m3)
      have hm3U := arbUnaryPre_of_disj hw10
        (by framecalc using hm3u : (ArbSlot (w + 40#64) ⋆ ArbAt st0 w va ⋆ _) m3)
      refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 160#64, st0, scrCap - 160, va, _, hwf0,
        (fun _ h => by cases h; exact hwpLe), by framecalc using hm3U,
        fun ok1a st1a vt1a m4 _ hwf1a hExt1a => ?_⟩
      have hExt01a := PoolState.Extends.trans hExt0 hExt1a
      constructor
      · intro h1 hat _ hm4; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := restDisjL hw10 (by framecalc using hm4 :
          (ArbUnaryRest st1a (w + 40#64) w va ⋆ _) m4)
        have hm4s := toArbSlotL (by framecalc using h : (ArbAt st1a w _ ⋆ _) m4)
        have hm4U := arbUnaryPre_of_eq
          (by framecalc using hm4s : (ArbAt st1a (w + 40#64) vt1a ⋆ _) m4)
        wp_unfold; refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 160#64, st1a, scrCap - 160, vt1a, _, hwf1a,
          by framecalc using hm4U, fun ok1 st1 vt1 m5 _ hwf1 hExt1 => ?_⟩
        have hExt01 := PoolState.Extends.trans hExt01a hExt1
        constructor
        · intro h1 hmul hm5; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
          have hm5u := restEqL (by framecalc using hm5 :
            (ArbUnaryRest st1 (w + 40#64) (w + 40#64) vt1a ⋆ _) m5)
          have h126 : va.contains (CReal.ofRat (1 / 26)) := by
            have h := hdiv (CReal.ofRat 1) (CReal.inBall_point 1) (by decide)
            rwa [← CReal.ofRat_div,
              show (BitVec.signExtend 64 (26 : BitVec 32)).toInt = 26 by decide] at h
          have hdom : -(1 : CReal) < CReal.ofRat (1 / 26) ∧ CReal.ofRat (1 / 26) < 1 :=
            ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
                exact (CReal.ofRat_lt_iff _ _).mpr (by grind),
              by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr (by grind)⟩
          have h18 := hmul _ (hat _ h126 hdom)
          rw [show (BitVec.signExtend 64 (18 : BitVec 32)).toInt = 18 by decide,
            CReal.mul_comm] at h18
          wp_unfold; exact hJ1 1#64 m5 ⟨st1, vt1, hwf1, hExt01, Or.inr rfl, fun _ => h18,
            by simp only [↓reduceIte]; framecalc using hm5u⟩
        · intro h0 hm5; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
          have h := restEqL (by framecalc using hm5 :
            (ArbUnaryRest st1 (w + 40#64) (w + 40#64) vt1a ⋆ _) m5)
          wp_unfold; exact hFail1 st1 m5 hwf1 hExt01 (by framecalc using h)
      · intro h0 hm4; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := restDisjL hw10 (by framecalc using hm4 :
          (ArbUnaryRest st1a (w + 40#64) w va ⋆ _) m4)
        have h := toArbSlotL (by framecalc using h : (ArbAt st1a w _ ⋆ _) m4)
        wp_unfold; exact hFail1 st1a m4 hwf1a hExt01a (by framecalc using h)
    · intro h0 hm3; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := restEqL (by framecalc using hm3 : (ArbUnaryRest st0 w w _ ⋆ _) m3)
      wp_unfold; exact hFail1 st0 m3 hwf0 hExt0 (by framecalc using h)
  -- Stage 2: `t2 = atanh(1/4801)`
  intro _ ok1 mA ⟨st1, vt1, hwf1, hExt1, hok101, hvt1In, hmA⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun ok2 mB => ∃ (st2 : PoolState) (vt2 : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))) ∧
        vt2.contains (cAtanh (CReal.ofRat (1 / 4801)))) ∧
      ((if ok2 = 1#64 then ArbSlot w ⋆ ArbAt st2 (w + 40#64) vt1 ⋆
          ArbAt st2 (w + 80#64) vt2 ⋆ ArbSlot (w + 120#64)
        else region w 160) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mB)
    ?_ ?_; rotate_left
  · intro J2 hJ2; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
      wp_unfold; exact hJ2 0#64 mA ⟨st1, .indet, hwf1, PoolState.Extends.refl st1, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hmA, fun mB1 hmB1 => ?_⟩; dsimp only
    refine wp_join_group (fun xs ml => J2 xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun _ hJ2p => ?_
    have hd4801 : (BitVec.signExtend 64 (4801 : BitVec 32)).toInt = 4801 := by decide
    refine log2_machin_term_wp (dst := w + 80#64) (d := BitVec.signExtend 64 (4801 : BitVec 32))
      (wp_ := prec + 24#64)
      (Rest := fun st' => ArbAt st' (w + 40#64) vt1 ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆ R)
      hDivSi hAtanhSmall hwf1 (by omega) hwpLe
      (fun {stA stB m'} hExt h => by
        have h1 := monoArbL hExt (by framecalc using h : (ArbAt stA (w + 40#64) vt1 ⋆ _) m')
        framecalc using h1)
      (by framecalc using hmB1) (fun _ h => by wp_unfold; exact h) (fun _ h => h)
      (fun st2 vt2 mB3 hwf2 hExt12 hvt2 hmB3 =>
        hJ2p (1#64, ()) mB3 (hJ2 1#64 mB3 ⟨st2, vt2, hwf2, hExt12, Or.inr rfl,
          fun _ => ⟨hvt1In rfl, by rw [hd4801] at hvt2; exact hvt2⟩,
          by simp only [↓reduceIte]; framecalc using hmB3⟩))
      (fun st2 mB3 hwf2 hExt12 hmB3 => by
        have h := toArbSlotL (by framecalc using hmB3 : (ArbAt st2 (w + 40#64) vt1 ⋆ _) mB3)
        exact hJ2p (0#64, ()) mB3 (hJ2 0#64 mB3 ⟨st2, .indet, hwf2, hExt12, Or.inl rfl,
          fun h => absurd h (by decide), by
            simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            have hc := log2Slots_to_region w mB3 (by framecalc using h); framecalc using hc⟩))
  -- Stage 3: `t2 *= 2; t3 = atanh(1/8749)`
  intro _ ok2 mB ⟨st2, vt2, hwf2, hExt2, hok201, hvt12In, hmB⟩; dsimp only [Blocks.get_here]
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  refine wp_join_vars1 (fun ok3 mC => ∃ (st3 : PoolState) (vt2s vt3 : ArbVal),
      st3.Wf ∧ st2.Extends st3 ∧ (ok3 = 0#64 ∨ ok3 = 1#64) ∧
      (ok3 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))) ∧
        vt2s.contains (CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801))) ∧
        vt3.contains (cAtanh (CReal.ofRat (1 / 8749)))) ∧
      ((if ok3 = 1#64 then ArbSlot w ⋆ ArbAt st3 (w + 40#64) vt1 ⋆
          ArbAt st3 (w + 80#64) vt2s ⋆ ArbAt st3 (w + 120#64) vt3
        else region w 160) ⋆
        ArbCtxPtrs ctx poolPtr st3 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mC)
    ?_ ?_; rotate_left
  · intro J3 hJ3; fbranch hok2Nz hok20; rotate_left
    · change ok2 = 0#64 at hok20; subst hok20
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
      wp_unfold; exact hJ3 0#64 mB ⟨st2, .indet, .indet, hwf2, PoolState.Extends.refl st2,
        Or.inl rfl, fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmB⟩
    have h2 := hok201.resolve_left hok2Nz; subst h2; simp only [↓reduceIte] at hmB
    have hmU2 := arbUnaryPre_of_eq (by framecalc using hmB : (ArbAt st2 (w + 80#64) vt2 ⋆ _) mB)
    wp_unfold; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, vt2, _, hwf2, hmU2, fun vt2s mC1 hsc2 _ _ hmC1 => ?_⟩
    dsimp only; have hmC1u := restEqL (by framecalc using hmC1 :
      (ArbUnaryRest st2 (w + 80#64) (w + 80#64) vt2 ⋆ _) mC1)
    have hvt2sIn : vt2s.contains (CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801))) := by
      have h := hsc2 _ (hvt12In rfl).2
      have hd : dyadicVal 1 (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 2 := by
        rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 by decide]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm] at h; exact h
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, _, hwf2, by framecalc using hmC1u, fun mC2 hmC2 => ?_⟩; dsimp only
    refine wp_join_group (fun xs ml => J3 xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun _ hJ3p => ?_
    have hd8749 : (BitVec.signExtend 64 (8749 : BitVec 32)).toInt = 8749 := by decide
    refine log2_machin_term_wp (dst := w + 120#64) (d := BitVec.signExtend 64 (8749 : BitVec 32))
      (wp_ := prec + 24#64)
      (Rest := fun st' => ArbAt st' (w + 40#64) vt1 ⋆ ArbAt st' (w + 80#64) vt2s ⋆ ArbSlot res ⋆ R)
      hDivSi hAtanhSmall hwf2 (by omega) hwpLe
      (fun {stA stB m'} hExt h => by
        have h1 := monoArbL hExt (by framecalc using h : (ArbAt stA (w + 40#64) vt1 ⋆ _) m')
        have h2 := monoArbL hExt (by framecalc using h1 : (ArbAt stA (w + 80#64) vt2s ⋆ _) m')
        framecalc using h2)
      (by framecalc using hmC2) (fun _ h => by wp_unfold; exact h) (fun _ h => h)
      (fun st3 vt3 mC4 hwf3 hExt23 hvt3 hmC4 =>
        hJ3p (1#64, ()) mC4 (hJ3 1#64 mC4 ⟨st3, vt2s, vt3, hwf3, hExt23, Or.inr rfl,
          fun _ => ⟨(hvt12In rfl).1, hvt2sIn, by rw [hd8749] at hvt3; exact hvt3⟩,
          by simp only [↓reduceIte]; framecalc using hmC4⟩))
      (fun st3 mC4 hwf3 hExt23 hmC4 => by
        have h := toArbSlotL (by framecalc using hmC4 : (ArbAt st3 (w + 40#64) vt1 ⋆ _) mC4)
        have h := toArbSlotL (by framecalc using h : (ArbAt st3 (w + 80#64) vt2s ⋆ _) mC4)
        exact hJ3p (0#64, ()) mC4 (hJ3 0#64 mC4 ⟨st3, .indet, .indet, hwf3, hExt23, Or.inl rfl,
          fun h => absurd h (by decide), by
            simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            have hc := log2Slots_to_region w mC4 (by framecalc using h); framecalc using hc⟩))
  -- Stage 4: `t3 *= 8; t1 = t1 - t2; res = t1 + t3`
  intro _ ok3 mC ⟨st3, vt2s, vt3, hwf3, hExt3, hok301, h123In, hmC⟩; dsimp only [Blocks.get_here]
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st3.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → vres.contains cLog2) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ region w 160 ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hl2, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_after_sub (sz := 160) hcap58 hscrPos
        hscrFit h160Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ region scrPtr 160 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt13 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hl2 rfl)
          (by framecalc using hctxF)) ?_
  intro Jf hJf; fbranch hok3Nz hok30; rotate_left
  · change ok3 = 0#64 at hok30; subst hok30
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmC
    wp_unfold; exact hJf 0#64 mC ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmC⟩
  have h3 := hok301.resolve_left hok3Nz; subst h3; simp only [↓reduceIte] at hmC
  have hmU3 := arbUnaryPre_of_eq (by framecalc using hmC : (ArbAt st3 (w + 120#64) vt3 ⋆ _) mC)
  wp_unfold; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vt3, _, hwf3, hmU3, fun vt3s mD1 hsc3 _ _ hmD1 => ?_⟩
  dsimp only; have hmD1u := restEqL (by framecalc using hmD1 :
    (ArbUnaryRest st3 (w + 120#64) (w + 120#64) vt3 ⋆ _) mD1)
  have hvt3sIn : vt3s.contains (CReal.ofRat 8 * cAtanh (CReal.ofRat (1 / 8749))) := by
    have h := hsc3 _ (h123In rfl).2.2
    have hd : dyadicVal 1 (BitVec.signExtend 64 (3 : BitVec 32)).toInt = 8 := by
      rw [show (BitVec.signExtend 64 (3 : BitVec 32)).toInt = 3 by decide]
      unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]; grind
    rw [hd, CReal.mul_comm] at h; exact h
  refine wp_join_group (fun xs ml => Jf xs ml)
    (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun _ hJfp => ?_
  have h12 : w + 40#64 ≠ w + 80#64 := arbAt_ne_arbAt_l
    (by framecalc using hmD1u : (ArbAt st3 (w + 40#64) vt1 ⋆ ArbAt st3 (w + 80#64) vt2s ⋆ _) mD1)
  have hmSub : (ArbBinPre st3 (w + 40#64) (w + 40#64) (w + 80#64) vt1 vt2s ⋆
      ArbCtxPtrs ctx poolPtr st3 (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbAt st3 (w + 120#64) vt3s ⋆ ArbSlot w ⋆ ArbSlot res ⋆ R) mD1 := by
    unfold ArbBinPre; simp only [↓reduceIte, h12]; framecalc using hmD1u
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 160#64, st3, scrCap - 160, vt1, vt2s, _, hwf3,
    by framecalc using hmSub, fun ok4 st4 vt12 mD2 _ hwf4 hExt4 => ?_⟩
  constructor
  · intro h1 hsub _ hmD2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := binLeftL h12 (by framecalc using hmD2 :
      (ArbBinRest st4 (w + 40#64) (w + 40#64) (w + 80#64) vt1 vt2s ⋆ _) mD2)
    have hmD2t := monoArbL hExt4 (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mD2)
    have hr1 : res ≠ w + 40#64 := arbSlot_ne_arbAt_l
      (by framecalc using hmD2t : (ArbSlot res ⋆ ArbAt st4 (w + 40#64) vt12 ⋆ _) mD2)
    have hr3 : res ≠ w + 120#64 := arbSlot_ne_arbAt_l
      (by framecalc using hmD2t : (ArbSlot res ⋆ ArbAt st4 (w + 120#64) vt3s ⋆ _) mD2)
    have h13 : w + 40#64 ≠ w + 120#64 := arbAt_ne_arbAt_l
      (by framecalc using hmD2t : (ArbAt st4 (w + 40#64) _ ⋆ ArbAt st4 (w + 120#64) _ ⋆ _) mD2)
    have hmAdd : (ArbBinPre st4 res (w + 40#64) (w + 120#64) vt12 vt3s ⋆
        ArbCtxPtrs ctx poolPtr st4 (scrPtr + 160#64) (scrCap - 160) ⋆
        ArbAt st4 (w + 80#64) vt2s ⋆ ArbSlot w ⋆ R) mD2 := by
      unfold ArbBinPre; simp only [hr1, hr3, h13, ↓reduceIte]; framecalc using hmD2t
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st4, scrCap - 160, vt12, vt3s, _, hwf4,
      by framecalc using hmAdd, fun okF stF vres mF _ hwfF hExtF => ?_⟩
    have hExt3F := PoolState.Extends.trans hExt4 hExtF
    constructor
    · intro h1 hadd _ hmF; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := binDisjL hr1 hr3 h13
        (by framecalc using hmF : (ArbBinRest stF res (w + 40#64) (w + 120#64) vt12 vt3s ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 40#64) _ ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 120#64) _ ⋆ _) mF)
      wp_unfold; refine hJfp (1#64, ()) mF (hJf 1#64 mF ⟨stF, vres, hwfF, hExt3F, Or.inr rfl,
        fun _ => ?_, by
          simp only [↓reduceIte]
          have hc := log2Slots_to_region w mF (by framecalc using h); framecalc using hc⟩)
      rw [cLog2_atanh_machin]
      exact hadd _ _ (hsub _ _ (h123In rfl).1 (h123In rfl).2.1 trivial) hvt3sIn trivial
    · intro h0 hmF; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := binDisjL hr1 hr3 h13
        (by framecalc using hmF : (ArbBinRest stF res (w + 40#64) (w + 120#64) vt12 vt3s ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 40#64) _ ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mF)
      have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 120#64) _ ⋆ _) mF)
      wp_unfold; exact hJfp (0#64, ()) mF (hJf 0#64 mF ⟨stF, .indet, hwfF, hExt3F, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
          have hc := log2Slots_to_region w mF (by framecalc using h); framecalc using hc⟩)
  · intro h0 hmD2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := binLeftL h12 (by framecalc using hmD2 :
      (ArbBinRest st4 (w + 40#64) (w + 40#64) (w + 80#64) vt1 vt2s ⋆ _) mD2)
    have h := toArbSlotL (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mD2)
    have h := toArbSlotL (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mD2)
    wp_unfold; exact hJfp (0#64, ()) mD2 (hJf 0#64 mD2 ⟨st4, .indet, hwf4, hExt4, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := log2Slots_to_region w mD2 (by framecalc using h); framecalc using hc⟩)

/-! ## 3. `arb_log_wp` (`42`) -/

private theorem log_rprop_lip {bx : RatBall} {vmlo vrho vrprop : Option Rat}
    (hmidPos : 0 < bx.mid)
    (hspec : (bx.rad = 0 ∧ vrprop = some 0) ∨
      (bx.rad ≠ 0 ∧ magLe vmlo (some bx.mid.abs) ∧ (∀ q, vmlo = some q → 0 ≤ q) ∧
        magLe (magDivOpt (some bx.rad) vmlo) vrho ∧ magLe (magGeomOpt vrho 1) vrprop))
    {qr : Rat} (hqr : vrprop = some qr) :
    ∀ r : CReal, CReal.inBall r bx →
      CReal.ofRat (-qr) ≤ cLog r - cLog (CReal.ofRat bx.mid) ∧
      cLog r - cLog (CReal.ofRat bx.mid) ≤ CReal.ofRat qr := by
  intro r hr
  rcases hspec with ⟨hrad0, h0⟩ | ⟨hradNz, hmlo, hmloNn, hrho, hgeom⟩
  · have hEq : qr = 0 := Option.some.inj (hqr.symm.trans h0)
    have hrEq : r = CReal.ofRat bx.mid := by
      obtain ⟨h1, h2⟩ := hr; rw [hrad0] at h1 h2
      rw [show bx.mid - 0 = bx.mid by grind] at h1; rw [Rat.add_zero] at h2
      exact CReal.le_antisymm h2 h1
    rw [hEq, hrEq, CReal.sub_self, Rat.neg_zero, CReal.ofRat_zero]
    exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
  · subst hqr
    cases vrho with
    | none => simp [magGeomOpt, magLe] at hgeom
    | some qrho =>
      have hrhoLt : qrho < 1 := by
        by_cases h : qrho < 1; · exact h
        · have hq0 : qrho ≠ 0 := by grind
          simp [magGeomOpt, h, hq0, magLe] at hgeom
      cases vmlo with
      | none => simp [magLe] at hmlo
      | some qmlo =>
        by_cases hqmlo0 : qmlo = 0
        · simp [magDivOpt, hqmlo0, magLe] at hrho
        · simp only [magDivOpt, hqmlo0, ↓reduceIte, magGeomOpt, hrhoLt, magLe] at hmlo hrho hgeom
          have hgeom' : qrho / (1 - qrho) ≤ qr := by
            by_cases h0 : qrho = 0
            · simp only [h0, ↓reduceIte] at hgeom; rw [h0]; grind
            · simp only [h0, ↓reduceIte, Rat.pow_one] at hgeom; exact hgeom
          rw [Rat.abs_of_nonneg (Rat.le_of_lt hmidPos)] at hmlo
          have hqmloPos : 0 < qmlo := Rat.lt_of_le_of_ne (hmloNn qmlo rfl) (Ne.symm hqmlo0)
          have hradLe : bx.rad ≤ bx.mid * qrho := by
            have h1 := Rat.mul_le_mul_of_nonneg_left hrho (Rat.le_of_lt hqmloPos)
            rw [Rat.mul_comm qmlo (bx.rad / qmlo), Rat.div_mul_cancel (Rat.ne_of_gt hqmloPos)] at h1
            have hrhoNn : 0 ≤ qrho := by
              have := Rat.mul_nonneg bx.rad_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hqmloPos))
              rw [← Rat.div_def] at this; exact Rat.le_trans this hrho
            exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hmlo hrhoNn)
          have hlip := cLog_lipschitz_rel (x := r) (m := CReal.ofRat bx.mid) (rad := bx.rad)
            (rho := qrho) (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos)
            bx.rad_nonneg hrhoLt
            (by rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hradLe)
            (by obtain ⟨h1, h2⟩ := hr; grind)
          exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hlip.1,
            CReal.le_trans hlip.2 ((CReal.ofRat_le_iff _ _).mpr hgeom')⟩

private theorem logSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ P) m') :
    (region mw 48 ⋆ region w 280 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 3 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc]; framecalc using hm' :
      (arbTrans_magSlots mw 3 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 7 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 7 ⋆ _) m')
  framecalc using h2

private theorem log_atanh_chain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vy : ArbVal} {yR : CReal}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hwf : st.Wf) (hwpLe : wp_.toNat ≤ 2 ^ 28) (hyPos : (0 : CReal) < yR) (hvyIn : vy.contains yR)
    (hm6 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st w vy ⋆ ArbAt st (w + 40#64) (.ball (RatBall.point 1)) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
      MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m6)
    {J : Cont [i64]} {e0 e1 e2 e3 : Expr Val Cont rs}
    (he0 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
      (Arg.var ctx, Arg.var (w + 80#64), Arg.var w, Arg.var (w + 40#64), Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) e1) m' → wp Γ Q X e0 m')
    (he1 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
      (Arg.var ctx, Arg.var (w + 120#64), Arg.var w, Arg.var (w + 40#64), Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) e2) m' → wp Γ Q X e1 m')
    (he2 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
      (Arg.var ctx, Arg.var (w + 160#64), Arg.var (w + 80#64), Arg.var (w + 120#64),
        Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) e3) m' → wp Γ Q X e2 m')
    (he3 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_atanh_small"
      (Arg.var ctx, Arg.var (w + 200#64), Arg.var (w + 160#64), Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J (Arg.imm 0#64, ())) (.jump J (Arg.imm 1#64, ()))) m' →
      wp Γ Q X e3 m')
    (hJ1 : ∀ ok1 mA, (∃ (st1 : PoolState) (vly : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vly.contains (cAtanh ((yR - 1) / (yR + 1)))) ∧
      ((if ok1 = 1#64 then
          ArbAt st1 (w + 200#64) vly ⋆ MagAt (scrPtr + 32#64) vrprop ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA) → J (ok1, ()) mA) :
    wp Γ Q X e0 m6 := by
  refine he0 m6 ?_
  have hw20 : w + 80#64 ≠ w := arbSlot_ne_arbAt_l
    (by framecalc using hm6 : (ArbSlot (w + 80#64) ⋆ ArbAt st w vy ⋆ _) m6)
  have hw21 : w + 80#64 ≠ w + 40#64 := arbSlot_ne_arbAt_l
    (by framecalc using hm6 : (ArbSlot (w + 80#64) ⋆ ArbAt st (w + 40#64) _ ⋆ _) m6)
  have hw01 : w ≠ w + 40#64 := arbAt_ne_arbAt_l
    (by framecalc using hm6 : (ArbAt st w vy ⋆ ArbAt st (w + 40#64) _ ⋆ _) m6)
  have hFailL : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
        ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump J (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJ1 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := logSlots_to_region scrPtr w mF (by framecalc using hmF); framecalc using hc⟩
  have hmSub : (ArbBinPre st (w + 80#64) w (w + 40#64) vy (.ball (RatBall.point 1)) ⋆
      ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
      ArbSlot (w + 240#64) ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆
      MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m6 := by
    unfold ArbBinPre; simp only [hw20, hw21, hw01, ↓reduceIte]; framecalc using hm6
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st, scrCap - 328, vy, .ball (RatBall.point 1), _, hwf,
    by framecalc using hmSub, fun ok1a st1a vnum m7 _ hwf1a hExt1a => ?_⟩
  constructor
  · intro h1 hsub _ hm7; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := binDisjL hw20 hw21 hw01
      (by framecalc using hm7 : (ArbBinRest st1a (w + 80#64) w (w + 40#64) _ _ ⋆ _) m7)
    have hm7r := monoRestL hExt1a (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m7)
    have hw30 : w + 120#64 ≠ w := arbSlot_ne_arbAt_l
      (by framecalc using hm7r : (ArbSlot (w + 120#64) ⋆ ArbAt st1a w vy ⋆ _) m7)
    have hw31 : w + 120#64 ≠ w + 40#64 := arbSlot_ne_arbAt_l
      (by framecalc using hm7r : (ArbSlot (w + 120#64) ⋆ ArbAt st1a (w + 40#64) _ ⋆ _) m7)
    have hmAdd : (ArbBinPre st1a (w + 120#64) w (w + 40#64) vy (.ball (RatBall.point 1)) ⋆
        ArbCtxPtrs ctx poolPtr st1a (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbAt st1a (w + 80#64) vnum ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
        ArbSlot (w + 240#64) ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆
        MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1a res x (.ball bx) ⋆ R) m7 := by
      unfold ArbBinPre; simp only [hw30, hw31, hw01, ↓reduceIte]; framecalc using hm7r
    refine he1 m7 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st1a, scrCap - 328, vy, .ball (RatBall.point 1), _, hwf1a,
      by framecalc using hmAdd, fun ok1b st1b vden m8 _ hwf1b hExt1b => ?_⟩
    have hExt1ab := PoolState.Extends.trans hExt1a hExt1b
    constructor
    · intro h1 hadd _ hm8; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := binDisjL hw30 hw31 hw01
        (by framecalc using hm8 : (ArbBinRest st1b (w + 120#64) w (w + 40#64) _ _ ⋆ _) m8)
      have h := monoArbL hExt1b (by framecalc using h : (ArbAt st1a (w + 80#64) _ ⋆ _) m8)
      have hm8r := monoRestL hExt1b (by framecalc using h : (ArbUnaryRest st1a res x _ ⋆ _) m8)
      have hw42 : w + 160#64 ≠ w + 80#64 := arbSlot_ne_arbAt_l
        (by framecalc using hm8r : (ArbSlot (w + 160#64) ⋆ ArbAt st1b (w + 80#64) vnum ⋆ _) m8)
      have hw43 : w + 160#64 ≠ w + 120#64 := arbSlot_ne_arbAt_l
        (by framecalc using hm8r : (ArbSlot (w + 160#64) ⋆ ArbAt st1b (w + 120#64) vden ⋆ _) m8)
      have hw23 : w + 80#64 ≠ w + 120#64 := arbAt_ne_arbAt_l
        (by framecalc using hm8r : (ArbAt st1b (w + 80#64) _ ⋆ ArbAt st1b (w + 120#64) _ ⋆ _) m8)
      have hmDiv : (ArbBinPre st1b (w + 160#64) (w + 80#64) (w + 120#64) vnum vden ⋆
          ArbCtxPtrs ctx poolPtr st1b (scrPtr + 328#64) (scrCap - 328) ⋆
          ArbAt st1b w vy ⋆ ArbAt st1b (w + 40#64) (.ball (RatBall.point 1)) ⋆
          ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ MagAt (scrPtr + 32#64) vrprop ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆
          ArbUnaryRest st1b res x (.ball bx) ⋆ R) m8 := by
        unfold ArbBinPre; simp only [hw42, hw43, hw23, ↓reduceIte]; framecalc using hm8r
      refine he2 m8 ?_; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 328#64, st1b, scrCap - 328, vnum, vden, _, hwf1b,
        by framecalc using hmDiv, fun ok1c st1c vu m9 _ hwf1c hExt1c => ?_⟩
      have hExt1abc := PoolState.Extends.trans hExt1ab hExt1c
      constructor
      · intro h1 hdiv _ hm9; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := binDisjL hw42 hw43 hw23 (by framecalc using hm9 :
          (ArbBinRest st1c (w + 160#64) (w + 80#64) (w + 120#64) _ _ ⋆ _) m9)
        have hm9r := monoRestL hExt1c (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) m9)
        have hw54 : w + 200#64 ≠ w + 160#64 := arbSlot_ne_arbAt_l
          (by framecalc using hm9r : (ArbSlot (w + 200#64) ⋆ ArbAt st1c (w + 160#64) vu ⋆ _) m9)
        have hmAt := arbUnaryPre_of_disj hw54
          (by framecalc using hm9r : (ArbSlot (w + 200#64) ⋆ ArbAt st1c (w + 160#64) vu ⋆ _) m9)
        refine he3 m9 ?_; refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 328#64, st1c, scrCap - 328, vu, _, hwf1c,
          (fun _ h => by cases h; exact hwpLe), by framecalc using hmAt,
          fun ok1 st1 vly m10 _ hwf1 hExt1 => ?_⟩
        have hExt1all := PoolState.Extends.trans hExt1abc hExt1
        constructor
        · intro h1 hat _ hm10; subst h1; dsimp only; fbranch h0' hne'
          · exact absurd h0' (by decide)
          have h := restDisjL hw54
            (by framecalc using hm10 : (ArbUnaryRest st1 (w + 200#64) (w + 160#64) vu ⋆ _) m10)
          have h := monoRestL hExt1 (by framecalc using h : (ArbUnaryRest st1c res x _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1b w _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1b (w + 40#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 80#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 120#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) m10)
          have hyp1Pos : (0 : CReal) < yR + 1 := by have := CReal.zero_lt_one; grind
          have hnumIn : vnum.contains (yR - 1) := by
            have h' := hsub yR (CReal.ofRat 1) hvyIn (CReal.inBall_point 1) trivial
            rwa [CReal.ofRat_one] at h'
          have hdenIn : vden.contains (yR + 1) := by
            have h' := hadd yR (CReal.ofRat 1) hvyIn (CReal.inBall_point 1) trivial
            rwa [CReal.ofRat_one] at h'
          have huIn : vu.contains ((yR - 1) / (yR + 1)) := hdiv _ _ hnumIn hdenIn (by grind)
          have huDom : -(1 : CReal) < (yR - 1) / (yR + 1) ∧ (yR - 1) / (yR + 1) < 1 := by
            have hinvPos : (0 : CReal) < (yR + 1)⁻¹ := by
              rcases CReal.le_total 0 (yR + 1)⁻¹ with hle | hge
              · refine ⟨hle, fun h0 => ?_⟩
                have := CReal.mul_inv_cancel (show yR + 1 ≠ 0 by grind)
                rw [← h0, CReal.mul_zero] at this; exact CReal.one_ne_zero this.symm
              · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hyp1Pos.1
                rw [CReal.mul_inv_cancel (show yR + 1 ≠ 0 by grind), CReal.mul_zero] at this
                have := CReal.zero_lt_one; grind
            have h1 : (0 : CReal) < (yR - 1) / (yR + 1) + 1 := by
              have heq : (yR - 1) / (yR + 1) + 1 = (yR + yR) * (yR + 1)⁻¹ := by
                have := CReal.mul_inv_cancel (show yR + 1 ≠ 0 by grind)
                rw [CReal.div_eq_mul_inv]; grind
              rw [heq]; exact creal_mul_pos (by grind) hinvPos
            have h2 : (0 : CReal) < 1 - (yR - 1) / (yR + 1) := by
              have heq : 1 - (yR - 1) / (yR + 1) = (1 + 1) * (yR + 1)⁻¹ := by
                have := CReal.mul_inv_cancel (show yR + 1 ≠ 0 by grind)
                rw [CReal.div_eq_mul_inv]; grind
              rw [heq]; exact creal_mul_pos (by have := CReal.zero_lt_one; grind) hinvPos
            grind
          wp_unfold; exact hJ1 1#64 m10 ⟨st1, vly, hwf1, hExt1all, Or.inr rfl,
            fun _ => hat _ huIn huDom, by simp only [↓reduceIte]; framecalc using h⟩
        · intro h0 hm10; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
          have h := restDisjL hw54
            (by framecalc using hm10 : (ArbUnaryRest st1 (w + 200#64) (w + 160#64) vu ⋆ _) m10)
          have h := monoRestL hExt1 (by framecalc using h : (ArbUnaryRest st1c res x _ ⋆ _) m10)
          have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1b w _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1b (w + 40#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 80#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 120#64) _ ⋆ _) m10)
          have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) m10)
          exact hFailL st1 m10 hwf1 hExt1all (by framecalc using h)
      · intro h0 hm9; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := binDisjL hw42 hw43 hw23 (by framecalc using hm9 :
          (ArbBinRest st1c (w + 160#64) (w + 80#64) (w + 120#64) _ _ ⋆ _) m9)
        have h := monoRestL hExt1c (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) m9)
        have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) m9)
        have h := toArbSlotL (by framecalc using h : (ArbAt st1b w _ ⋆ _) m9)
        have h := toArbSlotL (by framecalc using h : (ArbAt st1b (w + 40#64) _ ⋆ _) m9)
        have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 80#64) _ ⋆ _) m9)
        have h := toArbSlotL (by framecalc using h : (ArbAt st1c (w + 120#64) _ ⋆ _) m9)
        exact hFailL st1c m9 hwf1c hExt1abc (by framecalc using h)
    · intro h0 hm8; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := binDisjL hw30 hw31 hw01
        (by framecalc using hm8 : (ArbBinRest st1b (w + 120#64) w (w + 40#64) _ _ ⋆ _) m8)
      have h := monoRestL hExt1b (by framecalc using h : (ArbUnaryRest st1a res x _ ⋆ _) m8)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) m8)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1b w _ ⋆ _) m8)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1b (w + 40#64) _ ⋆ _) m8)
      have h := toArbSlotL (by framecalc using h : (ArbAt st1a (w + 80#64) _ ⋆ _) m8)
      exact hFailL st1b m8 hwf1b hExt1ab (by framecalc using h)
  · intro h0 hm7; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := binDisjL hw20 hw21 hw01
      (by framecalc using hm7 : (ArbBinRest st1a (w + 80#64) w (w + 40#64) _ _ ⋆ _) m7)
    have h := monoRestL hExt1a (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m7)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) m7)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1a w _ ⋆ _) m7)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1a (w + 40#64) _ ⋆ _) m7)
    exact hFailL st1a m7 hwf1a hExt1a (by framecalc using h)

private theorem log_add_klog2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st1 : PoolState} {ctx poolPtr scrPtr w res x prec k uk : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vly2 : ArbVal} {R : Mem 64 → Prop} {mB1 : Mem 64}
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hprec : prec.toNat ≤ 2 ^ 26) (hmidPos : 0 < bx.mid) (hwf1 : st1.Wf)
    (hvly2In : vly2.contains (CReal.ofRat 2 *
      cAtanh ((CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt)) - 1) /
        (CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt)) + 1))))
    (hmB1 : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st1 (w + 200#64) vly2 ⋆ MagAt (scrPtr + 32#64) vrprop ⋆
      MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot (w + 240#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mB1)
    {Js : Cont [i64]} {eL2 eMul eAdd : Expr Val Cont rs}
    (heL2 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_log2"
        (Arg.var ctx, Arg.var (w + 240#64),
          Arg.var (prec + 24#64 + (64#64 - uk.clz) + 16#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Js (Arg.imm 0#64, ())) eMul) m' → wp Γ Q X eL2 m')
    (heMul : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul_si"
        (Arg.var ctx, Arg.var (w + 240#64), Arg.var (w + 240#64), Arg.var k,
          Arg.var (prec + 24#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Js (Arg.imm 0#64, ())) eAdd) m' → wp Γ Q X eMul m')
    (heAdd : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 200#64), Arg.var (w + 200#64), Arg.var (w + 240#64),
          Arg.var (prec + 24#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Js (Arg.imm 0#64, ()))
            (.jump Js (Arg.imm 1#64, ()))) m' → wp Γ Q X eAdd m')
    (hJ2' : ∀ ok2 mB, (∃ (st2 : PoolState) (vlyF : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid))) ∧
      ((if ok2 = 1#64 then
          ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (scrPtr + 32#64) vrprop ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB) → Js (ok2, ()) mB) :
    wp Γ Q X eL2 mB1 := by
  have hlogEq := cLog_mul_pow2_eq
    (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos) k.toInt
  have hclzLe : (64#64 - uk.clz).toNat ≤ 64 := by
    have h1 : uk.clz.toNat ≤ 64 := by rw [BitVec.toNat_clz]; split <;> omega
    rw [BitVec.toNat_sub]; simp only [show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
  have hl2Prec : (prec + 24#64 + (64#64 - uk.clz) + 16#64).toNat ≤ 2 ^ 27 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      show (24#64 : BitVec 64).toNat = 24 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hFailK : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st1.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
        ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Js (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJ2' 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := logSlots_to_region scrPtr w mF (by framecalc using hmF); framecalc using hc⟩
  refine heL2 mB1 ?_; refine wp_call_spec hLog2 ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st1, scrCap - 328, _, hwf1, hl2Prec,
    by framecalc using hmB1, fun ok2a st2a vln2 mB2 _ hwf2a hExt2a => ?_⟩
  constructor
  · intro h1 hl2 hmB2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := monoArbL hExt2a (by framecalc using hmB2 : (ArbAt st1 (w + 200#64) _ ⋆ _) mB2)
    have hmB2r := monoRestL hExt2a (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mB2)
    have hmU6 := arbUnaryPre_of_eq (by framecalc using hmB2r : (ArbAt st2a (w + 240#64) _ ⋆ _) mB2)
    refine heMul mB2 ?_; refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st2a, scrCap - 328, vln2, _, hwf2a,
      by framecalc using hmU6, fun ok2b st2b vkln2 mB3 _ hwf2b hExt2b => ?_⟩
    have hExt1b := PoolState.Extends.trans hExt2a hExt2b
    constructor
    · intro h1 hmulK hmB3; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := restEqL (by framecalc using hmB3 :
        (ArbUnaryRest st2b (w + 240#64) (w + 240#64) vln2 ⋆ _) mB3)
      have h := monoArbL hExt2b (by framecalc using h : (ArbAt st2a (w + 200#64) _ ⋆ _) mB3)
      have hmB3r := monoRestL hExt2b (by framecalc using h : (ArbUnaryRest st2a res x _ ⋆ _) mB3)
      have hw56 : w + 200#64 ≠ w + 240#64 := arbAt_ne_arbAt_l
        (by framecalc using hmB3r : (ArbAt st2b (w + 200#64) _ ⋆ ArbAt st2b (w + 240#64) _ ⋆ _) mB3)
      have hmAdd : (ArbBinPre st2b (w + 200#64) (w + 200#64) (w + 240#64) vly2 vkln2 ⋆
          ArbCtxPtrs ctx poolPtr st2b (scrPtr + 328#64) (scrCap - 328) ⋆
          MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
          ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
          ArbSlot (w + 160#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st2b res x (.ball bx) ⋆ R) mB3 := by
        unfold ArbBinPre; simp only [↓reduceIte, hw56]; framecalc using hmB3r
      refine heAdd mB3 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 328#64, st2b, scrCap - 328, vly2, vkln2, _, hwf2b,
        by framecalc using hmAdd, fun ok2 st2 vlyF mB4 _ hwf2 hExt2 => ?_⟩
      have hExt12 := PoolState.Extends.trans hExt1b hExt2
      constructor
      · intro h1 hadd _ hmB4; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := binLeftL hw56 (by framecalc using hmB4 :
          (ArbBinRest st2 (w + 200#64) (w + 200#64) (w + 240#64) vly2 vkln2 ⋆ _) mB4)
        have h := monoRestL hExt2 (by framecalc using h : (ArbUnaryRest st2b res x _ ⋆ _) mB4)
        have h := toArbSlotL (by framecalc using h : (ArbAt st2 (w + 240#64) _ ⋆ _) mB4)
        have hkln2 : vkln2.contains (CReal.ofRat (k.toInt : Rat) * cLog2) := by
          have h' := hmulK _ hl2; rwa [CReal.mul_comm] at h'
        wp_unfold; refine hJ2' 1#64 mB4 ⟨st2, vlyF, hwf2, hExt12, Or.inr rfl, fun _ => ?_,
          by simp only [↓reduceIte]; framecalc using h⟩
        rw [hlogEq]; exact hadd _ _ hvly2In hkln2 trivial
      · intro h0 hmB4; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := binLeftL hw56 (by framecalc using hmB4 :
          (ArbBinRest st2 (w + 200#64) (w + 200#64) (w + 240#64) vly2 vkln2 ⋆ _) mB4)
        have h := monoRestL hExt2 (by framecalc using h : (ArbUnaryRest st2b res x _ ⋆ _) mB4)
        have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mB4)
        have h := toArbSlotL (by framecalc using h : (ArbAt st2 (w + 240#64) _ ⋆ _) mB4)
        exact hFailK st2 mB4 hwf2 hExt12 (by framecalc using h)
    · intro h0 hmB3; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := restEqL (by framecalc using hmB3 :
        (ArbUnaryRest st2b (w + 240#64) (w + 240#64) vln2 ⋆ _) mB3)
      have h := monoRestL hExt2b (by framecalc using h : (ArbUnaryRest st2a res x _ ⋆ _) mB3)
      have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mB3)
      have h := toArbSlotL (by framecalc using h : (ArbAt st2a (w + 200#64) _ ⋆ _) mB3)
      exact hFailK st2b mB3 hwf2b hExt1b (by framecalc using h)
  · intro h0 hmB2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := monoRestL hExt2a (by framecalc using hmB2 : (ArbUnaryRest st1 res x _ ⋆ _) mB2)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mB2)
    have h := toArbSlotL (by framecalc using h : (ArbAt st1 (w + 200#64) _ ⋆ _) mB2)
    exact hFailK st2a mB2 hwf2a hExt2a (by framecalc using h)

private theorem log_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st2 : PoolState} {ctx poolPtr scrPtr w res x prec ok2 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vlyF : ArbVal} {R : Mem 64 → Prop} {mB : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 48#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h328Le : 48 + 280 ≤ scrCap)
    (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (hok201 : ok2 = 0#64 ∨ ok2 = 1#64)
    (hdom : ∀ r : CReal, CReal.inBall r bx → (0 : CReal) < r)
    (hvlyFIn : ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid)))
    (hlipLog : ∀ qr, vrprop = some qr → ∀ r, CReal.inBall r bx →
      CReal.ofRat (-qr) ≤ cLog r - cLog (CReal.ofRat bx.mid) ∧
      cLog r - cLog (CReal.ofRat bx.mid) ≤ CReal.ofRat qr)
    (hmB : ((if ok2 = 1#64 then
        ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (scrPtr + 32#64) vrprop ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
      else region scrPtr 48 ⋆ region w 280) ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB)
    {eThen : Tup Cont [[i64]] → Expr Val Cont [i64]}
    {kRnd : Tup Cont [[i64]] → Tup Val [] → Expr Val Cont [i64]}
    (heThen : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (w + 200#64 + 24#64), Arg.var (w + 200#64 + 24#64),
          Arg.var (scrPtr + 32#64), ()) (kRnd Js)) m' → wp Γ Q X (eThen Js) m')
    (hkRnd : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
        (Arg.var ctx, Arg.var res, Arg.var (w + 200#64), Arg.var prec, ()) fun r =>
        .jump Js.1 (Arg.var r.1, ())) m' → wp Γ Q X (kRnd Js ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (∀ r : CReal, ArbVal.contains r (.ball bx) → (0 : CReal) < r → vres.contains (cLog r)) →
        (true = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) →
          (0 : CReal) < r) →
        (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Js =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok2) (Arg.imm 0#64))
          fun c => Expr.jnz (Arg.var c.1) (eThen Js) (.jump Js.1 (Arg.var ok2, ())))) mB := by
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st2.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cLog r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 48 ⋆ region w 280 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 48) (sz2 := 280)
        hcap58 hscrPos hscrFit h328Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
            region scrPtr 48 ⋆ region (scrPtr + 48#64) 280 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt12 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => hinc rfl r hr) (fun _ _ r hr => hdom r hr) (by framecalc using hctxF)) ?_
  intro Js hJf; fbranch hokNz hok0; rotate_left
  · change ok2 = 0#64 at hok0; subst hok0
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
    wp_unfold; exact hJf 0#64 mB ⟨st2, .indet, hwf2, PoolState.Extends.refl st2, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmB⟩
  have hok1 : ok2 = 1#64 := hok201.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hmB
  refine heThen (Js, ()) mB ?_
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmB))
    (by framecalc using hmB) fun vsumW mC hadd hnone hind hmC => ?_
  have hresNeS : res ≠ w + 200#64 := arbSlot_ne_arbAt_l
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt st2 (w + 200#64) vsumW ⋆ _) mC)
  have hmU := arbUnaryPre_of_disj hresNeS
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt st2 (w + 200#64) vsumW ⋆ _) mC)
  refine hkRnd (Js, ()) mC ?_; refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st2, scrCap - 328, vsumW, _, hwf2,
    by framecalc using hmU, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  constructor
  · intro h1 hrnd _ hmF; subst h1; dsimp only
    have h := restDisjL hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res (w + 200#64) vsumW ⋆ _) mF)
    have h := monoRestL hExtF (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mF)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mF)
    have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 200#64) _ ⋆ _) mF)
    wp_unfold; refine hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl, fun _ r hr => ?_, by
      simp only [↓reduceIte]
      have hc := logSlots_to_region scrPtr w mF (by framecalc using h); framecalc using hc⟩
    refine hrnd _ ?_
    have h' := arb_widen_ball_rad (hvlyFIn rfl) hadd hnone hind
      (δ := cLog r - cLog (CReal.ofRat bx.mid)) (fun qr hqr => hlipLog qr hqr r hr)
    rwa [arbTrans_creal_add_sub] at h'
  · intro h0 hmF; subst h0; dsimp only
    have h := restDisjL hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res (w + 200#64) vsumW ⋆ _) mF)
    have h := monoRestL hExtF (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mF)
    have h := toMagSlotL (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mF)
    have h := toArbSlotL (by framecalc using h : (ArbAt stF (w + 200#64) _ ⋆ _) mF)
    wp_unfold; exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := logSlots_to_region scrPtr w mF (by framecalc using h); framecalc using hc⟩

theorem arb_log_wp (Γ : Env)
    (hPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hGetMagLo : Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec) (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbLogFullSpec xs m Q X → Func.wp Γ arb_log.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 26 := hprec _ rfl
  dsimp only [Func.wp, arb_log, arb_log_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_call_spec hPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, hrx, by framecalc using hmU, fun rc h01 h1iff hposSound => ?_⟩
  dsimp only; fbranch hnp hp
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => by cases h) (by framecalc using hm1)⟩
  have hrc1 : rc = 1#64 := h01.resolve_left hp
  obtain ⟨bx, rfl, hradLt⟩ := h1iff.mp hrc1
  have hdom : ∀ r : CReal, CReal.inBall r bx → (0 : CReal) < r := hposSound hrc1
  have hmidPos : 0 < bx.mid := by have := bx.rad_nonneg; grind
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 48) (sz2 := 280) (n2 := 7#64) ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · decide
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h328Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 48#64
  have hm2M := arbTrans_region_to_magSlots_sep 3 (by decide)
    (by framecalc using hm2 : (region mw 48 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 7 (by decide)
    (by framecalc using hm2M : (region w 280 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆ _) m2)
  have hm1_16 : BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 := by decide
  have hm2_16 : BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
  have hw1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
  have hw2_40 : BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide
  have hw3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
  have hw4_40 : BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 := by decide
  have hw5_40 : BitVec.signExtend 64 (5 : BitVec 32) * (40 : BitVec 64) = 200#64 := by decide
  have hw6_40 : BitVec.signExtend 64 (6 : BitVec 32) * (40 : BitVec 64) = 240#64 := by decide
  -- Step 1: compute `rprop` (`mw + 2`)
  refine wp_join0 (fun m3 => ∃ vrprop : Option Rat,
      (∀ qr, vrprop = some qr → ∀ r, CReal.inBall r bx →
        CReal.ofRat (-qr) ≤ cLog r - cLog (CReal.ofRat bx.mid) ∧
        cLog r - cLog (CReal.ofRat bx.mid) ≤ CReal.ofRat qr) ∧
      (MagAt (mw + 32#64) vrprop ⋆ MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆
        ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
        ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbUnaryPre st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
  · intro _ hJrp
    obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, ⟨Rm2, hm2Rm⟩⟩, _⟩ :=
      arbUnaryPre_extract (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
    wp_unfold; refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨some bx.rad, Rm2, hm2Rm, ?_⟩; dsimp only; fbranch hrz1 hrz0
    · have hrad0 : bx.rad = 0 := by
        by_cases h : bx.rad = 0; · exact h
        · simp only [Option.some.injEq, h, ↓reduceIte] at hrz1; exact absurd rfl hrz1
      wp_unfold; rw [hm2_16]; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
      refine ⟨_, by framecalc using hm2A, fun m3 hm3 => by
        dsimp only; wp_unfold; exact hJrp m3 ⟨some 0,
          fun _ h => log_rprop_lip (vmlo := none) (vrho := none) hmidPos (Or.inl ⟨hrad0, rfl⟩) h,
          by framecalc using hm3⟩⟩
    · have hradNz : bx.rad ≠ 0 := fun h => by
        simp only [h, ↓reduceIte] at hrz0; exact absurd hrz0 (by decide)
      wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
      refine wp_call_spec hGetMagLo ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .finite bx.mid, _, hwf, hrfx2, by framecalc using hm2U,
        fun vmlo m3a hmlo hm3a => ?_⟩
      dsimp only
      have hmloNn := magWord_val_nonneg_opt (by framecalc using hm3a : (MagAt mw vmlo ⋆ _) m3a)
      obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx3a⟩, _⟩ :=
        arbUnaryPre_extract (by framecalc using hm3a : (ArbUnaryPre st res x _ ⋆ _) m3a)
      wp_unfold; rw [hm1_16]
      refine wp_mag_div_reads hMagDiv hrmx3a (MagReads.of_magAt (by framecalc using hm3a))
        (by framecalc using hm3a) fun vrho m3b hrho hm3b => ?_
      obtain ⟨rm, re, hwfr, hvalr, hldr0, hldr1⟩ := MagReads.load_pair
        (MagReads.of_magAt (by framecalc using hm3b : (MagAt (mw + 16#64) vrho ⋆ _) m3b))
      wp_unfold; rw [hm2_16, hm1_16]; refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
      refine ⟨rm, re, _, hldr0, hldr1, hwfr, by framecalc using hm3b,
        fun vrprop m3 hgeom hm3 => ?_⟩
      dsimp only; rw [hvalr] at hgeom
      have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
          BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m3)
      have h := toMagSlotL (by framecalc using hm3C : (MagAt mw _ ⋆ _) m3)
      have h := toMagSlotL (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) m3)
      wp_unfold; exact hJrp m3 ⟨vrprop,
        fun qr hqr => log_rprop_lip hmidPos (Or.inr ⟨hradNz, hmlo, hmloNn, hrho, hgeom⟩) hqr,
        by framecalc using h⟩
  intro _ m3 ⟨vrprop, hlipLog, hm3⟩; dsimp only [Blocks.get_here]
  -- Step 2: compute exponent reduction `k`
  obtain ⟨_, _, _, hm3U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm3 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆ _) m3)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, ⟨xm, xe, _, hwfX, hldx0, hldx1, _⟩, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm3U : (ArbUnaryPre st res x _ ⋆ _) m3)
  obtain ⟨_, zx, hdx, _, helo, hehi, hqx⟩ := hwfX
  have hzxNe : zx ≠ 0 := fun h0 => by rw [h0, dyadicVal_zero_mant] at hqx; grind
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm3U), xm, hldx0, ?_⟩
  refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, by framecalc using hm3U, ?_⟩; dsimp only
  let bl : BitVec 64 := BitVec.ofNat 64 (natBitLen zx.natAbs)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hdx
  have hblLt : natBitLen zx.natAbs < 64 * biMaxLimbs := by
    have h1 := natBitLen_le_64_mul_biLimbs zx; unfold biMaxLimbs at hnaMax ⊢; omega
  have hblN : bl.toNat = natBitLen zx.natAbs := by
    dsimp only [bl]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hblLt; omega)]
  have hblI : bl.toInt = (bl.toNat : Int) :=
    bv64_toInt_eq_toNat_of_lt (by rw [hblN]; unfold biMaxLimbs at hblLt; omega)
  wp_unfold; refine ⟨xe, hldx1, poolPtr, loadVal_cell64 (by framecalc using hm3U), xm, hldx0, ?_⟩
  refine wp_call_spec hTop64 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, by framecalc using hm3U, fun top _ _ _ => ?_⟩; dsimp only
  have h1sext : (BitVec.signExtend 64 (1 : BitVec 32)) = 1#64 := by decide
  have h1I : (1#64 : BitVec 64).toInt = 1 := by decide
  have hk0Bnd : -arfExpBound - 2 ≤ (xe + bl - 1#64).toInt ∧
      (xe + bl - 1#64).toInt ≤ arfExpBound + 64 * biMaxLimbs := by
    have h1 : (xe + bl).toInt = xe.toInt + bl.toInt :=
      bv64_toInt_add_small (by rw [hblI, hblN]; unfold arfExpBound biMaxLimbs at *; omega)
        (by rw [hblI, hblN]; unfold arfExpBound biMaxLimbs at *; omega)
    have h2 : (xe + bl - 1#64).toInt = (xe + bl).toInt - 1 := by
      rw [bv64_toInt_sub_small
        (by rw [h1, hblI, hblN, h1I]; unfold arfExpBound biMaxLimbs at *; omega)
        (by rw [h1, hblI, hblN, h1I]; unfold arfExpBound biMaxLimbs at *; omega), h1I]
    rw [h2, h1, hblI, hblN]; unfold arfExpBound biMaxLimbs at *; omega
  dsimp only [bl] at hk0Bnd
  fjoin_vars (inv := fun k m4 => m3 = m4 ∧ -(2 ^ 60 : Int) ≤ k.toInt ∧ k.toInt ≤ 2 ^ 60)
  rotate_left
  · fbranch htopGt htopLe
    · wp_unfold; rw [h1sext]
      have hk1 : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64 + 1#64).toInt =
          (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt + 1 := by
        rw [bv64_toInt_add_small (by rw [h1I]; unfold arfExpBound biMaxLimbs at *; omega)
          (by rw [h1I]; unfold arfExpBound biMaxLimbs at *; omega), h1I]
      exact hJ _ m3 ⟨rfl, by rw [hk1]; unfold arfExpBound biMaxLimbs at *; omega,
        by rw [hk1]; unfold arfExpBound biMaxLimbs at *; omega⟩
    · wp_unfold; rw [h1sext]
      exact hJ _ m3 ⟨rfl, by unfold arfExpBound biMaxLimbs at *; omega,
        by unfold arfExpBound biMaxLimbs at *; omega⟩
  rintro ⟨rfl, hkLo, hkHi⟩
  have hnegK : (BitVec.signExtend 64 (0 : BitVec 32) - k).toInt = -k.toInt := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
      bv64_toInt_sub_small (by rw [bv64_zero_toInt]; omega) (by rw [bv64_zero_toInt]; omega),
      bv64_zero_toInt]; omega
  -- Step 3: `y = x->mid * 2^(-k)`, `ly = 2 * atanh((y-1)/(y+1)) + k * ln2`
  have hwpLe28 : (prec + 24#64).toNat ≤ 2 ^ 28 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  wp_unfold; refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf
    (by framecalc using hm3) fun m4 hm4 => ?_
  have hmU4 := arbUnaryPre_of_eq (by framecalc using hm4 : (ArbAt st w _ ⋆ _) m4)
  wp_unfold; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball (RatBall.point bx.mid), _, hwf, hmU4, fun vy m5 hvySc _ _ hm5 => ?_⟩
  dsimp only; have hm5u := restEqL (by framecalc using hm5 : (ArbUnaryRest st w w _ ⋆ _) m5)
  let yR : CReal := CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt))
  have hyPos : (0 : CReal) < yR := by
    have hdp : (0 : Rat) < dyadicVal 1 (-k.toInt) := (dyadicVal_gt_zero_iff 1 _).mpr (by omega)
    exact creal_mul_pos (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos)
      (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hdp)
  have hvyIn : vy.contains yR := by
    have h := hvySc (CReal.ofRat bx.mid) (CReal.inBall_point bx.mid); rwa [hnegK] at h
  wp_unfold; rw [hw1_40]; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm5u, fun m6 hm6 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 mA => ∃ (st1 : PoolState) (vly : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vly.contains (cAtanh ((yR - 1) / (yR + 1)))) ∧
      ((if ok1 = 1#64 then
          ArbAt st1 (w + 200#64) vly ⋆ MagAt (mw + 32#64) vrprop ⋆
          MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
        else region mw 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA) ?_ ?_; rotate_left
  · intro _ hJ1
    exact log_atanh_chain_wp (w := w) (wp_ := prec + 24#64) hSub hAdd hDiv hAtanhSmall
      hwf hwpLe28 hyPos hvyIn (by framecalc using hm6)
      (fun _ h => by wp_unfold; rw [hw2_40, hw1_40]; exact h)
      (fun _ h => by wp_unfold; rw [hw3_40, hw1_40]; exact h)
      (fun _ h => by wp_unfold; rw [hw4_40, hw2_40, hw3_40]; exact h)
      (fun _ h => by wp_unfold; rw [hw5_40, hw4_40]; exact h) hJ1
  -- Step 4: `ly *= 2; if (k != 0) ly += k * ln2`
  intro _ ok1 mA ⟨st1, vly, hwf1, hExt1, hok101, hvlyIn, hmA⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun ok2 mB => ∃ (st2 : PoolState) (vlyF : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid))) ∧
      ((if ok2 = 1#64 then
          ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (mw + 32#64) vrprop ⋆
          MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
        else region mw 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB) ?_ ?_; rotate_left
  · intro J2 hJ2; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
      wp_unfold; exact hJ2 0#64 mA ⟨st1, .indet, hwf1, PoolState.Extends.refl st1, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    have hmU5 := arbUnaryPre_of_eq (by framecalc using hmA : (ArbAt st1 (w + 200#64) vly ⋆ _) mA)
    wp_unfold; rw [hw5_40]; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vly, _, hwf1, hmU5, fun vly2 mB1 hsc _ _ hmB1 => ?_⟩
    dsimp only; have hmB1u := restEqL (by framecalc using hmB1 :
      (ArbUnaryRest st1 (w + 200#64) (w + 200#64) vly ⋆ _) mB1)
    have hvly2In : vly2.contains (CReal.ofRat 2 * cAtanh ((yR - 1) / (yR + 1))) := by
      have h := hsc _ (hvlyIn rfl)
      have hd : dyadicVal 1 (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 2 := by
        rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 by decide]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm] at h; exact h
    have hlogEq := cLog_mul_pow2_eq
      (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos) k.toInt
    refine wp_join_group (fun xs ml => J2 xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun J2' hJ2p => ?_
    wp_unfold; fbranch hkNz hk0; rotate_left
    · have hkI0 : k.toInt = 0 := by rw [hk0]; decide
      refine hJ2p (1#64, ()) mB1 (hJ2 1#64 mB1 ⟨st1, vly2, hwf1,
        PoolState.Extends.refl st1, Or.inr rfl, fun _ => ?_,
        by simp only [↓reduceIte]; framecalc using hmB1u⟩)
      rw [hlogEq, hkI0, Rat.intCast_zero, CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]
      dsimp only [yR] at hvly2In; rw [hkI0, Int.neg_zero] at hvly2In; exact hvly2In
    fjoin_vars (inv := fun uk mB2 => mB1 = mB2); rotate_left
    · fbranch hkN hkNn
      · wp_unfold; exact hJ (0#64 - k) mB1 rfl
      · wp_unfold; exact hJ k mB1 rfl
    rintro rfl; wp_unfold
    refine wp_join_group (fun xs ml => J2' xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun _ hJ2pp => ?_
    exact log_add_klog2_wp (w := w) (uk := uk) hLog2 hMulSi hAdd hprec hmidPos hwf1 hvly2In
      (by framecalc using hmB1u)
      (fun _ h => by wp_unfold; rw [hw6_40]; exact h)
      (fun _ h => by wp_unfold; rw [hw6_40]; exact h)
      (fun _ h => by wp_unfold; rw [hw5_40, hw6_40]; exact h)
      (fun ok2 mB hInv => hJ2pp (ok2, ()) mB (hJ2p (ok2, ()) mB (hJ2 ok2 mB hInv)))
  -- Step 5: widen `ly` by `rprop`, round into `res`, restore scratch!
  intro _ ok2 mB ⟨st2, vlyF, hwf2, hExt2, hok201, hvlyFIn, hmB⟩; dsimp only [Blocks.get_here]
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  exact log_exit_wp (w := w) hMagAdd hSetRnd rfl hcap58 hscrPos hscrFit h328Le hwf2 hExt12
    hok201 hdom hvlyFIn hlipLog hmB
    (fun _ _ h => by wp_unfold; rw [hw5_40, hm2_16]; exact h)
    (fun _ _ h => by wp_unfold; rw [hw5_40]; exact h) hQ

end

end LeanQbe.T.Examples.Flint.Proofs
