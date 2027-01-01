/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceNewtonWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 3 SSI Marcher Helpers & Fns `15`–`16` WP Proofs (100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceMarchHelpersWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `15`–`17`:
15. `vkst_dot3_pos_wp` (`brep_vkst_dot3_pos`)
16. `vkst_predict_step_wp` (`brep_vkst_predict_step`)
17. `vkst_march_ssi_segment_wp` (`brep_vkst_march_ssi_segment`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `VkstRatPt3` Array/Slot & Shift Helpers -/

public theorem vkst_ratPt3Slots_append (base : BitVec 64) (a b : Nat) :
    VkstRatPt3Slots base (a + b) =
      (VkstRatPt3Slots base a ⋆ VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkstRatPt3Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkstRatPt3Slots]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * k) =
        base + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_ratPt3ArrayAt_append_one (base : BitVec 64) (l : List VkstRatPt3Model)
    (pt : VkstRatPt3Model) :
    VkstRatPt3ArrayAt base (l ++ [pt]) =
      (VkstRatPt3ArrayAt base l ⋆
       VkstRatPt3At (base + BitVec.ofNat 64 (32 * l.length)) pt) := by
  induction l generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkstRatPt3ArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, VkstRatPt3ArrayAt]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * tl.length) =
        base + BitVec.ofNat 64 (32 * (tl.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_ratPt3ArrayAt_ro_i {base : BitVec 64} {l : List VkstRatPt3Model} {i : Nat}
    (hi : i < l.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstRatPt3ArrayAt base l ⋆ R) m) :
    VkstRatPt3RoAt (base + BitVec.ofNat 64 (32 * i)) (l[i]'hi) m := by
  induction l generalizing base i R m with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [VkstRatPt3ArrayAt] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact vkst_ratPt3RoAt_of_at (fperm% hm : (VkstRatPt3At base hd ⋆ _) m)
    | succ j =>
      have hj : j < tl.length := by simp at hi; omega
      have hA : base + 32#64 + BitVec.ofNat 64 (32 * j) = base + BitVec.ofNat 64 (32 * (j + 1)) :=
        by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (VkstRatPt3ArrayAt (base + 32#64) tl ⋆ _) m)

private theorem vkst_shiftDown_fuel_eq (fuel ax ay az mx : Nat) (hmx : mx < 2 ^ fuel) :
    vkstShiftDownLoop fuel ax ay az mx =
      if mx ≤ vkstPredShiftLim then (ax, ay, az)
      else vkstShiftDownLoop (fuel + 1) ax ay az mx := by
  induction fuel generalizing ax ay az mx with
  | zero =>
    have h0 : mx = 0 := by omega
    subst h0; simp [vkstShiftDownLoop, vkstPredShiftLim]
  | succ f ih =>
    simp only [vkstShiftDownLoop]
    by_cases hle : mx ≤ vkstPredShiftLim
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hHalf : mx / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hmx; omega
      have hRec := ih (ax / 2) (ay / 2) (az / 2) (mx / 2) hHalf
      by_cases hle2 : mx / 2 ≤ vkstPredShiftLim
      · rw [hRec, ite_eq_left hle2]; unfold vkstShiftDownLoop; rw [ite_eq_left hle2]
      · rw [ite_eq_right hle2] at hRec; exact hRec

#assert_std3 vkst_ratPt3Slots_append
#assert_std3 vkst_ratPt3ArrayAt_append_one
#assert_std3 vkst_ratPt3ArrayAt_ro_i

/-! ## 2. Function `15`: `brep_vkst_dot3_pos` WP Proof -/

/-- 15. `brep_vkst_dot3_pos`: exact 128-bit positive forward tangent orientation check. -/
public theorem vkst_dot3_pos_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec) :
    ∀ xs m Q X, vkstDot3PosSpec xs m Q X → Func.wp Γ brep_vkst_dot3_pos.body xs m Q X := by
  dsimp [brep_vkst_dot3_pos, vkstDot3PosSpec]
  rintro ⟨pTan, dirSgn, dx, dy, dz, ⟨⟩⟩ m Q X
    ⟨tx, ty, tz, ⟨htx64, hty64, htz64, ltx, lty, ltz⟩, hDir, htx1, htx2, hty1, hty2,
      htz1, htz2, hdx1, hdx2, hdy1, hdy2, hdz1, hdz2, hQ⟩
  let otx := if dirSgn.toInt < 0 then -tx else tx
  let oty := if dirSgn.toInt < 0 then -ty else ty
  let otz := if dirSgn.toInt < 0 then -tz else tz
  have hotx64 : vkstInI64 otx := by dsimp only [otx]; split <;> constructor <;> omega
  have hoty64 : vkstInI64 oty := by dsimp only [oty]; split <;> constructor <;> omega
  have hotz64 : vkstInI64 otz := by dsimp only [otz]; split <;> constructor <;> omega
  have hP1B := vkst_int_mul_bound (a := otx) (b := dx.toInt) (A := 2 ^ 60) (B := 2 ^ 30)
    (by dsimp only [otx]; split <;> omega) ⟨hdx1, hdx2⟩
  have hP2B := vkst_int_mul_bound (a := oty) (b := dy.toInt) (A := 2 ^ 60) (B := 2 ^ 30)
    (by dsimp only [oty]; split <;> omega) ⟨hdy1, hdy2⟩
  have hP3B := vkst_int_mul_bound (a := otz) (b := dz.toInt) (A := 2 ^ 60) (B := 2 ^ 30)
    (by dsimp only [otz]; split <;> omega) ⟨hdz1, hdz2⟩
  have hMulSplit : ∀ (a : Int) (b : BitVec 64), vkstInI64 a →
      (BitVec.ofInt 64 (vkstMul128Hi a b.toInt)).toInt * (2 ^ 64 : Int) +
        ((BitVec.ofInt 64 a * b).toNat : Int) = a * b.toInt := by
    intro a b ha
    have hHi := (vkst_mul128_hi_exact (BitVec.ofInt 64 a) b).2
    rw [vkst_bv64_ofInt_toInt ha] at hHi
    have hProd : BitVec.ofInt 64 a * b = BitVec.ofInt 64 (a * b.toInt) := by
      conv => lhs; rw [← BitVec.ofInt_toInt (x := b)]
      exact vkst_bv64_ofInt_mul a b.toInt
    rw [vkst_bv64_ofInt_toInt hHi, hProd, BitVec.toNat_ofInt,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    unfold vkstMul128Hi
    have hdm := Int.mul_ediv_add_emod (a * b.toInt) (2 ^ 64 : Int)
    rw [Int.mul_comm] at hdm; exact hdm
  have hHold : VkstHold (Q (BitVec.ofNat 64
      (if vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt dz.toInt then 1 else 0), ()) m) :=
    ⟨hQ⟩
  clear hQ
  unfold Func.wp brep_vkst_dot3_pos_body
  sym =>
    fsteps_nogrp; ftactic => apply vkst_wp_load64 ltx
    fsteps_nogrp; ftactic => apply vkst_wp_load64 lty
    fsteps_nogrp; ftactic => apply vkst_wp_load64 ltz
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (tx1, ty1, tz1, ()) ml => m = ml ∧
          tx1 = BitVec.ofInt 64 otx ∧ ty1 = BitVec.ofInt 64 oty ∧ tz1 = BitVec.ofInt 64 otz)
      · rintro _Jd ⟨tx1, ty1, tz1, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hMulHi
            dsimp only [vals, Arg.val, vkstMul128HiSpec]
            rw [vkst_bv64_ofInt_toInt hotx64]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hMulHi
                dsimp only [vals, Arg.val, vkstMul128HiSpec]
                rw [vkst_bv64_ofInt_toInt hoty64]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let lo1 := BitVec.ofInt 64 otx * dx
                    let hi1 := BitVec.ofInt 64 (vkstMul128Hi otx dx.toInt)
                    let lo2 := BitVec.ofInt 64 oty * dy
                    let hi2 := BitVec.ofInt 64 (vkstMul128Hi oty dy.toInt)
                    let s1 := lo1 + lo2
                    apply wp_join_group (ts := [i64])
                      (P := fun (c1, ()) ml1 => m = ml1 ∧
                        c1 = BitVec.ofInt 64 (if s1.toNat < lo2.toNat then 1 else 0))
                    · rintro _Jc1 ⟨c1, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                      have hM1 : hi1.toInt * (2 ^ 64 : Int) + (lo1.toNat : Int) = otx * dx.toInt :=
                        hMulSplit otx dx hotx64
                      have hM2 : hi2.toInt * (2 ^ 64 : Int) + (lo2.toNat : Int) = oty * dy.toInt :=
                        hMulSplit oty dy hoty64
                      have hHi1B : -(2 ^ 28 : Int) ≤ hi1.toInt ∧ hi1.toInt ≤ (2 ^ 28 : Int) := by
                        have := lo1.isLt; omega
                      have hHi2B : -(2 ^ 28 : Int) ≤ hi2.toInt ∧ hi2.toInt ≤ (2 ^ 28 : Int) := by
                        have := lo2.isLt; omega
                      have hSum12 : (hi1 + hi2 +
                        BitVec.ofInt 64 (if s1.toNat < lo2.toNat then 1 else 0)).toInt *
                          (2 ^ 64 : Int) + (s1.toNat : Int) = otx * dx.toInt + oty * dy.toInt := by
                        have hCarry : (if s1.toNat < lo2.toNat then (1 : Int) else 0) =
                            ((lo1.toNat + lo2.toNat) / 2 ^ 64 : Nat) := by
                          have hS1 : s1.toNat = (lo1.toNat + lo2.toNat) % 2 ^ 64 :=
                            BitVec.toNat_add _ _
                          have hlt1 := lo1.isLt; have hlt2 := lo2.isLt
                          rw [hS1]
                          by_cases hw : lo1.toNat + lo2.toNat < 2 ^ 64
                          · rw [Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw]; simp
                          · have hMod : (lo1.toNat + lo2.toNat) % 2 ^ 64 = lo1.toNat + lo2.toNat -
                              2 ^ 64 := by
                              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                            have hDiv : (lo1.toNat + lo2.toNat) / 2 ^ 64 = 1 := by
                              have := Nat.div_add_mod (lo1.toNat + lo2.toNat) (2 ^ 64); omega
                            rw [hMod, hDiv]; simp; omega
                        have hHiSum : (hi1 + hi2 +
                          BitVec.ofInt 64 (if s1.toNat < lo2.toNat then 1 else 0)).toInt =
                            hi1.toInt + hi2.toInt + (if s1.toNat < lo2.toNat then 1 else 0) := by
                          have hEq : hi1 + hi2 +
                            BitVec.ofInt 64 (if s1.toNat < lo2.toNat then 1 else 0) =
                              BitVec.ofInt 64 (hi1.toInt + hi2.toInt +
                                (if s1.toNat < lo2.toNat then 1 else 0)) := by
                            conv =>
                              lhs
                              rw [← BitVec.ofInt_toInt (x := hi1), ← BitVec.ofInt_toInt (x := hi2)]
                            simp only [vkst_bv64_ofInt_add]
                          rw [hEq, vkst_bv64_ofInt_toInt (by split <;> constructor <;> omega)]
                        rw [hHiSum, hCarry]
                        have hdm := Nat.div_add_mod (lo1.toNat + lo2.toNat) (2 ^ 64)
                        have hS1 : s1.toNat = (lo1.toNat + lo2.toNat) % 2 ^ 64 :=
                          BitVec.toNat_add _ _
                        have h1 : (2 ^ 64 : Int) * ((lo1.toNat + lo2.toNat) / 2 ^ 64 : Nat) +
                            ((lo1.toNat + lo2.toNat) % 2 ^ 64 : Nat) =
                            (lo1.toNat : Int) + (lo2.toNat : Int) := by exact_mod_cast hdm
                        rw [hS1]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMulHi
                          dsimp only [vals, Arg.val, vkstMul128HiSpec]
                          rw [vkst_bv64_ofInt_toInt hotz64]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let hi12 := hi1 + hi2 +
                                BitVec.ofInt 64 (if s1.toNat < lo2.toNat then 1 else 0)
                              let lo3 := BitVec.ofInt 64 otz * dz
                              let hi3 := BitVec.ofInt 64 (vkstMul128Hi otz dz.toInt)
                              let s2 := s1 + lo3
                              apply wp_join_group (ts := [i64])
                                (P := fun (c2, ()) ml2 => m = ml2 ∧
                                  c2 = BitVec.ofInt 64 (if s2.toNat < lo3.toNat then 1 else 0))
                              · rintro _Jc2 ⟨c2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                let hiFin := hi12 + hi3 +
                                  BitVec.ofInt 64 (if s2.toNat < lo3.toNat then 1 else 0)
                                have hM3 : hi3.toInt * (2 ^ 64 : Int) + (lo3.toNat : Int) =
                                  otz * dz.toInt :=
                                  hMulSplit otz dz hotz64
                                change hi12.toInt * (2 ^ 64 : Int) + (s1.toNat : Int) =
                                  otx * dx.toInt + oty * dy.toInt at hSum12
                                have hHi12B : -(2 ^ 29 : Int) ≤ hi12.toInt ∧
                                  hi12.toInt ≤ (2 ^ 29 : Int) := by
                                  have := s1.isLt; omega
                                have hHi3B : -(2 ^ 28 : Int) ≤ hi3.toInt ∧
                                  hi3.toInt ≤ (2 ^ 28 : Int) := by
                                  have := lo3.isLt; omega
                                have hSum123 : hiFin.toInt * (2 ^ 64 : Int) + (s2.toNat : Int) =
                                    otx * dx.toInt + oty * dy.toInt + otz * dz.toInt := by
                                  have hCarry : (if s2.toNat < lo3.toNat then (1 : Int) else 0) =
                                      ((s1.toNat + lo3.toNat) / 2 ^ 64 : Nat) := by
                                    have hS2 : s2.toNat = (s1.toNat + lo3.toNat) % 2 ^ 64 :=
                                      BitVec.toNat_add _ _
                                    have hlt1 := s1.isLt; have hlt2 := lo3.isLt
                                    rw [hS2]
                                    by_cases hw : s1.toNat + lo3.toNat < 2 ^ 64
                                    · rw [Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw]; simp
                                    · have hMod : (s1.toNat + lo3.toNat) % 2 ^ 64 = s1.toNat +
                                        lo3.toNat - 2 ^ 64 := by
                                        rw [Nat.mod_eq_sub_mod (by omega),
                                          Nat.mod_eq_of_lt (by omega)]
                                      have hDiv : (s1.toNat + lo3.toNat) / 2 ^ 64 = 1 := by
                                        have := Nat.div_add_mod (s1.toNat + lo3.toNat) (2 ^ 64)
                                        omega
                                      rw [hMod, hDiv]; simp; omega
                                  have hHiSum : hiFin.toInt =
                                      hi12.toInt + hi3.toInt +
                                        (if s2.toNat < lo3.toNat then 1 else 0) := by
                                    have hEq : hiFin =
                                        BitVec.ofInt 64 (hi12.toInt + hi3.toInt +
                                          (if s2.toNat < lo3.toNat then 1 else 0)) := by
                                      dsimp only [hiFin]
                                      conv =>
                                        lhs
                                        rw [← BitVec.ofInt_toInt (x := hi12),
                                          ← BitVec.ofInt_toInt (x := hi3)]
                                      simp only [vkst_bv64_ofInt_add]
                                    rw [hEq, vkst_bv64_ofInt_toInt (by split <;> constructor <;>
                                      omega)]
                                  rw [hHiSum, hCarry]
                                  have hdm := Nat.div_add_mod (s1.toNat + lo3.toNat) (2 ^ 64)
                                  have hS2 : s2.toNat = (s1.toNat + lo3.toNat) % 2 ^ 64 :=
                                    BitVec.toNat_add _ _
                                  have h1 : (2 ^ 64 : Int) * ((s1.toNat +
                                    lo3.toNat) / 2 ^ 64 : Nat) +
                                      ((s1.toNat + lo3.toNat) % 2 ^ 64 : Nat) =
                                      (s1.toNat : Int) + (lo3.toNat : Int) := by exact_mod_cast hdm
                                  rw [hS2]; omega
                                have hS2Nn : 0 ≤ (s2.toNat : Int) := Int.natCast_nonneg _
                                have hS2Lt : (s2.toNat : Int) < 2 ^ 64 := Int.ofNat_lt.mpr s2.isLt
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hPos : 0 < hiFin.toInt := by
                                        have :=
                                          (BitVec.slt_iff_toInt_lt (x := 0#64) (y := hiFin)).mp hc
                                        simpa using this
                                      have hDotPos : 0 < otx * dx.toInt + oty * dy.toInt +
                                        otz * dz.toInt := by omega
                                      have hT : vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt
                                        dz.toInt = true := by
                                        unfold vkstDot3PosB
                                        exact decide_eq_true (by
                                          dsimp only [otx, oty, otz] at hDotPos; exact hDotPos)
                                      rw [hT] at hHold; exact hHold.val
                                  · ftactic =>
                                      rename_i _ hHi0
                                      have hHiE : hiFin.toInt = 0 := by
                                        change hiFin = 0#64 at hHi0; rw [hHi0]; rfl
                                      have hLoPos : 0 < s2.toNat :=
                                        Classical.byContradiction fun h0 =>
                                          hc (BitVec.eq_of_toNat_eq (by
                                            change s2.toNat = (0 : BitVec 64).toNat; simp; omega))
                                      have hDotPos : 0 < otx * dx.toInt + oty * dy.toInt +
                                        otz * dz.toInt := by
                                        have hLoI : (0 : Int) < (s2.toNat : Int) :=
                                          Int.ofNat_lt.mpr hLoPos
                                        rw [hHiE] at hSum123
                                        simp only [Int.zero_mul, Int.zero_add] at hSum123
                                        rw [← hSum123]; exact hLoI
                                      have hT : vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt
                                        dz.toInt = true := by
                                        unfold vkstDot3PosB
                                        exact decide_eq_true (by
                                          dsimp only [otx, oty, otz] at hDotPos; exact hDotPos)
                                      rw [hT] at hHold; exact hHold.val
                                  · ftactic =>
                                      rename_i _ hHi0
                                      have hHiE : hiFin.toInt = 0 := by
                                        change hiFin = 0#64 at hHi0; rw [hHi0]; rfl
                                      have hLo0 : s2.toNat = 0 := by
                                        change s2 = 0#64 at hc; rw [hc]; rfl
                                      have hDot0 : otx * dx.toInt + oty * dy.toInt +
                                        otz * dz.toInt = 0 := by
                                        rw [hHiE, hLo0] at hSum123
                                        simp only [Int.zero_mul, Int.zero_add,
                                        Int.ofNat_zero] at hSum123; omega
                                      have hF : vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt
                                        dz.toInt = false := by
                                        unfold vkstDot3PosB; dsimp only [otx, oty, otz] at hDot0
                                        exact decide_eq_false (by omega)
                                      rw [hF] at hHold; exact hHold.val
                                  · ftactic =>
                                      rename_i hNgt
                                      have hLe : hiFin.toInt ≤ 0 := by
                                        have :=
                                          mt (BitVec.slt_iff_toInt_lt (x := 0#64) (y := hiFin)).mpr
                                          (by
                                            rw [← show (0 : BitVec 64) = 0#64 from rfl]
                                            rw [hNgt]; decide)
                                        simpa using this
                                      have hNe : hiFin.toInt ≠ 0 := fun h0 =>
                                        hc (by change hiFin =
                                          0#64; rw [← BitVec.ofInt_toInt (x := hiFin), h0]; rfl)
                                      have hDotNeg : otx * dx.toInt + oty * dy.toInt +
                                        otz * dz.toInt < 0 := by omega
                                      have hF : vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt
                                        dz.toInt = false := by
                                        unfold vkstDot3PosB; dsimp only [otx, oty, otz] at hDotNeg
                                        exact decide_eq_false (by omega)
                                      rw [hF] at hHold; exact hHold.val
                              · intro _Jc2 _hJc2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨rfl, by
                                        rw [ite_eq_left (by simpa [s2, s1, lo1, lo2, lo3] using hc)]
                                        rfl⟩
                                  · ftactic =>
                                      exact ⟨rfl, by
                                        rw [ite_eq_right
                                          (by simpa [s2, s1, lo1, lo2, lo3] using hc)]
                                        rfl⟩
                    · intro _Jc1 _hJc1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact ⟨rfl, by
                              rw [ite_eq_left (by simpa [s1, lo1, lo2] using hc)]; rfl⟩
                        · ftactic =>
                            exact ⟨rfl, by
                              rw [ite_eq_right (by simpa [s1, lo1, lo2] using hc)]; rfl⟩
      · intro _Jd _hJd
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : dirSgn.toInt < 0 := by
                have := (BitVec.slt_iff_toInt_lt (x := dirSgn) (y := 0#64)).mp hc; simpa using this
              exact ⟨rfl, by dsimp only [otx]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt],
                by dsimp only [oty]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt],
                by dsimp only [otz]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt]⟩
          · ftactic =>
              have hge : ¬ dirSgn.toInt < 0 := by
                have := mt (BitVec.slt_iff_toInt_lt (x := dirSgn) (y := 0#64)).mpr
                  (by rw [← show (0 : BitVec 64) = 0#64 from rfl]; rw [hc]; decide)
                simpa using this
              exact ⟨rfl, by dsimp only [otx]; rw [ite_eq_right hge],
                by dsimp only [oty]; rw [ite_eq_right hge],
                by dsimp only [otz]; rw [ite_eq_right hge]⟩

#assert_std3 vkst_dot3_pos_wp

/-! ## 3. Function `16`: `brep_vkst_predict_step` WP Proof -/

private theorem vkst_bv64_natAbs_ofInt {v : Int} (hv : -(2 ^ 60 : Int) ≤ v ∧ v ≤ 2 ^ 60) :
    (if (BitVec.ofInt 64 v).slt 0#64 then (0 : BitVec 64) - BitVec.ofInt 64 v
     else BitVec.ofInt 64 v) = BitVec.ofNat 64 v.natAbs := by
  have h64 : vkstInI64 v := ⟨by omega, by omega⟩
  have hslt : (BitVec.ofInt 64 v).slt 0#64 = true ↔ v < 0 := by
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl]
    exact vkst_bv64_slt_iff h64 ⟨by omega, by omega⟩
  by_cases h : v < 0
  · rw [ite_eq_left (hslt.mpr h), vkst_bv64_neg_ofInt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega),
      vkst_bv64_ofNat_toNat (by omega)]; omega
  · rw [ite_eq_right (mt hslt.mp h)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega),
      vkst_bv64_ofNat_toNat (by omega)]; omega

/-- 16. `brep_vkst_predict_step`: exact integer `isqrt64`-normalized tangent predictor WP. -/
private abbrev vkstPredictTailExpr {L : List Ty → Type}
    (pCur pCfg pPred otx oty otz ax0 ay0 az0 mx0 : Val i64) : Expr Val L [i64] :=
  .group (sig := [[i64, i64, i64, i64]]) (fun j1 => Blocks.cons (fun v2 => .let_ (Op.mk (.cmp
  .ugt i64 Ty.bool rfl) (.var v2.2.2.2.1, .imm 16777216, ())) fun v3 => .jnz (.var v3.1)
  (.let_ (Op.mk (.lshr i64) (.var v2.1, .imm 1, ())) fun v4 => .let_ (Op.mk (.lshr i64) (.var
  v2.2.1, .imm 1, ())) fun v5 => .let_ (Op.mk (.lshr i64) (.var v2.2.2.1, .imm 1, ())) fun v6
  => .let_ (Op.mk (.lshr i64) (.var v2.2.2.2.1, .imm 1, ())) fun v7 => .jump j1.1 (.var v4.1,
  .var v5.1, .var v6.1, .var v7.1, ())) (.let_ (Op.mk (.mul i64) (.var v2.1, .var v2.1, ()))
  fun v8 => .let_ (Op.mk (.mul i64) (.var v2.2.1, .var v2.2.1, ())) fun v9 => .let_ (Op.mk
  (.add i64) (.var v8.1, .var v9.1, ())) fun v10 => .let_ (Op.mk (.mul i64) (.var v2.2.2.1,
  .var v2.2.2.1, ())) fun v11 => .let_ (Op.mk (.add i64) (.var v10.1, .var v11.1, ())) fun v12
  => .call (as := [i64]) (bs := [i64]) "brep_vkst_isqrt64" (.var v12.1, ()) fun v13 => .let_
  (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var v13.1, .imm 0, ())) fun v14 => .jnz (.var v14.1)
  (.ret (.imm 3, ())) (.let_ (Op.mk (.add i64) (.var pCur, .imm 24, ())) fun v15 => .load i64
  (.var v15.1) fun l16 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 48, ())) fun v17 => .load
  i64 (.var v17.1) fun l18 => .let_ (Op.mk (.mul i64) (.var l18, .var v13.1, ())) fun v19 =>
  .let_ (Op.mk (.add i64) (.var pCfg, .imm 40, ())) fun v20 => .load i64 (.var v20.1) fun l21
  => .let_ (Op.mk (.mul i64) (.var l21, .var l16, ())) fun v22 => .let_ (Op.mk (.lshr i64)
  (.var v19.1, .imm 1, ())) fun v23 => .let_ (Op.mk (.mul i64) (.var v2.1, .var v22.1, ()))
  fun v24 => .let_ (Op.mk (.add i64) (.var v24.1, .var v23.1, ())) fun v25 => .let_ (Op.mk
  (.udiv 64) (.var v25.1, .var v19.1, ())) fun v26 => .let_ (Op.mk (.mul i64) (.var v2.2.1,
  .var v22.1, ())) fun v27 => .let_ (Op.mk (.add i64) (.var v27.1, .var v23.1, ())) fun v28 =>
  .let_ (Op.mk (.udiv 64) (.var v28.1, .var v19.1, ())) fun v29 => .let_ (Op.mk (.mul i64)
  (.var v2.2.2.1, .var v22.1, ())) fun v30 => .let_ (Op.mk (.add i64) (.var v30.1, .var v23.1,
  ())) fun v31 => .let_ (Op.mk (.udiv 64) (.var v31.1, .var v19.1, ())) fun v32 => .group (sig
  := [[i64]]) (fun _ => Blocks.cons (fun v34 => .group (sig := [[i64]]) (fun _ => Blocks.cons
  (fun v36 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v38 => .store (t := i64)
  (.var v34.1) (.var pPred) (.let_ (Op.mk (.add i64) (.var pPred, .imm 8, ())) fun v39 =>
  .store (t := i64) (.var v36.1) (.var v39.1) (.let_ (Op.mk (.add i64) (.var pPred, .imm 16,
  ())) fun v40 => .store (t := i64) (.var v38.1) (.var v40.1) (.let_ (Op.mk (.add i64) (.var
  pPred, .imm 24, ())) fun v41 => .store (t := i64) (.var l16) (.var v41.1) (.ret (.imm 1,
  ())))))) Blocks.nil) fun j42 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var otz, .imm 0,
  ())) fun v43 => .jnz (.var v43.1) (.let_ (Op.mk (.add i64) (.var pCur, .imm 16, ())) fun v44
  => .load i64 (.var v44.1) fun l45 => .let_ (Op.mk (.sub i64) (.var l45, .var v32.1, ())) fun
  v46 => .jump j42.1 (.var v46.1, ())) (.let_ (Op.mk (.add i64) (.var pCur, .imm 16, ())) fun
  v47 => .load i64 (.var v47.1) fun l48 => .let_ (Op.mk (.add i64) (.var l48, .var v32.1, ()))
  fun v49 => .jump j42.1 (.var v49.1, ()))) Blocks.nil) fun j50 => .let_ (Op.mk (.cmp .slt i64
  Ty.bool rfl) (.var oty, .imm 0, ())) fun v51 => .jnz (.var v51.1) (.let_ (Op.mk (.add i64)
  (.var pCur, .imm 8, ())) fun v52 => .load i64 (.var v52.1) fun l53 => .let_ (Op.mk (.sub
  i64) (.var l53, .var v29.1, ())) fun v54 => .jump j50.1 (.var v54.1, ())) (.let_ (Op.mk
  (.add i64) (.var pCur, .imm 8, ())) fun v55 => .load i64 (.var v55.1) fun l56 => .let_
  (Op.mk (.add i64) (.var l56, .var v29.1, ())) fun v57 => .jump j50.1 (.var v57.1, ())))
  Blocks.nil) fun j58 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var otx, .imm 0, ())) fun
  v59 => .jnz (.var v59.1) (.load i64 (.var pCur) fun l60 => .let_ (Op.mk (.sub i64) (.var
  l60, .var v26.1, ())) fun v61 => .jump j58.1 (.var v61.1, ())) (.load i64 (.var pCur) fun
  l62 => .let_ (Op.mk (.add i64) (.var l62, .var v26.1, ())) fun v63 => .jump j58.1 (.var
  v63.1, ()))))) Blocks.nil) fun j64 => .jump j64.1 (.var ax0, .var ay0, .var az0, .var mx0,
  ())

private theorem vkst_predict_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cur : VkstRatPt3Model} {tx ty tz : Int} {cfg : VkstMarchCfgModel}
    {pCur pCfg pPred : BitVec 64} {R : Mem 64 → Prop} {mR : Mem 64}
    (hSqrt : Γ.Has "brep_vkst_isqrt64" vkstIsqrt64Spec)
    (hCurRo : VkstRatPt3RoAt pCur cur mR) (hCfgRo : VkstMarchCfgRoAt pCfg cfg mR)
    (hLift : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v)
    (hSlotsR : (VkstWord64Slots pPred 4 ⋆ R) m)
    (_hDir : cfg.dirSgn = 1 ∨ cfg.dirSgn = -1)
    (hhn1 : 1 ≤ cfg.hNum) (hhn2 : cfg.hNum ≤ vkstMaxH)
    (hhd1 : 1 ≤ cfg.hDen) (hhd2 : cfg.hDen ≤ vkstMaxH)
    (hq1 : 1 ≤ cur.q) (hq2 : cur.q ≤ vkstMaxQ)
    (hxqB : vkstInScaledQ cur.q cur.xQ) (hyqB : vkstInScaledQ cur.q cur.yQ)
    (hzqB : vkstInScaledQ cur.q cur.zQ)
    (hotxB : -(2 ^ 60 : Int) ≤ (if cfg.dirSgn < 0 then -tx else tx) ∧
      (if cfg.dirSgn < 0 then -tx else tx) ≤ 2 ^ 60)
    (hotyB : -(2 ^ 60 : Int) ≤ (if cfg.dirSgn < 0 then -ty else ty) ∧
      (if cfg.dirSgn < 0 then -ty else ty) ≤ 2 ^ 60)
    (hotzB : -(2 ^ 60 : Int) ≤ (if cfg.dirSgn < 0 then -tz else tz) ∧
      (if cfg.dirSgn < 0 then -tz else tz) ≤ 2 ^ 60)
    (hSome : ∀ pred, vkstPredictStepEval cur tx ty tz cfg.dirSgn cfg.hNum cfg.hDen = some pred →
      ∀ m', (VkstRatPt3At pPred pred ⋆ R) m' → Q (BitVec.ofNat 64 vkstOk, ()) m')
    (hNone : vkstPredictStepEval cur tx ty tz cfg.dirSgn cfg.hNum cfg.hDen = none →
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m) :
    let otx := if cfg.dirSgn < 0 then -tx else tx
    let oty := if cfg.dirSgn < 0 then -ty else ty
    let otz := if cfg.dirSgn < 0 then -tz else tz
    let ax0 := otx.natAbs; let ay0 := oty.natAbs; let az0 := otz.natAbs
    let mx0 := max (max ax0 ay0) az0
    wp Γ Q X (vkstPredictTailExpr pCur pCfg pPred (BitVec.ofInt 64 otx) (BitVec.ofInt 64 oty)
      (BitVec.ofInt 64 otz) (BitVec.ofNat 64 ax0) (BitVec.ofNat 64 ay0) (BitVec.ofNat 64 az0)
      (BitVec.ofNat 64 mx0)) m := by
  dsimp only
  let otx := if cfg.dirSgn < 0 then -tx else tx
  let oty := if cfg.dirSgn < 0 then -ty else ty
  let otz := if cfg.dirSgn < 0 then -tz else tz
  let ax0 := otx.natAbs; let ay0 := oty.natAbs; let az0 := otz.natAbs
  let mx0 := max (max ax0 ay0) az0
  have hax0N : (BitVec.ofNat 64 ax0).toNat = ax0 := vkst_bv64_ofNat_toNat (by omega)
  have hay0N : (BitVec.ofNat 64 ay0).toNat = ay0 := vkst_bv64_ofNat_toNat (by omega)
  have haz0N : (BitVec.ofNat 64 az0).toNat = az0 := vkst_bv64_ofNat_toNat (by omega)
  -- Shift-down loop while (mx > 33554432)
  apply vkst_wp_while_nat (ts := [i64, i64, i64, i64])
    (I := fun (ax, ay, az, mx, ()) ml => m = ml ∧
      ax.toNat ≤ mx.toNat ∧ ay.toNat ≤ mx.toNat ∧ az.toNat ≤ mx.toNat ∧
      mx.toNat < 2 ^ 63 ∧
      vkstShiftDownLoop 64 ax.toNat ay.toNat az.toNat mx.toNat =
        vkstShiftDownLoop 64 ax0 ay0 az0 mx0)
    (V := fun (_, _, _, mx, ()) _ => mx.toNat)
  · refine ⟨rfl, by dsimp only [Arg.val]; rw [hax0N, vkst_bv64_ofNat_toNat (by omega)]; omega,
      by dsimp only [Arg.val]; rw [hay0N, vkst_bv64_ofNat_toNat (by omega)]; omega,
      by dsimp only [Arg.val]; rw [haz0N, vkst_bv64_ofNat_toNat (by omega)]; omega,
      by dsimp only [Arg.val]; rw [vkst_bv64_ofNat_toNat (by omega)]; omega,
      by dsimp only [Arg.val]; rw [hax0N, hay0N, haz0N, vkst_bv64_ofNat_toNat (by omega)]⟩
  · rintro _Jw ⟨ax, ay, az, mx, ⟨⟩⟩ _ ⟨rfl, haxLe, hayLe, hazLe, hmxLt, hShiftEq⟩ _ih
    sym =>
    fsteps_nogrp
    · ftactic =>
        rw [show (16777216 : BitVec 64).toNat = vkstPredShiftLim from rfl] at hc
        have hShr : ∀ x : BitVec 64, (x >>> (1 : Nat)).toNat = x.toNat / 2 := fun x => by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        have hStep : vkstShiftDownLoop 64 (ax >>> (1 : Nat)).toNat (ay >>> (1 : Nat)).toNat
            (az >>> (1 : Nat)).toNat (mx >>> (1 : Nat)).toNat =
            vkstShiftDownLoop 64 ax.toNat ay.toNat az.toNat mx.toNat := by
          rw [hShr ax, hShr ay, hShr az, hShr mx]
          have h63 := vkst_shiftDown_fuel_eq 63 (ax.toNat / 2) (ay.toNat / 2) (az.toNat / 2)
            (mx.toNat / 2) (by omega)
          conv => rhs; unfold vkstShiftDownLoop
          rw [ite_eq_right (by omega : ¬ mx.toNat ≤ vkstPredShiftLim)]
          by_cases h2 : mx.toNat / 2 ≤ vkstPredShiftLim
          · rw [ite_eq_left h2] at h63; rw [h63]; unfold vkstShiftDownLoop; rw [ite_eq_left h2]
          · rw [ite_eq_right h2] at h63; exact h63.symm
        exact ⟨⟨rfl, by rw [hShr ax, hShr mx]; omega, by rw [hShr ay, hShr mx]; omega,
          by rw [hShr az, hShr mx]; omega, by rw [hShr mx]; omega, hStep.trans hShiftEq⟩,
          by rw [hShr mx]; unfold vkstPredShiftLim at hc; omega⟩
    · ftactic =>
        rw [show (16777216 : BitVec 64).toNat = vkstPredShiftLim from rfl] at hc
        have hmxLe : mx.toNat ≤ vkstPredShiftLim := by omega
        have hLoopRes : vkstShiftDownLoop 64 ax0 ay0 az0 mx0 = (ax.toNat, ay.toNat, az.toNat) := by
          rw [← hShiftEq]; unfold vkstShiftDownLoop; rw [ite_eq_left hmxLe]
        unfold vkstPredShiftLim at hmxLe
        have hnsqB : ax.toNat * ax.toNat + ay.toNat * ay.toNat + az.toNat * az.toNat < 2 ^ 53 := by
          have h1 := Nat.mul_le_mul (show ax.toNat ≤ 16777216 by omega) (show ax.toNat ≤ 16777216 by
            omega)
          have h2 := Nat.mul_le_mul (show ay.toNat ≤ 16777216 by omega) (show ay.toNat ≤ 16777216 by
            omega)
          have h3 := Nat.mul_le_mul (show az.toNat ≤ 16777216 by omega) (show az.toNat ≤ 16777216 by
            omega)
          omega
        have hnsqBv : (ax * ax + ay * ay + az * az).toNat =
            ax.toNat * ax.toNat + ay.toNat * ay.toNat + az.toNat * az.toNat := by
          have h1 := Nat.mul_le_mul (show ax.toNat ≤ 16777216 by omega) (show ax.toNat ≤ 16777216 by
            omega)
          have h2 := Nat.mul_le_mul (show ay.toNat ≤ 16777216 by omega) (show ay.toNat ≤ 16777216 by
            omega)
          have h3 := Nat.mul_le_mul (show az.toNat ≤ 16777216 by omega) (show az.toNat ≤ 16777216 by
            omega)
          simp only [BitVec.toNat_add, BitVec.toNat_mul]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSqrt
          dsimp only [vals, Arg.val, vkstIsqrt64Spec]
          rw [hnsqBv]
          let nsq := ax.toNat * ax.toNat + ay.toNat * ay.toNat + az.toNat * az.toNat
          let nrm := vkstIsqrt64 nsq
          have hnrmLe : nrm ≤ 2 ^ 27 := by
            have hsq := vkst_isqrt64_exact nsq (by omega)
            have hlt : nrm < 2 ^ 27 + 1 := Classical.byContradiction fun h => by
              have hge : 2 ^ 27 + 1 ≤ nrm := by omega
              have hm := Nat.mul_le_mul hge hge; dsimp only [nrm] at hm; omega
            omega
          have hnrmLe' : vkstIsqrt64 (ax.toNat * ax.toNat + ay.toNat * ay.toNat +
            az.toNat * az.toNat) ≤ 2 ^ 27 := hnrmLe
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hnrm0 : nrm = 0 := by
                have := congrArg BitVec.toNat hc
                rw [vkst_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat =
                  0 from rfl] at this; exact this
              have hEv : vkstPredictStepEval cur tx ty tz cfg.dirSgn cfg.hNum cfg.hDen = none := by
                unfold vkstPredictStepEval; dsimp only; rw [hLoopRes]; dsimp only
                rw [ite_eq_left hnrm0]
              exact hNone hEv
          · ftactic =>
              have hnrmPos : 0 < nrm := by
                have : nrm ≠ 0 := fun h0 => hc (by change BitVec.ofNat 64 nrm = 0; rw [h0]; rfl)
                omega
              have hEv : vkstPredictStepEval cur tx ty tz cfg.dirSgn cfg.hNum cfg.hDen =
                  some ⟨if otx < 0 then cur.xQ - (((ax.toNat * (cfg.hNum * cur.q) +
                    cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int)
                          else cur.xQ + (((ax.toNat * (cfg.hNum * cur.q) +
                            cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int),
                        if oty < 0 then cur.yQ - (((ay.toNat * (cfg.hNum * cur.q) +
                          cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int)
                          else cur.yQ + (((ay.toNat * (cfg.hNum * cur.q) +
                            cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int),
                        if otz < 0 then cur.zQ - (((az.toNat * (cfg.hNum * cur.q) +
                          cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int)
                          else cur.zQ + (((az.toNat * (cfg.hNum * cur.q) +
                            cfg.hDen * nrm / 2) / (cfg.hDen * nrm) : Nat) : Int),
                        cur.q⟩ := by
                unfold vkstPredictStepEval; dsimp only; rw [hLoopRes]; dsimp only
                rw [ite_eq_right (by omega : ¬ nrm = 0)]
              have hDone := hSome _ hEv
              let den := cfg.hDen * nrm
              let hq := cfg.hNum * cur.q
              let half := den / 2
              let sx := (ax.toNat * hq + half) / den
              let sy := (ay.toNat * hq + half) / den
              let sz := (az.toNat * hq + half) / den
              have hdenLt : den < 2 ^ 44 := by
                have := Nat.mul_le_mul hhd2 hnrmLe; dsimp only [den]; omega
              have hhqLt : hq < 2 ^ 25 := by
                have := Nat.mul_le_mul hhn2 hq2; dsimp only [hq]; omega
              have hdenPos : 0 < den := Nat.mul_pos hhd1 hnrmPos
              have hDenBv : BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm = BitVec.ofNat 64 den :=
                by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
                  vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hHqBv : BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q = BitVec.ofNat 64 hq :=
                by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
                  vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hHalfBv : BitVec.ofNat 64 den >>> (1 : Nat) = BitVec.ofNat 64 half := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, vkst_bv64_ofNat_toNat (by omega),
                  vkst_bv64_ofNat_toNat (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]
              have hStepBv : ∀ (a : BitVec 64), a.toNat ≤ 16777216 →
                  (a * BitVec.ofNat 64 hq + BitVec.ofNat 64 half) / BitVec.ofNat 64 den =
                    BitVec.ofInt 64 (((a.toNat * hq + half) / den : Nat) : Int) ∧
                  (a.toNat * hq + half) / den < 2 ^ 51 := by
                intro a ha
                have h1 := Nat.mul_le_mul ha (Nat.le_of_lt hhqLt)
                have h2 := Nat.div_le_self (a.toNat * hq + half) den
                have h3 : (a.toNat * hq + half) / den < 2 ^ 51 := by omega
                refine ⟨?_, h3⟩
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_mul,
                  vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega),
                  vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofInt,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : (a.toNat *
                    hq + half) / den < 2 ^ 64)),
                  Int.toNat_natCast]
              obtain ⟨hsxBv, hsxLt⟩ := hStepBv ax (by omega)
              obtain ⟨hsyBv, hsyLt⟩ := hStepBv ay (by omega)
              obtain ⟨hszBv, hszLt⟩ := hStepBv az (by omega)
              let px := if otx < 0 then cur.xQ - (sx : Int) else cur.xQ + (sx : Int)
              let py := if oty < 0 then cur.yQ - (sy : Int) else cur.yQ + (sy : Int)
              let pz := if otz < 0 then cur.zQ - (sz : Int) else cur.zQ + (sz : Int)
              have h16 : (16384 : Int) * (cur.q : Int) ≤ 4194304 := by
                have hqI : (cur.q : Int) ≤ 256 := Int.ofNat_le.mpr hq2
                exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hqI (by decide : (0 : Int) ≤
                  16384)) (by decide)
              have hcurX : -4194304 ≤ cur.xQ ∧ cur.xQ ≤ 4194304 :=
                ⟨Int.le_trans (Int.neg_le_neg h16) hxqB.1, Int.le_trans hxqB.2 h16⟩
              have hcurY : -4194304 ≤ cur.yQ ∧ cur.yQ ≤ 4194304 :=
                ⟨Int.le_trans (Int.neg_le_neg h16) hyqB.1, Int.le_trans hyqB.2 h16⟩
              have hcurZ : -4194304 ≤ cur.zQ ∧ cur.zQ ≤ 4194304 :=
                ⟨Int.le_trans (Int.neg_le_neg h16) hzqB.1, Int.le_trans hzqB.2 h16⟩
              have hsxI : 0 ≤ (sx : Int) ∧ (sx : Int) < 2 ^ 51 :=
                ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hsxLt⟩
              have hsyI : 0 ≤ (sy : Int) ∧ (sy : Int) < 2 ^ 51 :=
                ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hsyLt⟩
              have hszI : 0 ≤ (sz : Int) ∧ (sz : Int) < 2 ^ 51 :=
                ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hszLt⟩
              have hpx64 : vkstInI64 px := by dsimp only [px]; split <;> constructor <;> omega
              have hpy64 : vkstInI64 py := by dsimp only [py]; split <;> constructor <;> omega
              have hpz64 : vkstInI64 pz := by dsimp only [pz]; split <;> constructor <;> omega
              have h4 : VkstWord64Slots pPred 4 =
                  (VkstWord64Slots pPred 1 ⋆ VkstWord64Slots (pPred + 8#64) 1 ⋆
                   VkstWord64Slots (pPred + 16#64) 1 ⋆ VkstWord64Slots (pPred + 24#64) 1) := by
                have a1 := vkst_word64Slots_append pPred 1 3
                have a2 := vkst_word64Slots_append (pPred + 8#64) 1 2
                have a3 := vkst_word64Slots_append (pPred + 16#64) 1 1
                simp only [BitVec.add_assoc] at a1 a2 a3
                change VkstWord64Slots pPred 4 = (VkstWord64Slots pPred 1 ⋆ VkstWord64Slots (pPred +
                  8#64) 3) at a1
                change VkstWord64Slots (pPred + 8#64) 3 = (VkstWord64Slots (pPred + 8#64) 1 ⋆
                  VkstWord64Slots (pPred + 16#64) 2) at a2
                change VkstWord64Slots (pPred + 16#64) 2 = (VkstWord64Slots (pPred + 16#64) 1 ⋆
                  VkstWord64Slots (pPred + 24#64) 1) at a3
                rw [a1, a2, a3]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
              rw [h4] at hSlotsR
              obtain ⟨ok0, mp1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 px) (fperm% hSlotsR :
                (VkstWord64Slots pPred 1 ⋆ _) m)
              obtain ⟨ok1, mp2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 py) (fperm% mp1 :
                (VkstWord64Slots (pPred + 8#64) 1 ⋆ _) _)
              obtain ⟨ok2, mp3⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 pz) (fperm% mp2 :
                (VkstWord64Slots (pPred + 16#64) 1 ⋆ _) _)
              obtain ⟨ok3, mp4⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cur.q) (fperm% mp3 :
                (VkstWord64Slots (pPred + 24#64) 1 ⋆ _) _)
              rcases hCurRo with ⟨_, _, _, _, lCurX, lCurY, lCurZ, lCurQ⟩
              rcases hCfgRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, lHn, lHd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
              have hDenNe0 : BitVec.ofNat 64 den ≠ 0#64 := fun h => by
                have := congrArg BitVec.toNat h
                rw [vkst_bv64_ofNat_toNat (by omega)] at this; simp at this; omega
              have hShrDen : BitVec.ofNat 64 den >>> ((1 : BitVec 64).toNat % 64) =
                BitVec.ofNat 64 half := hHalfBv
              refine ⟨_, hLift lCurQ, _, hLift lHd, _, hLift lHn, ?_⟩
              refine ⟨by dsimp only [Arg.val, lift2]; rw [hDenBv]; exact hDenNe0,
                by dsimp only [Arg.val, lift2]; rw [hDenBv]; exact hDenNe0,
                by dsimp only [Arg.val, lift2]; rw [hDenBv]; exact hDenNe0, ?_⟩
              -- Now 3 sign join groups (px, py, pz) + 4 stores!
              have hSxEq : (ax * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> ((1 : BitVec 64).toNat %
                    64))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = BitVec.ofInt 64 (sx : Int) :=
                    by
                change (ax * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> (1 : Nat))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = _
                rw [hDenBv, hHqBv, hHalfBv]; exact hsxBv
              have hSyEq : (ay * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> ((1 : BitVec 64).toNat %
                    64))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = BitVec.ofInt 64 (sy : Int) :=
                    by
                change (ay * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> (1 : Nat))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = _
                rw [hDenBv, hHqBv, hHalfBv]; exact hsyBv
              have hSzEq : (az * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> ((1 : BitVec 64).toNat %
                    64))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = BitVec.ofInt 64 (sz : Int) :=
                    by
                change (az * (BitVec.ofNat 64 cfg.hNum * BitVec.ofNat 64 cur.q) +
                  ((BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) >>> (1 : Nat))) /
                  (BitVec.ofNat 64 cfg.hDen * BitVec.ofNat 64 nrm) = _
                rw [hDenBv, hHqBv, hHalfBv]; exact hszBv
              apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧ r =
                BitVec.ofInt 64 px)
              · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧ r =
                  BitVec.ofInt 64 py)
                · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                  apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧ r =
                    BitVec.ofInt 64 pz)
                  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
                    apply hDone
                    obtain ⟨ma, mb, hu, hdj, hC, hR'⟩ := sep_iff.mp
                      (fperm% mp4 : ((cell64 pPred _ ⋆ cell64 (pPred + 8#64) _ ⋆
                        cell64 (pPred + 16#64) _ ⋆ cell64 (pPred + 24#64) _) ⋆ R) _)
                    have hAt : VkstRatPt3At pPred ⟨px, py, pz, cur.q⟩ ma :=
                      ⟨hpx64, hpy64, hpz64, by omega, hC⟩
                    exact sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hR'⟩
                  · intro Jz hJz
                    refine ⟨fun hc => ⟨_, hLift lCurZ, ?_⟩, fun hc => ⟨_, hLift lCurZ, ?_⟩⟩
                    · apply hJz _ m; refine ⟨rfl, ?_⟩
                      have hlt := (vkst_bv64_slt_iff (a := otz) (b := 0) ⟨by omega,
                        by omega⟩ ⟨by omega, by omega⟩).mp (by
                          dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                          simpa [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] using hc)
                      dsimp only [Arg.val, lift2, pz]
                      rw [ite_eq_left hlt, hSzEq, vkst_bv64_ofInt_sub_eq]
                    · apply hJz _ m; refine ⟨rfl, ?_⟩
                      have hge := mt (vkst_bv64_slt_iff (a := otz) (b := 0) ⟨by omega,
                        by omega⟩ ⟨by omega, by omega⟩).mpr (by
                          dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                          rw [← show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, hc]; decide)
                      dsimp only [Arg.val, lift2, pz]
                      rw [ite_eq_right hge, hSzEq, vkst_bv64_ofInt_add]
                · intro Jy hJy
                  refine ⟨fun hc => ⟨_, hLift lCurY, ?_⟩, fun hc => ⟨_, hLift lCurY, ?_⟩⟩
                  · apply hJy _ m; refine ⟨rfl, ?_⟩
                    have hlt := (vkst_bv64_slt_iff (a := oty) (b := 0) ⟨by omega,
                      by omega⟩ ⟨by omega, by omega⟩).mp (by
                        dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                        simpa [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] using hc)
                    dsimp only [Arg.val, lift2, py]
                    rw [ite_eq_left hlt, hSyEq, vkst_bv64_ofInt_sub_eq]
                  · apply hJy _ m; refine ⟨rfl, ?_⟩
                    have hge := mt (vkst_bv64_slt_iff (a := oty) (b := 0) ⟨by omega,
                      by omega⟩ ⟨by omega, by omega⟩).mpr (by
                        dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                        rw [← show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, hc]; decide)
                    dsimp only [Arg.val, lift2, py]
                    rw [ite_eq_right hge, hSyEq, vkst_bv64_ofInt_add]
              · intro Jx hJx
                refine ⟨fun hc => ⟨_, hLift lCurX, ?_⟩, fun hc => ⟨_, hLift lCurX, ?_⟩⟩
                · apply hJx _ m; refine ⟨rfl, ?_⟩
                  have hlt := (vkst_bv64_slt_iff (a := otx) (b := 0) ⟨by omega, by omega⟩ ⟨by omega,
                    by omega⟩).mp (by
                      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                      simpa [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] using hc)
                  dsimp only [Arg.val, lift2, px]
                  rw [ite_eq_left hlt, hSxEq, vkst_bv64_ofInt_sub_eq]
                · apply hJx _ m; refine ⟨rfl, ?_⟩
                  have hge := mt (vkst_bv64_slt_iff (a := otx) (b := 0) ⟨by omega,
                    by omega⟩ ⟨by omega, by omega⟩).mpr (by
                      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc
                      rw [← show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, hc]; decide)
                  dsimp only [Arg.val, lift2, px]; rw [ite_eq_right hge, hSxEq, vkst_bv64_ofInt_add]

private theorem vkst_pr_load64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {n : Nat} {k : Val i64 → Expr Val Cont [i64]}
    (hLd : loadVal m i64 (p + BitVec.ofNat 64 n) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .load i64 (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkst_pr_join3_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64, i64, i64] → Expr Val Cont [i64]} {a b c : BitVec 64}
    (h : wp Γ Q X (body (a, b, c, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (a, b, c, ())) m := h

private theorem vkst_pr_cmp_vi_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .imm b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

private theorem vkst_pr_cmp_vv_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .var b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

private theorem vkst_pr_sub_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.imm a, .var b, ())) k) m := hk

private theorem vkst_pr_join1_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64] → Expr Val Cont [i64]} {a : BitVec 64}
    (h : wp Γ Q X (body (a, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (a, ())) m := h

public theorem vkst_predict_step_wp (Γ : Env)
    (hSqrt : Γ.Has "brep_vkst_isqrt64" vkstIsqrt64Spec) :
    ∀ xs m Q X, vkstPredictStepSpec xs m Q X → Func.wp Γ brep_vkst_predict_step.body xs m Q X := by
  dsimp only [brep_vkst_predict_step, vkstPredictStepSpec]
  rintro ⟨pCur, pTan, pCfg, pPred, ⟨⟩⟩ m Q X
    ⟨cur, tx, ty, tz, cfg, R, mR, hRmR, hCurRo, hTanRo, hCfgRo, hMem,
      hDir, hhn1, hhn2, hhd1, hhd2, hq1, hq2, hxqB, hyqB, hzqB,
      htx1, htx2, hty1, hty2, htz1, htz2, hPost⟩
  dsimp only at hCurRo hTanRo hCfgRo hMem hPost
  have hLift : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v := fun hld =>
    loadVal_frame (fperm% hMem : (Eq mR ⋆ VkstWord64Slots pPred 4) m) hld
  have hSlotsR : (VkstWord64Slots pPred 4 ⋆ R) m := by
    obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp hMem
    exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
  let otx := if cfg.dirSgn < 0 then -tx else tx
  let oty := if cfg.dirSgn < 0 then -ty else ty
  let otz := if cfg.dirSgn < 0 then -tz else tz
  have hotxB : -(2 ^ 60 : Int) ≤ otx ∧ otx ≤ 2 ^ 60 := by dsimp only [otx]; split <;> omega
  have hotyB : -(2 ^ 60 : Int) ≤ oty ∧ oty ≤ 2 ^ 60 := by dsimp only [oty]; split <;> omega
  have hotzB : -(2 ^ 60 : Int) ≤ otz ∧ otz ≤ 2 ^ 60 := by dsimp only [otz]; split <;> omega
  let ax0 := otx.natAbs; let ay0 := oty.natAbs; let az0 := otz.natAbs
  let mx0 := max (max ax0 ay0) az0
  have hCfgRoFull := hCfgRo
  rcases hTanRo with ⟨_, _, _, lTx, lTy, lTz⟩
  rcases hCfgRo with ⟨hDir64, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lDir, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  delta Func.wp brep_vkst_predict_step_body
  with_reducible apply vkst_pr_load64_off (hLift lTx)
  with_reducible apply vkst_pr_load64_off (hLift lTy)
  with_reducible apply vkst_pr_load64_off (hLift lTz)
  with_reducible apply wp_join_group (ts := [i64, i64, i64]) (P := fun (t1, t2, t3, ()) ml =>
    m = ml ∧ t1 = BitVec.ofInt 64 otx ∧ t2 = BitVec.ofInt 64 oty ∧ t3 = BitVec.ofInt 64 otz)
  · rintro _ ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
    with_reducible apply vkst_pr_join3_head
    with_reducible apply wp_join_group (ts := [i64]) (P := fun (ax, ()) ml => m = ml ∧ ax =
      BitVec.ofNat 64 ax0)
    · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      with_reducible apply vkst_pr_join1_head
      with_reducible apply wp_join_group (ts := [i64]) (P := fun (ay, ()) ml => m = ml ∧ ay =
        BitVec.ofNat 64 ay0)
      · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        with_reducible apply vkst_pr_join1_head
        with_reducible apply wp_join_group (ts := [i64]) (P := fun (az, ()) ml => m = ml ∧ az =
          BitVec.ofNat 64 az0)
        · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          with_reducible apply vkst_pr_join1_head
          have hax0N : (BitVec.ofNat 64 ax0).toNat = ax0 := vkst_bv64_ofNat_toNat (by omega)
          have hay0N : (BitVec.ofNat 64 ay0).toNat = ay0 := vkst_bv64_ofNat_toNat (by omega)
          have haz0N : (BitVec.ofNat 64 az0).toNat = az0 := vkst_bv64_ofNat_toNat (by omega)
          with_reducible apply wp_join_group (ts := [i64]) (P := fun (mx, ()) ml => m = ml ∧ mx =
            BitVec.ofNat 64 (max ax0 ay0))
          · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            with_reducible apply vkst_pr_join1_head
            have hmx1N : (BitVec.ofNat 64 (max ax0 ay0)).toNat = max ax0 ay0 :=
              vkst_bv64_ofNat_toNat (by omega)
            with_reducible apply wp_join_group (ts := [i64]) (P := fun (mx, ()) ml => m = ml ∧ mx =
              BitVec.ofNat 64 mx0)
            · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              with_reducible apply vkst_pr_join1_head
              have hTail := vkst_predict_tail_wp (X := X) (pCur := pCur) (pCfg := pCfg) (pPred :=
                pPred)
                hSqrt hCurRo hCfgRoFull hLift hSlotsR
                hDir hhn1 hhn2 hhd1 hhd2 hq1 hq2 hxqB hyqB hzqB hotxB hotyB hotzB
                (fun pred hE => by rw [hE] at hPost; exact hPost)
                (fun hE => by rw [hE] at hPost; exact hPost)
              with_reducible exact hTail
            · intro J hJ
              with_reducible apply vkst_pr_cmp_vv_jnz
              · intro hc
                apply hJ _ m; refine ⟨rfl, ?_⟩
                simp only [CmpOp.evalBits] at hc
                have hgt := of_decide_eq_true hc; rw [hmx1N, haz0N] at hgt
                exact congrArg (BitVec.ofNat 64) (by omega)
              · intro hc
                apply hJ _ m; refine ⟨rfl, ?_⟩
                simp only [CmpOp.evalBits] at hc
                have hle := of_decide_eq_false hc; rw [hmx1N, haz0N] at hle
                exact congrArg (BitVec.ofNat 64) (by omega)
          · intro J hJ
            with_reducible apply vkst_pr_cmp_vv_jnz
            · intro hc
              apply hJ _ m; refine ⟨rfl, ?_⟩
              simp only [CmpOp.evalBits] at hc
              have hgt := of_decide_eq_true hc; rw [hax0N, hay0N] at hgt
              exact congrArg (BitVec.ofNat 64) (by omega)
            · intro hc
              apply hJ _ m; refine ⟨rfl, ?_⟩
              simp only [CmpOp.evalBits] at hc
              have hle := of_decide_eq_false hc; rw [hax0N, hay0N] at hle
              exact congrArg (BitVec.ofNat 64) (by omega)
        · intro J hJ
          with_reducible apply vkst_pr_cmp_vi_jnz
          · intro hc
            with_reducible apply vkst_pr_sub_iv
            apply hJ _ m; refine ⟨rfl, ?_⟩
            simp only [CmpOp.evalBits] at hc
            rw [← vkst_bv64_natAbs_ofInt hotzB, ite_eq_left (by
              simpa [show (0 : BitVec 64) = 0#64 from rfl] using hc)]; rfl
          · intro hc
            apply hJ _ m; refine ⟨rfl, ?_⟩
            simp only [CmpOp.evalBits] at hc
            rw [← vkst_bv64_natAbs_ofInt hotzB, ite_eq_right (by
              rw [← show (0 : BitVec 64) = 0#64 from rfl, hc]; decide)]; rfl
      · intro J hJ
        with_reducible apply vkst_pr_cmp_vi_jnz
        · intro hc
          with_reducible apply vkst_pr_sub_iv
          apply hJ _ m; refine ⟨rfl, ?_⟩
          simp only [CmpOp.evalBits] at hc
          rw [← vkst_bv64_natAbs_ofInt hotyB, ite_eq_left (by
            simpa [show (0 : BitVec 64) = 0#64 from rfl] using hc)]; rfl
        · intro hc
          apply hJ _ m; refine ⟨rfl, ?_⟩
          simp only [CmpOp.evalBits] at hc
          rw [← vkst_bv64_natAbs_ofInt hotyB, ite_eq_right (by
            rw [← show (0 : BitVec 64) = 0#64 from rfl, hc]; decide)]; rfl
    · intro J hJ
      with_reducible apply vkst_pr_cmp_vi_jnz
      · intro hc
        with_reducible apply vkst_pr_sub_iv
        apply hJ _ m; refine ⟨rfl, ?_⟩
        simp only [CmpOp.evalBits] at hc
        rw [← vkst_bv64_natAbs_ofInt hotxB, ite_eq_left (by
          simpa [show (0 : BitVec 64) = 0#64 from rfl] using hc)]; rfl
      · intro hc
        apply hJ _ m; refine ⟨rfl, ?_⟩
        simp only [CmpOp.evalBits] at hc
        rw [← vkst_bv64_natAbs_ofInt hotxB, ite_eq_right (by
          rw [← show (0 : BitVec 64) = 0#64 from rfl, hc]; decide)]; rfl
  · intro J hJ
    with_reducible apply vkst_pr_load64_off (hLift lDir)
    with_reducible apply vkst_pr_cmp_vi_jnz
    · intro hc
      with_reducible apply vkst_pr_sub_iv
      with_reducible apply vkst_pr_sub_iv
      with_reducible apply vkst_pr_sub_iv
      apply hJ _ m
      simp only [CmpOp.evalBits] at hc
      have hlt := (vkst_bv64_slt_iff (a := cfg.dirSgn) (b := 0) hDir64 ⟨by omega, by omega⟩).mp
        (by simpa [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] using hc)
      exact ⟨rfl, by dsimp only [otx]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt]; rfl,
        by dsimp only [oty]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt]; rfl,
        by dsimp only [otz]; rw [ite_eq_left hlt, vkst_bv64_neg_ofInt]; rfl⟩
    · intro hc
      apply hJ _ m
      simp only [CmpOp.evalBits] at hc
      have hge := mt (vkst_bv64_slt_iff (a := cfg.dirSgn) (b := 0) hDir64 ⟨by omega, by omega⟩).mpr
        (by rw [← show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, hc]; decide)
      exact ⟨rfl, by dsimp only [otx]; rw [ite_eq_right hge]; rfl,
        by dsimp only [oty]; rw [ite_eq_right hge]; rfl,
        by dsimp only [otz]; rw [ite_eq_right hge]; rfl⟩
#assert_std3 vkst_predict_step_wp

/-! ## 4. Function `17`: `brep_vkst_march_ssi_segment` WP Proof -/

public theorem vkst_march_out_split102 (pInfo : BitVec 64) :
    VkstWord64Slots pInfo 102 =
      (VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
       VkstWord64Slots (pInfo + 16#64) 1 ⋆ VkstWord64Slots (pInfo + 24#64) 1 ⋆
       VkstWord64Slots (pInfo + 32#64) 1 ⋆ VkstWord64Slots (pInfo + 40#64) 1 ⋆
       VkstWord64Slots (pInfo + 48#64) 1 ⋆ VkstWord64Slots (pInfo + 56#64) 1 ⋆
       VkstWord64Slots (pInfo + 64#64) 38 ⋆ VkstWord64Slots (pInfo + 368#64) 6 ⋆
       VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4) := by
  have a0 := vkst_word64Slots_append pInfo 1 101
  have a1 := vkst_word64Slots_append (pInfo + 8#64) 1 100
  have a2 := vkst_word64Slots_append (pInfo + 16#64) 1 99
  have a3 := vkst_word64Slots_append (pInfo + 24#64) 1 98
  have a4 := vkst_word64Slots_append (pInfo + 32#64) 1 97
  have a5 := vkst_word64Slots_append (pInfo + 40#64) 1 96
  have a6 := vkst_word64Slots_append (pInfo + 48#64) 1 95
  have a7 := vkst_word64Slots_append (pInfo + 56#64) 1 94
  have a8 := vkst_word64Slots_append (pInfo + 64#64) 38 56
  have a9 := vkst_word64Slots_append (pInfo + 368#64) 6 50
  have a10 := vkst_word64Slots_append (pInfo + 416#64) 46 4
  simp only [BitVec.add_assoc] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  change VkstWord64Slots pInfo 102 = (VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo +
    8#64) 101) at a0
  change VkstWord64Slots (pInfo + 8#64) 101 = (VkstWord64Slots (pInfo + 8#64) 1 ⋆
    VkstWord64Slots (pInfo + 16#64) 100) at a1
  change VkstWord64Slots (pInfo + 16#64) 100 = (VkstWord64Slots (pInfo + 16#64) 1 ⋆
    VkstWord64Slots (pInfo + 24#64) 99) at a2
  change VkstWord64Slots (pInfo + 24#64) 99 = (VkstWord64Slots (pInfo + 24#64) 1 ⋆
    VkstWord64Slots (pInfo + 32#64) 98) at a3
  change VkstWord64Slots (pInfo + 32#64) 98 = (VkstWord64Slots (pInfo + 32#64) 1 ⋆
    VkstWord64Slots (pInfo + 40#64) 97) at a4
  change VkstWord64Slots (pInfo + 40#64) 97 = (VkstWord64Slots (pInfo + 40#64) 1 ⋆
    VkstWord64Slots (pInfo + 48#64) 96) at a5
  change VkstWord64Slots (pInfo + 48#64) 96 = (VkstWord64Slots (pInfo + 48#64) 1 ⋆
    VkstWord64Slots (pInfo + 56#64) 95) at a6
  change VkstWord64Slots (pInfo + 56#64) 95 = (VkstWord64Slots (pInfo + 56#64) 1 ⋆
    VkstWord64Slots (pInfo + 64#64) 94) at a7
  change VkstWord64Slots (pInfo + 64#64) 94 = (VkstWord64Slots (pInfo + 64#64) 38 ⋆
    VkstWord64Slots (pInfo + 368#64) 56) at a8
  change VkstWord64Slots (pInfo + 368#64) 56 = (VkstWord64Slots (pInfo + 368#64) 6 ⋆
    VkstWord64Slots (pInfo + 416#64) 50) at a9
  change VkstWord64Slots (pInfo + 416#64) 50 = (VkstWord64Slots (pInfo + 416#64) 46 ⋆
    VkstWord64Slots (pInfo + 784#64) 4) at a10
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_march_out_fold94 (pInfo : BitVec 64) :
    VkstWord64Slots (pInfo + 64#64) 94 =
      (VkstWord64Slots (pInfo + 64#64) 38 ⋆ VkstWord64Slots (pInfo + 368#64) 6 ⋆
       VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4) := by
  have a8 := vkst_word64Slots_append (pInfo + 64#64) 38 56
  have a9 := vkst_word64Slots_append (pInfo + 368#64) 6 50
  have a10 := vkst_word64Slots_append (pInfo + 416#64) 46 4
  simp only [BitVec.add_assoc] at a8 a9 a10
  change VkstWord64Slots (pInfo + 64#64) 94 = (VkstWord64Slots (pInfo + 64#64) 38 ⋆
    VkstWord64Slots (pInfo + 368#64) 56) at a8
  change VkstWord64Slots (pInfo + 368#64) 56 = (VkstWord64Slots (pInfo + 368#64) 6 ⋆
    VkstWord64Slots (pInfo + 416#64) 50) at a9
  change VkstWord64Slots (pInfo + 416#64) 50 = (VkstWord64Slots (pInfo + 416#64) 46 ⋆
    VkstWord64Slots (pInfo + 784#64) 4) at a10
  rw [a8, a9, a10]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_march_nout_split46 (p : BitVec 64) :
    VkstWord64Slots p 46 =
      (VkstWord64Slots p 12 ⋆ VkstWord64Slots (p + 96#64) 12 ⋆
       VkstWord64Slots (p + 192#64) 12 ⋆ VkstWord64Slots (p + 288#64) 10) := by
  have a1 := vkst_word64Slots_append p 12 34
  have a2 := vkst_word64Slots_append (p + 96#64) 12 22
  have a3 := vkst_word64Slots_append (p + 192#64) 12 10
  simp only [BitVec.add_assoc] at a1 a2 a3
  change VkstWord64Slots p 46 = (VkstWord64Slots p 12 ⋆ VkstWord64Slots (p + 96#64) 34) at a1
  change VkstWord64Slots (p + 96#64) 34 = (VkstWord64Slots (p + 96#64) 12 ⋆ VkstWord64Slots (p +
    192#64) 22) at a2
  change VkstWord64Slots (p + 192#64) 22 = (VkstWord64Slots (p + 192#64) 12 ⋆ VkstWord64Slots (p +
    288#64) 10) at a3
  rw [a1, a2, a3]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_word64Slots_of_newtonOutAt {p : BitVec 64} {o : VkstNewtonOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstNewtonOutAt p o ⋆ R) m) :
    (VkstWord64Slots p 46 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  have s1 := vkst_word64Slots_of_ratPt3At (fperm% h0 : (VkstRatPt3At p _ ⋆ _) m)
  have s2 := vkst_word64Slots_of_i128At (fperm% s1 : (VkstI128At (p + 32#64) _ ⋆ _) m)
  have s3 := vkst_word64Slots_of_i128At (fperm% s2 : (VkstI128At (p + 48#64) _ ⋆ _) m)
  have s4 := vkst_word64Slots_of_i128At (fperm% s3 : (VkstI128At (p + 64#64) _ ⋆ _) m)
  have s5 := vkst_word64Slots_of_cell64 (fperm% s4 : (cell64 (p + 80#64) _ ⋆ _) m)
  have s6 := vkst_word64Slots_of_cell64 (fperm% s5 : (cell64 (p + 88#64) _ ⋆ _) m)
  have a1 := vkst_word64Slots_append p 4 42
  have a2 := vkst_word64Slots_append (p + 32#64) 2 40
  have a3 := vkst_word64Slots_append (p + 48#64) 2 38
  have a4 := vkst_word64Slots_append (p + 64#64) 2 36
  have a5 := vkst_word64Slots_append (p + 80#64) 1 35
  have a6 := vkst_word64Slots_append (p + 88#64) 1 34
  simp only [BitVec.add_assoc] at a1 a2 a3 a4 a5 a6
  change VkstWord64Slots p 46 = (VkstWord64Slots p 4 ⋆ VkstWord64Slots (p + 32#64) 42) at a1
  change VkstWord64Slots (p + 32#64) 42 = (VkstWord64Slots (p + 32#64) 2 ⋆ VkstWord64Slots (p +
    48#64) 40) at a2
  change VkstWord64Slots (p + 48#64) 40 = (VkstWord64Slots (p + 48#64) 2 ⋆ VkstWord64Slots (p +
    64#64) 38) at a3
  change VkstWord64Slots (p + 64#64) 38 = (VkstWord64Slots (p + 64#64) 2 ⋆ VkstWord64Slots (p +
    80#64) 36) at a4
  change VkstWord64Slots (p + 80#64) 36 = (VkstWord64Slots (p + 80#64) 1 ⋆ VkstWord64Slots (p +
    88#64) 35) at a5
  change VkstWord64Slots (p + 88#64) 35 = (VkstWord64Slots (p + 88#64) 1 ⋆ VkstWord64Slots (p +
    96#64) 34) at a6
  rw [a1, a2, a3, a4, a5, a6]; fperm s6

public theorem vkst_march_store_pt_one (base : BitVec 64) (acc : List VkstRatPt3Model)
    (outCap : Nat) (pt : VkstRatPt3Model) (R : Mem 64 → Prop) (m : Mem 64)
    (hLt : acc.length < outCap)
    (hx : vkstInI64 pt.xQ) (hy : vkstInI64 pt.yQ) (hz : vkstInI64 pt.zQ) (hq : pt.q < 2 ^ 64)
    (hm : (VkstRatPt3ArrayAt base acc ⋆
      VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆ R) m) :
    let pE := base + BitVec.ofNat 64 (32 * acc.length)
    let m1 := storeMem m i64 pE (BitVec.ofInt 64 pt.xQ)
    let m2 := storeMem m1 i64 (pE + 8#64) (BitVec.ofInt 64 pt.yQ)
    let m3 := storeMem m2 i64 (pE + 16#64) (BitVec.ofInt 64 pt.zQ)
    let m4 := storeMem m3 i64 (pE + 24#64) (BitVec.ofNat 64 pt.q)
    storeOk m i64 pE ∧ storeOk m1 i64 (pE + 8#64) ∧
    storeOk m2 i64 (pE + 16#64) ∧ storeOk m3 i64 (pE + 24#64) ∧
    (VkstRatPt3ArrayAt base (acc ++ [pt]) ⋆
      VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * (acc ++ [pt]).length))
        (outCap - (acc ++ [pt]).length) ⋆ R) m4 := by
  have hSub : outCap - acc.length = (outCap - (acc.length + 1)) + 1 := by omega
  have hPeel : VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) =
      (VkstWord64Slots (base + BitVec.ofNat 64 (32 * acc.length)) 4 ⋆
       VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * acc.length) + 32#64)
         (outCap - (acc.length + 1))) := by rw [hSub]; rfl
  rw [hPeel] at hm
  let pE := base + BitVec.ofNat 64 (32 * acc.length)
  have h4 : VkstWord64Slots pE 4 =
      (VkstWord64Slots pE 1 ⋆ VkstWord64Slots (pE + 8#64) 1 ⋆
       VkstWord64Slots (pE + 16#64) 1 ⋆ VkstWord64Slots (pE + 24#64) 1) := by
    have a1 := vkst_word64Slots_append pE 1 3
    have a2 := vkst_word64Slots_append (pE + 8#64) 1 2
    have a3 := vkst_word64Slots_append (pE + 16#64) 1 1
    simp only [BitVec.add_assoc] at a1 a2 a3
    change VkstWord64Slots pE 4 = (VkstWord64Slots pE 1 ⋆ VkstWord64Slots (pE + 8#64) 3) at a1
    change VkstWord64Slots (pE + 8#64) 3 = (VkstWord64Slots (pE + 8#64) 1 ⋆ VkstWord64Slots (pE +
      16#64) 2) at a2
    change VkstWord64Slots (pE + 16#64) 2 = (VkstWord64Slots (pE + 16#64) 1 ⋆ VkstWord64Slots (pE +
      24#64) 1) at a3
    rw [a1, a2, a3]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h4] at hm
  obtain ⟨ok0, h1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 pt.xQ) (fperm% hm :
    (VkstWord64Slots pE 1 ⋆ _) m)
  obtain ⟨ok1, h2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 pt.yQ) (fperm% h1 :
    (VkstWord64Slots (pE + 8#64) 1 ⋆ _) _)
  obtain ⟨ok2, h3⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 pt.zQ) (fperm% h2 :
    (VkstWord64Slots (pE + 16#64) 1 ⋆ _) _)
  obtain ⟨ok3, h4'⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 pt.q) (fperm% h3 :
    (VkstWord64Slots (pE + 24#64) 1 ⋆ _) _)
  refine ⟨ok0, ok1, ok2, ok3, ?_⟩
  rw [vkst_ratPt3ArrayAt_append_one]
  have hLen : (acc ++ [pt]).length = acc.length + 1 := by simp
  rw [hLen]
  have hPtr : pE + 32#64 = base + BitVec.ofNat 64 (32 * (acc.length + 1)) := by
    dsimp only [pE]; rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hPtr] at h4'
  obtain ⟨ma, mb, hu, hdj, hC, hRest⟩ := sep_iff.mp
    (fperm% h4' : ((cell64 pE _ ⋆ cell64 (pE + 8#64) _ ⋆
      cell64 (pE + 16#64) _ ⋆ cell64 (pE + 24#64) _) ⋆
      (VkstRatPt3ArrayAt base acc ⋆
       VkstRatPt3Slots (base + BitVec.ofNat 64 (32 * (acc.length + 1)))
         (outCap - (acc.length + 1)) ⋆ R)) _)
  have hPtAt : VkstRatPt3At pE pt ma := ⟨hx, hy, hz, hq, hC⟩
  have hAll := sep_iff.mpr ⟨ma, mb, hu, hdj, hPtAt, hRest⟩; fperm hAll

public theorem vkst_march_ncfg_cells_to_slots {p : BitVec 64} {c : VkstNewtonCfgModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p (BitVec.ofNat 64 c.qOut) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 c.tolANum) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c.tolADen) ⋆ cell64 (p +
        24#64) (BitVec.ofNat 64 c.tolBNum) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 c.tolBDen) ⋆ cell64 (p +
        40#64) (BitVec.ofNat 64 c.maxIters) ⋆ R) m) :
    (VkstWord64Slots p 6 ⋆ R) m := by
  have c0 := vkst_word64Slots_of_cell64 (fperm% hm : (cell64 p _ ⋆ _) m)
  have c1 := vkst_word64Slots_of_cell64 (fperm% c0 : (cell64 (p + 8#64) _ ⋆ _) m)
  have c2 := vkst_word64Slots_of_cell64 (fperm% c1 : (cell64 (p + 16#64) _ ⋆ _) m)
  have c3 := vkst_word64Slots_of_cell64 (fperm% c2 : (cell64 (p + 24#64) _ ⋆ _) m)
  have c4 := vkst_word64Slots_of_cell64 (fperm% c3 : (cell64 (p + 32#64) _ ⋆ _) m)
  have c5 := vkst_word64Slots_of_cell64 (fperm% c4 : (cell64 (p + 40#64) _ ⋆ _) m)
  have a1 := vkst_word64Slots_append p 1 5
  have a2 := vkst_word64Slots_append (p + 8#64) 1 4
  have a3 := vkst_word64Slots_append (p + 16#64) 1 3
  have a4 := vkst_word64Slots_append (p + 24#64) 1 2
  have a5 := vkst_word64Slots_append (p + 32#64) 1 1
  simp only [BitVec.add_assoc] at a1 a2 a3 a4 a5
  change VkstWord64Slots p 6 = (VkstWord64Slots p 1 ⋆ VkstWord64Slots (p + 8#64) 5) at a1
  change VkstWord64Slots (p + 8#64) 5 = (VkstWord64Slots (p + 8#64) 1 ⋆ VkstWord64Slots (p +
    16#64) 4) at a2
  change VkstWord64Slots (p + 16#64) 4 = (VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p +
    24#64) 3) at a3
  change VkstWord64Slots (p + 24#64) 3 = (VkstWord64Slots (p + 24#64) 1 ⋆ VkstWord64Slots (p +
    32#64) 2) at a4
  change VkstWord64Slots (p + 32#64) 2 = (VkstWord64Slots (p + 32#64) 1 ⋆ VkstWord64Slots (p +
    40#64) 1) at a5
  rw [a1, a2, a3, a4, a5]; fperm c5

public theorem vkst_march_ncfg_ro {p : BitVec 64} {c : VkstNewtonCfgModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hq : c.qOut < 2 ^ 64) (htan : c.tolANum < 2 ^ 64) (htad : c.tolADen < 2 ^ 64)
    (htbn : c.tolBNum < 2 ^ 64) (htbd : c.tolBDen < 2 ^ 64) (hmi : c.maxIters < 2 ^ 64)
    (hm : (cell64 p (BitVec.ofNat 64 c.qOut) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 c.tolANum) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c.tolADen) ⋆ cell64 (p +
        24#64) (BitVec.ofNat 64 c.tolBNum) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 c.tolBDen) ⋆ cell64 (p +
        40#64) (BitVec.ofNat 64 c.maxIters) ⋆ R) m) :
    VkstNewtonCfgRoAt p c m :=
  ⟨hq, htan, htad, htbn, htbd, hmi,
    loadVal_cell64 (fperm% hm : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hm : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hm : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hm : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hm : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hm : (cell64 (p + 40#64) _ ⋆ _) m)⟩

public theorem vkst_march_cfg_ro_frame {p : BitVec 64} {c : VkstMarchCfgModel}
    {mR M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq mR ⋆ F) M) (h : VkstMarchCfgRoAt p c mR) :
    VkstMarchCfgRoAt p c M := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    hS, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    vkst_ratPt3RoAt_frame hM hS, loadVal_frame hM l1, loadVal_frame hM l2, loadVal_frame hM l3,
    loadVal_frame hM l4, loadVal_frame hM l5, loadVal_frame hM l6, loadVal_frame hM l7,
    loadVal_frame hM l8, loadVal_frame hM l9, loadVal_frame hM l10, loadVal_frame hM l11,
    loadVal_frame hM l12, loadVal_frame hM l13, loadVal_frame hM l14, loadVal_frame hM l15,
    loadVal_frame hM l16, loadVal_frame hM l17, loadVal_frame hM l18⟩

public theorem vkst_march_aabb_bv_iff (cfg : VkstMarchCfgModel) (x y z : Int)
    (hXmn : vkstInCoord cfg.xmin) (hYmn : vkstInCoord cfg.ymin) (hZmn : vkstInCoord cfg.zmin)
    (hXmx : vkstInCoord cfg.xmax) (hYmx : vkstInCoord cfg.ymax) (hZmx : vkstInCoord cfg.zmax)
    (hq1 : 1 ≤ cfg.pStart.q) (hq2 : cfg.pStart.q ≤ vkstMaxQ)
    (hx : vkstInI64 x) (hy : vkstInI64 y) (hz : vkstInI64 z) :
    let qi : Int := (cfg.pStart.q : Int)
    let xlo := BitVec.ofInt 64 (cfg.xmin * qi); let xhi := BitVec.ofInt 64 (cfg.xmax * qi)
    let ylo := BitVec.ofInt 64 (cfg.ymin * qi); let yhi := BitVec.ofInt 64 (cfg.ymax * qi)
    let zlo := BitVec.ofInt 64 (cfg.zmin * qi); let zhi := BitVec.ofInt 64 (cfg.zmax * qi)
    let outOfBox :=
      (BitVec.ofInt 64 x).slt xlo = true ∨ xhi.slt (BitVec.ofInt 64 x) = true ∨
      (BitVec.ofInt 64 y).slt ylo = true ∨ yhi.slt (BitVec.ofInt 64 y) = true ∨
      (BitVec.ofInt 64 z).slt zlo = true ∨ zhi.slt (BitVec.ofInt 64 z) = true
    (outOfBox ↔ vkstInAabbQB cfg x y z = false) ∧
    (¬ outOfBox ↔ vkstInAabbQB cfg x y z = true) := by
  dsimp only
  unfold vkstInCoord vkstCoordBound at hXmn hYmn hZmn hXmx hYmx hZmx
  unfold vkstMaxQ at hq2
  have hB : ∀ {c : Int}, -16384 ≤ c ∧ c ≤ 16384 → vkstInI64 (c * (cfg.pStart.q : Int)) :=
    fun {c} hc => by
    have := vkst_int_mul_bound (a := c) (b := (cfg.pStart.q : Int)) (A := 16384) (B := 256) (by
      omega) (by omega)
    constructor <;> omega
  rw [vkst_bv64_slt_iff hx (hB hXmn), vkst_bv64_slt_iff (hB hXmx) hx,
    vkst_bv64_slt_iff hy (hB hYmn), vkst_bv64_slt_iff (hB hYmx) hy,
    vkst_bv64_slt_iff hz (hB hZmn), vkst_bv64_slt_iff (hB hZmx) hz]
  unfold vkstInAabbQB; dsimp only
  constructor
  · rw [Bool.eq_false_iff, Ne]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

public theorem vkst_march_dist2_bv (dx dy dz : Int)
    (hx : -(2 ^ 25 : Int) ≤ dx ∧ dx ≤ 2 ^ 25)
    (hy : -(2 ^ 25 : Int) ≤ dy ∧ dy ≤ 2 ^ 25)
    (hz : -(2 ^ 25 : Int) ≤ dz ∧ dz ≤ 2 ^ 25) :
    (BitVec.ofInt 64 dx * BitVec.ofInt 64 dx + BitVec.ofInt 64 dy * BitVec.ofInt 64 dy +
      BitVec.ofInt 64 dz * BitVec.ofInt 64 dz).toNat =
      (dx * dx + dy * dy + dz * dz).toNat := by
  have h1 := vkst_int_mul_bound hx hx
  have h2 := vkst_int_mul_bound hy hy
  have h3 := vkst_int_mul_bound hz hz
  have hsq : ∀ v : Int, 0 ≤ v * v := fun v => by
    by_cases h : 0 ≤ v
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hnn1 := hsq dx; have hnn2 := hsq dy; have hnn3 := hsq dz
  simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]

public theorem vkst_march_inScaled_of_aabb {cfg : VkstMarchCfgModel} {x y z : Int}
    (hXmn : vkstInCoord cfg.xmin) (hYmn : vkstInCoord cfg.ymin) (hZmn : vkstInCoord cfg.zmin)
    (hXmx : vkstInCoord cfg.xmax) (hYmx : vkstInCoord cfg.ymax) (hZmx : vkstInCoord cfg.zmax)
    (hBox : vkstInAabbQB cfg x y z = true) :
    vkstInScaledQ cfg.pStart.q x ∧ vkstInScaledQ cfg.pStart.q y ∧ vkstInScaledQ cfg.pStart.q z := by
  unfold vkstInAabbQB at hBox; dsimp only at hBox
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBox
  unfold vkstInCoord vkstCoordBound at hXmn hYmn hZmn hXmx hYmx hZmx
  unfold vkstInScaledQ vkstCoordBound
  have h1 := Int.mul_le_mul_of_nonneg_right hXmn.1 (Int.natCast_nonneg cfg.pStart.q)
  have h2 := Int.mul_le_mul_of_nonneg_right hXmx.2 (Int.natCast_nonneg cfg.pStart.q)
  have h3 := Int.mul_le_mul_of_nonneg_right hYmn.1 (Int.natCast_nonneg cfg.pStart.q)
  have h4 := Int.mul_le_mul_of_nonneg_right hYmx.2 (Int.natCast_nonneg cfg.pStart.q)
  have h5 := Int.mul_le_mul_of_nonneg_right hZmn.1 (Int.natCast_nonneg cfg.pStart.q)
  have h6 := Int.mul_le_mul_of_nonneg_right hZmx.2 (Int.natCast_nonneg cfg.pStart.q)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

public theorem vkst_march_idx_ptr {base k : BitVec 64} (hk : k.toNat < 2 ^ 58) :
    base + k * 32#64 = base + BitVec.ofNat 64 (32 * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
    vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

#assert_std3 vkst_march_out_split102
#assert_std3 vkst_march_out_fold94
#assert_std3 vkst_march_nout_split46
#assert_std3 vkst_word64Slots_of_newtonOutAt
#assert_std3 vkst_march_store_pt_one
#assert_std3 vkst_march_ncfg_cells_to_slots
#assert_std3 vkst_march_ncfg_ro
#assert_std3 vkst_march_cfg_ro_frame
#assert_std3 vkst_march_aabb_bv_iff
#assert_std3 vkst_march_dist2_bv
#assert_std3 vkst_march_inScaled_of_aabb
#assert_std3 vkst_march_idx_ptr


/-! ## 5. O(1) Marcher Combinators & Memory Helpers -/

public theorem vkst_mc_load64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {n : Nat} {k : Val i64 → Expr Val Cont [i64]}
    (hLd : loadVal m i64 (p + BitVec.ofNat 64 n) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .load i64 (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨v, hLd, hk⟩

public theorem vkst_mc_load64_0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hLd : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (.var p) k) m := ⟨v, hLd, hk⟩

public theorem vkst_mc_store64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p val : BitVec 64} {n : Nat} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 (p + BitVec.ofNat 64 n))
    (hk : wp Γ Q X k (storeMem m i64 (p + BitVec.ofNat 64 n) val)) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .store (t := i64) (.var val) (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨hOk, hk⟩

public theorem vkst_mc_store64_off_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {n v : Nat} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 (p + BitVec.ofNat 64 n))
    (hk : wp Γ Q X k (storeMem m i64 (p + BitVec.ofNat 64 n) (BitVec.ofNat 64 v))) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .store (t := i64) (.imm (OfNat.ofNat v)) (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨hOk, hk⟩

public theorem vkst_mc_store64_0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p val : BitVec 64} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p val)) :
    wp Γ Q X (.store (t := i64) (.var val) (.var p) k) m := ⟨hOk, hk⟩

public theorem vkst_mc_ret_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} (hQ : Q (BitVec.ofNat 64 n, ()) m) :
    wp Γ Q X (.ret (.imm (OfNat.ofNat n), ())) m := hQ

public theorem vkst_mc_add_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m := hk

public theorem vkst_mc_add_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m := hk

public theorem vkst_mc_sub_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var a, .var b, ())) k) m := hk

public theorem vkst_mc_sub_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.imm a, .var b, ())) k) m := hk

public theorem vkst_mc_mul_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var a, .var b, ())) k) m := hk

public theorem vkst_mc_mul_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var a, .imm b, ())) k) m := hk

public theorem vkst_mc_mul_ii {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm a, .imm b, ())) k) m := hk

public theorem vkst_mc_cmp_vi_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .imm b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

public theorem vkst_mc_cmp_vv_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .var b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

public theorem vkst_mc_while_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64] → Expr Val Cont [i64]} {st : BitVec 64}
    (h : wp Γ Q X (body (st, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (st, ())) m := h

public theorem vkst_mc_join0_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [] → Expr Val Cont [i64]} (h : wp Γ Q X (body ()) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here ()) m := h

public theorem vkst_mc_join3_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64, i64, i64] → Expr Val Cont [i64]} {a b c : BitVec 64}
    (h : wp Γ Q X (body (a, b, c, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (a, b, c, ())) m := h

public theorem vkst_mc_stop_store2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pInfo step : BitVec 64} {sr rc : Nat}
    (hOk0 : storeOk m i64 pInfo)
    (hOk1 : storeOk (storeMem m i64 pInfo (step + 1#64)) i64 (pInfo + 8#64))
    (hQ : Q (BitVec.ofNat 64 rc, ())
      (storeMem (storeMem m i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) (BitVec.ofNat 64 sr))) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var step, .imm (OfNat.ofNat 1), ())) fun vN =>
      .store (t := i64) (.var vN.1) (.var pInfo)
      (.let_ (Op.mk (.add i64) (.var pInfo, .imm (OfNat.ofNat 8), ())) fun vA =>
        .store (t := i64) (.imm (OfNat.ofNat sr)) (.var vA.1)
        (.ret (.imm (OfNat.ofNat rc), ())))) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]
  exact ⟨hOk0, hOk1, hQ⟩

public theorem vkst_mc_call_check_surf {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {s : VkabSurfModel} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec)
    (hpNe : p ≠ 0#64) (hs : VkstSurfRoAt p s m)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ↔ VkabSurfValid s) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "brep_vkst_check_surf" (.var p, ()) k) m := by
  apply wp_call_of_spec; apply hChk
  dsimp only [vals, Arg.val, vkstCheckSurfSpec]; rw [ite_eq_right hpNe]
  exact ⟨s, hs, fun rc _ hIff => hk rc hIff⟩

public theorem vkst_mc_aabb_group {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {px py pz xlo xhi ylo yhi zlo zhi : BitVec 64}
    {eOut eIn : Expr Val Cont [i64]}
    (hOut : (px.slt xlo = true ∨ xhi.slt px = true ∨
      py.slt ylo = true ∨ yhi.slt py = true ∨
      pz.slt zlo = true ∨ zhi.slt pz = true) → wp Γ Q X eOut m)
    (hIn : ¬ (px.slt xlo = true ∨ xhi.slt px = true ∨
      py.slt ylo = true ∨ yhi.slt py = true ∨
      pz.slt zlo = true ∨ zhi.slt pz = true) → wp Γ Q X eIn m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eOut) Blocks.nil)
      (fun j => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var px, .var xlo, ())) fun c1 =>
        .jnz (.var c1.1) (.jump j.1 ())
        (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var px, .var xhi, ())) fun c2 =>
          .jnz (.var c2.1) (.jump j.1 ())
          (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var py, .var ylo, ())) fun c3 =>
            .jnz (.var c3.1) (.jump j.1 ())
            (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var py, .var yhi, ())) fun c4 =>
              .jnz (.var c4.1) (.jump j.1 ())
              (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var pz, .var zlo, ())) fun c5 =>
                .jnz (.var c5.1) (.jump j.1 ())
                (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var pz, .var zhi, ())) fun c6 =>
                  .jnz (.var c6.1) (.jump j.1 ()) eIn))))))) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  intro J hJ
  have hStep := hJ.1 () m
  refine ⟨fun h1 => hStep (hOut (Or.inl h1)), fun h1 =>
    ⟨fun h2 => hStep (hOut (Or.inr (Or.inl h2))), fun h2 =>
    ⟨fun h3 => hStep (hOut (Or.inr (Or.inr (Or.inl h3)))), fun h3 =>
    ⟨fun h4 => hStep (hOut (Or.inr (Or.inr (Or.inr (Or.inl h4))))), fun h4 =>
    ⟨fun h5 => hStep (hOut (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))), fun h5 =>
    ⟨fun h6 => hStep (hOut (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))), fun h6 =>
      hIn (by rintro (h | h | h | h | h | h) <;> simp_all)⟩⟩⟩⟩⟩⟩

public theorem vkst_mc_aabb_ret6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {px py pz xlo xhi ylo yhi zlo zhi : BitVec 64} {eIn : Expr Val Cont [i64]}
    (hOut : (px.slt xlo = true ∨ xhi.slt px = true ∨
      py.slt ylo = true ∨ yhi.slt py = true ∨
      pz.slt zlo = true ∨ zhi.slt pz = true) → Q (6#64, ()) m)
    (hIn : ¬ (px.slt xlo = true ∨ xhi.slt px = true ∨
      py.slt ylo = true ∨ yhi.slt py = true ∨
      pz.slt zlo = true ∨ zhi.slt pz = true) → wp Γ Q X eIn m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var px, .var xlo, ())) fun c1 =>
      .jnz (.var c1.1) (.ret (.imm 6, ()))
      (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var px, .var xhi, ())) fun c2 =>
        .jnz (.var c2.1) (.ret (.imm 6, ()))
        (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var py, .var ylo, ())) fun c3 =>
          .jnz (.var c3.1) (.ret (.imm 6, ()))
          (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var py, .var yhi, ())) fun c4 =>
            .jnz (.var c4.1) (.ret (.imm 6, ()))
            (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var pz, .var zlo, ())) fun c5 =>
              .jnz (.var c5.1) (.ret (.imm 6, ()))
              (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var pz, .var zhi, ())) fun c6 =>
                .jnz (.var c6.1) (.ret (.imm 6, ())) eIn)))))) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h1 => hOut (Or.inl h1), fun h1 =>
    ⟨fun h2 => hOut (Or.inr (Or.inl h2)), fun h2 =>
    ⟨fun h3 => hOut (Or.inr (Or.inr (Or.inl h3))), fun h3 =>
    ⟨fun h4 => hOut (Or.inr (Or.inr (Or.inr (Or.inl h4)))), fun h4 =>
    ⟨fun h5 => hOut (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))), fun h5 =>
    ⟨fun h6 => hOut (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))), fun h6 =>
      hIn (by rintro (h | h | h | h | h | h) <;> simp_all)⟩⟩⟩⟩⟩⟩

public theorem vkst_mc_qscale_bnd {q k : Nat} (hq1 : 1 ≤ q) (hq2 : q ≤ vkstMaxQ)
    (hk : k ≤ vkabSurfTorus) : 1 ≤ vkcbQScale k q ∧ vkcbQScale k q ≤ 2 ^ 32 := by
  unfold vkstMaxQ at hq2; unfold vkabSurfTorus at hk
  have h2 := Nat.mul_le_mul hq2 hq2; have h4 := Nat.mul_le_mul h2 h2
  have hp2 := Nat.mul_pos hq1 hq1
  have hp4 := Nat.mul_pos hp2 hp2
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    (unfold vkcbQScale vkabSurfPlane vkabSurfTorus; split <;> (try split) <;> exact ⟨by omega,
      by omega⟩)


#assert_std3 vkst_mc_load64_off
#assert_std3 vkst_mc_load64_0
#assert_std3 vkst_mc_store64_off
#assert_std3 vkst_mc_store64_off_imm
#assert_std3 vkst_mc_store64_0
#assert_std3 vkst_mc_ret_imm
#assert_std3 vkst_mc_add_vi
#assert_std3 vkst_mc_add_vv
#assert_std3 vkst_mc_sub_vv
#assert_std3 vkst_mc_sub_iv
#assert_std3 vkst_mc_mul_vv
#assert_std3 vkst_mc_mul_vi
#assert_std3 vkst_mc_mul_ii
#assert_std3 vkst_mc_cmp_vi_jnz
#assert_std3 vkst_mc_cmp_vv_jnz
#assert_std3 vkst_mc_while_head
#assert_std3 vkst_mc_join0_head
#assert_std3 vkst_mc_join3_head
#assert_std3 vkst_mc_stop_store2
#assert_std3 vkst_mc_call_check_surf
#assert_std3 vkst_mc_aabb_group
#assert_std3 vkst_mc_aabb_ret6
#assert_std3 vkst_mc_qscale_bnd

public theorem vkst_march_word64Slots_of_tangentOutAt {p : BitVec 64} {o : VkstTangentOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkstTangentOutAt p o ⋆ R) m) : (VkstWord64Slots p 38 ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, hO, hR⟩ := sep_iff.mp hm
  rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC⟩
  have h1 : (cell64 p (BitVec.ofInt 64 o.gax) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 o.gay) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 o.gaz) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 o.gbx) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 o.gby) ⋆ cell64 (p + 40#64) (BitVec.ofInt 64 o.gbz) ⋆
      cell64 (p + 48#64) (BitVec.ofInt 64 o.tx) ⋆ cell64 (p + 56#64) (BitVec.ofInt 64 o.ty) ⋆
      cell64 (p + 64#64) (BitVec.ofInt 64 o.tz) ⋆ VkstI128At (p + 72#64) o.normSq ⋆
      cell64 (p + 88#64) (BitVec.ofNat 64 o.status) ⋆
      cell64 (p + 96#64) (BitVec.ofNat 64 o.gaScale) ⋆
      cell64 (p + 104#64) (BitVec.ofNat 64 o.gbScale) ⋆
      VkstWord64Slots (p + 112#64) 24 ⋆ R) m := by
    have := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, hR⟩; fperm this
  have s0 := vkst_word64Slots_of_cell64 (fperm% h1 : (cell64 p _ ⋆ _) m)
  have s1 := vkst_word64Slots_of_cell64 (fperm% s0 : (cell64 (p + 8#64) _ ⋆ _) m)
  have s2 := vkst_word64Slots_of_cell64 (fperm% s1 : (cell64 (p + 16#64) _ ⋆ _) m)
  have s3 := vkst_word64Slots_of_cell64 (fperm% s2 : (cell64 (p + 24#64) _ ⋆ _) m)
  have s4 := vkst_word64Slots_of_cell64 (fperm% s3 : (cell64 (p + 32#64) _ ⋆ _) m)
  have s5 := vkst_word64Slots_of_cell64 (fperm% s4 : (cell64 (p + 40#64) _ ⋆ _) m)
  have s6 := vkst_word64Slots_of_cell64 (fperm% s5 : (cell64 (p + 48#64) _ ⋆ _) m)
  have s7 := vkst_word64Slots_of_cell64 (fperm% s6 : (cell64 (p + 56#64) _ ⋆ _) m)
  have s8 := vkst_word64Slots_of_cell64 (fperm% s7 : (cell64 (p + 64#64) _ ⋆ _) m)
  have s9 := vkst_word64Slots_of_i128At (fperm% s8 : (VkstI128At (p + 72#64) _ ⋆ _) m)
  have s10 := vkst_word64Slots_of_cell64 (fperm% s9 : (cell64 (p + 88#64) _ ⋆ _) m)
  have s11 := vkst_word64Slots_of_cell64 (fperm% s10 : (cell64 (p + 96#64) _ ⋆ _) m)
  have s12 := vkst_word64Slots_of_cell64 (fperm% s11 : (cell64 (p + 104#64) _ ⋆ _) m)
  have a0 := vkst_word64Slots_append p 1 37
  have a1 := vkst_word64Slots_append (p + 8#64) 1 36
  have a2 := vkst_word64Slots_append (p + 16#64) 1 35
  have a3 := vkst_word64Slots_append (p + 24#64) 1 34
  have a4 := vkst_word64Slots_append (p + 32#64) 1 33
  have a5 := vkst_word64Slots_append (p + 40#64) 1 32
  have a6 := vkst_word64Slots_append (p + 48#64) 1 31
  have a7 := vkst_word64Slots_append (p + 56#64) 1 30
  have a8 := vkst_word64Slots_append (p + 64#64) 1 29
  have a9 := vkst_word64Slots_append (p + 72#64) 2 27
  have a10 := vkst_word64Slots_append (p + 88#64) 1 26
  have a11 := vkst_word64Slots_append (p + 96#64) 1 25
  have a12 := vkst_word64Slots_append (p + 104#64) 1 24
  simp only [BitVec.add_assoc] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  change VkstWord64Slots p 38 =
    (VkstWord64Slots p 1 ⋆ VkstWord64Slots (p + 8#64) 37) at a0
  change VkstWord64Slots (p + 8#64) 37 =
    (VkstWord64Slots (p + 8#64) 1 ⋆ VkstWord64Slots (p + 16#64) 36) at a1
  change VkstWord64Slots (p + 16#64) 36 =
    (VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p + 24#64) 35) at a2
  change VkstWord64Slots (p + 24#64) 35 =
    (VkstWord64Slots (p + 24#64) 1 ⋆ VkstWord64Slots (p + 32#64) 34) at a3
  change VkstWord64Slots (p + 32#64) 34 =
    (VkstWord64Slots (p + 32#64) 1 ⋆ VkstWord64Slots (p + 40#64) 33) at a4
  change VkstWord64Slots (p + 40#64) 33 =
    (VkstWord64Slots (p + 40#64) 1 ⋆ VkstWord64Slots (p + 48#64) 32) at a5
  change VkstWord64Slots (p + 48#64) 32 =
    (VkstWord64Slots (p + 48#64) 1 ⋆ VkstWord64Slots (p + 56#64) 31) at a6
  change VkstWord64Slots (p + 56#64) 31 =
    (VkstWord64Slots (p + 56#64) 1 ⋆ VkstWord64Slots (p + 64#64) 30) at a7
  change VkstWord64Slots (p + 64#64) 30 =
    (VkstWord64Slots (p + 64#64) 1 ⋆ VkstWord64Slots (p + 72#64) 29) at a8
  change VkstWord64Slots (p + 72#64) 29 =
    (VkstWord64Slots (p + 72#64) 2 ⋆ VkstWord64Slots (p + 88#64) 27) at a9
  change VkstWord64Slots (p + 88#64) 27 =
    (VkstWord64Slots (p + 88#64) 1 ⋆ VkstWord64Slots (p + 96#64) 26) at a10
  change VkstWord64Slots (p + 96#64) 26 =
    (VkstWord64Slots (p + 96#64) 1 ⋆ VkstWord64Slots (p + 104#64) 25) at a11
  change VkstWord64Slots (p + 104#64) 25 =
    (VkstWord64Slots (p + 104#64) 1 ⋆ VkstWord64Slots (p + 112#64) 24) at a12
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]; fperm s12

public theorem vkst_newton_loop_rc_cases (sa sb : VkabSurfModel) (cfg : VkstNewtonCfgModel) :
    ∀ fuel it cur lastOut,
      (vkstNewtonLoop sa sb cfg fuel it cur lastOut).1 = vkstOk ∨
      (vkstNewtonLoop sa sb cfg fuel it cur lastOut).1 = vkstErrDegenerate ∨
      (vkstNewtonLoop sa sb cfg fuel it cur lastOut).1 = vkstErrCertFail
  | 0, _, _, _ => Or.inr (Or.inr rfl)
  | fuel + 1, it, cur, lastOut => by
    unfold vkstNewtonLoop; dsimp only
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr rfl)
      · split
        · exact Or.inr (Or.inl rfl)
        · split
          · exact Or.inr (Or.inr rfl)
          · split
            · exact Or.inl rfl
            · exact vkst_newton_loop_rc_cases sa sb cfg fuel _ _ _

public theorem vkst_newton_eval_rc_cases (sa sb : VkabSurfModel) (p0 : VkstRatPt3Model)
    (cfg : VkstNewtonCfgModel) :
    (vkstNewtonProjectEval sa sb p0 cfg).1 = vkstOk ∨
    (vkstNewtonProjectEval sa sb p0 cfg).1 = vkstErrDegenerate ∨
    (vkstNewtonProjectEval sa sb p0 cfg).1 = vkstErrCertFail :=
  vkst_newton_loop_rc_cases sa sb cfg cfg.maxIters 0 p0 default

public theorem vkst_march_finish_stop {Q : Post [i64]} {sa sb : VkabSurfModel}
    {cfg : VkstMarchCfgModel} {acc : List VkstRatPt3Model} {ltx lty ltz : Int}
    {pPts pInfo step : BitVec 64} {R : Mem 64 → Prop} {mR mX : Mem 64}
    {rc sr : Nat}
    (hRmR : R mR) (hms2 : cfg.maxSteps ≤ vkstMaxSteps) (hStepLe : step.toNat ≤ cfg.maxSteps)
    (hltx64 : vkstInI64 ltx) (hlty64 : vkstInI64 lty) (hltz64 : vkstInI64 ltz)
    (hStep1Bv : step + 1#64 = BitVec.ofNat 64 (step.toNat + 1)) (hsr64 : sr < 2 ^ 64)
    (hEqEv : (rc, acc, ⟨step.toNat + 1, sr, ltx, lty, ltz, 0, 0, 0⟩) = vkstMarchSsiEval sa sb cfg)
    (hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
        VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
        VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hmX : (VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆
      cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) mX) :
    storeOk mX i64 pInfo ∧
    storeOk (storeMem mX i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) ∧
    Q (BitVec.ofNat 64 rc, ())
      (storeMem (storeMem mX i64 pInfo (step + 1#64)) i64 (pInfo + 8#64)
        (BitVec.ofNat 64 sr)) := by
  let ncfg : VkstNewtonCfgModel :=
    ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
  obtain ⟨okN, mN⟩ := vkst_word64Slots_one_store (step + 1#64)
    (fperm% hmX : (VkstWord64Slots pInfo 1 ⋆ _) mX)
  obtain ⟨okS, mS⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 sr)
    (fperm% mN : (VkstWord64Slots (pInfo + 8#64) 1 ⋆ _) _)
  refine ⟨okN, okS, ?_⟩
  have hP := hFinalPost.val; rw [← hEqEv] at hP; dsimp only at hP; apply hP
  have hNcfgSl := vkst_march_ncfg_cells_to_slots (p := pInfo + 368#64) (c := ncfg)
    (by simp only [BitVec.add_assoc]; fperm mS)
  rw [hStep1Bv] at hNcfgSl
  have h94 : ((cell64 pInfo (BitVec.ofNat 64 (step.toNat + 1)) ⋆
      cell64 (pInfo + 8#64) (BitVec.ofNat 64 sr) ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 94) ⋆
      (VkstRatPt3ArrayAt pPts acc ⋆
       VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length))
         (cfg.outCap - acc.length) ⋆ Eq mR))
      (storeMem (storeMem mX i64 pInfo (BitVec.ofNat 64 (step.toNat + 1))) i64
        (pInfo + 8#64) (BitVec.ofNat 64 sr)) := by
    rw [vkst_march_out_fold94 pInfo]; fperm hNcfgSl
  obtain ⟨mOa, mOb, huO, hdjO, hOC, hOR⟩ := sep_iff.mp h94
  have hOutAt : VkstMarchOutAt pInfo ⟨step.toNat + 1, sr, ltx, lty, ltz, 0, 0, 0⟩ mOa :=
    ⟨by dsimp only; unfold vkstMaxSteps at hms2; omega, hsr64, hltx64, hlty64, hltz64,
      by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, hOC⟩
  have hAll := sep_iff.mpr ⟨mOa, mOb, huO, hdjO, hOutAt, hOR⟩
  obtain ⟨mFa, mFb, huF, hdjF, hFS, rfl⟩ := sep_iff.mp (fperm% hAll : (_ ⋆ Eq mR) _)
  rw [hStep1Bv]; have := sep_iff.mpr ⟨mFa, mR, huF, hdjF, hFS, hRmR⟩; fperm this

public theorem vkst_march_closed_finish {Q : Post [i64]} {sa sb : VkabSurfModel}
    {cfg : VkstMarchCfgModel} {acc' : List VkstRatPt3Model} {ltx' lty' ltz' : Int}
    {pPts pInfo step : BitVec 64} {R : Mem 64 → Prop} {mR mX : Mem 64}
    (hRmR : R mR) (hms2 : cfg.maxSteps ≤ vkstMaxSteps) (hStepLt : step.toNat < cfg.maxSteps)
    (hltx'64 : vkstInI64 ltx') (hlty'64 : vkstInI64 lty') (hltz'64 : vkstInI64 ltz')
    (hStep2Bv : step + 1#64 + 1#64 = BitVec.ofNat 64 (step.toNat + 2))
    (hEqEv : (vkstOk, acc', ⟨step.toNat + 2, vkstStopClosedLoop, ltx', lty', ltz', 1, 0, 0⟩) =
      vkstMarchSsiEval sa sb cfg)
    (hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
        VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
        VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hmX : (cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz') ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty') ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx') ⋆
      VkstRatPt3ArrayAt pPts acc' ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc'.length)) (cfg.outCap - acc'.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) mX) :
    storeOk mX i64 pInfo ∧
    storeOk (storeMem mX i64 pInfo (step + 1#64 + 1#64)) i64 (pInfo + 8#64) ∧
    storeOk (storeMem (storeMem mX i64 pInfo (step + 1#64 + 1#64)) i64 (pInfo + 8#64) 1#64)
      i64 (pInfo + 40#64) ∧
    Q (1#64, ()) (storeMem (storeMem (storeMem mX i64 pInfo (step + 1#64 + 1#64))
      i64 (pInfo + 8#64) 1#64) i64 (pInfo + 40#64) 1#64) := by
  let ncfg : VkstNewtonCfgModel :=
    ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
  have hCl40 := vkst_word64Slots_of_cell64 (fperm% hmX : (cell64 (pInfo + 40#64) _ ⋆ _) mX)
  obtain ⟨okC0, mC0⟩ := vkst_word64Slots_one_store (step + 1#64 + 1#64)
    (fperm% hCl40 : (VkstWord64Slots pInfo 1 ⋆ _) _)
  obtain ⟨okC1, mC1⟩ := vkst_word64Slots_one_store 1#64
    (fperm% mC0 : (VkstWord64Slots (pInfo + 8#64) 1 ⋆ _) _)
  obtain ⟨okC2, mC2⟩ := vkst_word64Slots_one_store 1#64
    (fperm% mC1 : (VkstWord64Slots (pInfo + 40#64) 1 ⋆ _) _)
  refine ⟨okC0, okC1, okC2, ?_⟩
  have hP := hFinalPost.val; rw [← hEqEv] at hP; dsimp only at hP; apply hP
  have hNcfgSl := vkst_march_ncfg_cells_to_slots (p := pInfo + 368#64) (c := ncfg)
    (by simp only [BitVec.add_assoc]; fperm mC2)
  rw [hStep2Bv] at hNcfgSl
  have h94 : ((cell64 pInfo (BitVec.ofNat 64 (step.toNat + 2)) ⋆ cell64 (pInfo + 8#64) 1#64 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx') ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty') ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz') ⋆ cell64 (pInfo + 40#64) 1#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 94) ⋆
      (VkstRatPt3ArrayAt pPts acc' ⋆
       VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc'.length))
         (cfg.outCap - acc'.length) ⋆ Eq mR))
      (storeMem (storeMem (storeMem mX i64 pInfo (BitVec.ofNat 64 (step.toNat + 2)))
        i64 (pInfo + 8#64) 1#64) i64 (pInfo + 40#64) 1#64) := by
    rw [vkst_march_out_fold94 pInfo]; fperm hNcfgSl
  obtain ⟨mOa, mOb, huO, hdjO, hOC, hOR⟩ := sep_iff.mp h94
  have hOutAt : VkstMarchOutAt pInfo ⟨step.toNat + 2, 1, ltx', lty', ltz', 1, 0, 0⟩ mOa :=
    ⟨by dsimp only; unfold vkstMaxSteps at hms2; omega, by dsimp only; decide,
      hltx'64, hlty'64, hltz'64, by dsimp only; decide, by dsimp only; decide,
      by dsimp only; decide, hOC⟩
  have hAll := sep_iff.mpr ⟨mOa, mOb, huO, hdjO, hOutAt, hOR⟩
  obtain ⟨mFa, mFb, huF, hdjF, hFS, rfl⟩ := sep_iff.mp (fperm% hAll : (_ ⋆ Eq mR) _)
  rw [hStep2Bv]; have := sep_iff.mpr ⟨mFa, mR, huF, hdjF, hFS, hRmR⟩; fperm this

public theorem vkst_march_tanvec_ro {p : BitVec 64} {tout : VkstTangentOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstTangentOutAt p tout ⋆ R) m) :
    VkstTangentVecRoAt p tout.tx tout.ty tout.tz m := by
  obtain ⟨ma, mb, hu, hdj, hTO, _⟩ := sep_iff.mp hm
  have h0 : (_ ⋆ fun _ => True) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, hTO.2.2.2.2.2.2.2.2.2.2.2.2, trivial⟩
  exact ⟨hTO.2.2.2.2.2.2.1, hTO.2.2.2.2.2.2.2.1, hTO.2.2.2.2.2.2.2.2.1,
    loadVal_cell64 (fperm% h0 : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 56#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 64#64) _ ⋆ _) m)⟩

public theorem vkst_march_tan_sign_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {pCfg : BitVec 64} {dirSgn tx ty tz : Int} {Jt : Cont [i64, i64, i64]}
    (hDir64 : vkstInI64 dirSgn)
    (hLd : loadVal m i64 (pCfg + 32#64) = some (BitVec.ofInt 64 dirSgn))
    (hJt : ∀ xs ml, (match xs with
      | (a, b, c, ()) => ml = m ∧
          a = BitVec.ofInt 64 (if dirSgn < 0 then -tx else tx) ∧
          b = BitVec.ofInt 64 (if dirSgn < 0 then -ty else ty) ∧
          c = BitVec.ofInt 64 (if dirSgn < 0 then -tz else tz)) → Jt xs ml) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var pCfg, .imm 32, ())) fun v109 =>
      .load i64 (.var v109.1) fun l110 =>
      .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l110, .imm 0, ())) fun v111 =>
      .jnz (.var v111.1)
        (.let_ (Op.mk (.sub i64) (.imm 0, .var (BitVec.ofInt 64 tx), ())) fun v112 =>
         .let_ (Op.mk (.sub i64) (.imm 0, .var (BitVec.ofInt 64 ty), ())) fun v113 =>
         .let_ (Op.mk (.sub i64) (.imm 0, .var (BitVec.ofInt 64 tz), ())) fun v114 =>
         .jump Jt (.var v112.1, .var v113.1, .var v114.1, ()))
        (.jump Jt (.var (BitVec.ofInt 64 tx), .var (BitVec.ofInt 64 ty),
          .var (BitVec.ofInt 64 tz), ()))) m := by
  with_reducible apply vkst_mc_load64_off hLd
  with_reducible apply vkst_mc_cmp_vi_jnz
  · intro hNegB
    have hNeg : dirSgn < 0 := by
      simp only [CmpOp.evalBits] at hNegB
      rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hNegB
      exact (vkst_bv64_slt_iff hDir64 ⟨by omega, by omega⟩).mp hNegB
    with_reducible apply vkst_mc_sub_iv
    with_reducible apply vkst_mc_sub_iv
    with_reducible apply vkst_mc_sub_iv
    exact hJt _ m ⟨rfl, by rw [ite_eq_left hNeg, vkst_bv64_neg_ofInt]; rfl,
      by rw [ite_eq_left hNeg, vkst_bv64_neg_ofInt]; rfl,
      by rw [ite_eq_left hNeg, vkst_bv64_neg_ofInt]; rfl⟩
  · intro hPosB
    have hPos : ¬ dirSgn < 0 := fun hNeg => by
      simp only [CmpOp.evalBits] at hPosB
      rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hPosB
      have := (vkst_bv64_slt_iff hDir64 ⟨by omega, by omega⟩).mpr hNeg
      rw [hPosB] at this; exact Bool.noConfusion this
    exact hJt _ m ⟨rfl, by rw [ite_eq_right hPos]; rfl,
      by rw [ite_eq_right hPos]; rfl, by rw [ite_eq_right hPos]; rfl⟩

public theorem vkst_march_nrc_fail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m3 : Mem 64}
    {pInfo step : BitVec 64} {nrc : Nat} {eOk : Expr Val Cont [i64]}
    (hNrcOk : nrc ≠ vkstOk) (hNrc64 : nrc < 2 ^ 64)
    (hDeg : nrc = vkstErrDegenerate →
      storeOk m3 i64 pInfo ∧
      storeOk (storeMem m3 i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) ∧
      Q (1#64, ()) (storeMem (storeMem m3 i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) 3#64))
    (hOther : nrc ≠ vkstErrDegenerate →
      storeOk m3 i64 pInfo ∧
      storeOk (storeMem m3 i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) ∧
      Q (1#64, ()) (storeMem (storeMem m3 i64 pInfo (step + 1#64)) i64 (pInfo + 8#64) 5#64)) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var (BitVec.ofNat 64 nrc), .imm 3, ()))
      fun v5 => .jnz (.var v5.1)
        (.let_ (Op.mk (.add i64) (.var step, .imm 1, ())) fun v6 =>
          .store (t := i64) (.var v6.1) (.var pInfo)
          (.let_ (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v7 =>
            .store (t := i64) (.imm 3) (.var v7.1) (.ret (.imm 1, ()))))
        (.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var (BitVec.ofNat 64 nrc), .imm 1, ()))
          fun v8 => .jnz (.var v8.1)
            (.let_ (Op.mk (.add i64) (.var step, .imm 1, ())) fun v9 =>
              .store (t := i64) (.var v9.1) (.var pInfo)
              (.let_ (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v10 =>
                .store (t := i64) (.imm 5) (.var v10.1) (.ret (.imm 1, ()))))
            eOk)) m3 := by
  with_reducible apply vkst_mc_cmp_vi_jnz
  · intro hDegB
    simp only [CmpOp.evalBits] at hDegB
    have hD : nrc = vkstErrDegenerate := by
      have := congrArg BitVec.toNat (of_decide_eq_true hDegB)
      rw [vkst_bv64_ofNat_toNat hNrc64, show (3 : BitVec 64).toNat = 3 from rfl] at this; exact this
    obtain ⟨okN, okS, hDone⟩ := hDeg hD
    exact vkst_mc_stop_store2 okN okS hDone
  · intro hNdegB
    simp only [CmpOp.evalBits] at hNdegB
    have hNd : nrc ≠ vkstErrDegenerate := fun h => of_decide_eq_false hNdegB (by rw [h]; rfl)
    with_reducible apply vkst_mc_cmp_vi_jnz
    · intro _
      obtain ⟨okN, okS, hDone⟩ := hOther hNd
      exact vkst_mc_stop_store2 okN okS hDone
    · intro hEq1B
      simp only [CmpOp.evalBits] at hEq1B
      have := congrArg BitVec.toNat (Decidable.of_not_not (of_decide_eq_false hEq1B))
      rw [vkst_bv64_ofNat_toNat hNrc64, show (1 : BitVec 64).toNat = 1 from rfl] at this
      exact absurd this hNrcOk

public theorem vkst_march_m3back_of_nout {pPts pInfo : BitVec 64} {cfg : VkstMarchCfgModel}
    {acc : List VkstRatPt3Model} {ltx lty ltz : Int} {nout : VkstNewtonOutModel}
    {tout : VkstTangentOutModel} {pred : VkstRatPt3Model} {mR m3 : Mem 64}
    (hm3 : (VkstNewtonOutAt (pInfo + 416#64) nout ⋆ VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstTangentOutAt (pInfo + 64#64) tout ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstRatPt3At (pInfo + 784#64) pred ⋆ Eq mR) m3) :
    (VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) m3 := by
  have s1 := vkst_word64Slots_of_newtonOutAt
    (fperm% hm3 : (VkstNewtonOutAt (pInfo + 416#64) _ ⋆ _) m3)
  have s2 := vkst_march_word64Slots_of_tangentOutAt
    (fperm% s1 : (VkstTangentOutAt (pInfo + 64#64) _ ⋆ _) m3)
  have s3 := vkst_word64Slots_of_ratPt3At (fperm% s2 : (VkstRatPt3At (pInfo + 784#64) _ ⋆ _) m3)
  fperm s3

public theorem vkst_march_m3back_of_slots {pPts pInfo : BitVec 64} {cfg : VkstMarchCfgModel}
    {acc : List VkstRatPt3Model} {ltx lty ltz : Int}
    {tout : VkstTangentOutModel} {pred : VkstRatPt3Model} {mR m3 : Mem 64}
    (hm3 : (VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstTangentOutAt (pInfo + 64#64) tout ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstRatPt3At (pInfo + 784#64) pred ⋆ Eq mR) m3) :
    (VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) m3 := by
  have s2 := vkst_march_word64Slots_of_tangentOutAt
    (fperm% hm3 : (VkstTangentOutAt (pInfo + 64#64) _ ⋆ _) m3)
  have s3 := vkst_word64Slots_of_ratPt3At (fperm% s2 : (VkstRatPt3At (pInfo + 784#64) _ ⋆ _) m3)
  fperm s3

#assert_std3 vkst_march_word64Slots_of_tangentOutAt
#assert_std3 vkst_newton_loop_rc_cases
#assert_std3 vkst_newton_eval_rc_cases
#assert_std3 vkst_march_finish_stop
#assert_std3 vkst_march_closed_finish
#assert_std3 vkst_march_tanvec_ro
#assert_std3 vkst_march_tan_sign_wp
#assert_std3 vkst_march_nrc_fail_wp
#assert_std3 vkst_march_m3back_of_nout
#assert_std3 vkst_march_m3back_of_slots

public theorem vkst_march_closed_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel} {nout : VkstNewtonOutModel}
    {acc : List VkstRatPt3Model} {ltx' lty' ltz' : Int}
    {pPts pInfo step : BitVec 64} {Jc : Cont []} {R : Mem 64 → Prop} {mR mX : Mem 64}
    (hRmR : R mR) (hms2 : cfg.maxSteps ≤ vkstMaxSteps) (hStepLt : step.toNat < cfg.maxSteps)
    (hStep1 : (step + 1#64).toNat = step.toNat + 1)
    (hq2 : cfg.pStart.q ≤ vkstMaxQ) (hctsLe : cfg.closeTolSq ≤ vkstMaxStepSq)
    (hNxtQ : nout.pOut.q = cfg.pStart.q)
    (hStartSc : vkstInScaledQ cfg.pStart.q cfg.pStart.xQ ∧
      vkstInScaledQ cfg.pStart.q cfg.pStart.yQ ∧ vkstInScaledQ cfg.pStart.q cfg.pStart.zQ)
    (hNxtSc : vkstInScaledQ cfg.pStart.q nout.pOut.xQ ∧
      vkstInScaledQ cfg.pStart.q nout.pOut.yQ ∧ vkstInScaledQ cfg.pStart.q nout.pOut.zQ)
    (hltx'64 : vkstInI64 ltx') (hlty'64 : vkstInI64 lty') (hltz'64 : vkstInI64 ltz')
    (hLoopEq : (match (if 3 ≤ step.toNat + 1 then
      let cx := nout.pOut.xQ - cfg.pStart.xQ
      let cy := nout.pOut.yQ - cfg.pStart.yQ
      let cz := nout.pOut.zQ - cfg.pStart.zQ
      let cd2 := (cx * cx + cy * cy + cz * cz).toNat
      if cd2 ≤ cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q) then
        Sum.inl (vkstOk, acc ++ [nout.pOut],
          ⟨step.toNat + 2, vkstStopClosedLoop, ltx', lty', ltz', 1, 0, 0⟩)
      else Sum.inr (acc ++ [nout.pOut], ltx', lty', ltz')
    else Sum.inr (acc ++ [nout.pOut], ltx', lty', ltz')) with
      | Sum.inl done => done
      | Sum.inr (acc', ltx'', lty'', ltz'') =>
          vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat + 1)
            acc' ltx'' lty'' ltz'') = vkstMarchSsiEval sa sb cfg)
    (hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
        VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
        VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hmX : (cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz') ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty') ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx') ⋆
      VkstRatPt3ArrayAt pPts (acc ++ [nout.pOut]) ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * (acc ++ [nout.pOut]).length))
        (cfg.outCap - (acc ++ [nout.pOut]).length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) mX)
    (hJc : ∀ xs ml, (ml = mX ∧
      vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat + 1)
        (acc ++ [nout.pOut]) ltx' lty' ltz' = vkstMarchSsiEval sa sb cfg) → Jc xs ml) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 Ty.bool rfl) (.var (step + 1#64), .imm 3, ()))
      fun v95 => .jnz (.var v95.1)
        (.let_ (Op.mk (.sub i64) (.var (BitVec.ofInt 64 nout.pOut.xQ),
          .var (BitVec.ofInt 64 cfg.pStart.xQ), ())) fun v96 =>
         .let_ (Op.mk (.sub i64) (.var (BitVec.ofInt 64 nout.pOut.yQ),
          .var (BitVec.ofInt 64 cfg.pStart.yQ), ())) fun v97 =>
         .let_ (Op.mk (.sub i64) (.var (BitVec.ofInt 64 nout.pOut.zQ),
          .var (BitVec.ofInt 64 cfg.pStart.zQ), ())) fun v98 =>
         .let_ (Op.mk (.mul i64) (.var v96.1, .var v96.1, ())) fun v99 =>
         .let_ (Op.mk (.mul i64) (.var v97.1, .var v97.1, ())) fun v100 =>
         .let_ (Op.mk (.add i64) (.var v99.1, .var v100.1, ())) fun v101 =>
         .let_ (Op.mk (.mul i64) (.var v98.1, .var v98.1, ())) fun v102 =>
         .let_ (Op.mk (.add i64) (.var v101.1, .var v102.1, ())) fun v103 =>
         .let_ (Op.mk (.cmp .ule i64 Ty.bool rfl) (.var v103.1,
           .var (BitVec.ofNat 64 (cfg.closeTolSq * (nout.pOut.q * nout.pOut.q))), ())) fun v104 =>
         .jnz (.var v104.1)
           (.let_ (Op.mk (.add i64) (.var (step + 1#64), .imm 1#64, ())) fun v105 =>
            .store (t := i64) (.var v105.1) (.var pInfo)
            (.let_ (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v106 =>
             .store (t := i64) (.imm 1#64) (.var v106.1)
             (.let_ (Op.mk (.add i64) (.var pInfo, .imm 40, ())) fun v107 =>
              .store (t := i64) (.imm 1#64) (.var v107.1) (.ret (.imm 1#64, ())))))
           (.jump Jc ()))
        (.jump Jc ())) mX := by
  with_reducible apply vkst_mc_cmp_vi_jnz
  · intro hGe3B
    simp only [CmpOp.evalBits] at hGe3B
    have hGe3 : 3 ≤ step.toNat + 1 := by
      have := of_decide_eq_true hGe3B
      rw [hStep1, show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
    rw [ite_eq_left hGe3] at hLoopEq
    let cx := nout.pOut.xQ - cfg.pStart.xQ
    let cy := nout.pOut.yQ - cfg.pStart.yQ
    let cz := nout.pOut.zQ - cfg.pStart.zQ
    have hcB : (-(2 ^ 25 : Int) ≤ cx ∧ cx ≤ 2 ^ 25) ∧
        (-(2 ^ 25 : Int) ≤ cy ∧ cy ≤ 2 ^ 25) ∧ (-(2 ^ 25 : Int) ≤ cz ∧ cz ≤ 2 ^ 25) := by
      unfold vkstInScaledQ vkstCoordBound at hStartSc hNxtSc; unfold vkstMaxQ at hq2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hcd2Bv := vkst_march_dist2_bv cx cy cz hcB.1 hcB.2.1 hcB.2.2
    have hCloseLimN :
        (BitVec.ofNat 64 (cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q))).toNat =
          cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q) := by
      apply vkst_bv64_ofNat_toNat
      unfold vkstMaxStepSq at hctsLe; unfold vkstMaxQ at hq2
      have hqq := Nat.mul_le_mul hq2 hq2; have := Nat.mul_le_mul hctsLe hqq; omega
    with_reducible apply vkst_mc_sub_vv
    with_reducible apply vkst_mc_sub_vv
    with_reducible apply vkst_mc_sub_vv
    rw [vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq]
    with_reducible apply vkst_mc_mul_vv; with_reducible apply vkst_mc_mul_vv
    with_reducible apply vkst_mc_add_vv; with_reducible apply vkst_mc_mul_vv
    with_reducible apply vkst_mc_add_vv
    with_reducible apply vkst_mc_cmp_vv_jnz
    · intro hClB
      simp only [CmpOp.evalBits] at hClB
      have hClLe : (cx * cx + cy * cy + cz * cz).toNat ≤
          cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q) := by
        have := of_decide_eq_true hClB
        dsimp only [cx, cy, cz] at hcd2Bv ⊢
        rw [hNxtQ, hcd2Bv, hCloseLimN] at this; exact this
      dsimp only [cx, cy, cz] at hClLe
      rw [ite_eq_left hClLe] at hLoopEq; dsimp only at hLoopEq
      have hStep2 : (step + 1#64 + 1#64).toNat = step.toNat + 2 := by
        have h2 := vkst_bv64_add1_toNat (x := step + 1#64)
          (by rw [hStep1]; unfold vkstMaxSteps at hms2; omega)
        rw [hStep1] at h2; exact h2
      have hStep2Bv : step + 1#64 + 1#64 = BitVec.ofNat 64 (step.toNat + 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [hStep2, vkst_bv64_ofNat_toNat (by unfold vkstMaxSteps at hms2; omega)]
      obtain ⟨okC0, okC1, okC2, hClDone⟩ :=
        vkst_march_closed_finish hRmR hms2 hStepLt hltx'64 hlty'64 hltz'64
          hStep2Bv hLoopEq hFinalPost (fperm% hmX)
      with_reducible apply vkst_mc_add_vi
      with_reducible apply vkst_mc_store64_0 okC0
      refine ⟨okC1, okC2, ?_⟩
      dsimp only [Arg.val, lift2]; exact hClDone
    · intro hNclB
      simp only [CmpOp.evalBits] at hNclB
      have hNcl : ¬ (cx * cx + cy * cy + cz * cz).toNat ≤
          cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q) := by
        have := of_decide_eq_false hNclB
        dsimp only [cx, cy, cz] at hcd2Bv ⊢
        rw [hNxtQ, hcd2Bv, hCloseLimN] at this; exact this
      dsimp only [cx, cy, cz] at hNcl
      rw [ite_eq_right hNcl] at hLoopEq; dsimp only at hLoopEq
      exact hJc () _ ⟨rfl, hLoopEq⟩
  · intro hLt3B
    simp only [CmpOp.evalBits] at hLt3B
    have hLt3 : ¬ 3 ≤ step.toNat + 1 := by
      have := of_decide_eq_false hLt3B
      rw [hStep1, show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
    rw [ite_eq_right hLt3] at hLoopEq; dsimp only at hLoopEq
    exact hJc () _ ⟨rfl, hLoopEq⟩

#assert_std3 vkst_march_closed_check_wp

end LeanQbe.T.Examples.BRep.Proofs
