/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdCheckSdd`: Verified SDD AM–GM Checker WP (`<= std3`)

FrameCalc V2 WP proof for `l0c1_psd_check_sdd` (`bwen_l0_card_depth_psd.h`):
1-pass outward-rounded SDD AM–GM residual verification establishing `sdd_psd_split_quad_ge`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckSdd

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. SDD AM–GM Residual Checker (`l0c1_psd_check_sdd_wp`) -/

public theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
public theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
public theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

public theorem zext32_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem fcmpLeaf_gt_pinf_false {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .gt .d a 0x7FF0000000000000#64 = false := by
  have hfa : (unpackFloat .d a).isFinite = true := by
    rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_pinf]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => rfl

private theorem fcmpLeaf_pinf_gt_true {b : BitVec 64} (hb : f64IsFinite b = true) :
    fcmpLeaf .gt .d 0x7FF0000000000000#64 b = true := by
  have hfb : (unpackFloat .d b).isFinite = true := by
    rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_pinf]
  cases hu : unpackFloat .d b with
  | notANumber | infinity _ => rw [hu] at hfb; cases hfb
  | zero _ | finite _ _ _ _ => rfl

private theorem fabs_not_nan_fin_or_pinf (x : BitVec 64)
    (hnn : ((x &&& 0x7FFFFFFFFFFFFFFF#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000) :
    f64IsFinite (x &&& 0x7FFFFFFFFFFFFFFF#64) = true ∨
      (x &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64 := by
  let a := x &&& 0x7FFFFFFFFFFFFFFF#64
  have hsign : f64Sign a = false := by
    apply Bool.eq_false_iff.mpr; intro h; rw [f64Sign_iff_ge, f64AbsBits_toNat] at h
    have := Nat.mod_lt x.toNat (Nat.two_pow_pos 63); omega
  have hexpLt := f64Exp_lt a; have hmanLt := f64Mant_lt a
  by_cases hf : f64Exp a < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt a).mpr hf)
  · right
    have he : f64Exp a = 2047 := by omega
    have hmod : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp a * 2 ^ 52 + f64Mant a :=
      f64AbsBits_eq_exp_mant a
    have hnnA : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 2047 * 2 ^ 52 := hnn
    have hm0 : f64Mant a = 0 := by rw [hmod, he] at hnnA; omega
    have hdec := f64_toNat_decomp a
    apply BitVec.eq_of_toNat_eq
    rw [hdec, hsign, he, hm0]; decide

private theorem csConstsOk_mono {k m : Nat} {c e : BitVec 64}
    (hle : k ≤ m) (hcs : CsConstsOk m c e) : CsConstsOk k c e := by
  rcases hcs with ⟨hcF, heF, nu, den, hnuF, hdenF, hnuLe, hdenLe, hdenP, hcGe, heGe⟩
  have hkm : (k : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hle
  have hu0 : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have he0 : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hinv0 : (0 : Rat) ≤ (f64ValRat den)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hdenP)
  refine ⟨hcF, heF, nu, den, hnuF, hdenF,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hkm hu0) hnuLe, hdenLe, hdenP, hcGe, ?_⟩
  have h1 : (k : Rat) * eta64 ≤ (m : Rat) * eta64 := Rat.mul_le_mul_of_nonneg_right hkm he0
  have h2 : ((k : Rat) * eta64) / f64ValRat den ≤ ((m : Rat) * eta64) / f64ValRat den := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right h1 hinv0
  exact Rat.le_trans h2 heGe

private theorem finSum_prefix_eq {k m : Nat} (hle : k ≤ m) (f : Nat → Rat) :
    finSum (fun i : Fin m => if i.val < k then f i.val else 0) =
      finSum (fun i : Fin k => f i.val) := by
  let emb : Fin k → Fin m := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
  have hinj : Function.Injective emb := fun a b h => Fin.ext (congrArg (fun x : Fin m => x.val) h)
  rw [finSum_eq_subSum_of_supp hinj _ (fun j hj => by
    by_cases hlt : j.val < k
    · exact False.elim (hj ⟨j.val, hlt⟩ (Fin.ext rfl))
    · simp [hlt])]
  exact finSum_congr fun i => by simp [emb, i.isLt]

private theorem normSq_prefix_le {k1 k2 : Nat} (hle : k1 ≤ k2) (f : Nat → Rat) :
    normSq (fun i : Fin k1 => f i.val) ≤ normSq (fun i : Fin k2 => f i.val) := by
  unfold normSq
  rw [← finSum_prefix_eq hle (fun i => ratSq (f i))]
  refine finSum_le fun i => ?_
  by_cases hi : i.val < k1
  · simp only [hi, ↓reduceIte]; exact Rat.le_refl
  · simp only [hi, ↓reduceIte]; exact ratSq_nonneg _

private theorem lowerTri_matMulT_eq_dot_prefix {m : Nat} {L : Fin m → Fin m → Rat}
    (hL : IsLowerTri L) (a b : Fin m) (hab : a.val ≤ b.val) :
    matMulT L a b =
      dot (fun k : Fin (a.val + 1) => L a ⟨k.val, Nat.lt_of_lt_of_le k.isLt a.isLt⟩)
          (fun k : Fin (a.val + 1) => L b ⟨k.val, Nat.lt_of_lt_of_le k.isLt a.isLt⟩) := by
  rw [lowerTri_matMulT_trunc hL a b]
  have hmin : min a.val b.val = a.val := Nat.min_eq_left hab
  let g : Nat → Rat := fun k =>
    if h : k < m then L a ⟨k, h⟩ * L b ⟨k, h⟩ else 0
  have h1 : finSum (fun k : Fin m => if k.val ≤ min a.val b.val then L a k * L b k else 0) =
      finSum (fun k : Fin m => if k.val < a.val + 1 then g k.val else 0) :=
    finSum_congr fun k => by
      dsimp only [g]; rw [hmin, dite_eq_left k.isLt]
      by_cases hk : k.val < a.val + 1
      · have hk' : k.val ≤ a.val := by omega
        simp [hk, hk']
      · have hk' : ¬(k.val ≤ a.val) := by omega
        simp [hk, hk']
  rw [h1, finSum_prefix_eq a.isLt g]
  unfold dot
  refine finSum_congr fun k => ?_
  dsimp only [g]
  rw [dite_eq_left (Nat.lt_of_lt_of_le k.isLt a.isLt)]

private theorem sdd_dot_norm_enc_general {len : Nat} {as bs : List (BitVec 64)}
    {coeffHi etaN ca cb prod1 prod2 errHi dLo dHi : BitVec 64}
    (hCs : CsConstsOk len coeffHi etaN) (hlenPos : 1 ≤ len)
    (hcaNN : 0 ≤ f64ValRat ca) (hcbNN : 0 ≤ f64ValRat cb)
    (hcaN : normSq (fun i : Fin len => f64ValRat (as.getD i.val 0#64)) ≤ ratSq (f64ValRat ca))
    (hcbN : normSq (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ≤ ratSq (f64ValRat cb))
    (hMul1 : f64IsFinite prod1 = true →
      f64IsFinite coeffHi = true ∧ f64IsFinite ca = true ∧
      f64ValRat coeffHi * f64ValRat ca ≤ f64ValRat prod1)
    (hMul2 : f64IsFinite prod2 = true →
      f64IsFinite prod1 = true ∧ f64IsFinite cb = true ∧
      f64ValRat prod1 * f64ValRat cb ≤ f64ValRat prod2)
    (hAdd : f64IsFinite errHi = true →
      f64IsFinite prod2 = true ∧ f64IsFinite etaN = true ∧
      f64ValRat prod2 + f64ValRat etaN ≤ f64ValRat errHi)
    (herrF : 1 ≤ len → f64IsFinite errHi = true)
    (hDot : 1 ≤ len →
      ∀ (ca' cb' nuHi denLo coeffHi' etaN' : BitVec 64),
        0 ≤ f64ValRat ca' → 0 ≤ f64ValRat cb' →
        normSq (fun i : Fin len => f64ValRat (as.getD i.val 0#64)) ≤ ratSq (f64ValRat ca') →
        normSq (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ≤ ratSq (f64ValRat cb') →
        (len : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi' →
        ((len : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN' →
        f64ValRat coeffHi' * (f64ValRat ca' * f64ValRat cb') + f64ValRat etaN' ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin len => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ∧
        dot (fun i : Fin len => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ≤ f64ValRat dHi) :
    f64ValRat dLo ≤ dot (fun i : Fin len => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ∧
    dot (fun i : Fin len => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin len => f64ValRat (bs.getD i.val 0#64)) ≤ f64ValRat dHi := by
  obtain ⟨hp2F, _, haddLe⟩ := hAdd (herrF hlenPos)
  obtain ⟨hp1F, _, hmul2Le⟩ := hMul2 hp2F
  obtain ⟨_, _, hmul1Le⟩ := hMul1 hp1F
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcGe, heGe⟩
  have h1 : (f64ValRat coeffHi * f64ValRat ca) * f64ValRat cb ≤ f64ValRat prod1 * f64ValRat cb :=
    Rat.mul_le_mul_of_nonneg_right hmul1Le hcbNN
  have herrBd : f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤
      f64ValRat errHi := by
    rw [← Rat.mul_assoc]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_trans h1 hmul2Le)) haddLe
  exact hDot hlenPos ca cb nuHi denLo coeffHi etaN hcaNN hcbNN hcaN hcbN
    hnu hden hdenP hcGe heGe herrBd

private def sddPairDone (a b i j : Nat) : Bool :=
  decide (i < a ∨ j < a ∨ (i = a ∧ j < b) ∨ (j = a ∧ i < b))

private def sddPartialRowErr {m : Nat} (a b : Nat) (e : Fin m → Fin m → Rat) (k : Fin m) : Rat :=
  finSum fun j : Fin m => if sddPairDone a b k.val j.val then e k j else 0

private def SddLoopInv (P : UnifiedProb) {m : Nat} (cols : Fin m → Fin P.p)
    (L_mat : Fin m → Fin m → Rat) (B_diag : Fin m → Rat)
    (a b : Nat) (rowErrWs : List (BitVec 64)) (e : Fin m → Fin m → Rat) : Prop :=
  (∀ i j : Fin m, e i j = e j i) ∧
  (∀ i j : Fin m, sddPairDone a b i.val j.val = true →
    (subGram cols P.X i j - (if i = j then B_diag i else 0) - matMulT L_mat i j).abs ≤ e i j) ∧
  (∀ k : Fin m, f64IsFinite (rowErrWs.getD k.val 0#64) = true →
    sddPartialRowErr a b e k ≤ f64ValRat (rowErrWs.getD k.val 0#64))

private theorem sddLoopInv_init (P : UnifiedProb) {m : Nat} (cols : Fin m → Fin P.p)
    (L_mat : Fin m → Fin m → Rat) (B_diag : Fin m → Rat) (rowErrWs : List (BitVec 64))
    (hZero : ∀ k : Fin m, f64ValRat (rowErrWs.getD k.val 0#64) = 0) :
    SddLoopInv P cols L_mat B_diag 0 0 rowErrWs (fun _ _ => 0) := by
  refine ⟨fun _ _ => rfl, fun i j h => ?_, fun k _ => ?_⟩
  · simp [sddPairDone] at h
  · rw [hZero k]; unfold sddPartialRowErr
    have hz : (fun j : Fin m => if sddPairDone 0 0 k.val j.val then (0 : Rat) else 0) =
        fun _ => 0 := funext fun j => by simp [sddPairDone]
    rw [hz, finSum_zero]; exact Rat.le_refl

private theorem sddLoopInv_next_row {P : UnifiedProb} {m : Nat} {cols : Fin m → Fin P.p}
    {L_mat : Fin m → Fin m → Rat} {B_diag : Fin m → Rat} {a : Nat}
    {rowErrWs : List (BitVec 64)} {e : Fin m → Fin m → Rat}
    (hinv : SddLoopInv P cols L_mat B_diag a m rowErrWs e) :
    SddLoopInv P cols L_mat B_diag (a + 1) (a + 1) rowErrWs e := by
  have heq : ∀ i j : Fin m, sddPairDone (a + 1) (a + 1) i.val j.val = sddPairDone a m i.val j.val :=
    fun i j => by
      have hi := i.isLt; have hj := j.isLt
      unfold sddPairDone
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  refine ⟨hinv.1, fun i j h => hinv.2.1 i j (by rwa [← heq i j]), fun k hfk => ?_⟩
  have hsp : sddPartialRowErr (a + 1) (a + 1) e k = sddPartialRowErr a m e k :=
    finSum_congr fun j => by rw [heq k j]
  rw [hsp]; exact hinv.2.2 k hfk

private theorem sddLoopInv_done {P : UnifiedProb} {m : Nat} {cols : Fin m → Fin P.p}
    {L_mat : Fin m → Fin m → Rat} {B_diag : Fin m → Rat}
    {rowErrWs : List (BitVec 64)} {e : Fin m → Fin m → Rat}
    (hinv : SddLoopInv P cols L_mat B_diag m m rowErrWs e) :
    (∀ i j : Fin m, e i j = e j i) ∧
    (∀ i j : Fin m,
      (subGram cols P.X i j - (if i = j then B_diag i else 0) - matMulT L_mat i j).abs ≤ e i j) ∧
    (∀ k : Fin m, f64IsFinite (rowErrWs.getD k.val 0#64) = true →
      rowErr e k ≤ f64ValRat (rowErrWs.getD k.val 0#64)) := by
  have hall : ∀ i j : Fin m, sddPairDone m m i.val j.val = true := fun i _ => by
    unfold sddPairDone; simp [i.isLt]
  refine ⟨hinv.1, fun i j => hinv.2.1 i j (hall i j), fun k hfk => ?_⟩
  have hr : rowErr e k = sddPartialRowErr m m e k := by
    unfold rowErr sddPartialRowErr
    exact finSum_congr fun j => by simp [hall k j]
  rw [hr]; exact hinv.2.2 k hfk

private theorem sddLoopInv_step_diag {P : UnifiedProb} {m : Nat} {cols : Fin m → Fin P.p}
    {L_mat : Fin m → Fin m → Rat} {B_diag : Fin m → Rat} {a : Nat}
    {rowErrWs : List (BitVec 64)} {e : Fin m → Fin m → Rat} {eAb rA : BitVec 64}
    (ha : a < m) (hRowL : m ≤ rowErrWs.length)
    (hinv : SddLoopInv P cols L_mat B_diag a a rowErrWs e)
    (hErr : (subGram cols P.X ⟨a, ha⟩ ⟨a, ha⟩ - B_diag ⟨a, ha⟩ -
      matMulT L_mat ⟨a, ha⟩ ⟨a, ha⟩).abs ≤ f64ValRat eAb)
    (hAddA : f64IsFinite rA = true →
      f64IsFinite (rowErrWs.getD a 0#64) = true ∧ f64IsFinite eAb = true ∧
      f64ValRat (rowErrWs.getD a 0#64) + f64ValRat eAb ≤ f64ValRat rA) :
    ∃ e' : Fin m → Fin m → Rat,
      SddLoopInv P cols L_mat B_diag a (a + 1) (rowErrWs.set a rA) e' := by
  let aF : Fin m := ⟨a, ha⟩
  let e' : Fin m → Fin m → Rat := fun i j => if i = aF ∧ j = aF then f64ValRat eAb else e i j
  refine ⟨e', fun i j => ?_, fun i j hd => ?_, fun k hfk => ?_⟩
  · dsimp only [e']
    by_cases h1 : i = aF ∧ j = aF
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬(j = aF ∧ i = aF) := fun ⟨hja, hia⟩ => h1 ⟨hia, hja⟩
      simp [h1, h2, hinv.1 i j]
  · dsimp only [e']
    by_cases h1 : i = aF ∧ j = aF
    · rcases h1 with ⟨rfl, rfl⟩; simp only [↓reduceIte, and_self]; exact hErr
    · simp only [h1, ↓reduceIte]
      have hd0 : sddPairDone a a i.val j.val = true := by
        unfold sddPairDone at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢
        have hne : ¬(i.val = a ∧ j.val = a) := fun ⟨h1a, h2a⟩ => h1 ⟨Fin.ext h1a, Fin.ext h2a⟩
        omega
      exact hinv.2.1 i j hd0
  · rw [list_set_getD_eq _ _ _ _ _ (Nat.lt_of_lt_of_le ha hRowL)] at hfk ⊢
    by_cases hka : k.val = a
    · have hkf : k = aF := Fin.ext hka; subst hkf
      simp only [aF, ↓reduceIte] at hfk ⊢
      obtain ⟨hOldF, _, hAddLe⟩ := hAddA hfk
      have hOldBd := hinv.2.2 ⟨a, ha⟩ hOldF
      have hDiff : sddPartialRowErr a (a + 1) e' ⟨a, ha⟩ =
          sddPartialRowErr a a e ⟨a, ha⟩ + f64ValRat eAb := by
        unfold sddPartialRowErr
        rw [← finSum_ite_eq (⟨a, ha⟩ : Fin m) (f64ValRat eAb), ← finSum_add]
        refine finSum_congr fun j => ?_
        by_cases hja : j.val = a
        · have hjf : j = aF := Fin.ext hja; subst hjf
          have hd0 : sddPairDone a a a a = false := by unfold sddPairDone; simp
          have hd1 : sddPairDone a (a + 1) a a = true := by unfold sddPairDone; simp
          simp only [aF, e', hd0, hd1, Bool.false_eq_true, ↓reduceIte, and_self, Rat.zero_add]
        · have hjne : j ≠ aF := fun h => hja (congrArg Fin.val h)
          have hdeq : sddPairDone a (a + 1) a j.val = sddPairDone a a a j.val := by
            unfold sddPairDone; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          simp only [aF, e', hjne, hdeq, and_false, ↓reduceIte, Rat.add_zero]
      rw [hDiff]
      exact Rat.le_trans (Rat.add_le_add_right.mpr hOldBd) hAddLe
    · simp only [hka, ↓reduceIte] at hfk ⊢
      have hEq : sddPartialRowErr a (a + 1) e' k = sddPartialRowErr a a e k := by
        unfold sddPartialRowErr; refine finSum_congr fun j => ?_
        have hkne : k ≠ aF := fun h => hka (congrArg Fin.val h)
        have hdeq : sddPairDone a (a + 1) k.val j.val = sddPairDone a a k.val j.val := by
          unfold sddPairDone; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        simp [e', hkne, hdeq]
      rw [hEq]; exact hinv.2.2 k hfk

private theorem sddLoopInv_step_offdiag {P : UnifiedProb} {m : Nat} {cols : Fin m → Fin P.p}
    {L_mat : Fin m → Fin m → Rat} {B_diag : Fin m → Rat} {a b : Nat}
    {rowErrWs : List (BitVec 64)} {e : Fin m → Fin m → Rat} {eAb rA rB : BitVec 64}
    (hab : a < b) (hb : b < m) (hRowL : m ≤ rowErrWs.length)
    (hinv : SddLoopInv P cols L_mat B_diag a b rowErrWs e)
    (hErr : (subGram cols P.X ⟨a, Nat.lt_trans hab hb⟩ ⟨b, hb⟩ -
      matMulT L_mat ⟨a, Nat.lt_trans hab hb⟩ ⟨b, hb⟩).abs ≤ f64ValRat eAb)
    (hAddA : f64IsFinite rA = true →
      f64IsFinite (rowErrWs.getD a 0#64) = true ∧ f64IsFinite eAb = true ∧
      f64ValRat (rowErrWs.getD a 0#64) + f64ValRat eAb ≤ f64ValRat rA)
    (hAddB : f64IsFinite rB = true →
      f64IsFinite (rowErrWs.getD b 0#64) = true ∧ f64IsFinite eAb = true ∧
      f64ValRat (rowErrWs.getD b 0#64) + f64ValRat eAb ≤ f64ValRat rB) :
    ∃ e' : Fin m → Fin m → Rat,
      SddLoopInv P cols L_mat B_diag a (b + 1) ((rowErrWs.set a rA).set b rB) e' := by
  have ha : a < m := Nat.lt_trans hab hb
  let aF : Fin m := ⟨a, ha⟩
  let bF : Fin m := ⟨b, hb⟩
  have habNe : aF ≠ bF := fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
  let e' : Fin m → Fin m → Rat :=
    fun i j => if (i = aF ∧ j = bF) ∨ (i = bF ∧ j = aF) then f64ValRat eAb else e i j
  have hSubSym : subGram cols P.X bF aF = subGram cols P.X aF bF :=
    finSum_congr fun i => Rat.mul_comm _ _
  have hMatSym : matMulT L_mat bF aF = matMulT L_mat aF bF :=
    finSum_congr fun k => Rat.mul_comm _ _
  refine ⟨e', fun i j => ?_, fun i j hd => ?_, fun k hfk => ?_⟩
  · dsimp only [e']
    by_cases h1 : (i = aF ∧ j = bF) ∨ (i = bF ∧ j = aF)
    · have h2 : (j = aF ∧ i = bF) ∨ (j = bF ∧ i = aF) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      simp [h1, h2]
    · have h2 : ¬((j = aF ∧ i = bF) ∨ (j = bF ∧ i = aF)) := by
        intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h1 (by simp)
      simp [h1, h2, hinv.1 i j]
  · dsimp only [e']
    by_cases h1 : (i = aF ∧ j = bF) ∨ (i = bF ∧ j = aF)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [habNe, ↓reduceIte]
        rwa [show subGram cols P.X aF bF - 0 = subGram cols P.X aF bF by grind]
      · simp only [habNe.symm, ↓reduceIte, hSubSym, hMatSym]
        rwa [show subGram cols P.X aF bF - 0 = subGram cols P.X aF bF by grind]
    · simp only [h1, ↓reduceIte]
      have hd0 : sddPairDone a b i.val j.val = true := by
        unfold sddPairDone at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢
        have hne1 : ¬(i.val = a ∧ j.val = b) := fun ⟨hi, hj⟩ => h1 (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩)
        have hne2 : ¬(i.val = b ∧ j.val = a) := fun ⟨hi, hj⟩ => h1 (Or.inr ⟨Fin.ext hi, Fin.ext hj⟩)
        omega
      exact hinv.2.1 i j hd0
  · rw [list_set_getD_eq _ _ _ _ _ (by simp; omega),
      list_set_getD_eq _ _ _ _ _ (Nat.lt_of_lt_of_le ha hRowL)] at hfk ⊢
    by_cases hkb : k.val = b
    · have hkf : k = bF := Fin.ext hkb; subst hkf
      simp only [bF, ↓reduceIte] at hfk ⊢
      obtain ⟨hOldF, _, hAddLe⟩ := hAddB hfk
      have hOldBd := hinv.2.2 bF hOldF
      have hDiff : sddPartialRowErr a (b + 1) e' bF =
          sddPartialRowErr a b e bF + f64ValRat eAb := by
        unfold sddPartialRowErr
        rw [← finSum_ite_eq aF (f64ValRat eAb), ← finSum_add]
        refine finSum_congr fun j => ?_
        by_cases hja : j.val = a
        · have hjf : j = aF := Fin.ext hja; subst hjf
          have hd0 : sddPairDone a b b a = false := by unfold sddPairDone; simp; omega
          have hd1 : sddPairDone a (b + 1) b a = true := by unfold sddPairDone; simp
          simp only [aF, bF, e', hd0, hd1, Bool.false_eq_true, ↓reduceIte, and_self, or_true,
            Rat.zero_add]
        · have hjne : j ≠ aF := fun h => hja (congrArg Fin.val h)
          have hdeq : sddPairDone a (b + 1) bF.val j.val = sddPairDone a b bF.val j.val := by
            unfold sddPairDone; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            dsimp only [bF]; omega
          have hcond : ¬((bF = aF ∧ j = bF) ∨ (bF = bF ∧ j = aF)) := by
            intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact habNe.symm h1
            · exact hjne h2
          dsimp only [e']
          rw [hdeq, ite_eq_right hcond, ite_eq_right hjne, Rat.add_zero]
      rw [hDiff]
      exact Rat.le_trans (Rat.add_le_add_right.mpr hOldBd) hAddLe
    · simp only [hkb, ↓reduceIte] at hfk ⊢
      by_cases hka : k.val = a
      · have hkf : k = aF := Fin.ext hka; subst hkf
        simp only [aF, ↓reduceIte] at hfk ⊢
        obtain ⟨hOldF, _, hAddLe⟩ := hAddA hfk
        have hOldBd := hinv.2.2 aF hOldF
        have hDiff : sddPartialRowErr a (b + 1) e' aF =
            sddPartialRowErr a b e aF + f64ValRat eAb := by
          unfold sddPartialRowErr
          rw [← finSum_ite_eq bF (f64ValRat eAb), ← finSum_add]
          refine finSum_congr fun j => ?_
          by_cases hjb : j.val = b
          · have hjf : j = bF := Fin.ext hjb; subst hjf
            have hd0 : sddPairDone a b a b = false := by unfold sddPairDone; simp; omega
            have hd1 : sddPairDone a (b + 1) a b = true := by unfold sddPairDone; simp
            simp only [aF, bF, e', hd0, hd1, Bool.false_eq_true, ↓reduceIte, and_self, true_or,
              Rat.zero_add]
          · have hjne : j ≠ bF := fun h => hjb (congrArg Fin.val h)
            have hdeq : sddPairDone a (b + 1) aF.val j.val = sddPairDone a b aF.val j.val := by
              unfold sddPairDone; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              dsimp only [aF]; omega
            have hcond : ¬((aF = aF ∧ j = bF) ∨ (aF = bF ∧ j = aF)) := by
              intro h; rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
              · exact hjne h1
              · exact habNe h2
            dsimp only [e']
            rw [hdeq, ite_eq_right hcond, ite_eq_right hjne, Rat.add_zero]
        rw [hDiff]
        exact Rat.le_trans (Rat.add_le_add_right.mpr hOldBd) hAddLe
      · simp only [hka, ↓reduceIte] at hfk ⊢
        have hEq : sddPartialRowErr a (b + 1) e' k = sddPartialRowErr a b e k := by
          unfold sddPartialRowErr; refine finSum_congr fun j => ?_
          have hkneA : k ≠ aF := fun h => hka (congrArg Fin.val h)
          have hkneB : k ≠ bF := fun h => hkb (congrArg Fin.val h)
          have hdeq : sddPairDone a (b + 1) k.val j.val = sddPairDone a b k.val j.val := by
            unfold sddPairDone; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          simp [e', hkneA, hkneB, hdeq]
        rw [hEq]; exact hinv.2.2 k hfk

/-! ### Minimal Shielded Cell Splits for `l0c1_psd_check_sdd` -/

public theorem array64_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]

public theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]

private def sddProbShield (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) : Mem 64 → Prop :=
  Shield (array64 (probPtr + 8#64) [ps.p, ps.nGroups] ⋆
    array64 (probPtr + 32#64) [ps.pY, ps.pLamPos, ps.pLamNeg] ⋆
    array64 (probPtr + 64#64) [ps.pLo, ps.pHi])

private abbrev sddProbCells (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) : Mem 64 → Prop :=
  cell64 probPtr ps.n ⋆ cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 56#64) ps.pRho ⋆
  sddProbShield probPtr ps

fc_unfold sddProbCells

private theorem probMem_split_sdd (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) :
    BwenL0C1ProbMem probPtr ps = sddProbCells probPtr ps := by
  unfold BwenL0C1ProbMem BwenL0C1ProbStruct.toWords sddProbCells sddProbShield Shield
  let a1 := [ps.p, ps.nGroups]
  let a3 := [ps.pY, ps.pLamPos, ps.pLamNeg]
  let a5 := [ps.pLo, ps.pHi]
  change array64 probPtr (ps.n :: (a1 ++ ps.pX :: (a3 ++ ps.pRho :: a5))) = _
  rw [array64_cons, show probPtr + 8 = probPtr + 8#64 from rfl,
    array64_chunk_off probPtr 8#64 24#64 a1 _ rfl,
    array64_cons_off probPtr 24#64 32#64 _ _ rfl,
    array64_chunk_off probPtr 32#64 56#64 a3 _ rfl,
    array64_cons_off probPtr 56#64 64#64 _ _ rfl]
  sep_perm!

private def sddStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 88#64) [st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign,
      st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin] ⋆
    cell64 (stPtr + 304#64) st.minDLo)

private abbrev sddStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆ sddStShield stPtr st

private def sddStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct) (errC : BitVec 64) :
    Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN ⋆ sddStShield stPtr st

fc_unfold sddStCells

private theorem sddStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    sddStCells stPtr st errC tlo thi =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ sddStNoTmp stPtr st errC) := by
  unfold sddStCells sddStNoTmp; sep_perm!

private theorem stMem_split_sdd (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      sddStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem sddStCells sddStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a2 := [st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign,
      st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin]
  change array64 stPtr (a0 ++ st.cert.err_code :: st.cert.tmp_lo :: st.cert.tmp_hi ::
    (a1 ++ st.pColNormHi :: (a2 ++ st.nCoeffHi :: st.etaN :: [st.minDLo]))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl, array64_cons_off stPtr 40#64 48#64 _ _ rfl,
    array64_cons_off stPtr 48#64 56#64 _ _ rfl, array64_chunk_off stPtr 56#64 80#64 a1 _ rfl,
    array64_cons_off stPtr 80#64 88#64 _ _ rfl, array64_chunk_off stPtr 88#64 288#64 a2 _ rfl,
    array64_cons_off stPtr 288#64 296#64 _ _ rfl, array64_cons_off stPtr 296#64 304#64 _ _ rfl,
    array64_one]
  sep_perm!

private theorem stMem_join_sdd (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    sddStCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (stMem_split_sdd stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

private def sddPsdShield (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  Shield (array64 (psdPtr + 40#64)
      [psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap, psd.active, psd.ownerSp] ⋆
    array64 (psdPtr + 96#64) [psd.y2Ok, psd.y2Lo, psd.fixOff, psd.nFix, psd.nextPos, psd.pad0])

private abbrev sddPsdCells (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  cell64 psdPtr psd.pCols ⋆ cell64 (psdPtr + 8#64) psd.pL ⋆
  cell64 (psdPtr + 16#64) psd.pLNormHi ⋆ cell64 (psdPtr + 24#64) psd.pRhoEff ⋆
  cell64 (psdPtr + 32#64) psd.pRowErr ⋆ cell64 (psdPtr + 88#64) psd.m ⋆
  sddPsdShield psdPtr psd

fc_unfold sddPsdCells

private theorem psdMem_split_sdd (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) :
    BwenL0C1PsdStateMem psdPtr psd = sddPsdCells psdPtr psd := by
  unfold BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords sddPsdCells sddPsdShield Shield
  let a1 := [psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap, psd.active, psd.ownerSp]
  let a2 := [psd.y2Ok, psd.y2Lo, psd.fixOff, psd.nFix, psd.nextPos, psd.pad0]
  change array64 psdPtr (psd.pCols :: psd.pL :: psd.pLNormHi :: psd.pRhoEff :: psd.pRowErr ::
    (a1 ++ psd.m :: a2)) = _
  rw [array64_cons, show psdPtr + 8 = psdPtr + 8#64 from rfl,
    array64_cons_off psdPtr 8#64 16#64 _ _ rfl,
    array64_cons_off psdPtr 16#64 24#64 _ _ rfl, array64_cons_off psdPtr 24#64 32#64 _ _ rfl,
    array64_cons_off psdPtr 32#64 40#64 _ _ rfl, array64_chunk_off psdPtr 40#64 88#64 a1 _ rfl,
    array64_cons_off psdPtr 88#64 96#64 _ _ rfl]
  sep_perm!

private c0_subexpr! sddRhoLoopSub from l0c1_psd_check_sdd_body at
  [to_loop 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! sddInnerLoopSub from l0c1_psd_check_sdd_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_loop 1]
private c0_subexpr! sddInnerAfterDotsSub from sddInnerLoopSub at
  [body 0, to_jnz 1, jnzT, after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
   after_call "iv_dot_norm_f64", to_jnz 1, jnzT]

private theorem sdd_rho_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    {probPtr stPtr psdPtr tlo0 thi0 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {rowErrWs : List (BitVec 64)} {Rsh : Mem 64 → Prop} {m0 : Mem 64}
    {hColsLt : ∀ a : Fin psd0.m.toNat, (psdb0.colsUs.getD a.val 0#32).toNat < P.p}
    {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (_hm2 : 2 ≤ psd0.m.toNat) (hmLeCap : psd0.m.toNat ≤ psd0.mCap.toNat)
    (hColsL : psdb0.colsUs.length = psd0.mCap.toNat)
    (hRhoL : psdb0.rhoEffWs.length = psd0.mCap.toNat)
    (hRowL : rowErrWs.length = psd0.mCap.toNat)
    (heSym : ∀ i j : Fin psd0.m.toNat, e i j = e j i)
    (heBd : ∀ i j : Fin psd0.m.toNat,
      let cols : Fin psd0.m.toNat → Fin P.p :=
        fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
      let L_mat : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat := fun a b =>
        f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64)
      let B_diag : Fin psd0.m.toNat → Rat := fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)
      (subGram cols P.X i j - (if i = j then B_diag i else 0) - matMulT L_mat i j).abs ≤ e i j)
    (hRowBd : ∀ k : Fin psd0.m.toNat, f64IsFinite (rowErrWs.getD k.val 0#64) = true →
      rowErr e k ≤ f64ValRat (rowErrWs.getD k.val 0#64))
    (hm0 : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStCells stPtr st0 st0.cert.err_code tlo0 thi0 ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowErrWs ⋆ Rsh) m0)
    (hDone : ∀ (ok : Bool) (errC tlo thi : BitVec 64)
      (rhoWs' rowWs' : List (BitVec 64)) (m' : Mem 64),
      rhoWs'.length = psd0.mCap.toNat → rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 errC tlo thi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff rhoWs' ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      (ok = true →
        let mN := psd0.m.toNat
        let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
        let L_mat : Fin mN → Fin mN → Rat := fun a b =>
          f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
        (∀ a : Fin mN, f64IsFinite (rhoWs'.getD a.val 0#64) = true ∧
          0 ≤ f64ValRat (rhoWs'.getD a.val 0#64)) ∧
        ∃ (B_diag : RVec mN) (e : Fin mN → Fin mN → Rat),
          (∀ a b : Fin mN,
            (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L_mat a b).abs ≤
              e a b) ∧
          (∀ a b : Fin mN, e a b = e b a) ∧
          (∀ a : Fin mN,
            f64ValRat (rhoWs'.getD a.val 0#64) ≤ P.rho (cols a) + B_diag a - rowErr e a)) →
      Q (ok, ()) m') :
    wp Γ Q X (sddRhoLoopSub probPtr stPtr psdPtr psd0.m) m0 := by
  unfold sddRhoLoopSub
  let mN := psd0.m.toNat
  let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
  let L_mat : Fin mN → Fin mN → Rat := fun a b =>
    f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
  let B_diag : Fin mN → Rat := fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)
  have hm512 : mN ≤ 512 := Nat.le_trans hmLeCap (Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p))
  refine wp_loop_inv (ts := [i64])
    (fun (aBV, ()) mA =>
      ∃ rhoWs : List (BitVec 64),
        (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
          sddStCells stPtr st0 st0.cert.err_code tlo0 thi0 ⋆
          array64 st0.pColNormHi sb0.colNormHiWs ⋆
          sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
          array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
          array64 psd0.pRhoEff rhoWs ⋆ array64 psd0.pRowErr rowErrWs ⋆ Rsh) mA ∧
        rhoWs.length = psd0.mCap.toNat ∧ aBV.toNat ≤ mN ∧
        (∀ k : Fin mN, k.val < aBV.toNat →
          f64IsFinite (rhoWs.getD k.val 0#64) = true ∧
          0 ≤ f64ValRat (rhoWs.getD k.val 0#64) ∧
          f64ValRat (rhoWs.getD k.val 0#64) ≤ P.rho (cols k) + B_diag k - rowErr e k) ∧
        (∀ k : Fin mN, aBV.toNat ≤ k.val → rhoWs.getD k.val 0#64 = psdb0.rhoEffWs.getD k.val 0#64))
    (fun (aBV, ()) _ => mN - aBV.toNat)
    (fun J hJ => by
      sym => fsteps; tactic =>
        exact ⟨psdb0.rhoEffWs, hm0, hRhoL, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
    (fun J (aBV, ()) mA ⟨rhoWs, hmA, hrhoL, haLe, hDoneA, hRestA⟩ ih => ?_)
  by_cases haDone : mN ≤ aBV.toNat
  · have haEq : aBV.toNat = mN := Nat.le_antisymm haLe haDone
    sym =>
      fsteps
      tactic =>
        refine hDone true st0.cert.err_code tlo0 thi0 rhoWs rowErrWs mA hrhoL hRowL hmA ?_
        intro _
        have hFinNN : ∀ k : Fin mN,
            f64IsFinite (rhoWs.getD k.val 0#64) = true ∧ 0 ≤ f64ValRat (rhoWs.getD k.val 0#64) :=
          fun k => let h := hDoneA k (Nat.lt_of_lt_of_eq k.isLt haEq.symm); ⟨h.1, h.2.1⟩
        exact ⟨hFinNN, B_diag, e, heBd, heSym,
          fun k => (hDoneA k (Nat.lt_of_lt_of_eq k.isLt haEq.symm)).2.2⟩
  · have haLt : aBV.toNat < mN := Nat.lt_of_not_ge haDone
    have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
    have ha1 := bv64_add1_toNat aBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le haLt hm512)) (d_true rfl))
    let aF : Fin mN := ⟨aBV.toNat, haLt⟩
    have hcaElem : psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap) = psdb0.colsUs.getD aBV.toNat 0#32 :=
      getElem_eq_getD psdb0.colsUs 0#32 (hColsL ▸ haCap) rfl
    have hcaLtElem : (psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat < pb.rhoWs.length := by
      rw [hcaElem, hVal.hrhoL]; exact hColsLt aF
    have hRhoElem : pb.rhoWs[(psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat]'hcaLtElem =
        pb.rhoWs.getD (cols aF).val 0#64 := by
      rw [getElem_eq_getD pb.rhoWs 0#64 hcaLtElem rfl, hcaElem]
    have hBdElem : rhoWs[aBV.toNat]'(hrhoL ▸ haCap) = psdb0.rhoEffWs.getD aBV.toNat 0#64 := by
      rw [getElem_eq_getD rhoWs 0#64 (hrhoL ▸ haCap) rfl]; exact hRestA aF (Nat.le_refl _)
    have hRowElem : rowErrWs[aBV.toNat]'(hRowL ▸ haCap) = rowErrWs.getD aBV.toNat 0#64 :=
      getElem_eq_getD rowErrWs 0#64 (hRowL ▸ haCap) rfl
    sym =>
      fsteps_nogrp
      fcall hAddLo; rename_i sumLo hSumLo
      fsteps_nogrp
      fcall hSubLo; rename_i rEff hREff
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [])
          (fun () mF =>
            (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
              sddStCells stPtr st0 st0.cert.err_code tlo0 thi0 ⋆
              array64 st0.pColNormHi sb0.colNormHiWs ⋆ sddPsdCells psdPtr psd0 ⋆
              array (t := i32) psd0.pCols psdb0.colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
              array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff rhoWs ⋆
              array64 psd0.pRowErr rowErrWs ⋆ Rsh) mF)
          (fun _ () mF hmF => by
            sym => fsteps; tactic =>
              exact hDone false 8#64 tlo0 thi0 rhoWs rowErrWs _ hrhoL hRowL (by fperm)
                (fun h => nomatch h))
          (fun Jfail hJfail => by
            sym =>
              fsteps
              · tactic =>
                  rw [ha1]; exact n_sub_succ_lt haLt
              · tactic =>
                  have hrF : f64IsFinite rEff = true :=
                    (f64IsFinite_iff_expMask rEff).mpr (by assumption)
                  have hrNN : 0 ≤ f64ValRat rEff := f64Ge_zero_of_cmp hrF (by assumption)
                  obtain ⟨hSumF, hRowF, hrSubLe⟩ := hREff hrF
                  obtain ⟨_, _, hSumLe⟩ := hSumLo hSumF
                  rw [hRhoElem, hBdElem] at hSumLe
                  rw [hRowElem] at hRowF hrSubLe
                  have hRhoEq : f64ValRat (pb.rhoWs.getD (cols aF).val 0#64) = P.rho (cols aF) :=
                    (hVal.hrhoFin (cols aF)).2.1
                  have hSnd := iv64_psd_rho_eff_sound hSumLe (hRowBd aF hRowF) hrSubLe hrNN
                  rw [hRhoEq] at hSnd
                  refine ⟨rhoWs.set aBV.toNat rEff, by subst_vars; fperm!, by simp [hrhoL],
                    ha1 ▸ haLt, ?_, ?_⟩
                  · intro k hk
                    rw [ha1] at hk
                    rw [list_set_getD_eq _ _ _ _ _ (hrhoL ▸ haCap)]
                    by_cases hka : k.val = aBV.toNat
                    · have hkf : k = aF := Fin.ext hka; subst hkf
                      simp only [aF, ↓reduceIte]; exact ⟨hrF, hSnd.1, hSnd.2⟩
                    · simp only [hka, ↓reduceIte]; exact hDoneA k (n_lt_succ_ne hk hka)
                  · intro k hk
                    rw [ha1] at hk
                    rw [list_set_getD_eq _ _ _ _ _ (hrhoL ▸ haCap), ite_eq_right (by omega)]
                    exact hRestA k (by omega)
              · tactic => exact hmA
              · tactic => exact hmA)

private theorem sdd_inner_after_dots_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr stPtr psdPtr aBV bBV gLo gHi mLo mHi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {rowErrWs : List (BitVec 64)} {Rsh : Mem 64 → Prop} {mC : Mem 64} {Jb : Cont [i64]}
    {hColsLt : ∀ a : Fin psd0.m.toNat, (psdb0.colsUs.getD a.val 0#32).toNat < P.p}
    {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    (_hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hmLeCap : psd0.m.toNat ≤ psd0.mCap.toNat)
    (hRhoL : psdb0.rhoEffWs.length = psd0.mCap.toNat)
    (hRowL : rowErrWs.length = psd0.mCap.toNat)
    (hab : aBV.toNat ≤ bBV.toNat) (hbLt : bBV.toNat < psd0.m.toNat)
    (hInv : SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
      (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
      (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)) aBV.toNat bBV.toNat rowErrWs e)
    (hGLo : f64ValRat gLo ≤ subGram (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
      P.X ⟨aBV.toNat, Nat.lt_of_le_of_lt hab hbLt⟩ ⟨bBV.toNat, hbLt⟩)
    (hGHi : subGram (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
      P.X ⟨aBV.toNat, Nat.lt_of_le_of_lt hab hbLt⟩ ⟨bBV.toNat, hbLt⟩ ≤ f64ValRat gHi)
    (hMLo : f64ValRat mLo ≤
      matMulT (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
      ⟨aBV.toNat, Nat.lt_of_le_of_lt hab hbLt⟩ ⟨bBV.toNat, hbLt⟩)
    (hMHi : matMulT (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
      ⟨aBV.toNat, Nat.lt_of_le_of_lt hab hbLt⟩ ⟨bBV.toNat, hbLt⟩ ≤ f64ValRat mHi)
    (hmC : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowErrWs ⋆ Rsh) mC)
    (hFail : ∀ (errC tlo thi : BitVec 64) (rowWs' : List (BitVec 64)) (m' : Mem 64),
      rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 errC tlo thi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      Q (false, ()) m')
    (hNext : ∀ (rowWs' : List (BitVec 64)) (e' : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat)
      (m' : Mem 64),
      rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
        (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
        (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)) aBV.toNat (bBV.toNat + 1) rowWs' e' →
      Jb (bBV + 1, ()) m') :
    wp Γ Q X (sddInnerAfterDotsSub stPtr psdPtr aBV (Jb, ()) bBV gLo gHi) mC := by
  unfold sddInnerAfterDotsSub
  have haLt : aBV.toNat < psd0.m.toNat := Nat.lt_of_le_of_lt hab hbLt
  have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
  have hbCap : bBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le hbLt hmLeCap
  let mN := psd0.m.toNat
  let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
  let L_mat : Fin mN → Fin mN → Rat := fun a b =>
    f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
  let B_diag : Fin mN → Rat := fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)
  let mC0 := mC
  have hmC0 : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowErrWs ⋆ Rsh) mC0 := hmC
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (bAb, ()) m1 => m1 = mC0 ∧
          bAb = if aBV = bBV then psdb0.rhoEffWs.getD aBV.toNat 0#64 else 0#64)
        (fun _ (bAb, ()) m1 ⟨hm1, hbAbEq⟩ => by
          subst hm1
          sym =>
            fcall hSubLo; rename_i sLo hSLo
            fcall hSubLo; rename_i dLo hDLo
            fcall hSubHi; rename_i sHi hSHi
            fcall hSubHi; rename_i dHi hDHi
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [f64])
                (fun (eAb, ()) m2 => m2 = mC0 ∧
                  (f64IsFinite eAb = true →
                    f64IsFinite dLo = true ∧ f64IsFinite dHi = true ∧
                    f64ValRat (dLo &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat eAb ∧
                    f64ValRat (dHi &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat eAb))
                (fun _ (eAb, ()) m2 ⟨hm2, heAbSpec⟩ => by
                  subst hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have heF : f64IsFinite eAb = true :=
                          (f64IsFinite_iff_expMask eAb).mpr (by assumption)
                        obtain ⟨hdLoF, hdHiF, hELo, hEHi⟩ := heAbSpec heF
                        obtain ⟨hsLoF, _, hDLoLe⟩ := hDLo hdLoF
                        obtain ⟨_, _, hSLoLe⟩ := hSLo hsLoF
                        obtain ⟨hsHiF, _, hDHiLe⟩ := hDHi hdHiF
                        obtain ⟨_, _, hSHiLe⟩ := hSHi hsHiF
                        have hErrB := iv64_psd_err_max_fabs_le hGLo hGHi hMLo hMHi
                          hSLoLe hSHiLe hDLoLe hDHiLe hELo hEHi
                        sym =>
                          fsteps_nogrp
                          fcall hAddHi; rename_i rA hAddA
                          fsteps_nogrp
                          ftactic =>
                            have hrAEq : rowErrWs[aBV.toNat]'(hRowL ▸ haCap) =
                                rowErrWs.getD aBV.toNat 0#64 :=
                              getElem_eq_getD rowErrWs 0#64 (hRowL ▸ haCap) rfl
                            rw [hrAEq] at hAddA
                            refine wp_join_group (ts := [])
                              (fun () m3 =>
                                ∃ (rowWs' : List (BitVec 64))
                                  (e' : Fin mN → Fin mN → Rat),
                                  rowWs'.length = psd0.mCap.toNat ∧
                                  (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                                    array64 ps.pRho pb.rhoWs ⋆
                                    sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆
                                    array64 st0.pColNormHi sb0.colNormHiWs ⋆
                                    sddPsdCells psdPtr psd0 ⋆
                                    array (t := i32) psd0.pCols psdb0.colsUs ⋆
                                    array64 psd0.pL psdb0.lWs ⋆
                                    array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                                    array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                                    array64 psd0.pRowErr rowWs' ⋆ Rsh) m3 ∧
                                  SddLoopInv P cols L_mat B_diag aBV.toNat (bBV.toNat + 1)
                                    rowWs' e')
                              (fun _ () m3 ⟨rowWs', e', hrowL', hm3, hInv'⟩ => by
                                sym => fsteps; tactic => exact hNext rowWs' e' m3 hrowL' hm3 hInv')
                              (fun J3 hJ3 => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hba : aBV.toNat < bBV.toNat := by omega
                                      have habNe : aBV ≠ bBV := fun h => by rw [h] at hba; omega
                                      have hbAb0 : bAb = 0#64 := by rw [hbAbEq, ite_eq_right habNe]
                                      have hErrOff :
                                          (subGram cols P.X ⟨aBV.toNat, haLt⟩ ⟨bBV.toNat, hbLt⟩ -
                                            matMulT L_mat ⟨aBV.toNat, haLt⟩ ⟨bBV.toNat, hbLt⟩).abs ≤
                                          f64ValRat eAb := by
                                        have h1 := hErrB.2
                                        rw [hbAb0, f64ValRat_zero] at h1
                                        have hSub0 :
                                            subGram cols P.X ⟨aBV.toNat, haLt⟩ ⟨bBV.toNat, hbLt⟩ -
                                              0 =
                                            subGram cols P.X ⟨aBV.toNat, haLt⟩
                                              ⟨bBV.toNat, hbLt⟩ := by grind
                                        rwa [hSub0] at h1
                                      sym =>
                                        fsteps_nogrp
                                        fcall hAddHi; rename_i rB hAddB
                                        fsteps
                                        tactic =>
                                          subst_vars
                                          have hrBEq : (rowErrWs.set aBV.toNat rA)[bBV.toNat]'(by
                                              simp [hRowL, hbCap]) =
                                              rowErrWs.getD bBV.toNat 0#64 := by
                                            rw [getElem_eq_getD _ 0#64 _ rfl,
                                              list_set_getD_eq _ _ _ _ _ (hRowL ▸ haCap),
                                              ite_eq_right (Nat.ne_of_gt hba)]
                                          rw [hrBEq] at hAddB
                                          obtain ⟨e', hInv'⟩ := sddLoopInv_step_offdiag hba hbLt
                                            (hRowL ▸ hmLeCap) hInv hErrOff hAddA hAddB
                                          exact ⟨(rowErrWs.set aBV.toNat rA).set bBV.toNat rB, e',
                                            by simp [hRowL], by fperm, hInv'⟩
                                  · tactic =>
                                      have hbaEq : bBV.toNat = aBV.toNat := by omega
                                      have habEq : aBV = bBV := BitVec.eq_of_toNat_eq hbaEq.symm
                                      have hbAbVal : bAb = psdb0.rhoEffWs.getD aBV.toNat 0#64 := by
                                        rw [hbAbEq, ite_eq_left habEq]
                                      have hErrD :
                                          (subGram cols P.X ⟨aBV.toNat, haLt⟩ ⟨aBV.toNat, haLt⟩ -
                                            B_diag ⟨aBV.toNat, haLt⟩ -
                                            matMulT L_mat ⟨aBV.toNat, haLt⟩ ⟨aBV.toNat, haLt⟩).abs ≤
                                          f64ValRat eAb := by
                                        have h1 := hErrB.2
                                        rw [hbAbVal] at h1
                                        have hfinEq :
                                            (⟨bBV.toNat, hbLt⟩ : Fin mN) = ⟨aBV.toNat, haLt⟩ :=
                                          Fin.ext hbaEq
                                        rwa [hfinEq] at h1
                                      have hInv'0 : SddLoopInv P cols L_mat B_diag
                                          aBV.toNat aBV.toNat rowErrWs e := by
                                        rwa [hbaEq] at hInv
                                      obtain ⟨e', hInv'⟩ :=
                                        sddLoopInv_step_diag haLt (hRowL ▸ hmLeCap)
                                          hInv'0 hErrD hAddA
                                      exact ⟨rowErrWs.set aBV.toNat rA, e', by simp [hRowL],
                                        by subst_vars; fperm!, by rwa [hbaEq]⟩)
                    · fsteps; tactic =>
                        exact hFail 5#64 mLo mHi rowErrWs _ hRowL (by fperm))
                (fun J2 hJ2 => by
                  sym =>
                    fsteps
                    · tactic =>
                        refine ⟨rfl, fun hF => ?_⟩
                        have hnot : f64IsFinite (9221120237041090560 : BitVec 64) = false := by
                          decide
                        rw [hnot] at hF; cases hF
                    · tactic =>
                        refine ⟨rfl, fun hF => ?_⟩
                        have hnot : f64IsFinite (9221120237041090560 : BitVec 64) = false := by
                          decide
                        rw [hnot] at hF; cases hF
                    · tactic =>
                        refine ⟨rfl, fun hF => ?_⟩
                        have hnnY :
                            ((dHi &&& 0x7FFFFFFFFFFFFFFF#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤
                            0x7FF0000000000000 := by
                          rw [f64AbsBits_toNat, f64AbsBits_toNat, Nat.mod_mod]
                          change dHi.toNat % 9223372036854775808 ≤ 9218868437227405312; omega
                        have hgt : fcmpLeaf .gt .d (dLo &&& 0x7FFFFFFFFFFFFFFF#64)
                            (dHi &&& 0x7FFFFFFFFFFFFFFF#64) = true := by assumption
                        have hbFin : f64IsFinite (dHi &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
                          rcases fabs_not_nan_fin_or_pinf dHi hnnY with hf | hinf
                          · exact hf
                          · rw [hinf, fcmpLeaf_gt_pinf_false hF] at hgt; cases hgt
                        have hlt := (fcmpLeaf_eq_rat_gt hF hbFin).mp hgt
                        exact ⟨(f64IsFinite_fabs dLo).symm.trans hF,
                          (f64IsFinite_fabs dHi).symm.trans hbFin, Rat.le_refl, Rat.le_of_lt hlt⟩
                    · tactic =>
                        refine ⟨rfl, fun hF => ?_⟩
                        have hnnX :
                            ((dLo &&& 0x7FFFFFFFFFFFFFFF#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤
                            0x7FF0000000000000 := by
                          rw [f64AbsBits_toNat, f64AbsBits_toNat, Nat.mod_mod]
                          change dLo.toNat % 9223372036854775808 ≤ 9218868437227405312; omega
                        have hngt : fcmpLeaf .gt .d (dLo &&& 0x7FFFFFFFFFFFFFFF#64)
                            (dHi &&& 0x7FFFFFFFFFFFFFFF#64) = false := by assumption
                        have haFin : f64IsFinite (dLo &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
                          rcases fabs_not_nan_fin_or_pinf dLo hnnX with hf | hinf
                          · exact hf
                          · rw [hinf, fcmpLeaf_pinf_gt_true hF] at hngt; cases hngt
                        have hle : f64ValRat (dLo &&& 0x7FFFFFFFFFFFFFFF#64) ≤
                            f64ValRat (dHi &&& 0x7FFFFFFFFFFFFFFF#64) := by
                          by_cases hgt : f64ValRat (dHi &&& 0x7FFFFFFFFFFFFFFF#64) <
                              f64ValRat (dLo &&& 0x7FFFFFFFFFFFFFFF#64)
                          · have ht := (fcmpLeaf_eq_rat_gt haFin hF).mpr hgt
                            rw [ht] at hngt; cases hngt
                          · grind
                        exact ⟨(f64IsFinite_fabs dLo).symm.trans haFin,
                          (f64IsFinite_fabs dHi).symm.trans hF, hle, Rat.le_refl⟩))
        (fun J1 hJ1 => by
          sym =>
            fsteps
            · tactic =>
                have heq : aBV = bBV := by assumption
                rw [ite_eq_left heq, getElem_eq_getD psdb0.rhoEffWs 0#64 (hRhoL ▸ haCap) rfl]
                exact ⟨rfl, rfl⟩
            · tactic =>
                have hne : aBV ≠ bBV := by assumption
                rw [ite_eq_right hne]; exact ⟨rfl, rfl⟩)

private theorem sdd_inner_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    {probPtr stPtr psdPtr mCoeff mEta aBV ncGa mcLa tlo0 thi0 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {rowErrWs0 : List (BitVec 64)} {Rsh : Mem 64 → Prop} {m0 : Mem 64} {Ja : Cont [i64]}
    {hColsLt : ∀ a : Fin psd0.m.toNat, (psdb0.colsUs.getD a.val 0#32).toNat < P.p}
    {e0 : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hCnHiL : sb0.colNormHiWs.length = P.p)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hm2 : 2 ≤ psd0.m.toNat) (hmLeCap : psd0.m.toNat ≤ psd0.mCap.toNat)
    (hColsL : psdb0.colsUs.length = psd0.mCap.toNat)
    (hLL : psdb0.lWs.length = psd0.mCap.toNat * psd0.mCap.toNat)
    (hLNL : psdb0.lNormHiWs.length = psd0.mCap.toNat)
    (hRhoL : psdb0.rhoEffWs.length = psd0.mCap.toNat)
    (hRowL0 : rowErrWs0.length = psd0.mCap.toNat)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCsM : CsConstsOk psd0.m.toNat mCoeff mEta)
    (hCn : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hCnOk : ∀ a : Fin psd0.m.toNat,
      sb0.colNormOkBs.getD (psdb0.colsUs.getD a.val 0#32).toNat 0#8 ≠ 0#8)
    (hLTri : ∀ a b : Fin psd0.m.toNat,
      f64IsFinite (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64) = true ∧
      (a.val < b.val → f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64) = 0))
    (hLNorm : ∀ a : Fin psd0.m.toNat,
      f64IsFinite (psdb0.lNormHiWs.getD a.val 0#64) = true ∧
      0 ≤ f64ValRat (psdb0.lNormHiWs.getD a.val 0#64) ∧
      normSq (fun k : Fin (a.val + 1) =>
        f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + k.val) 0#64)) ≤
        ratSq (f64ValRat (psdb0.lNormHiWs.getD a.val 0#64)))
    (haLt : aBV.toNat < psd0.m.toNat)
    (hNcGa : f64IsFinite ncGa = true →
      f64IsFinite st0.nCoeffHi = true ∧
      f64IsFinite (sb0.colNormHiWs.getD (psdb0.colsUs.getD aBV.toNat 0#32).toNat 0#64) = true ∧
      f64ValRat st0.nCoeffHi *
        f64ValRat (sb0.colNormHiWs.getD (psdb0.colsUs.getD aBV.toNat 0#32).toNat 0#64) ≤
        f64ValRat ncGa)
    (hMcLa : f64IsFinite mcLa = true →
      f64IsFinite mCoeff = true ∧
      f64IsFinite (psdb0.lNormHiWs.getD aBV.toNat 0#64) = true ∧
      f64ValRat mCoeff * f64ValRat (psdb0.lNormHiWs.getD aBV.toNat 0#64) ≤ f64ValRat mcLa)
    (hInv0 : SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
      (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
      (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)) aBV.toNat aBV.toNat rowErrWs0 e0)
    (hm0 : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStCells stPtr st0 st0.cert.err_code tlo0 thi0 ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowErrWs0 ⋆ Rsh) m0)
    (hFail : ∀ (errC tlo thi : BitVec 64) (rowWs' : List (BitVec 64)) (m' : Mem 64),
      rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 errC tlo thi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      Q (false, ()) m')
    (hNextA : ∀ (tloN thiN : BitVec 64) (rowWs' : List (BitVec 64))
      (e' : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat) (m' : Mem 64),
      rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 st0.cert.err_code tloN thiN ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
        (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
        (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)) (aBV.toNat + 1) (aBV.toNat + 1)
        rowWs' e' →
      Ja (aBV + 1, ()) m') :
    wp Γ Q X (sddInnerLoopSub probPtr stPtr psdPtr mEta ps.n psd0.m (Ja, ()) aBV
      (ps.pX + BitVec.setWidth 64 (psdb0.colsUs.getD aBV.toNat 0#32) * ps.n * 8#64)
      (psd0.pL + aBV * psd0.m * 8#64) ncGa mcLa) m0 := by
  unfold sddInnerLoopSub
  have hPn := hVal.hn; have hn1 := hVal.hn1; have hnM := hVal.hnM; have hpM := hVal.hpM
  let mN := psd0.m.toNat
  let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
  let L_mat : Fin mN → Fin mN → Rat := fun a b =>
    f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
  let B_diag : Fin mN → Rat := fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)
  let aF : Fin mN := ⟨aBV.toNat, haLt⟩
  have hm512 : mN ≤ 512 := Nat.le_trans hmLeCap (Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p))
  have hmCap512 : psd0.mCap.toNat ≤ 512 := Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p)
  have hxaPtr : ps.pX + BitVec.setWidth 64 (psdb0.colsUs.getD aBV.toNat 0#32) * ps.n * 8#64 =
      ps.pX + BitVec.ofNat 64 (8 * ((cols aF).val * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8m : 8 % 2 ^ 64 = 8 := rfl
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, zext32_toNat, hPn, h8m, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  have hlaPtr : psd0.pL + aBV * psd0.m * 8#64 =
      psd0.pL + BitVec.ofNat 64 (8 * (aBV.toNat * mN)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8m : 8 % 2 ^ 64 = 8 := rfl
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h8m, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  have hxaFit : (cols aF).val * P.n + P.n ≤ pb.xWs.length := by
    rw [hVal.hxL, Nat.mul_comm P.n P.p,
      show (cols aF).val * P.n + P.n = ((cols aF).val + 1) * P.n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right P.n (cols aF).isLt
  have hlaFit : aBV.toNat * mN + (aBV.toNat + 1) ≤ psdb0.lWs.length := by
    rw [hLL]
    have h1 : aBV.toNat * mN + (aBV.toNat + 1) ≤ (aBV.toNat + 1) * mN := by
      rw [Nat.succ_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right mN haLt)
      (Nat.mul_le_mul hmLeCap hmLeCap))
  have ha1BV : (aBV + 1#64).toNat = aBV.toNat + 1 := bv64_add1_toNat aBV (by omega)
  have hCnA := hCn (cols aF) (hCnOk aF)
  have hLNormA := hLNorm aF
  refine wp_loop_inv (ts := [i64])
    (fun (bBV, ()) mB =>
      ∃ (tloB thiB : BitVec 64) (rowWs : List (BitVec 64)) (e : Fin mN → Fin mN → Rat),
        (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
          sddStCells stPtr st0 st0.cert.err_code tloB thiB ⋆
          array64 st0.pColNormHi sb0.colNormHiWs ⋆
          sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
          array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
          array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh) mB ∧
        rowWs.length = psd0.mCap.toNat ∧ aBV.toNat ≤ bBV.toNat ∧ bBV.toNat ≤ mN ∧
        SddLoopInv P cols L_mat B_diag aBV.toNat bBV.toNat rowWs e)
    (fun (bBV, ()) _ => mN - bBV.toNat)
    (fun Jb hJb => by
      sym => fsteps; tactic =>
        exact ⟨tlo0, thi0, rowErrWs0, e0, hm0, hRowL0, Nat.le_refl _, Nat.le_of_lt haLt, hInv0⟩)
    (fun Jb (bBV, ()) mB ⟨tloB, thiB, rowWs, e, hmB, hRowL, habLe, hbLe, hInvB⟩ ihB => ?_)
  by_cases hbDone : mN ≤ bBV.toNat
  · have hbEq : bBV.toNat = mN := Nat.le_antisymm hbLe hbDone
    rw [hbEq] at hInvB
    sym =>
      fsteps
      tactic =>
        exact hNextA tloB thiB rowWs e mB hRowL hmB (sddLoopInv_next_row hInvB)
  · have hbLt : bBV.toNat < mN := Nat.lt_of_not_ge hbDone
    have hbCap : bBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le hbLt hmLeCap
    have hb1 := bv64_add1_toNat bBV (by omega)
    let bF : Fin mN := ⟨bBV.toNat, hbLt⟩
    have hcbElem : psdb0.colsUs[bBV.toNat]'(hColsL ▸ hbCap) = psdb0.colsUs.getD bBV.toNat 0#32 :=
      getElem_eq_getD psdb0.colsUs 0#32 (hColsL ▸ hbCap) rfl
    have hcbLtCn : (psdb0.colsUs[bBV.toNat]'(hColsL ▸ hbCap)).toNat < sb0.colNormHiWs.length := by
      rw [hcbElem, hCnHiL]; exact hColsLt bF
    have hxbPtr :
        ps.pX + BitVec.setWidth 64 (psdb0.colsUs[bBV.toNat]'(hColsL ▸ hbCap)) * ps.n * 8#64 =
        ps.pX + BitVec.ofNat 64 (8 * ((cols bF).val * P.n)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      have h8m : 8 % 2 ^ 64 = 8 := rfl
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, zext32_toNat, hcbElem, hPn, h8m,
        Nat.mod_mul_mod]
      rw [Nat.mul_comm]
    have hlbPtr : psd0.pL + bBV * psd0.m * 8#64 =
        psd0.pL + BitVec.ofNat 64 (8 * (bBV.toNat * mN)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      have h8m : 8 % 2 ^ 64 = 8 := rfl
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h8m, Nat.mod_mul_mod]
      rw [Nat.mul_comm]
    have hxbFit : (cols bF).val * P.n + P.n ≤ pb.xWs.length := by
      rw [hVal.hxL, Nat.mul_comm P.n P.p,
        show (cols bF).val * P.n + P.n = ((cols bF).val + 1) * P.n from (Nat.succ_mul _ _).symm]
      exact Nat.mul_le_mul_right P.n (cols bF).isLt
    have hlbFit : bBV.toNat * mN + (aBV.toNat + 1) ≤ psdb0.lWs.length := by
      rw [hLL]
      have h1 : bBV.toNat * mN + (aBV.toNat + 1) ≤ (bBV.toNat + 1) * mN := by
        rw [Nat.succ_mul]; omega
      exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right mN hbLt)
        (Nat.mul_le_mul hmLeCap hmLeCap))
    have hCnB := hCn (cols bF) (hCnOk bF)
    have hLNormB := hLNorm bF
    let Rdot : Mem 64 → Prop :=
      sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStNoTmp stPtr st0 st0.cert.err_code ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh
    let xColA := (pb.xWs.drop ((cols aF).val * P.n)).take P.n
    let xColB := (pb.xWs.drop ((cols bF).val * P.n)).take P.n
    let lRowA := (psdb0.lWs.drop (aBV.toNat * mN)).take (aBV.toNat + 1)
    let lRowB := (psdb0.lWs.drop (bBV.toNat * mN)).take (aBV.toNat + 1)
    sym =>
      fsteps_nogrp
      fcall hMulHi; rename_i gProd hGProd
      fsteps_nogrp
      fcall hAddHi; rename_i gErr hGErr
      fsteps_nogrp
      ftactic =>
        have hcbCnElem : sb0.colNormHiWs[(psdb0.colsUs[bBV.toNat]'(hColsL ▸ hbCap)).toNat]'hcbLtCn =
            sb0.colNormHiWs.getD (cols bF).val 0#64 := by
          rw [getElem_eq_getD sb0.colNormHiWs 0#64 hcbLtCn rfl, hcbElem]
        rw [hcbCnElem] at hGProd
        refine head_wp_call
          (vs := (ps.pX + BitVec.setWidth 64 (psdb0.colsUs.getD aBV.toNat 0#32) * ps.n * 8#64,
            ps.pX + BitVec.setWidth 64 (psdb0.colsUs[bBV.toNat]'(hColsL ▸ hbCap)) * ps.n * 8#64,
            ps.n, gErr, stPtr + 40#64, stPtr + 48#64, ())) rfl
          (hDotNorm _ mB _ X ⟨xColA, xColB, tloB, thiB, Rdot,
            by dsimp only [Rdot, sddStNoTmp]; fperm hmB,
            fun mR hmR =>
              ⟨by rw [hxaPtr]
                  exact array64_slice_ro (Rw := sddProbCells probPtr ps ⋆ array64 ps.pRho pb.rhoWs ⋆
                    sddStNoTmp stPtr st0 st0.cert.err_code ⋆
                    array64 st0.pColNormHi sb0.colNormHiWs ⋆
                    sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
                    array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                    array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh)
                    (fperm% hmR) hxaFit,
               by rw [hxbPtr]
                  exact array64_slice_ro (Rw := sddProbCells probPtr ps ⋆ array64 ps.pRho pb.rhoWs ⋆
                    sddStNoTmp stPtr st0 st0.cert.err_code ⋆
                    array64 st0.pColNormHi sb0.colNormHiWs ⋆
                    sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
                    array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                    array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh)
                    (fperm% hmR) hxbFit⟩,
            by dsimp only [xColA]; rw [col_take_len hVal.hxL (cols aF).isLt, hPn],
            by dsimp only [xColB]; rw [col_take_len hVal.hxL (cols bF).isLt, hPn],
            Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
            fun okG gLo gHi mG hmG hokG => ?_⟩)
        have hmG' : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
            sddStCells stPtr st0 st0.cert.err_code gLo gHi ⋆
            array64 st0.pColNormHi sb0.colNormHiWs ⋆
            sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
            array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
            array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh) mG := by
          dsimp only [Rdot] at hmG; rw [sddStCells_split_tmp]; fperm hmG
        clear hmG
        cases okG
        · sym => fsteps; tactic => exact hFail 5#64 gLo gHi rowWs _ hRowL (by fperm)
        obtain ⟨_, _, _, _, hGPos, hGErrF⟩ := hokG rfl
        have hGBd : f64ValRat gLo ≤ subGram cols P.X aF bF ∧
            subGram cols P.X aF bF ≤ f64ValRat gHi := by
          have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
              normSq (fun i : Fin n' => f64ValRat (xColA.getD i.val 0#64)) ≤
                ratSq (f64ValRat (sb0.colNormHiWs.getD (cols aF).val 0#64)) ∧
              normSq (fun i : Fin n' => f64ValRat (xColB.getD i.val 0#64)) ≤
                ratSq (f64ValRat (sb0.colNormHiWs.getD (cols bF).val 0#64)) ∧
              dot (fun i : Fin n' => f64ValRat (xColA.getD i.val 0#64))
                (fun i : Fin n' => f64ValRat (xColB.getD i.val 0#64)) = subGram cols P.X aF bF := by
            intro n' hnE; subst hnE
            have hA : (fun i : Fin P.n => f64ValRat (xColA.getD i.val 0#64)) = P.col (cols aF) :=
              funext fun i => by
                dsimp only [xColA]; rw [col_take_getD i.isLt, hVal.hxVal i (cols aF) (hCnA.2.2.1 i)]
                rfl
            have hB : (fun i : Fin P.n => f64ValRat (xColB.getD i.val 0#64)) = P.col (cols bF) :=
              funext fun i => by
                dsimp only [xColB]; rw [col_take_getD i.isLt, hVal.hxVal i (cols bF) (hCnB.2.2.1 i)]
                rfl
            rw [hA, hB]; exact ⟨hCnA.2.2.2, hCnB.2.2.2, rfl⟩
          obtain ⟨hcaN', hcbN', hdotEq⟩ := hfn ps.n.toNat hPn
          have hres := sdd_dot_norm_enc_general (hPn.symm ▸ hCsN) (hPn.symm ▸ hn1)
            hCnA.2.1 hCnB.2.1 hcaN' hcbN' hNcGa hGProd hGErr hGErrF hGPos
          rwa [hdotEq] at hres
        sym =>
          fsteps_nogrp
          fcall hMulHi; rename_i mProd hMProd
          fsteps_nogrp
          fcall hAddHi; rename_i mErr hMErr
          fsteps_nogrp
          tactic =>
            have hLNbElem : psdb0.lNormHiWs[bBV.toNat]'(hLNL ▸ hbCap) =
                psdb0.lNormHiWs.getD bBV.toNat 0#64 :=
              getElem_eq_getD psdb0.lNormHiWs 0#64 (hLNL ▸ hbCap) rfl
            rw [hLNbElem] at hMProd
            refine head_wp_call
              (vs := (psd0.pL + aBV * psd0.m * 8#64, psd0.pL + bBV * psd0.m * 8#64,
                aBV + 1#64, mErr, stPtr + 40#64, stPtr + 48#64, ())) rfl
              (hDotNorm _ mG _ X ⟨lRowA, lRowB, gLo, gHi, Rdot,
                by dsimp only [Rdot, sddStNoTmp]; fperm hmG',
                fun mR hmR =>
                  ⟨by rw [hlaPtr]
                      exact array64_slice_ro (Rw := sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                        array64 ps.pRho pb.rhoWs ⋆ sddStNoTmp stPtr st0 st0.cert.err_code ⋆
                        array64 st0.pColNormHi sb0.colNormHiWs ⋆ sddPsdCells psdPtr psd0 ⋆
                        array (t := i32) psd0.pCols psdb0.colsUs ⋆
                        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                        array64 psd0.pRowErr rowWs ⋆ Rsh) (fperm% hmR) hlaFit,
                   by rw [hlbPtr]
                      exact array64_slice_ro (Rw := sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                        array64 ps.pRho pb.rhoWs ⋆ sddStNoTmp stPtr st0 st0.cert.err_code ⋆
                        array64 st0.pColNormHi sb0.colNormHiWs ⋆ sddPsdCells psdPtr psd0 ⋆
                        array (t := i32) psd0.pCols psdb0.colsUs ⋆
                        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                        array64 psd0.pRowErr rowWs ⋆ Rsh) (fperm% hmR) hlbFit⟩,
                by dsimp only [lRowA]; rw [List.length_take, List.length_drop, ha1BV]; omega,
                by dsimp only [lRowB]; rw [List.length_take, List.length_drop, ha1BV]; omega,
                by rw [ha1BV]; omega,
                fun okM mLo mHi mM hmM hokM => ?_⟩)
            have hmM' : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆
                array64 st0.pColNormHi sb0.colNormHiWs ⋆
                sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
                array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh) mM := by
              dsimp only [Rdot] at hmM; rw [sddStCells_split_tmp]; fperm hmM
            clear hmM
            cases okM
            · sym => fsteps; tactic => exact hFail 5#64 mLo mHi rowWs _ hRowL (by fperm)
            obtain ⟨_, _, _, _, hMPos, hMErrF⟩ := hokM rfl
            have hMBd : f64ValRat mLo ≤ matMulT L_mat aF bF ∧
                matMulT L_mat aF bF ≤ f64ValRat mHi := by
              have hfn : ∀ (k' : Nat) (hkE : k' = aBV.toNat + 1),
                  normSq (fun i : Fin k' => f64ValRat (lRowA.getD i.val 0#64)) ≤
                    ratSq (f64ValRat (psdb0.lNormHiWs.getD aBV.toNat 0#64)) ∧
                  normSq (fun i : Fin k' => f64ValRat (lRowB.getD i.val 0#64)) ≤
                    ratSq (f64ValRat (psdb0.lNormHiWs.getD bBV.toNat 0#64)) ∧
                  dot (fun i : Fin k' => f64ValRat (lRowA.getD i.val 0#64))
                    (fun i : Fin k' => f64ValRat (lRowB.getD i.val 0#64)) =
                    matMulT L_mat aF bF := by
                intro k' hkE; subst hkE
                have hLA : (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowA.getD i.val 0#64)) =
                    fun i : Fin (aBV.toNat + 1) =>
                      L_mat aF ⟨i.val, Nat.lt_of_lt_of_le i.isLt haLt⟩ :=
                  funext fun i => by
                    dsimp only [lRowA, L_mat, aF]
                    rw [list_getD_take_lt _ _ _ _ i.isLt, list_getD_drop_eq]
                have hLB : (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowB.getD i.val 0#64)) =
                    fun i : Fin (aBV.toNat + 1) =>
                      L_mat bF ⟨i.val, Nat.lt_of_lt_of_le i.isLt haLt⟩ :=
                  funext fun i => by
                    dsimp only [lRowB, L_mat, bF]
                    rw [list_getD_take_lt _ _ _ _ i.isLt, list_getD_drop_eq]
                have hN1 :
                    normSq (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowA.getD i.val 0#64)) ≤
                    ratSq (f64ValRat (psdb0.lNormHiWs.getD aBV.toNat 0#64)) := by
                  rw [hLA]; exact hLNormA.2.2
                have hN2 :
                    normSq (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowB.getD i.val 0#64)) ≤
                    ratSq (f64ValRat (psdb0.lNormHiWs.getD bBV.toNat 0#64)) := by
                  rw [hLB]
                  exact Rat.le_trans
                    (normSq_prefix_le (Nat.succ_le_succ habLe)
                      (fun k => f64ValRat (psdb0.lWs.getD (bBV.toNat * mN + k) 0#64)))
                    hLNormB.2.2
                have hDotEq : dot (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowA.getD i.val 0#64))
                    (fun i : Fin (aBV.toNat + 1) => f64ValRat (lRowB.getD i.val 0#64)) =
                    matMulT L_mat aF bF := by
                  rw [hLA, hLB]
                  exact (lowerTri_matMulT_eq_dot_prefix (fun i j hij => (hLTri i j).2 hij)
                    aF bF habLe).symm
                exact ⟨hN1, hN2, hDotEq⟩
              obtain ⟨hcaN', hcbN', hdotEq⟩ := hfn (aBV + 1#64).toNat ha1BV
              have hres := sdd_dot_norm_enc_general
                (csConstsOk_mono (ha1BV ▸ haLt) hCsM) (ha1BV ▸ Nat.succ_pos _)
                hLNormA.2.1 hLNormB.2.1 hcaN' hcbN' hMcLa hMProd hMErr hMErrF hMPos
              rwa [hdotEq] at hres
            dsimp only
            rw [wp_jnz]
            refine ⟨fun _ => ?_, fun h => nomatch h⟩
            have hStepB : ∀ (rowWs' : List (BitVec 64))
                (e' : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat) (m' : Mem 64),
                rowWs'.length = psd0.mCap.toNat →
                (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                  sddStCells stPtr st0 st0.cert.err_code mLo mHi ⋆
                  array64 st0.pColNormHi sb0.colNormHiWs ⋆ sddPsdCells psdPtr psd0 ⋆
                  array (t := i32) psd0.pCols psdb0.colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
                  array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                  array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
                SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
                  (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
                  (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)) aBV.toNat (bBV.toNat + 1)
                  rowWs' e' →
                Jb (bBV + 1, ()) m' := fun rowWs' e' m' hRowL' hm' hInv' =>
              ihB (bBV + 1, ()) m'
                (by
                  change mN - (bBV + 1).toNat < mN - bBV.toNat
                  rw [hb1]; exact n_sub_succ_lt hbLt)
                ⟨mLo, mHi, rowWs', e', hm', hRowL', by rw [hb1]; omega,
                  hb1 ▸ hbLt, by rw [hb1]; exact hInv'⟩
            fsplit_wp (sdd_inner_after_dots_wp hAddHi hSubLo hSubHi hmCapLe hmLeCap hRhoL hRowL
              habLe hbLt hInvB hGBd.1 hGBd.2 hMBd.1 hMBd.2 hmM' hFail hStepB)

public section

theorem l0c1_psd_check_sdd_wp {Γ : Env}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec) :
    ∀ xs m Q X, l0c1PsdCheckSddSpec xs m Q X →
      Func.wp Γ l0c1_psd_check_sdd_body xs m Q X := by
  rintro ⟨probPtr, stPtr, psdPtr, mCoeff, mEta, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st0, sb0, psd0, psdb0, R, hColsLt, hm0, hVal, hsbWf, hpsdbWf,
     hm2, hmLeCap, hmCapLe, hCsN, hCsM, hCn, ⟨hCnOk, hLTri, hLNorm, hInitArr⟩, hQ⟩
  unfold Func.wp l0c1_psd_check_sdd_body
  have hge2Cap : 2 ≤ psd0.mCap.toNat := Nat.le_trans hm2 hmLeCap
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  unfold L0C1PsdBufsWf at hpsdbWf
  simp only [hnotLtCap, ↓reduceIte] at hpsdbWf
  rcases hpsdbWf with ⟨hColsL, hPadL, hLL, hLNL, hRhoL, hRowL0, hXLoL, hXHiL, hEtaL⟩
  have hCnHiL : sb0.colNormHiWs.length = P.p := hsbWf.2.2.2.1
  let mN := psd0.m.toNat
  let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
  let L_mat : Fin mN → Fin mN → Rat := fun a b =>
    f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
  let B_diag : Fin mN → Rat := fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64)
  have hm512 : mN ≤ 512 := Nat.le_trans hmLeCap (Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p))
  let Rsh : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
      array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
      array64 psd0.pXtyLo psdb0.xtyLoWs ⋆ array64 psd0.pXtyHi psdb0.xtyHiWs ⋆
      array64 psd0.pEtaBuf psdb0.etaBufWs ⋆ R)
  have hmU : (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      sddStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆
      sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr psdb0.rowErrWs ⋆ Rsh) mem := by
    unfold L0C1ProbMem L0C1StateMem L0C1PsdMem at hm0
    simp only [hge2Cap, ↓reduceIte] at hm0
    rw [probMem_split_sdd, stMem_split_sdd, psdMem_split_sdd] at hm0
    dsimp only [Rsh]; unfold Shield; fperm hm0
  have hDone : ∀ (ok : Bool) (errC tlo thi : BitVec 64)
      (rhoWs' rowWs' : List (BitVec 64)) (m' : Mem 64),
      rhoWs'.length = psd0.mCap.toNat → rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 errC tlo thi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff rhoWs' ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      (ok = true →
        (∀ a : Fin mN, f64IsFinite (rhoWs'.getD a.val 0#64) = true ∧
          0 ≤ f64ValRat (rhoWs'.getD a.val 0#64)) ∧
        ∃ (B_diag : RVec mN) (e : Fin mN → Fin mN → Rat),
          (∀ a b : Fin mN,
            (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L_mat a b).abs ≤
              e a b) ∧
          (∀ a b : Fin mN, e a b = e b a) ∧
          (∀ a : Fin mN,
            f64ValRat (rhoWs'.getD a.val 0#64) ≤ P.rho (cols a) + B_diag a - rowErr e a)) →
      Q (ok, ()) m' := by
    intro ok errC tlo thi rhoWs' rowWs' m' hrhoL' hrowL' hm' hpost
    let st' := { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
    let psdb' := { psdb0 with rhoEffWs := rhoWs', rowErrWs := rowWs' }
    refine hQ ok st' psdb' m' (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
          exact ⟨hColsL, hPadL, hLL, hLNL, hrhoL', hrowL', hXLoL, hXHiL, hEtaL⟩)
      ?_ hpost
    unfold L0C1ProbMem L0C1StateMem L0C1PsdMem
    simp only [hge2Cap, ↓reduceIte]
    rw [probMem_split_sdd, ← stMem_join_sdd stPtr st0 errC tlo thi, psdMem_split_sdd]
    dsimp only [Rsh] at hm'; unfold Shield at hm'; fperm hm'
  have hFail : ∀ (errC tlo thi : BitVec 64) (rowWs' : List (BitVec 64)) (m' : Mem 64),
      rowWs'.length = psd0.mCap.toNat →
      (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        sddStCells stPtr st0 errC tlo thi ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
      Q (false, ()) m' :=
    fun errC tlo thi rowWs' m' hrowL' hm' =>
      hDone false errC tlo thi psdb0.rhoEffWs rowWs' m' hRhoL hrowL' hm' (fun h => nomatch h)
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (aBV, ()) mA =>
          ∃ (tloA thiA : BitVec 64) (rowWs : List (BitVec 64)) (e : Fin mN → Fin mN → Rat),
            (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
              sddStCells stPtr st0 st0.cert.err_code tloA thiA ⋆
              array64 st0.pColNormHi sb0.colNormHiWs ⋆
              sddPsdCells psdPtr psd0 ⋆ array (t := i32) psd0.pCols psdb0.colsUs ⋆
              array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
              array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr rowWs ⋆ Rsh) mA ∧
            rowWs.length = psd0.mCap.toNat ∧ aBV.toNat ≤ mN ∧
            SddLoopInv P cols L_mat B_diag aBV.toNat aBV.toNat rowWs e)
        (fun (aBV, ()) _ => mN - aBV.toNat)
        (fun Ja hJa => by
          sym => fsteps; tactic =>
            exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, psdb0.rowErrWs, fun _ _ => 0,
              hmU, hRowL0, Nat.zero_le _,
              sddLoopInv_init P cols L_mat B_diag psdb0.rowErrWs (fun k => (hInitArr k).2.2)⟩)
        (fun Ja (aBV, ()) mA ⟨tloA, thiA, rowWs, e, hmA, hRowL, haLe, hInvA⟩ ihA => ?_)
      by_cases haDone : mN ≤ aBV.toNat
      · have haEq : aBV.toNat = mN := Nat.le_antisymm haLe haDone
        rw [haEq] at hInvA
        obtain ⟨heSym, heBd, hRowBd⟩ := sddLoopInv_done hInvA
        sym =>
          fsteps_nogrp
          ftactic =>
            fsplit_wp (sdd_rho_loop_wp hAddLo hSubLo hVal hmCapLe hm2 hmLeCap hColsL hRhoL hRowL
              heSym heBd hRowBd hmA hDone)
      · have haLt : aBV.toNat < mN := Nat.lt_of_not_ge haDone
        have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
        have ha1 := bv64_add1_toNat aBV (by omega)
        let aF : Fin mN := ⟨aBV.toNat, haLt⟩
        have hcaElem :
            psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap) = psdb0.colsUs.getD aBV.toNat 0#32 :=
          getElem_eq_getD psdb0.colsUs 0#32 (hColsL ▸ haCap) rfl
        have hcaLtCn :
            (psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat < sb0.colNormHiWs.length := by
          rw [hcaElem, hCnHiL]; exact hColsLt aF
        sym =>
          fsteps_nogrp
          fcall hMulHi; rename_i ncGa hNcGa
          fsteps_nogrp
          fcall hMulHi; rename_i mcLa hMcLa
          fsteps_nogrp
          tactic =>
            have hCnElem :
                sb0.colNormHiWs[(psdb0.colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat]'hcaLtCn =
                sb0.colNormHiWs.getD (psdb0.colsUs.getD aBV.toNat 0#32).toNat 0#64 := by
              rw [getElem_eq_getD sb0.colNormHiWs 0#64 hcaLtCn rfl, hcaElem]
            have hLNElem : psdb0.lNormHiWs[aBV.toNat]'(hLNL ▸ haCap) =
                psdb0.lNormHiWs.getD aBV.toNat 0#64 :=
              getElem_eq_getD psdb0.lNormHiWs 0#64 (hLNL ▸ haCap) rfl
            rw [hCnElem] at hNcGa
            rw [hLNElem] at hMcLa
            rw [hcaElem]
            have hStepA : ∀ (tloN thiN : BitVec 64) (rowWs' : List (BitVec 64))
                (e' : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat) (m' : Mem 64),
                rowWs'.length = psd0.mCap.toNat →
                (sddProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                  sddStCells stPtr st0 st0.cert.err_code tloN thiN ⋆
                  array64 st0.pColNormHi sb0.colNormHiWs ⋆ sddPsdCells psdPtr psd0 ⋆
                  array (t := i32) psd0.pCols psdb0.colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
                  array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                  array64 psd0.pRowErr rowWs' ⋆ Rsh) m' →
                SddLoopInv P (fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩)
                  (fun a b => f64ValRat (psdb0.lWs.getD (a.val * psd0.m.toNat + b.val) 0#64))
                  (fun a => f64ValRat (psdb0.rhoEffWs.getD a.val 0#64))
                  (aBV.toNat + 1) (aBV.toNat + 1) rowWs' e' →
                Ja (aBV + 1, ()) m' := fun tloN thiN rowWs' e' m' hRowL' hm' hInv' =>
              ihA (aBV + 1, ()) m'
                (by
                  change mN - (aBV + 1).toNat < mN - aBV.toNat
                  rw [ha1]; exact n_sub_succ_lt haLt)
                ⟨tloN, thiN, rowWs', e', hm', hRowL', ha1 ▸ haLt, by rw [ha1]; exact hInv'⟩
            fsplit_wp (sdd_inner_loop_wp hAddHi hSubLo hSubHi hMulHi hDotNorm hVal hCnHiL
              hmCapLe hm2 hmLeCap hColsL hLL hLNL hRhoL hRowL hCsN hCsM hCn hCnOk hLTri hLNorm
              haLt hNcGa hMcLa hInvA hmA hFail hStepA)

end

#assert_std3 d_true
#assert_std3 n_sub_succ_lt
#assert_std3 n_lt_succ_ne
#assert_std3 zext32_toNat
#assert_std3 array64_chunk_off
#assert_std3 array64_cons_off
#assert_std3 l0c1_psd_check_sdd_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckSdd
