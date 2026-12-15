/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ObbtHelpers`: OBBT Math Bridges + Nonneg/Unseen-X WPs (`<= std3`)

1. Pure math bridges connecting `Spec.L0ObbtSoundness` to `EvalCjTopPost`, `ObbtBoxRefines`,
   `L0C1PoolInv`, and standalone `decodeProbWords pws = some P` construction.
2. FrameCalc V2 WP proofs for `l0c1_obbt_check_nonneg` and `l0c1_certify_unseen_x`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerSpecs CheckerHelpers L0CardSpecs Specs FrameHelpers
open MathHelpers El0psMathHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_le_sub1 {a b : Nat} (h : a < b) : a ≤ b - 1 := Nat.le_sub_one_of_lt h
private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < c * d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (Nat.mul_comm d c ▸ Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)
private theorem n_align8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)

/-! ## 1. Pure Math Bridges (`ObbtBoxRefines`, Root Dual Sphere, & `decodeProbWords`) -/

private theorem hiOptLe_refl (a : Option Rat) : hiOptLe a a := by
  cases a with
  | none => trivial
  | some _ => exact Rat.le_refl

private theorem hiOptLe_trans {a b c : Option Rat}
    (h1 : hiOptLe a b) (h2 : hiOptLe b c) : hiOptLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [hiOptLe] at h1 h2 ⊢ <;>
    first | trivial | exact False.elim h1 | exact False.elim h2 | exact Rat.le_trans h1 h2

private theorem optBoundLe_of_loSat_hiSat {lo hi : Option Rat} {z : Rat}
    (hlo : loSat lo z) (hhi : hiSat hi z) : optBoundLe lo hi = true := by
  cases lo <;> cases hi <;> simp only [optBoundLe, decide_eq_true_eq, loSat, hiSat] at hlo hhi ⊢
  · exact Rat.le_trans hlo hhi

private theorem hiSat_of_hiOptLe {a b : Option Rat} {z : Rat}
    (hle : hiOptLe a b) (ha : hiSat a z) : hiSat b z := by
  cases a <;> cases b <;> simp only [hiOptLe, hiSat] at hle ha ⊢ <;>
    first | trivial | exact False.elim hle | exact Rat.le_trans ha hle

private theorem unifiedProbWithHi_boxFeas_imp {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    (hle : ∀ j, hiOptLe (hi' j) (P.hi j)) {β : RVec P.p}
    (hβ : (unifiedProbWithHi P hi' hbox').BoxFeas β) : P.BoxFeas β :=
  fun j => ⟨(hβ j).1, hiSat_of_hiOptLe (hle j) (hβ j).2⟩

private theorem unifiedProbWithHi_feas_imp {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    {flags : BitVec 64} {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    (hle : ∀ j, hiOptLe (hi' j) (P.hi j)) {β : RVec P.p}
    (hβ : L0C1Feas (unifiedProbWithHi P hi' hbox') flags K dmin compId β) :
    L0C1Feas P flags K dmin compId β :=
  ⟨unifiedProbWithHi_boxFeas_imp hle hβ.1, hβ.2⟩

public section

theorem unifiedProbWithHi_validProb {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    {hi' : Fin P.p → Option Rat} {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hzero' : ∀ j, hiSat (hi' j) 0) :
    L0C1ValidProb (unifiedProbWithHi P hi' hbox') lam0 flags nComps compId :=
  ⟨hval.1, hval.2.1, hval.2.2.1,
    fun j => ⟨(hval.2.2.2.1 j).1, hzero' j, (hval.2.2.2.1 j).2.2⟩, hval.2.2.2.2⟩

theorem obbtBoxRefines_hbox {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K nComps M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    {hi' : Fin P.p → Option Rat}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (href : ObbtBoxRefines P lam0 flags K dmin compId M pool tol hi') :
    ∀ j : Fin P.p, optBoundLe (P.lo j) (hi' j) = true :=
  fun j => optBoundLe_of_loSat_hiSat (hval.2.2.2.1 j).1 (href.1 j).2

theorem obbtBoxRefines_init {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K nComps M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId) :
    ObbtBoxRefines P lam0 flags K dmin compId M pool tol P.hi :=
  ⟨fun j => ⟨hiOptLe_refl (P.hi j), (hval.2.2.2.1 j).2.1⟩, fun _ hβ => Or.inl fun j => (hβ.1 j).2⟩

theorem obbtBoxRefines_pool_mono {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool pool' : TopMPool P.p}
    {hi' : Fin P.p → Option Rat}
    (href : ObbtBoxRefines P lam0 flags K dmin compId M pool tol hi')
    (hmono : pool.len = M → 0 < M → pool'.len = M ∧ pool'.pHi (M - 1) ≤ pool.pHi (M - 1)) :
    ObbtBoxRefines P lam0 flags K dmin compId M pool' tol hi' := by
  refine ⟨href.1, fun β hβ => ?_⟩
  rcases href.2 β hβ with hhi | ⟨hfull, hMpos, hcut⟩
  · exact Or.inl hhi
  · have ⟨hfull', hle'⟩ := hmono hfull hMpos
    exact Or.inr ⟨hfull', hMpos, by grind⟩

theorem obbtBoxRefines_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    {hi1 hi2 : Fin P.p → Option Rat}
    {hbox1 : ∀ j, optBoundLe (P.lo j) (hi1 j) = true}
    (htol : 0 ≤ tol)
    (href1 : ObbtBoxRefines P lam0 flags K dmin compId M pool tol hi1)
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hhi2 : ∀ j : Fin P.p, hiOptLe (hi2 j) (hi1 j) ∧ hiSat (hi2 j) 0)
    (hstep : ∀ β : RVec P.p,
      L0C1Feas (unifiedProbWithHi P hi1 hbox1) flags K dmin compId β →
      unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1) →
      ∀ j : Fin P.p, hiSat (hi2 j) (β j)) :
    ObbtBoxRefines P lam0 flags K dmin compId M pool tol hi2 := by
  refine ⟨fun j => ⟨hiOptLe_trans (hhi2 j).1 (href1.1 j).1, (hhi2 j).2⟩, fun β hβ => ?_⟩
  rcases href1.2 β hβ with hhi1 | hcut
  · by_cases hle : unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1)
    · have hβ1 : L0C1Feas (unifiedProbWithHi P hi1 hbox1) flags K dmin compId β :=
        ⟨fun j => ⟨(hβ.1 j).1, hhi1 j⟩, hβ.2⟩
      exact Or.inl (hstep β hβ1 hle)
    · exact Or.inr ⟨hfull, hMpos, by grind⟩
  · exact Or.inr hcut

theorem obbt_poolInv_tighten_gen {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    {hi1 hi2 : Fin P.p → Option Rat}
    {hbox1 : ∀ j, optBoundLe (P.lo j) (hi1 j) = true}
    {hbox2 : ∀ j, optBoundLe (P.lo j) (hi2 j) = true}
    {stack : List (L0C1Node P.p)} {extra : RVec P.p → Prop}
    (hinv1 : L0C1PoolInv (unifiedProbWithHi P hi1 hbox1) lam0 flags K dmin compId M pool tol
      stack [] extra)
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hle : ∀ j : Fin P.p, hiOptLe (hi2 j) (hi1 j))
    (hstep : ∀ β : RVec P.p,
      L0C1Feas (unifiedProbWithHi P hi1 hbox1) flags K dmin compId β →
      unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1) →
      ∀ j : Fin P.p, hiSat (hi2 j) (β j)) :
    L0C1PoolInv (unifiedProbWithHi P hi2 hbox2) lam0 flags K dmin compId M pool tol
      stack [] extra := by
  refine ⟨⟨hinv1.1.1, fun a ha => ?_, hinv1.1.2.2.1, hinv1.1.2.2.2⟩,
    hinv1.2.1, hinv1.2.2.1, fun β hβ => ?_⟩
  · have ⟨hFa, hObjA⟩ := hinv1.1.2.1 a ha
    have haM : a < M := hfull ▸ ha
    have hMLt : M - 1 < pool.len := by rw [hfull]; exact n_sub1_lt hMpos
    have hLeM : pool.pHi a ≤ pool.pHi (M - 1) := hinv1.1.2.2.2 a (M - 1) (n_le_sub1 haM) hMLt
    have hObjM : unifiedL0Obj P lam0 (pool.beta a) ≤ pool.pHi (M - 1) := Rat.le_trans hObjA hLeM
    have hBox2 : (unifiedProbWithHi P hi2 hbox2).BoxFeas (pool.beta a) :=
      fun j => ⟨(hFa.1 j).1, hstep (pool.beta a) hFa hObjM j⟩
    exact ⟨⟨hBox2, hFa.2⟩, hObjA⟩
  · exact hinv1.2.2.2 β ⟨fun j => ⟨(hβ.1 j).1, hiSat_of_hiOptLe (hle j) (hβ.1 j).2⟩, hβ.2⟩

theorem obbt_poolInv_tighten_root {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    {hi1 hi2 : Fin P.p → Option Rat}
    {hbox1 : ∀ j, optBoundLe (P.lo j) (hi1 j) = true}
    {hbox2 : ∀ j, optBoundLe (P.lo j) (hi2 j) = true}
    (hinv1 : L0C1PoolInv (unifiedProbWithHi P hi1 hbox1) lam0 flags K dmin compId M pool tol
      [l0c1RootNode P.p] [])
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hstep : ∀ β : RVec P.p,
      L0C1Feas (unifiedProbWithHi P hi1 hbox1) flags K dmin compId β →
      unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1) →
      ∀ j : Fin P.p, hiSat (hi2 j) (β j)) :
    L0C1PoolInv (unifiedProbWithHi P hi2 hbox2) lam0 flags K dmin compId M pool tol
      [l0c1RootNode P.p] [] := by
  have hconsRoot : ∀ β : RVec P.p, L0C1NodeConsistent (l0c1RootNode P.p) β := fun β =>
    ⟨fun _ h => by simp [l0c1RootNode] at h,
     fun _ h => by simp [l0c1RootNode] at h,
     fun g h => by simp [l0c1RootNode] at h⟩
  refine ⟨⟨hinv1.1.1, fun a ha => ?_, hinv1.1.2.2.1, hinv1.1.2.2.2⟩,
    hinv1.2.1, hinv1.2.2.1,
    fun β _ => Or.inr (Or.inl ⟨l0c1RootNode P.p, List.Mem.head _, hconsRoot β⟩)⟩
  have ⟨hFa, hObjA⟩ := hinv1.1.2.1 a ha
  have haM : a < M := hfull ▸ ha
  have hMLt : M - 1 < pool.len := by rw [hfull]; exact n_sub1_lt hMpos
  have hLeM : pool.pHi a ≤ pool.pHi (M - 1) := hinv1.1.2.2.2 a (M - 1) (n_le_sub1 haM) hMLt
  have hObjM : unifiedL0Obj P lam0 (pool.beta a) ≤ pool.pHi (M - 1) := Rat.le_trans hObjA hLeM
  have hBox2 : (unifiedProbWithHi P hi2 hbox2).BoxFeas (pool.beta a) :=
    fun j => ⟨(hFa.1 j).1, hstep (pool.beta a) hFa hObjM j⟩
  exact ⟨⟨hBox2, hFa.2⟩, hObjA⟩

theorem obbt_poolInv_transfer_back {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    {hi' : Fin P.p → Option Rat} {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    {extra : RVec P.p → Prop}
    (href : ObbtBoxRefines P lam0 flags K dmin compId M pool tol hi')
    (hinv' : L0C1PoolInv (unifiedProbWithHi P hi' hbox') lam0 flags K dmin compId M pool tol
      [] [] extra) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol [] [] extra := by
  refine ⟨⟨hinv'.1.1, fun a ha => ?_, hinv'.1.2.2.1, hinv'.1.2.2.2⟩,
    hinv'.2.1, hinv'.2.2.1, fun β hβ => ?_⟩
  · have ⟨hFa, hOa⟩ := hinv'.1.2.1 a ha
    exact ⟨unifiedProbWithHi_feas_imp (fun j => (href.1 j).1) hFa, hOa⟩
  · rcases href.2 β hβ with hhi | hcut
    · exact hinv'.2.2.2 β ⟨fun j => ⟨(hβ.1 j).1, hhi j⟩, hβ.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcut)))

/-- **Root Dual-Gap Sphere from `EvalCjTopPost` (`<= std3`):** -/
theorem obbt_root_eval_dual_sphere {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {θ : RVec P.n} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hμ : 0 ≤ f64ValRat muB)
    (hfit : f64ValRat fitBit ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hC : ∀ j : Fin P.p, ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat (cjWs.getD j.val 0#64))
    (heval : EvalCjTopPost P lam0 flags nComps K M compId (l0c1RootNode P.p)
      poolPHiWs fitBit muB dLoBit tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs) :
    normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤
      2 * (unifiedL0Obj P lam0 β - f64ValRat dLoBit) := by
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let μ := f64ValRat muB
  rcases heval with ⟨_, _, _, _, _, _, _, _, hDprop, _, hclP, hDbd⟩
  have hk1Zero : finCount (fun j : Fin P.p => (l0c1RootNode P.p).raw j == 2#8) = 0 := by
    have : (fun j : Fin P.p => (l0c1RootNode P.p).raw j == 2#8) = fun _ => false :=
      funext fun _ => rfl
    rw [this]; exact finCount_false
  have hFix0 : finSum (fun j : Fin P.p => if (l0c1RootNode P.p).raw j = 2#8 then lam0 j else 0) =
      0 := by
    have : (fun j : Fin P.p => if (l0c1RootNode P.p).raw j = 2#8 then lam0 j else 0) =
        fun _ => 0 := funext fun _ => by simp [l0c1RootNode]
    rw [this]; exact finSum_zero
  have hFixC0 : finSum (fun j : Fin P.p => if (l0c1RootNode P.p).raw j = 2#8 then C j else 0) =
      0 := by
    have : (fun j : Fin P.p => if (l0c1RootNode P.p).raw j = 2#8 then C j else 0) =
        fun _ => 0 := funext fun _ => by simp [l0c1RootNode]
    rw [this]; exact finSum_zero
  have hMp0 : ∀ f : Fin 64 → Rat,
      finSum (fun g : Fin 64 =>
        if ((((l0c1RootNode P.p).mm >>> g.val) &&& 1#64) == 1#64) then f g else 0) = 0 := by
    intro f
    have : (fun g : Fin 64 =>
        if ((((l0c1RootNode P.p).mm >>> g.val) &&& 1#64) == 1#64) then f g else 0) =
        fun _ => 0 := funext fun g => by simp [l0c1RootNode]
    rw [this]; exact finSum_zero
  have hcardLe : supportCount β ≤ K := by
    have hc := hfeas.2.1; unfold l0c1CardMode at hc
    by_cases he : l0c1HasExactK flags = true
    · simp only [he, ↓reduceIte, CardFeas] at hc; exact Nat.le_of_eq hc
    · simp only [he, Bool.false_eq_true, ↓reduceIte, CardFeas] at hc; exact hc
  have hmuSum : finSum (fun j : Fin P.p => if β j ≠ 0 then μ else 0) ≤ (K : Rat) * μ := by
    have h1 : finSum (fun j : Fin P.p => if β j ≠ 0 then μ else 0) =
        (supportCount β : Rat) * μ := by
      unfold supportCount
      rw [← finSum_ite_bool_const _ μ]
      refine finSum_congr fun j => ?_
      by_cases h0 : β j = 0 <;> simp [h0]
    rw [h1]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcardLe) hμ
  have hactSplit : finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) =
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j - μ else 0) +
      finSum (fun j : Fin P.p => if β j ≠ 0 then μ else 0) := by
    rw [← finSum_add]; refine finSum_congr fun j => ?_
    by_cases h0 : β j = 0 <;> simp [h0] <;> grind
  have hdLoLe : f64ValRat dLoBit ≤
      f64ValRat fitBit - finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) := by
    rw [hk1Zero, Nat.sub_zero, hFix0, hMp0, Rat.add_zero, Rat.add_zero] at hDbd
    by_cases hcd : l0c1HasCompDist flags = true
    · simp only [hcd, ↓reduceIte] at hDbd
      rw [hFixC0, hMp0, Rat.zero_add, Rat.add_zero] at hDbd
      have hcdB : finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j - μ else 0) ≤
          finSum (fun c : Fin nComps => clG c.val) := by
        have hVcd := hval.2.2.2.2; rw [ite_eq_left hcd] at hVcd
        have hcompBd := hVcd.2.2
        have hpart : finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j - μ else 0) =
            finSum (fun c : Fin nComps =>
              finSum (fun j : Fin P.p =>
                if compId j = c.val then (if β j ≠ 0 then C j - lam0 j - μ else 0) else 0)) := by
          rw [finSum_swap]; refine finSum_congr fun j => ?_
          let cJ : Fin nComps := ⟨compId j, hcompBd j⟩
          rw [finSum_congr (g := fun c : Fin nComps =>
              if c = cJ then (if β j ≠ 0 then C j - lam0 j - μ else 0) else 0)
            (fun c => by
              by_cases hc : c = cJ
              · subst hc; simp [cJ]
              · have hne : compId j ≠ c.val := fun h => hc (Fin.ext h.symm)
                simp [hc, hne]), finSum_ite_eq]
        rw [hpart]; refine finSum_le fun c => ?_
        by_cases hex : ∃ j0 : Fin P.p, compId j0 = c.val ∧ β j0 ≠ 0
        · obtain ⟨j0, hcj0, hnz0⟩ := hex
          have heq : finSum (fun j : Fin P.p =>
              if compId j = c.val then (if β j ≠ 0 then C j - lam0 j - μ else 0) else 0) =
              C j0 - lam0 j0 - μ := by
            rw [finSum_congr (g := fun j => if j = j0 then C j0 - lam0 j0 - μ else 0) (fun j => by
              by_cases hj : j = j0
              · subst hj; simp [hcj0, hnz0]
              · simp only [hj, ↓reduceIte]
                by_cases hcj : compId j = c.val
                · have hzj := (hfeas.2.2.2 hcd j j0 hj (hcj.trans hcj0.symm)).resolve_right hnz0
                  simp [hcj, hzj]
                · simp [hcj]), finSum_ite_eq]
          rw [heq]
          exact Rat.le_trans (hDprop j0 rfl).2.2 ((hclP hcd c.val c.isLt).2.2 j0 hcj0 rfl)
        · have hz : finSum (fun j : Fin P.p =>
              if compId j = c.val then (if β j ≠ 0 then C j - lam0 j - μ else 0) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
              by_cases hcj : compId j = c.val
              · have hzj : β j = 0 := Classical.byContradiction fun hnz => hex ⟨j, hcj, hnz⟩
                simp [hcj, hzj]
              · simp [hcj]), finSum_zero]
          rw [hz]; exact (hclP hcd c.val c.isLt).2.1
      dsimp only [C, clG, μ] at *; grind
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hDbd
      have hnoncd : finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j - μ else 0) ≤
          finSum (fun j : Fin P.p => D j) := by
        refine finSum_le fun j => ?_
        by_cases h0 : β j = 0
        · simp [h0]; exact (hDprop j rfl).2.1
        · simp [h0]; exact (hDprop j rfl).2.2
      have hDsumEq : finSum (fun j : Fin P.p =>
          if (l0c1RootNode P.p).raw j = 1#8 then 0
          else if (l0c1RootNode P.p).raw j = 2#8 then C j
          else if (l0c1RootNode P.p).raw j = 0#8 then D j
          else max 0 (C j - lam0 j - μ)) = finSum (fun j : Fin P.p => D j) :=
        finSum_congr fun j => by simp [l0c1RootNode]
      rw [hDsumEq] at hDbd
      dsimp only [C, D, μ] at *; grind
  have hs := unified_l0_dual_sphere P lam0 θ C hfeas.1 hfit hC hdLoLe
  have hobjEq : unifiedL0ObjSpec P lam0 β = unifiedL0Obj P lam0 β := by
    unfold unifiedL0ObjSpec unifiedL0Obj
    congr 1; refine finSum_congr fun j => by by_cases h0 : β j = 0 <;> simp [h0] <;> grind
  rwa [hobjEq] at hs

/-- Standalone constructor `decodeProbWords pws = some P` from `ParsedL0C1ProbLayout`,
`ValidatedL0C1Prob`, and full `X` finiteness (closing `R2 P1-6` / WP-2 #1!). -/
theorem exists_decodeProbWords_of_validated_allXFin {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    (hlay : ParsedL0C1ProbLayout bufPtr pws ps pb)
    (hval : ValidatedL0C1Prob ps pb P)
    (hxFin : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true) :
    decodeProbWords pws = some P := by
  have hlayCopy := hlay
  rcases hlay with ⟨_, hmag, hver, hnW, hpW, hngW, hflW, _, _, _, _, _, hpM, hsz, htotW,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  have hnEq : ps.n.toNat = P.n := hval.hn
  have hpEq : ps.p.toNat = P.p := hval.hp
  have hpM_bwen : P.p ≤ bwenMaxDim := Nat.le_trans hval.hpM (by decide)
  have hprobSzEq : bwenProbBytesSize P.n P.p 0 = l0c1ProbBytesSize P.n P.p 0 := by
    unfold bwenProbBytesSize l0c1ProbBytesSize
    have h1 : (P.n == 0 || P.p == 0 || P.n > bwenMaxDim || P.p > bwenMaxDim || 0 > P.p) =
        false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
      exact ⟨⟨⟨⟨Nat.ne_of_gt hval.hn1, Nat.ne_of_gt hval.hp1⟩, hval.hnM⟩, hpM_bwen⟩, Nat.zero_le _⟩
    have h2 : (P.n == 0 || P.p == 0 || P.n > bwenMaxDim || P.p > l0c1MaxP || (0 : Nat) != 0) =
        false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
        decide_eq_false_iff_not, Nat.not_lt]
      exact ⟨⟨⟨⟨Nat.ne_of_gt hval.hn1, Nat.ne_of_gt hval.hp1⟩, hval.hnM⟩, hval.hpM⟩, trivial⟩
    rw [h1, h2]; simp
  have hpwsLen8 : 8 ≤ pws.length := by
    have hszE := l0c1ProbBytesSize_eq_of_valid hval.hn1 hval.hnM hval.hp1 hval.hpM
    rw [hnEq, hpEq, hszE] at hsz; unfold bwenWireHdrBytes at hsz
    have h64 : 8 * 8 ≤ 8 * pws.length := hsz ▸ Nat.le_trans (Nat.le_add_right 64 _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Nat.le_of_mul_le_mul_left h64 (by decide)
  have hpwsLenGe8 : ¬ pws.length < 8 := Nat.not_lt_of_ge hpwsLen8
  have htotNat : (pws.getD 7 0#64).toNat = 8 * pws.length := by
    rw [htotW]
    have hlt := l0c1ProbBytesSize_lt_2_60 P.n P.p 0
    rw [hnEq, hpEq] at hsz
    exact toNat_ofNat_lt64 (Nat.lt_trans (hsz ▸ hlt) (by decide))
  have hhdr : pws.getD 0 0#64 = bwenWireMagic ∧ pws.getD 1 0#64 = bwenWireVersion ∧
      pws.getD 5 0#64 = 0#64 ∧ 1 ≤ (pws.getD 2 0#64).toNat ∧
      (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧ 1 ≤ (pws.getD 3 0#64).toNat ∧
      (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧ (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat ∧
      pws.length * 8 =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat := by
    rw [hmag, hver, hflW, hnW, hpW, hngW, hnEq, hpEq]
    change _ ∧ _ ∧ _ ∧ 1 ≤ P.n ∧ P.n ≤ bwenMaxDim ∧ 1 ≤ P.p ∧ P.p ≤ bwenMaxDim ∧ 0 ≤ P.p ∧
      bwenProbBytesSize P.n P.p 0 ≠ 0 ∧ (pws.getD 7 0#64).toNat = bwenProbBytesSize P.n P.p 0 ∧
      pws.length * 8 = bwenProbBytesSize P.n P.p 0
    rw [hnEq, hpEq] at hsz
    rw [hprobSzEq, htotNat, ← hsz]
    exact ⟨rfl, rfl, rfl, hval.hn1, hval.hnM, hval.hp1, hpM_bwen, Nat.zero_le _,
      Nat.mul_ne_zero (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hpwsLen8)), rfl,
      Nat.mul_comm pws.length 8⟩
  have hxOk : ((List.finRange P.n).all fun i =>
      (List.finRange P.p).all fun j =>
        f64IsFinite (pws.getD (8 + j.val * P.n + i.val) 0#64)) = true := by
    rw [List.all_eq_true]; intro i _
    rw [List.all_eq_true]; intro j _
    have hidx : j.val * P.n + i.val < P.n * P.p := n_mul_add_lt j.isLt i.isLt
    have hget : pb.xWs.getD (j.val * P.n + i.val) 0#64 =
        pws.getD (8 + j.val * P.n + i.val) 0#64 := by
      rw [hxW, hnEq, hpEq, list_getD_take_lt _ _ _ _ hidx, list_getD_drop_eq, Nat.add_assoc]
    rw [← hget]; exact hxFin i j
  have hyOk : probYOk pws P.n (8 + P.n * P.p) = true := by
    unfold probYOk; rw [List.all_eq_true]; intro i _
    have hget : pb.yWs.getD i.val 0#64 = pws.getD (8 + P.n * P.p + i.val) 0#64 := by
      rw [hyW, hnEq, hpEq, list_getD_take_lt _ _ _ _ i.isLt, list_getD_drop_eq]
    rw [← hget]; exact (hval.hyFin i).1
  have hlpOk : probNonnegVecOk pws P.p (8 + P.n * P.p + P.n) = true := by
    unfold probNonnegVecOk; rw [List.all_eq_true]; intro j _
    have hget : pb.lpWs.getD j.val 0#64 = pws.getD (8 + P.n * P.p + P.n + j.val) 0#64 := by
      rw [hlpW, hnEq, hpEq, list_getD_take_lt _ _ _ _ j.isLt, list_getD_drop_eq]
    rw [← hget]; have ⟨hf, hv, hnn⟩ := hval.hlpFin j
    exact Bool.and_eq_true_iff.mpr ⟨hf, decide_eq_true (hv.symm ▸ hnn)⟩
  have hlnOk : probNonnegVecOk pws P.p (8 + P.n * P.p + P.n + P.p) = true := by
    unfold probNonnegVecOk; rw [List.all_eq_true]; intro j _
    have hget : pb.lnWs.getD j.val 0#64 = pws.getD (8 + P.n * P.p + P.n + P.p + j.val) 0#64 := by
      rw [hlnW, hnEq, hpEq, list_getD_take_lt _ _ _ _ j.isLt, list_getD_drop_eq]
    rw [← hget]; have ⟨hf, hv, hnn⟩ := hval.hlnFin j
    exact Bool.and_eq_true_iff.mpr ⟨hf, decide_eq_true (hv.symm ▸ hnn)⟩
  have hrhoOk : probNonnegVecOk pws P.p (8 + P.n * P.p + P.n + P.p + P.p) = true := by
    unfold probNonnegVecOk; rw [List.all_eq_true]; intro j _
    have hget : pb.rhoWs.getD j.val 0#64 =
        pws.getD (8 + P.n * P.p + P.n + P.p + P.p + j.val) 0#64 := by
      rw [hrhoW, hnEq, hpEq, list_getD_take_lt _ _ _ _ j.isLt, list_getD_drop_eq, Nat.two_mul,
        ← Nat.add_assoc (8 + P.n * P.p + P.n)]
    rw [← hget]; have ⟨hf, hv, hnn⟩ := hval.hrhoFin j
    exact Bool.and_eq_true_iff.mpr ⟨hf, decide_eq_true (hv.symm ▸ hnn)⟩
  have hboxOk : probBoxOk pws P.p (8 + P.n * P.p + P.n + P.p + P.p + P.p)
      (8 + P.n * P.p + P.n + P.p + P.p + P.p + P.p) = true := by
    unfold probBoxOk; rw [List.all_eq_true]; intro j _
    have hgetLo : pb.loWs.getD j.val 0#64 =
        pws.getD (8 + P.n * P.p + P.n + P.p + P.p + P.p + j.val) 0#64 := by
      rw [hloW, hnEq, hpEq, list_getD_take_lt _ _ _ _ j.isLt, list_getD_drop_eq]
      rw [show 3 * P.p = P.p + P.p + P.p by rw [Nat.succ_mul, Nat.two_mul]]
      simp only [Nat.add_assoc]
    have hgetHi : pb.hiWs.getD j.val 0#64 =
        pws.getD (8 + P.n * P.p + P.n + P.p + P.p + P.p + P.p + j.val) 0#64 := by
      rw [hhiW, hnEq, hpEq, list_getD_take_lt _ _ _ _ j.isLt, list_getD_drop_eq]
      rw [show 4 * P.p = P.p + P.p + P.p + P.p by rw [Nat.succ_mul, Nat.succ_mul, Nat.two_mul]]
      simp only [Nat.add_assoc]
    rw [← hgetLo, ← hgetHi, hval.hloDec j, hval.hhiDec j]; exact P.hbox j
  have hgrpOk : ∀ off1 off2 off3, probGrpOk pws P.p 0 off1 off2 off3 = true := by
    intro _ _ _; unfold probGrpOk probGPtrFn probGKindOpt
    have hpPos : 0 < P.p := hval.hp1
    simp [hpPos]
  have hex : ∃ P2 : UnifiedProb, decodeProbWords pws = some P2 := by
    unfold decodeProbWords
    simp only [hpwsLenGe8, ↓reduceIte, dite_eq_left hhdr]
    have hnW' : (pws.getD 2 0#64).toNat = P.n := by rw [hnW, hnEq]
    have hpW' : (pws.getD 3 0#64).toNat = P.p := by rw [hpW, hpEq]
    have hngW' : (pws.getD 4 0#64).toNat = 0 := by rw [hngW]; rfl
    unfold buildUnifiedProbFromValidated; dsimp only
    rw [dite_eq_left (by
      generalize hnG : (pws.getD 2 0#64).toNat = nG
      generalize hpG : (pws.getD 3 0#64).toNat = pG
      generalize hngG : (pws.getD 4 0#64).toNat = ngG
      have h1 : nG = P.n := hnG.symm.trans hnW'
      have h2 : pG = P.p := hpG.symm.trans hpW'
      have h3 : ngG = 0 := hngG.symm.trans hngW'
      subst h1; subst h2; subst h3
      exact ⟨hxOk, hyOk, hlpOk, hlnOk, hrhoOk, hboxOk, hgrpOk _ _ _⟩)]
    exact ⟨_, rfl⟩
  obtain ⟨P2, hdec⟩ := hex
  have hEq := validatedL0C1Prob_eq_decodeProbWords hlayCopy hval hdec
  rwa [hEq]

end

/-! ## 2. FrameCalc V2 WP for `l0c1_obbt_check_nonneg` (`<= std3`) -/

private theorem l0c1_f64_ge_zero_of_fcmp {x : BitVec 64}
    (hf : f64IsFinite x = true) (hge : fcmpLeaf .ge .d x 0#64 = true) :
    0 ≤ f64ValRat x := by
  have h := (fcmpLeaf_eq_rat_ge hf f64IsFinite_zero).mp hge
  rwa [f64ValRat_zero] at h

private theorem l0c1_lo_eq_some_zero {w : BitVec 64} {lo : Option Rat}
    (hdec : decodeLoBound w = some lo) (h0 : loSat lo 0)
    (hf : f64IsFinite w = true) (hge : fcmpLeaf .ge .d w 0#64 = true) :
    lo = some 0 := by
  unfold decodeLoBound at hdec
  simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
  subst hdec
  unfold loSat at h0
  exact congrArg some (Rat.le_antisymm h0 (l0c1_f64_ge_zero_of_fcmp hf hge))

public theorem l0c1_obbt_check_nonneg_wp (Γ : Env) :
    ∀ xs m Q X, l0c1ObbtCheckNonnegSpec xs m Q X →
      Func.wp Γ l0c1_obbt_check_nonneg_body xs m Q X := by
  intro ⟨probPtr, ⟨⟩⟩ m Q X ⟨ps, pb, P, R, hm, hVal, hQ⟩
  unfold Func.wp l0c1_obbt_check_nonneg_body
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hxL := hVal.hxL; have hloL := hVal.hloL
  have hnpLt : P.n * P.p < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hnM hpM) (by decide)
  have hnpMul : (ps.n * ps.p).toNat = P.n * P.p := by
    rw [BitVec.toNat_mul, hPn, hPp, Nat.mod_eq_of_lt (Nat.lt_trans hnpLt (by decide))]
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pHi pb.hiWs ⋆ R)
  have hmUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pLo pb.loWs ⋆ RprobSh) m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords at hm
    dsimp only [RprobSh]; unfold Shield; fperm hm
  let m0 := m
  have hmUnp0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      array64 ps.pLo pb.loWs ⋆ RprobSh) m0 := hmUnp
  clear hm hmUnp
  sym => fsteps_nogrp; ftactic =>
    refine wp_loop_inv (ts := [i64])
      (fun (jBV, ()) mJ =>
        mJ = m0 ∧ jBV.toNat ≤ P.p ∧ ∀ j : Fin P.p, j.val < jBV.toNat → P.lo j = some 0)
      (fun (jBV, ()) _ => P.p - jBV.toNat)
      (fun J1 hJ1 => by sym => fsteps; tactic =>
        exact ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun J1 (jBV, ()) mJ ⟨hmEq, hjLe, hloSo⟩ ih1 => ?_)
    subst hmEq
    by_cases hjDone : P.p ≤ jBV.toNat
    · have hLoAll : ∀ j : Fin P.p, P.lo j = some 0 :=
        fun j => hloSo j (Nat.lt_of_lt_of_le j.isLt hjDone)
      sym => fsteps_nogrp; ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (iBV, ()) mI =>
            mI = m0 ∧ iBV.toNat ≤ P.n * P.p ∧
            ∀ k : Nat, k < iBV.toNat →
              f64IsFinite (pb.xWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.xWs.getD k 0#64))
          (fun (iBV, ()) _ => P.n * P.p - iBV.toNat)
          (fun J2 hJ2 => by sym => fsteps; tactic =>
            exact ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
          (fun J2 (iBV, ()) mI ⟨hmEq2, hiLe, hxSo⟩ ih2 => ?_)
        subst hmEq2
        by_cases hiDone : P.n * P.p ≤ iBV.toNat
        · sym => fsteps; tactic =>
            intro _
            refine ⟨hLoAll, fun i j => ?_⟩
            have hidx : j.val * P.n + i.val < P.n * P.p := n_mul_add_lt j.isLt i.isLt
            have ⟨hf, hnn⟩ := hxSo (j.val * P.n + i.val) (Nat.lt_of_lt_of_le hidx hiDone)
            exact ⟨hf, by rw [← hVal.hxVal i j hf]; exact hnn⟩
        · have hiLt : iBV.toNat < P.n * P.p := Nat.lt_of_not_ge hiDone
          have hi1 := bv64_add1_toNat iBV (Nat.lt_of_le_of_lt hiLt (Nat.lt_trans hnpLt (by decide)))
          have hiX : iBV.toNat < pb.xWs.length := hxL ▸ hiLt
          sym =>
            fsteps_nogrp
            · tactic => rw [hi1]; exact n_sub_lt hiLt
            · tactic =>
                have hxF : f64IsFinite (pb.xWs[iBV.toNat]'hiX) = true :=
                  (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hxGe : fcmpLeaf .ge .d (pb.xWs[iBV.toNat]'hiX) 0#64 = true := by assumption
                have hxNN : 0 ≤ f64ValRat (pb.xWs[iBV.toNat]'hiX) :=
                  l0c1_f64_ge_zero_of_fcmp hxF hxGe
                refine ⟨rfl, hi1 ▸ hiLt, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k = iBV.toNat
                · subst hki; rw [← getElem_eq_getD pb.xWs 0#64 hiX rfl]; exact ⟨hxF, hxNN⟩
                · exact hxSo k (n_lt_ne hk hki)
            · tactic => intro h; nomatch h
            · tactic => intro h; nomatch h
    · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
      have hj1 := bv64_add1_toNat jBV (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
      have hjLo : jBV.toNat < pb.loWs.length := hloL ▸ hjLt
      sym =>
        fsteps_nogrp
        · tactic => rw [hj1]; exact n_sub_lt hjLt
        · tactic =>
            have hloF : f64IsFinite (pb.loWs[jBV.toNat]'hjLo) = true :=
              (f64IsFinite_iff_expMask _).mpr (by assumption)
            have hloGe : fcmpLeaf .ge .d (pb.loWs[jBV.toNat]'hjLo) 0#64 = true := by assumption
            have hloJ : P.lo ⟨jBV.toNat, hjLt⟩ = some 0 := by
              have hgd := getElem_eq_getD pb.loWs 0#64 hjLo rfl
              rw [hgd] at hloF hloGe
              exact l0c1_lo_eq_some_zero (hVal.hloDec ⟨jBV.toNat, hjLt⟩)
                (hVal.hzero ⟨jBV.toNat, hjLt⟩).1 hloF hloGe
            refine ⟨rfl, hj1 ▸ hjLt, fun j hj => ?_⟩
            rw [hj1] at hj
            by_cases hjj : j.val = jBV.toNat
            · have : j = ⟨jBV.toNat, hjLt⟩ := Fin.ext hjj; rw [this]; exact hloJ
            · exact hloSo j (n_lt_ne hj hjj)
        · tactic => intro h; nomatch h
        · tactic => intro h; nomatch h

/-! ## 3. FrameCalc V2 WP for `l0c1_certify_unseen_x` (`<= std3`) -/

private def unseenStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi] ⋆
    array64 (stPtr + 96#64) [st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
      st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf,
      st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
      st.nCoeffHi, st.etaN, st.minDLo])

private theorem l0c1StMem_split_unseen (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
       cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
       unseenStShield stPtr st) := by
  unfold BwenL0C1StateMem unseenStShield Shield; rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi]
  let a3 := [st.pColNormOk]
  let a4 := [st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
      st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf,
      st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
      st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 4 ∧ a3.length = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
       cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
      (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
        (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
    rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sep_assoc]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 4))) a3 =
      cell64 (stPtr + 88#64) st.pColNormOk := by
    change (cell64 (stPtr + 88#64) st.pColNormOk ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc3]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆ array64 (stPtr + 96#64) a4) = _
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem l0c1StMem_join_unseen (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆
     cell64 (stPtr + 48#64) thi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
     unseenStShield stPtr st) =
    BwenL0C1StateMem stPtr
      { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_unseen stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

public theorem l0c1_certify_unseen_x_wp (Γ : Env)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, l0c1CertifyUnseenXSpec xs m Q X →
      Func.wp Γ l0c1_certify_unseen_x_body xs m Q X := by
  intro ⟨probPtr, stPtr, ⟨⟩⟩ m Q X ⟨ps, pb, P, st0, sb0, R, hm, hVal, hsbWf, hCn, hQ⟩
  unfold Func.wp l0c1_certify_unseen_x_body
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hCnOkL : sb0.colNormOkBs.length = bwenAlign8 P.p := hsbWf.2.2.2.2.1
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hPtSelf : ∀ errC tlo thi : BitVec 64,
      L0C1PtEq { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
        st0 := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Rrest : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      unseenStShield stPtr st0 ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)
  have hmUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆
      cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest) m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_unseen] at hm
    dsimp only [Rrest]; unfold Shield; fperm hm
  have hPack : ∀ (errC tlo thi : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆
        cell64 (stPtr + 48#64) thi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
        array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest) m' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
        sb0 ⋆ R) m' := by
    intro errC tlo thi m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_unseen stPtr st0 errC tlo thi]
    dsimp only [Rrest] at hm'; unfold Shield at hm'; fperm hm'
  clear hm
  sym => fsteps_nogrp; ftactic =>
    refine wp_loop_inv (ts := [i64])
      (fun (jBV, ()) mJ =>
        ∃ tloJ thiJ : BitVec 64,
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
            cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tloJ ⋆
            cell64 (stPtr + 48#64) thiJ ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
            array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest) mJ ∧
          jBV.toNat ≤ P.p ∧
          ∀ (j : Fin P.p), j.val < jBV.toNat → ∀ i : Fin P.n,
            f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true)
      (fun (jBV, ()) _ => P.p - jBV.toNat)
      (fun J1 hJ1 => by sym => fsteps; tactic =>
        exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, hmUnp, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun J1 (jBV, ()) mJ ⟨tloJ, thiJ, hmJ, hjLe, hxFinSo⟩ ih => ?_)
    by_cases hjDone : P.p ≤ jBV.toNat
    · sym => fsteps; tactic =>
        let stExit : BwenL0C1StateStruct :=
          { st0 with cert := { st0.cert with tmp_lo := tloJ, tmp_hi := thiJ } }
        exact hQ true stExit mJ (hPtSelf _ _ _) rfl rfl rfl rfl rfl rfl
          (hPack st0.cert.err_code tloJ thiJ _ hmJ)
          (fun _ i j => hxFinSo j (Nat.lt_of_lt_of_le j.isLt hjDone) i)
    · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
      have hj1 := bv64_add1_toNat jBV (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJnext : ∀ (tlo' thi' : BitVec 64) (m' : Mem 64),
              (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
                cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo' ⋆
                cell64 (stPtr + 48#64) thi' ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
                array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest) m' →
              (∀ i : Fin P.n,
                f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true) →
              J () m' := by
            intro tlo' thi' m' hm' hxJ
            apply hJ () m'
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; exact n_sub_lt hjLt
              · tactic =>
                  refine ⟨tlo', thi', hm', hj1 ▸ hjLt, fun j hj i => ?_⟩
                  rw [hj1] at hj
                  by_cases hjj : j.val = jBV.toNat
                  · rw [hjj]; exact hxJ i
                  · exact hxFinSo j (n_lt_ne hj hjj) i
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `col_norm_ok[j] == 0`: call `iv_norm2_sq_f64`
              ftactic =>
                have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
                let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
                have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
                let Rnorm : Mem 64 → Prop :=
                  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆
                  (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                   array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                     (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆
                  cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
                  array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest
                have hmPre : (cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
                    array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ Rnorm) mJ := by
                  rw [hXColSplit] at hmJ; dsimp only [xCol, Rnorm]; fperm hmJ
                refine head_wp_call
                  (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
                  (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mJ _ X
                    ⟨xCol, tloJ, thiJ, Rnorm, hmPre, hxColL.trans hPn.symm,
                      Nat.lt_of_le_of_lt (hPn.symm ▸ hnM) (by decide),
                      fun okN nLo nHi mN hmN hokN => ?_⟩)
                have hmN' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) nLo ⋆
                    cell64 (stPtr + 48#64) nHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
                    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ Rrest) mN := by
                  dsimp only [Rnorm, xCol] at hmN; rw [hXColSplit]; fperm hmN
                clear hmN hmPre
                cases okN
                · sym => fsteps; tactic =>
                    let cErr := { st0.cert with err_code := 1#64, tmp_lo := nLo, tmp_hi := nHi }
                    let stErr : BwenL0C1StateStruct := { st0 with cert := cErr }
                    exact hQ false stErr _ (hPtSelf _ _ _) rfl rfl rfl rfl rfl rfl
                      (hPack 1#64 nLo nHi _ (by framecalc)) (fun h => nomatch h)
                · have hxColFin := (hokN rfl).2.2.2.1
                  sym => fsteps; tactic =>
                    refine hJnext nLo nHi mN hmN' fun i => ?_
                    rw [← col_take_getD i.isLt]
                    exact hxColFin ⟨i.val, hPn.symm ▸ i.isLt⟩
            · -- `col_norm_ok[j] != 0`: already finite by `ColNormCacheOk`!
              tactic =>
                have hjOk : jBV.toNat < sb0.colNormOkBs.length :=
                  hCnOkL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
                have hne0 : sb0.colNormOkBs.getD jBV.toNat 0#8 ≠ 0#8 := by
                  rw [← getElem_eq_getD sb0.colNormOkBs 0#8 hjOk rfl]
                  intro hz
                  have hbv : (BitVec.zeroExtend 32 (sb0.colNormOkBs[jBV.toNat]'hjOk)) = 0#32 := by
                    rw [hz]; rfl
                  exact absurd hbv (by assumption)
                exact hJnext tloJ thiJ mJ hmJ (hCn ⟨jBV.toNat, hjLt⟩ hne0).2.2.1

private theorem obbt_insertSorted_length {p : Nat} (e : TopMEntry p) :
    ∀ l : List (TopMEntry p), (insertSorted e l).length = l.length + 1
  | [] => rfl
  | y :: xs => by
      unfold insertSorted
      by_cases h : e.pHi ≤ y.pHi <;> simp [h, obbt_insertSorted_length e xs]

private theorem obbt_insertSorted_mem {p : Nat} (e x : TopMEntry p) :
    ∀ l : List (TopMEntry p), x ∈ insertSorted e l ↔ x = e ∨ x ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
      unfold insertSorted
      by_cases h : e.pHi ≤ y.pHi
      · simp [h]
      · simp only [h, ↓reduceIte, List.mem_cons, obbt_insertSorted_mem e x ys]; grind

private theorem obbt_removeAt_length {α : Type} :
    ∀ (idx : Nat) (l : List α), idx < l.length → (removeAt idx l).length + 1 = l.length
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: tl, h => by
      simp only [removeAt, List.length_cons]
      exact congrArg (· + 1) (obbt_removeAt_length k tl (Nat.lt_of_succ_lt_succ h))

private theorem obbt_removeAt_mem_subset {α : Type} :
    ∀ (idx : Nat) (l : List α) (x : α), x ∈ removeAt idx l → x ∈ l
  | _, [], _, hx => by simp [removeAt] at hx
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | k + 1, _ :: tl, x, hx => by
      simp only [removeAt, List.mem_cons] at hx ⊢
      rcases hx with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (obbt_removeAt_mem_subset k tl x htl)

/-- Monotonicity of the `M`-th worst pool bound under `l0c1_pool_insert` (`<= std3`). -/
public theorem obbt_poolInsert_top_mono {p M : Nat} {oldPool newPool : TopMPool p}
    {e : TopMEntry p}
    (hSort : ∀ a b : Nat, a ≤ b → b < oldPool.len → oldPool.pHi a ≤ oldPool.pHi b)
    (hStep :
      (newPool = oldPool ∧
        ((∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ oldPool.pHi idx ≤ e.pHi) ∨
         ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
           oldPool.len = M ∧ oldPool.pHi (M - 1) ≤ e.pHi))) ∨
      (∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ e.pHi < oldPool.pHi idx ∧
        newPool = poolUpdateSameSupp oldPool idx e) ∨
      ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
        (oldPool.len < M ∨ (oldPool.len = M ∧ e.pHi < oldPool.pHi (M - 1))) ∧
        newPool = poolInsertDistinct M oldPool e))
    (hfull : oldPool.len = M) (hMpos : 0 < M) :
    newPool.len = M ∧ newPool.pHi (M - 1) ≤ oldPool.pHi (M - 1) := by
  have hMLtOld : M - 1 < oldPool.len := by rw [hfull]; exact n_sub1_lt hMpos
  have hMemLe : ∀ x ∈ oldPool.entries, x.pHi ≤ oldPool.pHi (M - 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h1 : oldPool.pHi i ≤ oldPool.pHi (M - 1) :=
      hSort i (M - 1) (n_le_sub1 (hfull ▸ hi)) hMLtOld
    have h2 : oldPool.pHi i = (oldPool.entries[i]'hi).pHi := by
      unfold TopMPool.pHi; rw [← getElem_eq_getD oldPool.entries (defaultTopMEntry p) hi rfl]
    rw [← h2]; exact h1
  rcases hStep with ⟨rfl, _⟩ | ⟨idx, hidx, _, hlt, rfl⟩ | ⟨_, hcond, rfl⟩
  · exact ⟨hfull, Rat.le_refl⟩
  · have hremL : (removeAt idx oldPool.entries).length + 1 = oldPool.entries.length :=
      obbt_removeAt_length idx oldPool.entries hidx
    have hlen : (poolUpdateSameSupp oldPool idx e).len = M := by
      unfold poolUpdateSameSupp TopMPool.len
      rw [obbt_insertSorted_length, hremL]; exact hfull
    refine ⟨hlen, ?_⟩
    have hmem : (poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p) ∈
        (poolUpdateSameSupp oldPool idx e).entries := by
      have hltM : M - 1 < (poolUpdateSameSupp oldPool idx e).entries.length := by
        change M - 1 < (poolUpdateSameSupp oldPool idx e).len; rw [hlen]; exact n_sub1_lt hMpos
      rw [← getElem_eq_getD _ _ hltM rfl]; exact List.getElem_mem hltM
    have hmem' : (poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p) ∈
        insertSorted e (removeAt idx oldPool.entries) := hmem
    rw [obbt_insertSorted_mem] at hmem'
    change ((poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
    rcases hmem' with heq | hrem
    · rw [heq]; exact Rat.le_trans (Rat.le_of_lt hlt)
        (hSort idx (M - 1) (n_le_sub1 (hfull ▸ hidx)) hMLtOld)
    · exact hMemLe _ (obbt_removeAt_mem_subset idx oldPool.entries _ hrem)
  · have hlt : e.pHi < oldPool.pHi (M - 1) := by
      rcases hcond with h | ⟨_, h⟩
      · exact absurd h (Nat.not_lt_of_ge (Nat.le_of_eq hfull.symm))
      · exact h
    have hlen : (poolInsertDistinct M oldPool e).len = M := by
      unfold poolInsertDistinct TopMPool.len
      rw [List.length_take, obbt_insertSorted_length]
      exact Nat.min_eq_left (hfull ▸ Nat.le_succ M)
    refine ⟨hlen, ?_⟩
    have hmem : (poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p) ∈
        insertSorted e oldPool.entries := by
      have hltM : M - 1 < (poolInsertDistinct M oldPool e).entries.length := by
        change M - 1 < (poolInsertDistinct M oldPool e).len; rw [hlen]; exact n_sub1_lt hMpos
      have hm1 : (poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p) ∈
          (poolInsertDistinct M oldPool e).entries := by
        rw [← getElem_eq_getD _ _ hltM rfl]; exact List.getElem_mem hltM
      exact List.mem_of_mem_take hm1
    rw [obbt_insertSorted_mem] at hmem
    change ((poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
    rcases hmem with heq | hold
    · rw [heq]; exact Rat.le_of_lt hlt
    · exact hMemLe _ hold

#assert_std3 obbt_root_eval_dual_sphere
#assert_std3 exists_decodeProbWords_of_validated_allXFin
#assert_std3 l0c1_obbt_check_nonneg_wp
#assert_std3 l0c1_certify_unseen_x_wp
#assert_std3 obbt_poolInsert_top_mono

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
