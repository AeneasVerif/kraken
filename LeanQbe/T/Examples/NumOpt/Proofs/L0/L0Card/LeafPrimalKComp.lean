/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPrimalKMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafPrimalKComp`: Support-`K` Outward Primal Upper Bound Completeness

Proves tight support-`K` outward-rounding completeness (`<= std3`, zero `sorry`, zero
`maxHeartbeats`, zero `ac_rfl`) for the sparse column-major interval `bwen_l0_card_primal_upper`.
Works for all `0 ≤ K ≤ P.p`, `supportCount β ≤ K`, and all `Rg.ρMin ≥ 0` (including `ρ = 0` Pure
BSS), exporting `bwen_l0_card_primal_upper_k_comp_wp` with BOTH `l0LeafPrimalFpErrK` AND
`l0CardPrimalFpErr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_set_getD_eq pu_col_split)

/-! ## 1. Pure Arithmetic, Separation-Logic & Memory Combinators -/

private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_ar h1) (r_al h2)
private theorem r_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := Rat.neg_le_neg_iff.mpr h
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_sub (a b c : Rat) : a - (b + c) = a - b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_sub_le_sub_left {a b c : Rat} (h : c ≤ b) : a - b ≤ a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_al (r_neg_le_neg h)

private theorem nat_maxDim_lt64 {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem nat_l0MaxP_lt64 {p : Nat} (h : p ≤ l0CardMaxP) : p < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_add1_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx hn)

private theorem bv64_addr_idx8 (a j : BitVec 64) :
    a + j * 8#64 = a + BitVec.ofNat 64 (8 * j.toNat) := by
  have h : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
  rw [h]

private theorem list_lt {α : Type} {xs : List α} {i : Nat} (n : Nat) (h : xs.length = n)
    (hi : i < n) : i < xs.length := h.symm ▸ hi

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_ult {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (he : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a.ult b)) t e) m :=
  ⟨fun h => ht (by rw [BitVec.ult_eq_decide] at h; exact of_decide_eq_true h),
   fun h => he (by rw [BitVec.ult_eq_decide] at h; exact Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem expMask_bne_true {w : BitVec 64} (hw : f64IsFinite w = true) :
    ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = true :=
  bne_iff_ne.mpr ((f64IsFinite_iff_expMask w).mp hw)

private theorem bwen_penCoord_zero {n p : Nat} (B : BwenProblem n p) (k : Fin p) :
    B.penCoord k 0 = 0 := by
  unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
  simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]

private theorem bwen_penCoord_nonneg {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (k : Fin p) (x : Rat) : 0 ≤ B.penCoord k x := by
  have hpp : 0 ≤ ratPosPart x := by
    unfold ratPosPart; by_cases h : 0 ≤ x
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
  have hnp : 0 ≤ ratNegPart x := by
    unfold ratNegPart; by_cases h : x ≤ 0
    · simp only [h, ↓reduceIte]
      have h1 := r_neg_le_neg h; rwa [Rat.neg_zero] at h1
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
  unfold BwenProblem.penCoord
  exact Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg (Rg.hlamNN k).1 hpp) (Rat.mul_nonneg (Rg.hlamNN k).2 hnp))
    (Rat.mul_nonneg (rat_div_nonneg (B.hrho k) (by decide : (0 : Rat) < 2)) (ratSq_nonneg x))

private theorem boxFeas_abs_le {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (k : Fin p) : (β k).abs ≤ Rg.M_β := by
  have ⟨h1, h2⟩ := hBox k; have ⟨h3, h4⟩ := Rg.hbox k
  rw [rat_abs_le_iff] at h3 h4 ⊢
  exact ⟨Rat.le_trans h3.1 h1, Rat.le_trans h2 h4.2⟩

private theorem penCoord_le_puPen0 {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (k : Fin p) :
    B.penCoord k (β k) ≤ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := by
  have hbjAbs := boxFeas_abs_le Rg hBox k
  have hab := rat_abs_le_iff.mp hbjAbs
  unfold BwenProblem.penCoord ratPosPart ratNegPart puPen0
  have hl1 : B.lamPos k * (if 0 ≤ β k then β k else 0) +
      B.lamNeg k * (if β k ≤ 0 then -β k else 0) ≤ Rg.M_lam * Rg.M_β := by
    by_cases hp : 0 ≤ β k
    · by_cases hn : β k ≤ 0
      · have hz : β k = 0 := Rat.le_antisymm hn hp
        simp only [hz, Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        exact Rat.mul_nonneg Rg.hMlam Rg.hMβ
      · simp only [hp, hn, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
        exact rat_mul_le_mul (Rg.hlamNN k).1 hp (Rg.hlam k).1 hab.2
    · have hn : β k ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hp)
      simp only [hp, hn, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
      have hnegNN : 0 ≤ -β k := by have h := r_neg_le_neg hn; rwa [Rat.neg_zero] at h
      have hnegLe : -β k ≤ Rg.M_β := by have h := r_neg_le_neg hab.1; rwa [Rat.neg_neg] at h
      exact rat_mul_le_mul (Rg.hlamNN k).2 hnegNN (Rg.hlam k).2 hnegLe
  have hsq := rat_sq_le_sq_of_abs_le (a := β k) (b := Rg.M_β)
    (by rw [rat_abs_eq Rg.M_β]; simp only [Rg.hMβ, ↓reduceIte]; exact hbjAbs)
  have hr := rat_mul_le_mul (B.hrho k) (ratSq_nonneg _) (Rg.hrhoHi k) hsq
  have hrDiv : B.rho k / 2 * ratSq (β k) ≤ (1 / 2) * Rg.M_ρ * ratSq Rg.M_β := by
    rw [Rat.div_def (B.rho k) 2, Rat.div_def 1 2, Rat.one_mul, Rat.mul_comm ((2 : Rat)⁻¹) Rg.M_ρ,
      Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm ((2 : Rat)⁻¹) (ratSq (β k)),
      Rat.mul_comm ((2 : Rat)⁻¹) (ratSq Rg.M_β), ← Rat.mul_assoc, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right hr (by
      have h := rat_div_nonneg (a := (1 : Rat)) (by decide) (by decide : (0 : Rat) < 2)
      rwa [Rat.div_def, Rat.one_mul] at h)
  exact r_add_le hl1 hrDiv

private theorem puStep_nonneg {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (K : Nat) :
    0 ≤ puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
    0 ≤ puL0Step K M_lam0 ∧
    0 ≤ puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := by
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hm0NN := (pu_pen0_bounds Rg).1
  refine ⟨?_, ?_, ?_⟩
  · unfold puPenStep
    exact Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN) hm0NN)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN)
          (Rat.mul_nonneg Rat.natCast_nonneg hm0NN)))
      (Rat.mul_nonneg (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) Rg.hMρ)) heNN)
  · unfold puL0Step
    exact Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN)
        (Rat.mul_nonneg Rat.natCast_nonneg hMl0NN))
      (Rat.mul_nonneg (by decide) heNN)
  · unfold puDeltaRStep
    exact Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN) (pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ))
      (Rat.mul_nonneg (by decide) heNN)

/-! ## 2. O(1) `CardPuCMem` Combinators & Sliced Sub-ASTs -/

private def CardPuCMem (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rLoWs ⋆ array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆
    BwenCertOutMem outPtr out ⋆ R) m

private theorem cardPuCMem_rejoin {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rLoWs.length = ps.n.toNat)
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rLoWs ++ rHiWs) ⋆ BwenCertOutMem outPtr out ⋆ R) m := by
  have haddr : work2nPtr + BitVec.ofNat 64 (8 * rLoWs.length) = work2nPtr + ps.n * 8#64 := by
    rw [hrL, bv64_addr_idx8]
  unfold CardPuCMem at hm
  rw [array64_append, haddr]
  simpa only [sep_assoc] using hm

private theorem cardPuCMem_prob {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 probPtr ps.toWords ⋆ R') m := by
  unfold CardPuCMem ProbMem BwenProbMem at hm; simp only [sep_assoc] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_x {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pX pb.xWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenProbMem _ _)] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_y {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pY pb.yWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pX _), sep_lc (BwenProbMem _ _)] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_lp {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pLamPos pb.lpWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _), sep_lc (BwenProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cardPuCMem_ln {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pLamNeg pb.lnWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _),
    sep_lc (BwenProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cardPuCMem_rho {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pRho pb.rhoWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
    sep_lc (array64 ps.pX _), sep_lc (BwenProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cardPuCMem_lo {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pLo pb.loWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _),
    sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _), sep_lc (BwenProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cardPuCMem_hi {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 ps.pHi pb.hiWs ⋆ R') m := by
  unfold CardPuCMem ProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
    sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _),
    sep_lc (BwenProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cardPuCMem_lam0 {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 lam0Ptr lam0Ws ⋆ R') m := by
  unfold CardPuCMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (ProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_beta {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 betaPtr betaWs ⋆ R') m := by
  unfold CardPuCMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 lam0Ptr lam0Ws), sep_lc (ProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_rLo_eq (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs out R =
    (array64 work2nPtr rLoWs ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆ BwenCertOutMem outPtr out ⋆ R)) := by
  funext m; unfold CardPuCMem; simp only [sep_assoc]
  rw [sep_lc (array64 betaPtr betaWs), sep_lc (array64 lam0Ptr lam0Ws),
    sep_lc (ProbMem probPtr ps pb)]

private theorem cardPuCMem_rHi_eq (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs out R =
    (array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rLoWs ⋆ BwenCertOutMem outPtr out ⋆ R)) := by
  funext m; unfold CardPuCMem; simp only [sep_assoc]
  rw [sep_lc (array64 work2nPtr rLoWs), sep_lc (array64 betaPtr betaWs),
    sep_lc (array64 lam0Ptr lam0Ws), sep_lc (ProbMem probPtr ps pb)]

private theorem cardPuCMem_out_eq (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) :
    CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs out R =
    (array64 outPtr out.toWords ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rLoWs ⋆ array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆ R)) := by
  funext m; unfold CardPuCMem BwenCertOutMem; simp only [sep_assoc]
  rw [sep_lc (array64 (work2nPtr + ps.n * 8#64) rHiWs), sep_lc (array64 work2nPtr rLoWs),
    sep_lc (array64 betaPtr betaWs), sep_lc (array64 lam0Ptr lam0Ws),
    sep_lc (ProbMem probPtr ps pb)]

private theorem cardPuCMem_rLo {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 work2nPtr rLoWs ⋆ R') m := by
  rw [cardPuCMem_rLo_eq] at hm; exact ⟨_, hm⟩

private theorem cardPuCMem_rHi {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    ∃ R', (array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆ R') m := by
  rw [cardPuCMem_rHi_eq] at hm; exact ⟨_, hm⟩

private theorem wp_card_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ps.toWords[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  let ⟨_, hP⟩ := cardPuCMem_prob hm
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hP, hk⟩

private theorem wp_card_ld_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 64)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hArr : ∃ R', (array64 ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 8#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ptr j)) ▸ loadVal_array64 hj hA, hk⟩

private theorem wp_card_st_rLo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m)
    (hav : av.val = v) (haa : aa.val = work2nPtr + idx * 8#64) (hi : idx.toNat < rLoWs.length)
    (hk : ∀ m', CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs
      (rLoWs.set idx.toNat v) rHiWs out R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cardPuCMem_rLo_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 v hi hm
  have ha' : aa.val = work2nPtr + BitVec.ofNat 64 (8 * idx.toNat) :=
    haa.trans (bv64_addr_idx8 work2nPtr idx)
  refine ⟨ha' ▸ h1, hk _ ?_⟩
  rw [cardPuCMem_rLo_eq, ha', hav]; exact h2

private theorem wp_card_st_rHi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m)
    (hav : av.val = v) (haa : aa.val = work2nPtr + ps.n * 8#64 + idx * 8#64)
    (hi : idx.toNat < rHiWs.length)
    (hk : ∀ m', CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs
      rLoWs (rHiWs.set idx.toNat v) out R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cardPuCMem_rHi_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 v hi hm
  have ha' : aa.val = (work2nPtr + ps.n * 8#64) + BitVec.ofNat 64 (8 * idx.toNat) :=
    haa.trans (bv64_addr_idx8 (work2nPtr + ps.n * 8#64) idx)
  refine ⟨ha' ▸ h1, hk _ ?_⟩
  rw [cardPuCMem_rHi_eq, ha', hav]; exact h2

private theorem wp_card_st_out_phi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (v : BitVec 64) {av : Arg Val f64} {aa : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m)
    (hav : av.val = v) (haa : aa.val = outPtr + 8#64)
    (hk : ∀ m', CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      { out with P_hi := v } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) av aa cont) m := by
  rw [cardPuCMem_out_eq] at hm
  obtain ⟨h1, h2⟩ := store_array64 (i := 1) v (list_lt 9 rfl (by decide : 1 < 9)) hm
  refine ⟨haa ▸ h1, hk _ ?_⟩
  rw [cardPuCMem_out_eq, haa, hav]; exact h2

private c0_subexpr_slice! cardPuCEntrySlice from bwen_l0_card_primal_upper_body at []
  cut [kMain at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr! cardPuCMainSub from bwen_l0_card_primal_upper_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr_slice! cardPuCMainSlice from cardPuCMainSub at []
  cut [kCol at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1],
       kFit at [to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr! cardPuCColSub from cardPuCMainSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1]

private c0_subexpr_slice! cardPuCColSlice from cardPuCColSub at []
  cut [kPen at [to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr! cardPuCPenSub from cardPuCColSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! cardPuCFitSub from cardPuCMainSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 3. Modular Completeness WPs for `cardPuCFitSub`, `cardPuCPenSub`, `cardPuCColSub`, Entry -/

private theorem card_pu_fit_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr penHi l0Hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K : Nat}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hCard : supportCount (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) ≤ K)
    (hrLoL : rLoWs.length = P.n) (hrHiL : rHiWs.length = P.n)
    (hResEnc : ∀ i : Fin P.n,
      let rEx := (P.toBwenProblem loVal hiVal hlo hhi hcurv).res
        (fun j => f64ValRat (betaWs.getD j.val 0#64)) i
      f64IsFinite (rLoWs.getD i.val 0#64) = true ∧ f64IsFinite (rHiWs.getD i.val 0#64) = true ∧
      rEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rLoWs.getD i.val 0#64) ∧
      f64ValRat (rLoWs.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiWs.getD i.val 0#64) ∧
      f64ValRat (rHiWs.getD i.val 0#64) ≤ rEx + (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hPenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hPenExUb : finSum (fun k : Fin P.p => (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
        (f64ValRat (betaWs.getD k.val 0#64))) ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (K : Rat) * M_lam0)
    (hPenLo : finSum (fun k : Fin P.p => (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
        (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hPenHi : f64ValRat penHi ≤ finSum (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (K : Rat) *
          puL0Step K M_lam0)
    (hPenNZ : f64ValRat penHi ≠ 0 → 1 ≤ K)
    (hm0 : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out0 R m0)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    wp Γ Q X (cardPuCFitSub work2nPtr outPtr nBV rHiPtr penHi l0Hi) m0 := by
  subst hnBV hrHiDef
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPnLt64 : P.n < 2 ^ 64 := nat_maxDim_lt64 hPnMax
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hPBox : P.BoxFeas β := fun j => by
    have ⟨h1, h2⟩ := hBox j; rw [hlo j, hhi j]; exact ⟨h1, h2⟩
  have hResBd : ∀ i : Fin P.n, (B.res β i).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := fun i => by
    have h := pu_partial_res_abs_le Rg hBox hCard i P.p
    rwa [rangeSum_full_eq] at h
  unfold cardPuCFitSub
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (i, fitHi, ()) => i.toNat ≤ P.n ∧ f64IsFinite fitHi = true ∧
      rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤ f64ValRat fitHi ∧
      f64ValRat fitHi ≤ rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) +
        (i.toNat : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
          puFitAddStep P.n K Rg.M_X Rg.M_y Rg.M_β))
    (fun (i, _, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      fsteps_straight
      refine hJt (0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]
        exact Rat.le_refl
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl)
    (fun Jt (i, fitHi, ()) ⟨hiLe, hfitF, hfitLo, hfitHi⟩ ihT => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ hiLtRaw
    have hi1 := bv64_add1_lt hiLt hPnLt64
    let iF : Fin P.n := ⟨i.toNat, hiLt⟩
    have hiRLo : i.toNat < rLoWs.length := hrLoL.symm ▸ hiLt
    have hiRHi : i.toNat < rHiWs.length := hrHiL.symm ▸ hiLt
    have hrloE := getElem_eq_getD rLoWs 0#64 hiRLo rfl
    have hrhiE := getElem_eq_getD rHiWs 0#64 hiRHi rfl
    obtain ⟨hloF, hhiF, hlo1, hlo2, hhi1, hhi2⟩ := hResEnc iF
    have hFitExNN : 0 ≤ rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) :=
      finSum_nonneg fun k => by split; exact ratSq_nonneg _; exact Rat.le_refl
    have hFitExUb : rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤
        (i.toNat : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) := by
      have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
      have h1 : rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤
          finSum (fun k : Fin P.n => if decide (k.val < i.toNat) then
            ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) else 0) :=
        finSum_le fun k => by
          by_cases hk : k.val < i.toNat
          · simp only [hk, Nat.zero_le, and_self, decide_true, ↓reduceIte]
            exact rat_sq_le_sq_of_abs_le
              (by rw [rat_abs_eq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)]
                  simp only [hMrNN, ↓reduceIte]; exact hResBd k)
          · simp only [hk, Nat.zero_le, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Rat.le_refl
      rw [finSum_ite_bool_const] at h1
      have hfc : ∀ m ≤ P.n, finCount (fun k : Fin P.n => decide (k.val < m)) = m := by
        intro m hm; induction m with
        | zero =>
          rw [finCount_congr (g := fun _ => false) (fun _ => decide_eq_false (Nat.not_lt_zero _))]
          exact finCount_false
        | succ m ihm =>
          have hst := finCount_range_step (p := P.n) (fun _ => true) (j := m) hm
          simp only [Bool.and_true, ↓reduceIte] at hst; rw [hst, ihm (Nat.le_of_lt hm)]
      rw [hfc i.toNat hiLe] at h1; exact h1
    fsteps_straight
    refine wp_card_ld_f64_idx i (cardPuCMem_rLo hm0) rfl hiRLo ?_
    fsteps_straight
    refine wp_card_ld_f64_idx i (cardPuCMem_rHi hm0) rfl hiRHi ?_
    have halF : f64IsFinite (rLoWs[i.toNat]'hiRLo &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
      rw [f64IsFinite_fabs, hrloE]; exact hloF
    have hahF : f64IsFinite (rHiWs[i.toNat]'hiRHi &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
      rw [f64IsFinite_fabs, hrhiE]; exact hhiF
    have halV : f64ValRat (rLoWs[i.toNat]'hiRLo &&& 0x7FFFFFFFFFFFFFFF#64) =
        (f64ValRat (rLoWs.getD i.toNat 0#64)).abs := by rw [f64ValRat_fabs, hrloE]
    have hahV : f64ValRat (rHiWs[i.toNat]'hiRHi &&& 0x7FFFFFFFFFFFFFFF#64) =
        (f64ValRat (rHiWs.getD i.toNat 0#64)).abs := by rw [f64ValRat_fabs, hrhiE]
    fsteps_straight
    refine wp_join_same (ts := [f64])
      (fun (ra, ()) => f64IsFinite ra = true ∧
        f64ValRat ra = if (f64ValRat (rLoWs.getD i.toNat 0#64)).abs >
          (f64ValRat (rHiWs.getD i.toNat 0#64)).abs then
          (f64ValRat (rLoWs.getD i.toNat 0#64)).abs else
          (f64ValRat (rHiWs.getD i.toNat 0#64)).abs)
      (fun _ (ra, ()) ⟨hraF, hraDef⟩ => by
        have ⟨_, hra950, hSqK⟩ := pu_fit_step_math Rg hPnMax hPpMax hKp hiLt (hResBd iF)
          hlo1 hlo2 hhi1 hhi2 hraDef hFitExNN hFitExUb hfitLo hfitHi
        fsteps_straight
        refine head_wp_call (vs := (ra, ra, ())) rfl
          (hMulHi (ra, ra, ()) m0 _ X ⟨hraF, hraF, hra950, fun sqW hsqF hsq1 hsq2 => ?_⟩)
        have ⟨hFit950, hFitK⟩ := hSqK (f64ValRat sqW) hsq1 hsq2
        fsteps_straight
        refine head_wp_call (vs := (fitHi, sqW, ())) rfl
          (hAddHi (fitHi, sqW, ()) m0 _ X ⟨hfitF, hsqF, hFit950, fun fitN hfitNF hfn1 hfn2 => ?_⟩)
        have ⟨hN1, hN2⟩ := hFitK (f64ValRat fitN) hfn1 hfn2
        fsteps_straight
        refine wp_jnz_t (expMask_bne_true hfitNF) ?_
        fsteps_straight
        have hdec : P.n - (i + 1#64).toNat < P.n - i.toNat := by
          rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt
        refine ihT (i + 1#64, fitN, ()) hdec ?_
        dsimp only; rw [hi1, rangeSum_step (Nat.zero_le _) hiLt]
        exact ⟨hiLt, hfitNF, hN1, hN2⟩)
      (fun Jra hJra => by
        fsteps_straight
        refine wp_jnz_split
          (fun hgtC => by
            fsteps_straight
            have hgt := (fcmpLeaf_eq_rat_gt halF hahF).mp hgtC
            rw [halV, hahV] at hgt
            exact hJra (_, ()) ⟨halF, by simp only [hgt, ↓reduceIte]; exact halV⟩)
          (fun hngC => by
            fsteps_straight
            have hng : ¬((f64ValRat (rHiWs.getD i.toNat 0#64)).abs <
                (f64ValRat (rLoWs.getD i.toNat 0#64)).abs) := fun h => by
              rw [← halV, ← hahV] at h
              exact Bool.false_ne_true (hngC.symm.trans ((fcmpLeaf_eq_rat_gt halF hahF).mpr h))
            exact hJra (_, ()) ⟨hahF, by simp only [hng, ↓reduceIte]; exact hahV⟩))
  · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeRaw)
    rw [hiEq, rangeSum_full_eq] at hfitLo hfitHi
    have hFitExNN : 0 ≤ finSum (fun k : Fin P.n => ratSq (B.res β k)) :=
      finSum_nonneg fun k => ratSq_nonneg _
    have hFitExUb : finSum (fun k : Fin P.n => ratSq (B.res β k)) ≤
        (P.n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) := by
      have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
      rw [← finSum_const (n := P.n)]
      exact finSum_le fun k => rat_sq_le_sq_of_abs_le
        (by rw [rat_abs_eq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)]
            simp only [hMrNN, ↓reduceIte]; exact hResBd k)
    have hPenExNN : 0 ≤ finSum (fun k : Fin P.p => B.penCoord k (β k)) :=
      finSum_nonneg fun k => bwen_penCoord_nonneg Rg k (β k)
    have hL0ExNN : 0 ≤ finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) :=
      finSum_nonneg fun k => by split; exact Rat.le_refl; exact (hl0.2.2.2 k).2.2
    have hUniEq : unifiedL0Obj P lam0 β =
        (1 / 2) * finSum (fun k : Fin P.n => ratSq (B.res β k)) +
          finSum (fun k : Fin P.p => B.penCoord k (β k)) +
          finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) := by
      unfold unifiedL0Obj normSq
      have hres : P.res β = B.res β := rfl
      have hpen : (fun k => P.penCoord k (β k)) = (fun k => B.penCoord k (β k)) := rfl
      rw [finSum_add, hres, hpen, Rat.add_assoc,
        Rat.add_comm (finSum fun k => if β k = 0 then 0 else lam0 k), ← Rat.add_assoc]
    have hComb := fun (halfFit bwenHi pHi : Rat) =>
      pu_final_combine_math Rg P.hn.1 hPnMax hPpMax hKp hMl0NN hMl0200
        (halfFit := halfFit) (bwenHi := bwenHi) (pHi := pHi)
        hFitExNN hFitExUb hPenExNN hPenExUb hL0ExNN hl0ExUb
        hfitLo hfitHi hPenLo hPenHi hl0Lo hl0Hi hPenNZ
    have hHalf950 : (f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi).abs ≤ pow2Z 950 := by
      rw [f64ValRat_half]; exact (hComb 0 0 0).1
    fsteps_straight
    refine head_wp_call (vs := (0x3FE0000000000000#64, fitHi, ())) rfl
      (hMulHi (0x3FE0000000000000#64, fitHi, ()) m0 _ X
        ⟨f64IsFinite_half, hfitF, hHalf950, fun halfW hHalfF hHalf1 hHalf2 => ?_⟩)
    rw [f64ValRat_half] at hHalf1 hHalf2
    fsteps_straight
    refine wp_join_same (ts := [f64])
      (fun (bwenW, ()) => f64IsFinite bwenW = true ∧
        (f64ValRat penHi ≠ 0 → f64ValRat halfW + f64ValRat penHi ≤ f64ValRat bwenW ∧
          f64ValRat bwenW ≤ f64ValRat halfW + f64ValRat penHi +
            4 * u64 * (f64ValRat halfW + f64ValRat penHi).abs + 4 * eta64) ∧
        (f64ValRat penHi = 0 → f64ValRat bwenW = f64ValRat halfW))
      (fun _ (bwenW, ()) ⟨hbwenF, hBw1, hBw2⟩ => by
        fsteps_straight
        refine wp_join_same (ts := [f64])
          (fun (pHiW, ()) => f64IsFinite pHiW = true ∧
            (f64ValRat l0Hi ≠ 0 → f64ValRat bwenW + f64ValRat l0Hi ≤ f64ValRat pHiW ∧
              f64ValRat pHiW ≤ f64ValRat bwenW + f64ValRat l0Hi +
                4 * u64 * (f64ValRat bwenW + f64ValRat l0Hi).abs + 4 * eta64) ∧
            (f64ValRat l0Hi = 0 → f64ValRat pHiW = f64ValRat bwenW))
          (fun _ (pHiW, ()) ⟨hpF, hp1, hp2⟩ => by
            have hFinRes := (((hComb (f64ValRat halfW) (f64ValRat bwenW)
              (f64ValRat pHiW)).2 hHalf1 hHalf2).2 hBw1 hBw2).2 hp1 hp2
            fsteps_straight
            refine wp_jnz_t (expMask_bne_true hpF) ?_
            fsteps_straight
            refine wp_card_st_out_phi pHiW hm0 rfl rfl fun m' hm' => ?_
            fsteps_straight
            rw [← hUniEq] at hFinRes
            exact hQ (rLoWs ++ rHiWs) { out0 with P_hi := pHiW } m'
              (by rw [List.length_append, hrLoL, hrHiL, Nat.two_mul])
              (cardPuCMem_rejoin (hrLoL.trans hPn.symm) hm')
              hpF hPBox hFinRes.1 hFinRes.2.1 hFinRes.2.2.1 hFinRes.2.2.2)
          (fun Jp hJp => by
            fsteps_straight
            refine wp_jnz_split
              (fun hl0C => by
                have hl0Ne : f64ValRat l0Hi ≠ 0 := (fcmpLeaf_ne_zero_iff hl0F).mp hl0C
                have h950 := (((hComb (f64ValRat halfW) (f64ValRat bwenW) 0).2
                  hHalf1 hHalf2).2 hBw1 hBw2).1 hl0Ne
                fsteps_straight
                refine head_wp_call (vs := (bwenW, l0Hi, ())) rfl
                  (hAddHi (bwenW, l0Hi, ()) m0 _ X ⟨hbwenF, hl0F, h950, fun pHiW hpF hp1 hp2 => ?_⟩)
                fsteps_straight
                exact hJp (pHiW, ()) ⟨hpF, fun _ => ⟨hp1, hp2⟩, fun h0 => absurd h0 hl0Ne⟩)
              (fun hl0C => by
                fsteps_straight
                have hl0Z : f64ValRat l0Hi = 0 := val_zero_of_not_ne hl0F hl0C
                exact hJp (bwenW, ()) ⟨hbwenF, fun h => absurd hl0Z h, fun _ => rfl⟩)))
      (fun Jb hJb => by
        fsteps_straight
        refine wp_jnz_split
          (fun hpenC => by
            have hpenNe : f64ValRat penHi ≠ 0 := (fcmpLeaf_ne_zero_iff hPenF).mp hpenC
            have h950 := ((hComb (f64ValRat halfW) 0 0).2 hHalf1 hHalf2).1 hpenNe
            fsteps_straight
            refine head_wp_call (vs := (halfW, penHi, ())) rfl
              (hAddHi (halfW, penHi, ()) m0 _ X ⟨hHalfF, hPenF, h950, fun bwenW hbF hb1 hb2 => ?_⟩)
            fsteps_straight
            exact hJb (bwenW, ()) ⟨hbF, fun _ => ⟨hb1, hb2⟩, fun h0 => absurd h0 hpenNe⟩)
          (fun hpenC => by
            fsteps_straight
            have hpenZ : f64ValRat penHi = 0 := val_zero_of_not_ne hPenF hpenC
            exact hJb (halfW, ()) ⟨hHalfF, fun h => absurd hpenZ h, fun _ => rfl⟩))

private theorem card_pu_pen_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr j penHi l0Hi bjW i : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K c : Nat}
    {lam0Ws betaWs rL1 rH1 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mI : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hcLt : c < K) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hbjNe0 : f64ValRat (betaWs.getD j.toNat 0#64) ≠ 0)
    (hpenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hpenExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (c : Rat) * M_lam0)
    (hpenLo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hpenHi : f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (c : Rat) *
          puL0Step K M_lam0)
    (hmBack : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1
      out0 R mI)
    (hNext : ∀ (penN l0N : BitVec 64),
      (f64IsFinite penN = true ∧ f64IsFinite l0N = true ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
           (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN ∧
       f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
           (f64ValRat (betaWs.getD k.val 0#64))) +
         ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N ∧
       f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) +
         ((c + 1 : Nat) : Rat) * puL0Step K M_lam0) →
      Jcol (i, penN, l0N, ()) mI) :
    wp Γ Q X (cardPuCPenSub probPtr lam0Ptr outPtr j penHi l0Hi bjW (Jcol, ()) i) mI := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjLp : j.toNat < pb.lpWs.length := hLpL.symm ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hLnL.symm ▸ hjLt
  have hjRho : j.toNat < pb.rhoWs.length := hRhoL.symm ▸ hjLt
  have hjLam : j.toNat < lam0Ws.length := hlamLen.symm ▸ hjLt
  have hlpE := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
  have hlnE := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have hrhoE := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
  have hlamE := getElem_eq_getD lam0Ws 0#64 hjLam rfl
  have hlpF : f64IsFinite (pb.lpWs[j.toNat]'hjLp) = true := by rw [hlpE]; exact (hCoord jF).1
  have hlpV : f64ValRat (pb.lpWs[j.toNat]'hjLp) = B.lamPos jF := by rw [hlpE]; exact (hCoord jF).2.1
  have hlnF : f64IsFinite (pb.lnWs[j.toNat]'hjLn) = true := by rw [hlnE]; exact (hCoord jF).2.2.1
  have hlnV : f64ValRat (pb.lnWs[j.toNat]'hjLn) = B.lamNeg jF := by
    rw [hlnE]; exact (hCoord jF).2.2.2.1
  have hrhoF : f64IsFinite (pb.rhoWs[j.toNat]'hjRho) = true := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.1
  have hrhoV : f64ValRat (pb.rhoWs[j.toNat]'hjRho) = B.rho jF := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.2.1
  have hlamF : f64IsFinite (lam0Ws[j.toNat]'hjLam) = true := by rw [hlamE]; exact (hlamVal jF).1
  have hlamV : f64ValRat (lam0Ws[j.toNat]'hjLam) = lam0 jF := by rw [hlamE]; exact (hlamVal jF).2
  have hbjAbs := boxFeas_abs_le Rg hBox jF
  have hPenExNN : 0 ≤ rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) :=
    finSum_nonneg fun k => by split; exact bwen_penCoord_nonneg Rg k (β k); exact Rat.le_refl
  have hL0ExNN : 0 ≤ rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) :=
    finSum_nonneg fun k => by
      dsimp only
      by_cases hlt : 0 ≤ k.val ∧ k.val < j.toNat
      · simp only [hlt]
        by_cases hz : β k = 0
        · simp only [hz, ↓reduceIte]; exact Rat.le_refl
        · simp only [hz, ↓reduceIte]; exact (hl0.2.2.2 k).2.2
      · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
  have hCoordM := pu_pen_coord_math Rg (j := jF) hbjAbs
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  unfold cardPuCPenSub
  fsteps_straight
  refine wp_join_same (ts := [f64])
    (fun (l1W, ()) => f64IsFinite l1W = true ∧
      (0 < β jF → B.lamPos jF * β jF ≤ f64ValRat l1W ∧
        f64ValRat l1W ≤ B.lamPos jF * β jF + 4 * u64 * m0 + 4 * eta64) ∧
      (¬(0 < β jF) → B.lamNeg jF * (-β jF) ≤ f64ValRat l1W ∧
        f64ValRat l1W ≤ B.lamNeg jF * (-β jF) + 4 * u64 * m0 + 4 * eta64))
    (fun _ (l1W, ()) ⟨hl1F, hl1P, hl1N⟩ => by
      have ⟨_, hRhoPosK, hRho0K⟩ := hCoordM.2.2 (f64ValRat l1W) hl1P hl1N
      fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (pqW, ()) => f64IsFinite pqW = true ∧ B.penCoord jF (β jF) ≤ f64ValRat pqW ∧
          f64ValRat pqW ≤ B.penCoord jF (β jF) + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64)
        (fun _ (pqW, ()) ⟨hpqF, hpq1, hpq2⟩ => by
          have ⟨hPen950, hL0950, hAddK⟩ := pu_pen_acc_math Rg hPpMax hKp hMl0NN hMl0200 hcLt
            (j := jF) hbjAbs (hl0.2.2.2 jF).2.2 (hMl0Bd jF) hPenExNN hpenExUb hL0ExNN hl0ExUb
            hpenLo hpenHi hl0Lo hl0Hi hpq1 hpq2
          fsteps_straight
          refine head_wp_call (vs := (penHi, pqW, ())) rfl
            (hAddHi (penHi, pqW, ()) mI _ X
              ⟨hpenF, hpqF, hPen950, fun penN hpenNF hpn1 hpn2 => ?_⟩)
          fsteps_straight
          refine wp_card_ld_f64_idx j (cardPuCMem_lam0 hmBack) rfl hjLam ?_
          fsteps_straight
          refine head_wp_call (vs := (l0Hi, lam0Ws[j.toNat]'hjLam, ())) rfl
            (hAddHi (l0Hi, lam0Ws[j.toNat]'hjLam, ()) mI _ X
              ⟨hl0F, hlamF, by rw [hlamV]; exact hL0950, fun l0N hl0NF hln1 hln2 => ?_⟩)
          rw [hlamV] at hln1 hln2
          have ⟨hP1, hP2, hL1, hL2⟩ := hAddK (f64ValRat penN) (f64ValRat l0N) hpn1 hpn2 hln1 hln2
          fsteps_straight
          refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
          fsteps_straight
          refine wp_jnz_t (expMask_bne_true hpenNF) ?_
          fsteps_straight
          refine wp_jnz_t (expMask_bne_true hl0NF) ?_
          fsteps_straight
          refine hNext penN l0N ⟨hpenNF, hl0NF, ?_, ?_, ?_, ?_⟩
          · rw [rangeSum_step (Nat.zero_le _) hjLt]; exact hP1
          · rw [rangeSum_step (Nat.zero_le _) hjLt]; exact hP2
          · rw [rangeSum_step (Nat.zero_le _) hjLt]; change _ ≤ f64ValRat l0N
            rw [ite_eq_right hbjNe0]; exact hL1
          · rw [rangeSum_step (Nat.zero_le _) hjLt]; change f64ValRat l0N ≤ _
            rw [ite_eq_right hbjNe0]; exact hL2)
        (fun Jpq hJpq => by
          fsteps_straight
          refine wp_card_ld_prob 7 ps.pRho hmBack rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_card_ld_f64_idx j (cardPuCMem_rho hmBack) rfl hjRho ?_
          fsteps_straight
          refine wp_jnz_split
            (fun hrhoC => by
              have hrhoPos : 0 < B.rho jF := by
                rw [← hrhoV]; exact (fcmpLeaf_gt_zero_iff hrhoF).mp hrhoC
              have ⟨hbb950, hB2K⟩ := hRhoPosK hrhoPos
              fsteps_straight
              refine wp_card_ld_prob 7 ps.pRho hmBack rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_card_ld_f64_idx j (cardPuCMem_rho hmBack) rfl hjRho ?_
              fsteps_straight
              refine head_wp_call (vs := (bjW, bjW, ())) rfl
                (hMulHi (bjW, bjW, ()) mI _ X
                  ⟨hbjF, hbjF, by rw [hbjV]; exact hbb950, fun b2W hb2F hb21 hb22 => ?_⟩)
              rw [hbjV] at hb21 hb22
              have ⟨hrb950, hRBK⟩ := hB2K (f64ValRat b2W) hb21 hb22
              fsteps_straight
              refine head_wp_call (vs := (pb.rhoWs[j.toNat]'hjRho, b2W, ())) rfl
                (hMulHi (pb.rhoWs[j.toNat]'hjRho, b2W, ()) mI _ X
                  ⟨hrhoF, hb2F, by rw [hrhoV]; exact hrb950, fun rb2W hrb2F hrb1 hrb2 => ?_⟩)
              rw [hrhoV] at hrb1 hrb2
              have ⟨hq950, hQK⟩ := hRBK (f64ValRat rb2W) hrb1 hrb2
              fsteps_straight
              refine head_wp_call (vs := (0x3FE0000000000000#64, rb2W, ())) rfl
                (hMulHi (0x3FE0000000000000#64, rb2W, ()) mI _ X
                  ⟨f64IsFinite_half, hrb2F, by rw [f64ValRat_half]; exact hq950,
                    fun qW hqF hq1 hq2 => ?_⟩)
              rw [f64ValRat_half] at hq1 hq2
              have ⟨hlq950, hPQK⟩ := hQK (f64ValRat qW) hq1 hq2
              fsteps_straight
              refine head_wp_call (vs := (l1W, qW, ())) rfl
                (hAddHi (l1W, qW, ()) mI _ X
                  ⟨hl1F, hqF, hlq950, fun pqW hpqF hpq1 hpq2 => ?_⟩)
              have ⟨h1, h2⟩ := hPQK (f64ValRat pqW) hpq1 hpq2
              fsteps_straight; exact hJpq (pqW, ()) ⟨hpqF, h1, h2⟩)
            (fun hrhoC => by
              fsteps_straight
              have hrho0 : B.rho jF = 0 := by
                by_cases h0 : B.rho jF = 0
                · exact h0
                · exfalso
                  have hpos : 0 < f64ValRat (pb.rhoWs[j.toNat]'hjRho) := by
                    rw [hrhoV]; exact Rat.lt_iff_le_and_ne.mpr ⟨B.hrho jF, fun h => h0 h.symm⟩
                  have h1 := (fcmpLeaf_gt_zero_iff hrhoF).mpr hpos
                  exact Bool.false_ne_true (hrhoC.symm.trans h1)
              have ⟨h1, h2⟩ := hRho0K hrho0
              exact hJpq (l1W, ()) ⟨hl1F, h1, h2⟩)))
    (fun Jl1 hJl1 => by
      fsteps_straight
      refine wp_jnz_split
        (fun hbC => by
          have hpos : 0 < β jF := by
            dsimp only [β, jF]; rw [← hbjV]; exact (fcmpLeaf_gt_zero_iff hbjF).mp hbC
          have ⟨h950, hleM⟩ := hCoordM.1 hpos
          fsteps_straight
          refine wp_card_ld_prob 5 ps.pLamPos hmBack rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_card_ld_f64_idx j (cardPuCMem_lp hmBack) rfl hjLp ?_
          fsteps_straight
          refine head_wp_call (vs := (pb.lpWs[j.toNat]'hjLp, bjW, ())) rfl
            (hMulHi (pb.lpWs[j.toNat]'hjLp, bjW, ()) mI _ X
              ⟨hlpF, hbjF, by rw [hlpV, hbjV]; exact h950, fun l1W hl1F hl11 hl12 => ?_⟩)
          rw [hlpV, hbjV] at hl11 hl12
          have hm := Rat.mul_le_mul_of_nonneg_left hleM
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
          fsteps_straight
          exact hJl1 (l1W, ()) ⟨hl1F, fun _ => ⟨hl11, Rat.le_trans hl12
            (r_ar (r_al (by rw [Rat.mul_assoc] at hm ⊢; exact hm)))⟩, fun h => absurd hpos h⟩)
        (fun hbC => by
          have hnpos : ¬(0 < β jF) := fun h =>
            Bool.false_ne_true (hbC.symm.trans ((fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ h)))
          have ⟨h950, hleM⟩ := hCoordM.2.1 hnpos
          have hnbF : f64IsFinite (bjW ^^^ 0x8000000000000000#64) = true := by
            rw [f64IsFinite_fneg]; exact hbjF
          fsteps_straight
          refine wp_card_ld_prob 6 ps.pLamNeg hmBack rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_card_ld_f64_idx j (cardPuCMem_ln hmBack) rfl hjLn ?_
          fsteps_straight
          refine head_wp_call (vs := (pb.lnWs[j.toNat]'hjLn,
              bjW ^^^ 0x8000000000000000#64, ())) rfl
            (hMulHi (pb.lnWs[j.toNat]'hjLn, bjW ^^^ 0x8000000000000000#64, ()) mI _ X
              ⟨hlnF, hnbF, by rw [hlnV, f64ValRat_neg, hbjV]; exact h950,
                fun l1W hl1F hl11 hl12 => ?_⟩)
          rw [hlnV, f64ValRat_neg, hbjV] at hl11 hl12
          have hm := Rat.mul_le_mul_of_nonneg_left hleM
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
          fsteps_straight
          exact hJl1 (l1W, ()) ⟨hl1F, fun h => absurd h hnpos,
            fun _ => ⟨hl11, Rat.le_trans hl12
              (r_ar (r_al (by rw [Rat.mul_assoc] at hm ⊢; exact hm)))⟩⟩))

private theorem card_pu_col_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW xjPtr : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K c : Nat}
    {lam0Ws betaWs rLo rHi : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hxjDef : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hcLt : c < K) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hrLoL : rLo.length = P.n) (hrHiL : rHi.length = P.n)
    (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hCard : supportCount (fun k : Fin P.p => f64ValRat (betaWs.getD k.val 0#64)) ≤ K)
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hbjNe0 : f64ValRat (betaWs.getD j.toNat 0#64) ≠ 0)
    (hpenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hpenExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (c : Rat) * M_lam0)
    (hpenLo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hpenHi : f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (c : Rat) *
          puL0Step K M_lam0)
    (hRes : ∀ i : Fin P.n,
      let rEx := P.y i - rangeSum 0 j.toNat (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64))
      f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
      rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rLo.getD i.val 0#64) ∧
      f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
      f64ValRat (rHi.getD i.val 0#64) ≤ rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hmL : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi
      out0 R mL)
    (hNext : ∀ (iN penN l0N : BitVec 64) (rLoN rHiN : List (BitVec 64)) (mN : Mem 64),
      f64IsFinite penN = true → f64IsFinite l0N = true →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN →
      f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) +
        ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N →
      f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) +
        ((c + 1 : Nat) : Rat) * puL0Step K M_lam0 →
      rLoN.length = P.n → rHiN.length = P.n →
      (∀ i : Fin P.n,
        let rEx := P.y i - rangeSum 0 (j.toNat + 1)
          (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64))
        f64IsFinite (rLoN.getD i.val 0#64) = true ∧ f64IsFinite (rHiN.getD i.val 0#64) = true ∧
        rEx - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
          f64ValRat (rLoN.getD i.val 0#64) ∧
        f64ValRat (rLoN.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiN.getD i.val 0#64) ∧
        f64ValRat (rHiN.getD i.val 0#64) ≤
          rEx + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) →
      CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
        out0 R mN →
      Jcol (iN, penN, l0N, ()) mN) :
    wp Γ Q X (cardPuCColSub probPtr lam0Ptr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW
      (Jcol, ()) xjPtr) mL := by
  subst hnBV hrHiDef hxjDef
  change wp Γ Q X (cardPuCColSlice work2nPtr outPtr ps.n (work2nPtr + ps.n * 8#64) bjW
    (ps.pX + j * ps.n * 8#64)
    (fun i => cardPuCPenSub probPtr lam0Ptr outPtr j penHi l0Hi bjW (Jcol, ()) i)) mL
  unfold cardPuCColSlice
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPnLt64 : P.n < 2 ^ 64 := nat_maxDim_lt64 hPnMax
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbjAbs := boxFeas_abs_le Rg hBox jF
  have hColSp := pu_col_split (pX := ps.pX) hXLen hjLt hPn hPnMax hPpMax
  let xjWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  have hxjLen : xjWs.length = P.n := col_take_len hXLen hjLt
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) mI =>
      i.toNat ≤ P.n ∧ ∃ rL1 rH1 : List (BitVec 64), rL1.length = P.n ∧ rH1.length = P.n ∧
      (∀ k : Fin P.n,
        let rEx := P.y k - rangeSum 0 (if k.val < i.toNat then j.toNat + 1 else j.toNat)
          (fun q => P.X k q * β q)
        let cnt := if k.val < i.toNat then c + 1 else c
        f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
        rEx - (cnt : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rL1.getD k.val 0#64) ∧
        f64ValRat (rL1.getD k.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rH1.getD k.val 0#64) ∧
        f64ValRat (rH1.getD k.val 0#64) ≤ rEx + (cnt : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
      CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1 out0 R mI)
    (fun (i, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      fsteps_straight
      exact hJt (0#64, ()) mL ⟨Nat.zero_le _, rLo, rHi, hrLoL, hrHiL,
        fun k => by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero,
          ↓reduceIte]; exact hRes k, hmL⟩)
    (fun Jt (i, ()) mI ⟨hiLe, rL1, rH1, hrL1, hrH1, hResI, hmI⟩ ihT => ?_)
  clear hmL
  fsteps_straight
  refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ hiLtRaw
    have hi1 := bv64_add1_lt hiLt hPnLt64
    let iF : Fin P.n := ⟨i.toNat, hiLt⟩
    have hiXj : i.toNat < xjWs.length := hxjLen.symm ▸ hiLt
    have hiRL : i.toNat < rL1.length := hrL1.symm ▸ hiLt
    have hiRH : i.toNat < rH1.length := hrH1.symm ▸ hiLt
    have hxiE : xjWs[i.toNat]'hiXj = pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 := by
      rw [getElem_eq_getD xjWs 0#64 hiXj rfl]
      simp only [xjWs, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        hiLt, ↓reduceIte]
    have hxiF : f64IsFinite (xjWs[i.toNat]'hiXj) = true := by rw [hxiE]; exact (hXVal iF jF).1
    have hxiV : f64ValRat (xjWs[i.toNat]'hiXj) = B.X iF jF := by rw [hxiE]; exact (hXVal iF jF).2
    have hrlE := getElem_eq_getD rL1 0#64 hiRL rfl
    have hrhE := getElem_eq_getD rH1 0#64 hiRH rfl
    have hRi := hResI iF
    have hnotLt : ¬(iF.val < i.toNat) := Nat.lt_irrefl i.toNat
    simp only [hnotLt, ↓reduceIte] at hRi
    obtain ⟨hrlF, hrhF, hrl1, hrl2, hrh1, hrh2⟩ := hRi
    have hrExNext : (P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) -
        B.X iF jF * β jF).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
      have hst := rangeSum_step (p := P.p) (f := fun q => P.X iF q * β q) (Nat.zero_le _) hjLt
      have hb := pu_partial_res_abs_le Rg hBox hCard iF (j.toNat + 1)
      change (P.y iF - rangeSum 0 (j.toNat + 1) (fun q => P.X iF q * β q)).abs ≤ _ at hb
      rw [hst, r_sub_sub] at hb; exact hb
    have hColM := fun (pLo pHi rLoN rHiN : Rat) =>
      pu_col_step_math Rg hPpMax hKp hcLt hrExNext (Rg.hX iF jF) hbjAbs
        hrl1 hrl2 hrh1 hrh2 (pLo := pLo) (pHi := pHi) (rLoN := rLoN) (rHiN := rHiN)
    have hxb950 := (hColM 0 0 0 0).1
    have hXjMem : ∃ R', (array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ R') mI := by
      obtain ⟨Rx, hx⟩ := cardPuCMem_x hmI
      rw [hColSp] at hx; simp only [sep_assoc] at hx
      rw [sep_lc (array64 ps.pX _)] at hx; exact ⟨_, hx⟩
    fsteps_straight
    refine wp_card_ld_f64_idx i hXjMem rfl hiXj ?_
    fsteps_straight
    refine head_wp_call (vs := (xjWs[i.toNat]'hiXj, bjW, ())) rfl
      (hMulLo (xjWs[i.toNat]'hiXj, bjW, ()) mI _ X
        ⟨hxiF, hbjF, by rw [hxiV, hbjV]; exact hxb950, fun pLoW hpLoF hpL1 hpL2 => ?_⟩)
    rw [hxiV, hbjV] at hpL1 hpL2
    fsteps_straight
    refine head_wp_call (vs := (xjWs[i.toNat]'hiXj, bjW, ())) rfl
      (hMulHi (xjWs[i.toNat]'hiXj, bjW, ()) mI _ X
        ⟨hxiF, hbjF, by rw [hxiV, hbjV]; exact hxb950, fun pHiW hpHiF hpH1 hpH2 => ?_⟩)
    rw [hxiV, hbjV] at hpH1 hpH2
    have hL950 := ((hColM (f64ValRat pLoW) (f64ValRat pHiW) 0 0).2 hpL1 hpL2 hpH1 hpH2).1
    have hH950 := ((hColM (f64ValRat pLoW) (f64ValRat pHiW) 0 0).2 hpL1 hpL2 hpH1 hpH2).2.1
    have hSubK := fun (nl nh : Rat) =>
      ((hColM (f64ValRat pLoW) (f64ValRat pHiW) nl nh).2 hpL1 hpL2 hpH1 hpH2).2.2
    fsteps_straight
    refine wp_card_ld_f64_idx i (cardPuCMem_rLo hmI) rfl hiRL ?_
    fsteps_straight
    refine head_wp_call (vs := (rL1[i.toNat]'hiRL, pHiW, ())) rfl
      (hSubLo (rL1[i.toNat]'hiRL, pHiW, ()) mI _ X
        ⟨hrlE ▸ hrlF, hpHiF, by rw [hrlE]; exact hL950, fun nlW hnlF hnl1 hnl2 => ?_⟩)
    rw [hrlE] at hnl1 hnl2
    fsteps_straight
    refine wp_card_ld_f64_idx i (cardPuCMem_rHi hmI) rfl hiRH ?_
    fsteps_straight
    refine head_wp_call (vs := (rH1[i.toNat]'hiRH, pLoW, ())) rfl
      (hSubHi (rH1[i.toNat]'hiRH, pLoW, ()) mI _ X
        ⟨hrhE ▸ hrhF, hpLoF, by rw [hrhE]; exact hH950, fun nhW hnhF hnh1 hnh2 => ?_⟩)
    rw [hrhE] at hnh1 hnh2
    have ⟨hN1, hN2, hN3, hN4⟩ := hSubK (f64ValRat nlW) (f64ValRat nhW) hnl1 hnl2 hnh1 hnh2
    fsteps_straight
    refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true hnlF) ?_
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true hnhF) ?_
    fsteps_straight
    refine wp_card_st_rLo i nlW hmI rfl rfl hiRL fun m1 hm1 => ?_
    fsteps_straight
    refine wp_card_st_rHi i nhW hm1 rfl rfl hiRH fun m2 hm2 => ?_
    fsteps_straight
    have hdec : P.n - (i + 1#64).toNat < P.n - i.toNat := by
      rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt
    refine ihT (i + 1#64, ()) m2 hdec ⟨hi1.symm ▸ hiLt, rL1.set i.toNat nlW, rH1.set i.toNat nhW,
      by rw [List.length_set, hrL1], by rw [List.length_set, hrH1], fun k => ?_, hm2⟩
    rw [list_set_getD_eq rL1 0#64 i.toNat k.val nlW hiRL,
      list_set_getD_eq rH1 0#64 i.toNat k.val nhW hiRH, hi1]
    by_cases hki : k.val = i.toNat
    · have hkEq : k = iF := Fin.ext hki; subst hkEq
      simp only [hki, ↓reduceIte, Nat.lt_succ_self]
      rw [rangeSum_step (Nat.zero_le _) hjLt, r_sub_sub]
      exact ⟨hnlF, hnhF, hN1, hN2, hN3, hN4⟩
    · simp only [hki, ↓reduceIte]
      have hltIff : (k.val < i.toNat + 1) ↔ (k.val < i.toNat) :=
        ⟨fun h => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hki, Nat.lt_succ_of_lt⟩
      simp only [hltIff]; exact hResI k
  · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeRaw)
    have hResDone : ∀ k : Fin P.n,
        let rEx := P.y k - rangeSum 0 (j.toNat + 1) (fun q => P.X k q * β q)
        f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
        rEx - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
          f64ValRat (rL1.getD k.val 0#64) ∧
        f64ValRat (rL1.getD k.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rH1.getD k.val 0#64) ∧
        f64ValRat (rH1.getD k.val 0#64) ≤
          rEx + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := fun k => by
      have hk := hResI k; simp only [hiEq, k.isLt, ↓reduceIte] at hk; exact hk
    exact card_pu_pen_comp_wp hAddHi hMulHi hVal hl0 hKp hcLt hMl0NN hMl0200 hMl0Bd hlamLen
      hjLt hlamVal hBox hbjF hbjV hbjNe0 hpenF hl0F hpenExUb hl0ExUb hpenLo hpenHi hl0Lo hl0Hi
      hmI (fun penN l0N ⟨h1, h2, h3, h4, h5, h6⟩ =>
        hNext i penN l0N rL1 rH1 mI h1 h2 h3 h4 h5 h6 hrL1 hrH1 hResDone hmI)

private theorem card_pu_main_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K : Nat}
    {lam0Ws betaWs rLo0 rHi0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p)
    (hrLoL : rLo0.length = P.n) (hrHiL : rHi0.length = P.n)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hCard : supportCount (fun k : Fin P.p => f64ValRat (betaWs.getD k.val 0#64)) ≤ K)
    (hInitY : ∀ i : Fin P.n,
      rLo0.getD i.val 0#64 = pb.yWs.getD i.val 0#64 ∧ rHi0.getD i.val 0#64 = pb.yWs.getD i.val 0#64)
    (hm0 : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo0 rHi0
      out0 R m0)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    wp Γ Q X (cardPuCMainSub probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0) m0 := by
  subst hnBV hpBV hrHiDef
  change wp Γ Q X (cardPuCMainSlice probPtr betaPtr ps.n ps.p i0
    (fun j penHi l0Hi bjW Jcol xjPtr =>
      cardPuCColSub probPtr lam0Ptr work2nPtr outPtr ps.n (work2nPtr + ps.n * 8#64)
        j penHi l0Hi bjW Jcol xjPtr)
    (fun penHi l0Hi =>
      cardPuCFitSub work2nPtr outPtr ps.n (work2nPtr + ps.n * 8#64) penHi l0Hi)) m0
  unfold cardPuCMainSlice
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpLt64 : P.p < 2 ^ 64 := nat_l0MaxP_lt64 hl0.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let nzCount : Nat → Nat :=
    fun jN => finCount (fun k : Fin P.p => decide (k.val < jN) && decide (β k ≠ 0))
  have hnzLeK : ∀ jN, nzCount jN ≤ K := fun jN =>
    Nat.le_trans (finCount_le fun k hk => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ite_eq_right hk.2) hCard
  have hpenExUb_of_nz : ∀ jN, rangeSum 0 jN (fun k : Fin P.p => B.penCoord k (β k)) ≤
      (nzCount jN : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := fun jN => by
    have h1 : rangeSum 0 jN (fun k : Fin P.p => B.penCoord k (β k)) ≤
        finSum (fun k : Fin P.p =>
          if decide (k.val < jN) && decide (β k ≠ 0) then
            puPen0 Rg.M_β Rg.M_lam Rg.M_ρ else 0) := by
      unfold rangeSum; refine finSum_le fun k => ?_
      by_cases hlt : k.val < jN
      · by_cases hz : β k = 0
        · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun h => h hz)
          simp only [hlt, Nat.zero_le, and_self, hdec, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [hz, bwen_penCoord_zero]; exact Rat.le_refl
        · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
          simp only [hlt, Nat.zero_le, and_self, decide_true, hdec, Bool.and_self, ↓reduceIte]
          exact penCoord_le_puPen0 Rg hBox k
      · simp only [hlt, Nat.zero_le, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]; exact Rat.le_refl
    rw [finSum_ite_bool_const] at h1; exact h1
  have hl0ExUb_of_nz : ∀ jN, rangeSum 0 jN (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
      (nzCount jN : Rat) * M_lam0 := fun jN => by
    have h1 : rangeSum 0 jN (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
        finSum (fun k : Fin P.p =>
          if decide (k.val < jN) && decide (β k ≠ 0) then M_lam0 else 0) := by
      unfold rangeSum; refine finSum_le fun k => ?_
      by_cases hlt : k.val < jN
      · by_cases hz : β k = 0
        · simp only [hlt, Nat.zero_le, and_self, hz, ↓reduceIte]
          exact Rat.le_refl
        · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
          simp only [hlt, Nat.zero_le, and_self, hz, decide_true, hdec, Bool.and_self, ↓reduceIte]
          exact hMl0Bd k
      · simp only [hlt, Nat.zero_le, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]; exact Rat.le_refl
    rw [finSum_ite_bool_const] at h1; exact h1
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, i64, f64, f64])
    (fun (j, _, penHi, l0Hi, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite penHi = true ∧ f64IsFinite l0Hi = true ∧
      (f64ValRat penHi ≠ 0 → 1 ≤ nzCount j.toNat) ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) ≤ f64ValRat penHi ∧
      f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) +
        (nzCount j.toNat : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi ∧
      f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) +
        (nzCount j.toNat : Rat) * puL0Step K M_lam0 ∧
      ∃ rLo rHi : List (BitVec 64), rLo.length = P.n ∧ rHi.length = P.n ∧
        (∀ i : Fin P.n,
          let rEx := P.y i - rangeSum 0 j.toNat (fun k => P.X i k * β k)
          f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
          rEx - (nzCount j.toNat : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
            f64ValRat (rLo.getD i.val 0#64) ∧
          f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
          f64ValRat (rHi.getD i.val 0#64) ≤
            rEx + (nzCount j.toNat : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
        CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi out0 R mL)
    (fun (j, _, _, _, ()) => P.p - j.toNat)
    (fun Jt hJt => by
      fsteps_straight
      have hnz0 : nzCount 0 = 0 := finCount_range_zero _
      refine hJt (0#64, i0, 0#64, 0#64, ()) m0 ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
        fun h => absurd f64ValRat_zero h, ?_, ?_, ?_, ?_, rLo0, rHi0, hrLoL, hrHiL,
        fun i => ?_, hm0⟩
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]
        exact Rat.le_refl
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]
        exact Rat.le_refl
      · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      · dsimp only
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0, (hInitY i).1,
          (hInitY i).2, (hYVal i).2, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
          r_sub_zero, r_sub_zero, Rat.add_zero]
        exact ⟨(hYVal i).1, (hYVal i).1, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩)
    (fun Jt (j, iCur, penHi, l0Hi, ()) mL
      ⟨hjLe, hpenF, hl0F, hpenNZ, hpenLo, hpenHi, hl0Lo, hl0Hi, rLo, rHi, hrLoL, hrHiL,
        hRes, hmL⟩ ihT => ?_)
  clear hm0
  fsteps_straight
  refine wp_jnz_ult (fun hjLtRaw => ?_) (fun hjGeRaw => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLtRaw
    have hj1 := bv64_add1_lt hjLt hPpLt64
    let jF : Fin P.p := ⟨j.toNat, hjLt⟩
    have hjB : j.toNat < betaWs.length := hbetaLen.symm ▸ hjLt
    have hbjE := getElem_eq_getD betaWs 0#64 hjB rfl
    have hbjF : f64IsFinite (betaWs[j.toNat]'hjB) = true := hbjE ▸ hBetaFin jF
    have hbjV : f64ValRat (betaWs[j.toNat]'hjB) = β jF := by rw [hbjE]
    have hnzStep := finCount_range_step (p := P.p) (fun k : Fin P.p => decide (β k ≠ 0)) hjLt
    fsteps_straight
    refine wp_card_ld_f64_idx j (cardPuCMem_beta hmL) rfl hjB ?_
    fsteps_straight
    refine wp_join_group (ts := [i64, f64, f64])
      (fun (_, penN, l0N, ()) mN =>
        f64IsFinite penN = true ∧ f64IsFinite l0N = true ∧
        (f64ValRat penN ≠ 0 → 1 ≤ nzCount (j.toNat + 1)) ∧
        rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => B.penCoord k (β k)) ≤ f64ValRat penN ∧
        f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => B.penCoord k (β k)) +
          (nzCount (j.toNat + 1) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
        rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
          f64ValRat l0N ∧
        f64ValRat l0N ≤
          rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) +
          (nzCount (j.toNat + 1) : Rat) * puL0Step K M_lam0 ∧
        ∃ rLoN rHiN : List (BitVec 64), rLoN.length = P.n ∧ rHiN.length = P.n ∧
          (∀ i : Fin P.n,
            let rEx := P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * β k)
            f64IsFinite (rLoN.getD i.val 0#64) = true ∧ f64IsFinite (rHiN.getD i.val 0#64) = true ∧
            rEx - (nzCount (j.toNat + 1) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
              f64ValRat (rLoN.getD i.val 0#64) ∧
            f64ValRat (rLoN.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiN.getD i.val 0#64) ∧
            f64ValRat (rHiN.getD i.val 0#64) ≤
              rEx + (nzCount (j.toNat + 1) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
          CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
            out0 R mN)
      (fun _ (iN, penN, l0N, ()) mN
        ⟨h1, h2, h3, h5, h6, h7, h8, rLoN, rHiN, h9, h10, h11, hmN⟩ => by
        fsteps_straight
        have hdec : P.p - (j + 1#64).toNat < P.p - j.toNat := by
          rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
        refine ihT (j + 1#64, iN, penN, l0N, ()) mN hdec ?_
        dsimp only; rw [hj1]
        exact ⟨hjLt, h1, h2, h3, h5, h6, h7, h8, rLoN, rHiN, h9, h10, h11, hmN⟩)
      (fun Jcol hJcol => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hbNeC => ?_) (fun hbEqC => ?_)
    · have hbjNe0 : β jF ≠ 0 := by rw [← hbjV]; exact (fcmpLeaf_ne_zero_iff hbjF).mp hbNeC
      have hnzInc : nzCount (j.toNat + 1) = nzCount j.toNat + 1 := by
        dsimp only [nzCount]; rw [hnzStep, decide_eq_true hbjNe0]; simp only [↓reduceIte]
      have hcLt : nzCount j.toNat < K := by
        have h := hnzLeK (j.toNat + 1); rw [hnzInc] at h; exact h
      fsteps_straight
      refine wp_card_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_
      fsteps_straight
      exact card_pu_col_comp_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl
        hVal hl0 hKp hcLt hMl0NN hMl0200 hMl0Bd hlamLen hrLoL hrHiL hjLt hlamVal hBox
        hCard hbjF hbjV hbjNe0 hpenF hl0F (hpenExUb_of_nz j.toNat) (hl0ExUb_of_nz j.toNat)
        hpenLo hpenHi hl0Lo hl0Hi hRes hmL
        (fun iN penN l0N rLoN rHiN mN h1 h2 h3 h4 h5 h6 h7 h8 h9 hmN =>
          hJcol (iN, penN, l0N, ()) mN
            ⟨h1, h2, fun _ => hnzInc.symm ▸ Nat.succ_le_succ (Nat.zero_le _),
              h3, by rw [hnzInc]; exact h4, h5, by rw [hnzInc]; exact h6,
              rLoN, rHiN, h7, h8, by rw [hnzInc]; exact h9, hmN⟩)
    · fsteps_straight
      have hbj0 : β jF = 0 := by rw [← hbjV]; exact val_zero_of_not_ne hbjF hbEqC
      have hnzEq : nzCount (j.toNat + 1) = nzCount j.toNat := by
        dsimp only [nzCount]; rw [hnzStep, decide_eq_false (fun h => h hbj0)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hpen0 : B.penCoord jF (β jF) = 0 := by rw [hbj0]; exact bwen_penCoord_zero B jF
      exact hJcol (iCur, penHi, l0Hi, ()) mL
        ⟨hpenF, hl0F, fun h => by rw [hnzEq]; exact hpenNZ h,
          by rw [rangeSum_step (Nat.zero_le _) hjLt, hpen0, Rat.add_zero]; exact hpenLo,
          by rw [rangeSum_step (Nat.zero_le _) hjLt, hpen0, hnzEq, Rat.add_zero]; exact hpenHi,
          by rw [rangeSum_step (Nat.zero_le _) hjLt]; change _ ≤ f64ValRat l0Hi
             rw [ite_eq_left hbj0, Rat.add_zero]; exact hl0Lo,
          by rw [rangeSum_step (Nat.zero_le _) hjLt, hnzEq]; change f64ValRat l0Hi ≤ _
             rw [ite_eq_left hbj0, Rat.add_zero]; exact hl0Hi,
          rLo, rHi, hrLoL, hrHiL, fun i => by
            rw [rangeSum_step (Nat.zero_le _) hjLt, hnzEq, hbj0, Rat.mul_zero, Rat.add_zero]
            exact hRes i, hmL⟩
  · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeRaw)
    have hnzK : nzCount P.p ≤ K := hnzLeK P.p
    have hnzKR : (nzCount P.p : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hnzK
    have hm0NN := (pu_pen0_bounds Rg).1
    obtain ⟨hpenStepNN, hl0StepNN, hdrStepNN⟩ := puStep_nonneg Rg hMl0NN K
    rw [hjEq, rangeSum_full_eq] at hpenLo hpenHi hl0Lo hl0Hi
    have hpenExK : finSum (fun k : Fin P.p => B.penCoord k (β k)) ≤
        (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := by
      have h1 := hpenExUb_of_nz P.p; rw [rangeSum_full_eq] at h1
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hnzKR hm0NN)
    have hl0ExK : finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
        (K : Rat) * M_lam0 := by
      have h1 := hl0ExUb_of_nz P.p; rw [rangeSum_full_eq] at h1
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hnzKR hMl0NN)
    have hpenHiK : f64ValRat penHi ≤ finSum (fun k : Fin P.p => B.penCoord k (β k)) +
        (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ :=
      Rat.le_trans hpenHi (r_al (Rat.mul_le_mul_of_nonneg_right hnzKR hpenStepNN))
    have hl0HiK : f64ValRat l0Hi ≤ finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) +
        (K : Rat) * puL0Step K M_lam0 :=
      Rat.le_trans hl0Hi (r_al (Rat.mul_le_mul_of_nonneg_right hnzKR hl0StepNN))
    have hResK : ∀ i : Fin P.n,
        let rEx := B.res β i
        f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
        rEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
          f64ValRat (rLo.getD i.val 0#64) ∧
        f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
        f64ValRat (rHi.getD i.val 0#64) ≤ rEx + (K : Rat) *
          puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := by
      intro i; have hi := hRes i; rw [hjEq, rangeSum_full_eq] at hi
      have hmul := Rat.mul_le_mul_of_nonneg_right hnzKR hdrStepNN
      have hrEq : B.res β i = P.y i - finSum (fun k => P.X i k * β k) := rfl
      rw [hrEq]
      exact ⟨hi.1, hi.2.1, Rat.le_trans (r_sub_le_sub_left hmul) hi.2.2.1,
        hi.2.2.2.1, hi.2.2.2.2.1, Rat.le_trans hi.2.2.2.2.2 (r_al hmul)⟩
    rw [hjEq] at hpenNZ
    exact card_pu_fit_comp_wp hAddHi hMulHi rfl rfl hVal hl0 hKp hMl0NN hMl0200 hBox
      hCard hrLoL hrHiL hResK hpenF hl0F hpenExK hl0ExK hpenLo hpenHiK hl0Lo hl0HiK
      (fun h => Nat.le_trans (hpenNZ h) hnzK) hmL hQ

/-- **Support-`K` Outward Primal Upper Completeness (`bwen_l0_card_primal_upper`, `<= std3`):** -/
public theorem bwen_l0_card_primal_upper_k_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {mem : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) (K : Nat)
    {lam0Ws betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (hm : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ j : Fin P.p, lam0 j ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p) (hw2nLen : w2nWs.length = 2 *
      P.n)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBoxB : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hCard : supportCount (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) ≤ K)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    Func.wp Γ bwen_l0_card_primal_upper_body
      (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) mem Q X := by
  change wp Γ Q X (cardPuCEntrySlice probPtr betaPtr work2nPtr outPtr
    (fun n p rHiPtr i0 =>
      cardPuCMainSub probPtr lam0Ptr betaPtr work2nPtr outPtr n p rHiPtr i0)) mem
  unfold cardPuCEntrySlice
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnLt64 : P.n < 2 ^ 64 := nat_maxDim_lt64 P.hn.2
  have hPpLt64 : P.p < 2 ^ 64 := nat_l0MaxP_lt64 hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnLe2n : P.n ≤ w2nWs.length := hw2nLen.symm ▸ Nat.le_mul_of_pos_left P.n (by decide)
  have hrTakeL : (w2nWs.take P.n).length = P.n := List.length_take_of_le hnLe2n
  have hrDropL : (w2nWs.drop P.n).length = P.n := by
    rw [List.length_drop, hw2nLen, Nat.two_mul, Nat.add_sub_cancel]
  have hmInit : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs
      (w2nWs.take P.n) (w2nWs.drop P.n) out0 R mem := by
    have haddr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = work2nPtr + ps.n * 8#64 := by
      rw [← hPn, bv64_addr_idx8]
    have hsp := array64_split_at work2nPtr w2nWs P.n hnLe2n
    rw [haddr] at hsp
    rw [hsp] at hm; unfold CardPuCMem; simpa only [sep_assoc] using hm
  clear hm
  fsteps_straight
  refine wp_card_ld_prob 0 ps.n hmInit (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_card_ld_prob 1 ps.p hmInit rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
    (fun (j, ()) => P.p - j.toNat)
    (fun Jt hJt => by fsteps_straight; exact hJt (0#64, ()) (Nat.zero_le _))
    (fun Jt (j, ()) hjLe ihT => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLtRaw => ?_) (fun _ => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLtRaw
    have hj1 := bv64_add1_lt hjLt hPpLt64
    let jF : Fin P.p := ⟨j.toNat, hjLt⟩
    have hjB : j.toNat < betaWs.length := hbetaLen.symm ▸ hjLt
    have hjLo : j.toNat < pb.loWs.length := hLoL.symm ▸ hjLt
    have hjHi : j.toNat < pb.hiWs.length := hHiL.symm ▸ hjLt
    have hbE := getElem_eq_getD betaWs 0#64 hjB rfl
    have hloE := getElem_eq_getD pb.loWs 0#64 hjLo rfl
    have hhiE := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
    have hdecLo := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hdecLo
    dsimp only [jF] at hdecLo; unfold decodeLoBound at hdecLo
    have ⟨hloF, hloV⟩ : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true ∧
        f64ValRat (pb.loWs.getD j.toNat 0#64) = loVal jF := by
      by_cases hf : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hdecLo; exact ⟨hf, hdecLo⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdecLo
        split at hdecLo <;> cases hdecLo
    have hdecHi := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hdecHi
    dsimp only [jF] at hdecHi; unfold decodeHiBound at hdecHi
    have ⟨hhiF, hhiV⟩ : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true ∧
        f64ValRat (pb.hiWs.getD j.toNat 0#64) = hiVal jF := by
      by_cases hf : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hdecHi; exact ⟨hf, hdecHi⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdecHi
        split at hdecHi <;> cases hdecHi
    have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) (betaWs[j.toNat]'hjB) = true := by
      rw [hloE, hbE]
      exact (fcmpLeaf_eq_rat_le hloF (hBetaFin jF)).mpr (by rw [hloV]; exact (hBoxB jF).1)
    have hleHi : fcmpLeaf .le .d (betaWs[j.toNat]'hjB) (pb.hiWs[j.toNat]'hjHi) = true := by
      rw [hbE, hhiE]
      exact (fcmpLeaf_eq_rat_le (hBetaFin jF) hhiF).mpr (by rw [hhiV]; exact (hBoxB jF).2)
    fsteps_straight
    refine wp_card_ld_f64_idx j (cardPuCMem_beta hmInit) rfl hjB ?_
    fsteps_straight
    refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true (hbE ▸ hBetaFin jF)) ?_
    fsteps_straight
    refine wp_card_ld_prob 8 ps.pLo hmInit rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_card_ld_f64_idx j (cardPuCMem_lo hmInit) rfl hjLo ?_
    fsteps_straight
    refine wp_jnz_t hleLo ?_
    fsteps_straight
    refine wp_card_ld_prob 9 ps.pHi hmInit rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_card_ld_f64_idx j (cardPuCMem_hi hmInit) rfl hjHi ?_
    fsteps_straight
    refine wp_jnz_t hleHi ?_
    fsteps_straight
    exact ihT (j + 1#64, ()) (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      (by dsimp only; rw [hj1]; exact hjLt)
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) mI =>
        i.toNat ≤ P.n ∧ ∃ rLo rHi : List (BitVec 64), rLo.length = P.n ∧ rHi.length = P.n ∧
          (∀ k : Fin P.n, k.val < i.toNat →
            rLo.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
            rHi.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
          CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi out0 R mI)
      (fun (i, ()) => P.n - i.toNat)
      (fun J1 hJ1 => by
        fsteps_straight
        exact hJ1 (0#64, ()) mem ⟨Nat.zero_le _, w2nWs.take P.n, w2nWs.drop P.n,
          hrTakeL, hrDropL, fun _ h => False.elim (Nat.not_lt_zero _ h), hmInit⟩)
      (fun J1 (i, ()) mI ⟨hiLe, rLo, rHi, hrLoL, hrHiL, hInit, hmI⟩ ih1 => ?_)
    clear hmInit
    fsteps_straight
    refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtRaw
      have hi1 := bv64_add1_lt hiLt hPnLt64
      have hiY : i.toNat < pb.yWs.length := hYLen.symm ▸ hiLt
      have hiRL : i.toNat < rLo.length := hrLoL.symm ▸ hiLt
      have hiRH : i.toNat < rHi.length := hrHiL.symm ▸ hiLt
      fsteps_straight
      refine wp_card_ld_prob 4 ps.pY hmI rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_card_ld_f64_idx i (cardPuCMem_y hmI) rfl hiY ?_
      fsteps_straight
      refine wp_card_st_rLo i (pb.yWs[i.toNat]'hiY) hmI rfl rfl hiRL fun m1 hm1 => ?_
      fsteps_straight
      refine wp_card_st_rHi i (pb.yWs[i.toNat]'hiY) hm1 rfl rfl hiRH fun m2 hm2 => ?_
      fsteps_straight
      have hdec : P.n - (i + 1#64).toNat < P.n - i.toNat := by
        rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt
      refine ih1 (i + 1#64, ()) m2 hdec ⟨hi1.symm ▸ hiLt,
        rLo.set i.toNat (pb.yWs[i.toNat]'hiY), rHi.set i.toNat (pb.yWs[i.toNat]'hiY),
        by rw [List.length_set, hrLoL], by rw [List.length_set, hrHiL], fun k hk => ?_, hm2⟩
      rw [hi1] at hk
      rw [list_set_getD_eq rLo 0#64 i.toNat k.val _ hiRL,
        list_set_getD_eq rHi 0#64 i.toNat k.val _ hiRH]
      by_cases hki : k.val = i.toNat
      · simp only [hki, ↓reduceIte]
        have hyE := getElem_eq_getD pb.yWs 0#64 hiY rfl
        exact ⟨hyE, hyE⟩
      · simp only [hki, ↓reduceIte]
        exact hInit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeRaw)
      exact card_pu_main_comp_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl
        hVal hl0 hKp hMl0NN hMl0200 hMl0Bd hlamLen hbetaLen hrLoL hrHiL hlamVal
        hBetaFin hBoxB hCard (fun k => hInit k (hiEq.symm ▸ k.isLt)) hmI hQ

#assert_std3 bwen_l0_card_primal_upper_k_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKComp
