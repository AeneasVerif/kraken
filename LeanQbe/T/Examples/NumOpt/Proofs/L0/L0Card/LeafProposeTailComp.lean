/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafProposeTailComp`: Framing, Refresh, & Exact-Card Leaf Nudge WP

Shared framing helpers, `c0_subexpr!` slices, residual refresh WP, and exact-card leaf nudge WP
(`propC_tail_wp`) for `bwen_l0_card_node_propose_comp_wp` (`<= std3`, zero `sorry`, zero `ac_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & Direct WP Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_add1_lt_dim {j : BitVec 64} {n : Nat}
    (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

private theorem bv64_add1_lt_cardP {j : BitVec 64} {p : Nat}
    (hj : j.toNat < p) (hp : p ≤ l0CardMaxP) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide))

private theorem bv64_eq_of_le_not_ult {j n : BitVec 64} {m : Nat} (hn : n.toNat = m)
    (hle : j.toNat ≤ m) (hF : decide (j.toNat < n.toNat) = false) : j.toNat = m :=
  Nat.le_antisymm hle (Nat.not_lt.mp (hn ▸ decide_eq_false_iff_not.mp hF))

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (h1 : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hc => Rat.not_lt.mpr (Rat.le_trans h2 hc) h1

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)

private theorem r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.add_zero] at h

private theorem fcmpLeaf_eq_zero_iff' {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .eq .d a 0#64 = true ↔ f64ValRat a = 0 := by
  rw [fcmpLeaf_eq_rat_eq ha f64IsFinite_zero, f64ValRat_zero]

private theorem fcmpLeaf_ne_zero_iff' {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .ne .d a 0#64 = true ↔ f64ValRat a ≠ 0 := by
  rw [fcmpLeaf_eq_rat_ne ha f64IsFinite_zero, f64ValRat_zero]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem wp_group_2 {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cont : Tup Val [t1, t2] → Expr Val Cont rs}
    {body : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t1, t2],
      (∀ v1 v2 m', wp Γ Q X (cont (v1, v2, ())) m' → J (v1, v2, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v1 v2 m' hm' => hJ (v1, v2, ()) m' hm')

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem f64IsFinite_of_expMask_bne {w : BitVec 64}
    (h : ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = true) :
    f64IsFinite w = true :=
  (f64IsFinite_iff_expMask w).mpr (bne_iff_ne.mp h)

private theorem f64IsFinite_false_of_expMask_bne_false {w : BitVec 64}
    (h : ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = false) :
    f64IsFinite w = false :=
  Bool.eq_false_iff.mpr fun hf =>
    (f64IsFinite_iff_expMask w).mp hf (bne_eq_false_iff_eq.mp h)

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

/-! ## 1. Public Framing Helpers, Pure Helpers, & `c0_subexpr!` Slices -/

public section

theorem array64_col_split {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjM : jBV.toNat ≤ l0CardMaxP := Nat.le_trans (Nat.le_of_lt hj) hp
    have hjn : jBV.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul hjM hn
    have hjnLt : jBV.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
    have h8jn : jBV.toNat * n * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn) (by decide)
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq,
      show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hjnLt, Nat.mod_eq_of_lt h8jn, Nat.mul_comm 8 (jBV.toNat * n),
      Nat.mod_eq_of_lt h8jn]
  have hdropGe : n ≤ (xWs.drop (jBV.toNat * n)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hjn_n_le
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le,
    array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n hdropGe, haddr]
  rw [← sep_assoc, sep_comm (array64 pX _), sep_assoc]

theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) : ((xWs.drop (j * n)).take n).length = n := by
  rw [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))

theorem col_take_getD {xWs : List (BitVec 64)} {n j i : Nat} (hi : i < n) :
    ((xWs.drop (j * n)).take n).getD i 0#64 = xWs.getD (j * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

theorem decodeLo_some_eq {loW : BitVec 64} {v : Rat}
    (h : decodeLoBound loW = some (some v)) : f64IsFinite loW = true ∧ f64ValRat loW = v := by
  unfold decodeLoBound at h; by_cases hf : f64IsFinite loW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

theorem decodeHi_some_eq {hiW : BitVec 64} {v : Rat}
    (h : decodeHiBound hiW = some (some v)) : f64IsFinite hiW = true ∧ f64ValRat hiW = v := by
  unfold decodeHiBound at h; by_cases hf : f64IsFinite hiW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

theorem val_zero_of_not_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = false) : f64ValRat w = 0 := by
  have h1 := fcmpLeaf_eq_rat_ne hf f64IsFinite_zero; rw [f64ValRat_zero] at h1
  exact Classical.byContradiction fun h0 => Bool.noConfusion ((h1.mpr h0).symm.trans hne)

theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  have hb8 : b.toNat < 256 := b.isLt
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans hb8 (by decide)
  constructor <;> intro h <;> apply BitVec.eq_of_toNat_eq
  · have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt hk32] at ht
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact ht
  · have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt hk32]; exact ht

theorem rangeSum_zero_eq {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

theorem floatResultRel_exists_d (u : Float.Model.UnpackedFloat) :
    ∃ r : BitVec 64, floatResultRel .d u r := by
  unfold floatResultRel; split
  · exact ⟨0x7FF8000000000000#64, by decide⟩
  · exact ⟨packFloat .d u, rfl⟩
end

public theorem partial_abs_le_Mr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) (k : Nat) :
    (B.y i).abs + rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤ R.M_r := by
  have hle : rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤
      finSum (fun q => (B.X i q * β q).abs) := by
    unfold rangeSum; refine finSum_le fun q => by split; exact Rat.le_refl; exact rat_abs_nonneg _
  have htot := (regime_res_abs_le_Mr R hβ i).1
  exact Rat.le_trans ((Rat.add_le_add_left (c := (B.y i).abs)).mpr hle) htot

private theorem tol_pos_of_nudgeMinTol {n p : Nat} {B : BwenProblem n p}
    (Rg : BwenBoxRegime B) {tol : Rat} (h : l0CardNudgeMinTol Rg < tol) : 0 < tol := by
  unfold l0CardNudgeMinTol l0CardMinNudge at h
  have hp1 : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have h1s : 0 ≤ l0CardNudgeLMax Rg := by
    unfold l0CardNudgeLMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
      (l0LeafMrHat_nonneg Rg)
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X)
    exact r_add_nonneg (r_add_nonneg (r_add_nonneg (r_add_nonneg (by decide) h1) Rg.hMlam) h2)
      Rg.hMρ
  have h8p : (0 : Rat) < 8 * ((p + 1 : Nat) : Rat) := rat_mul_pos (by decide) hp1
  have hL1 : (0 : Rat) < l0CardNudgeLMax Rg + 1 := by
    have h01 : (0 : Rat) < 1 := by decide
    have hle := (Rat.add_le_add_right (c := (1 : Rat))).mpr h1s
    rw [Rat.zero_add] at hle
    exact r_lt_le h01 hle
  have hpos := rat_mul_pos (rat_mul_pos h8p hL1) (pow2Z_pos (-900))
  exact r_lt_trans hpos h

private theorem denom_p_exact {p : Nat} (hp : p ≤ l0CardMaxP) {p1W denW : BitVec 64}
    (hp1F : f64IsFinite p1W = true) (hp1V : f64ValRat p1W = ((p + 1 : Nat) : Rat))
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4010000000000000#64) (unpackFloat .d p1W)) denW) :
    f64IsFinite denW = true ∧ f64ValRat denW = 4 * ((p + 1 : Nat) : Rat) := by
  have hp1Le : p + 1 ≤ 16385 := Nat.add_le_add_right hp 1
  have hlt : 4 * (p + 1) < 2 ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hp1Le) (by decide)
  have ⟨hexF, hexV⟩ := uitofp64_exact_lt_2_53 (4 * (p + 1)) hlt
  have ⟨hnn, hno⟩ := fmul_nearestOrOverflow f64IsFinite_four hp1F
  have heq : denW = f64Mul 0x4010000000000000#64 p1W :=
    floatResultRel_eq_pack_of_res_not_nan hRel hnn
  have h4p : f64ValRat 0x4010000000000000#64 * f64ValRat p1W = ((4 * (p + 1) : Nat) : Rat) := by
    rw [f64ValRat_four, hp1V, Rat.natCast_mul]; rfl
  have hdenF : f64IsFinite denW = true := by
    rw [heq]; refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
    rw [h4p, rat_abs_eq, ite_eq_left Rat.natCast_nonneg]
    have h17 : ((4 * (p + 1) : Nat) : Rat) ≤ pow2Z 17 := by
      change _ ≤ pow2Z ((17 : Nat) : Int); rw [pow2Z_ofNat_eq 17]
      exact Rat.natCast_le_natCast.mpr
        (Nat.le_trans (Nat.mul_le_mul_left 4 hp1Le) (by decide))
    exact pow2Z_le_lt_maxFinP h17 (by decide)
  have hnear := fmul_isNearestF64 f64IsFinite_four hp1F (heq ▸ hdenF)
  have h0 := hnear.2 _ hexF
  rw [hexV, h4p, r_sub_self, show (0 : Rat).abs = 0 by decide, ← heq,
    Rat.natCast_mul, show ((4 : Nat) : Rat) = 4 from rfl, rat_abs_le_iff, Rat.neg_zero] at h0
  refine ⟨hdenF, ?_⟩
  have hle1 : f64ValRat denW ≤ 4 * ((p + 1 : Nat) : Rat) := by
    have h := (Rat.add_le_add_right (c := 4 * ((p + 1 : Nat) : Rat))).mpr h0.2
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h
  have hle2 : 4 * ((p + 1 : Nat) : Rat) ≤ f64ValRat denW := by
    have h := (Rat.add_le_add_right (c := 4 * ((p + 1 : Nat) : Rat))).mpr h0.1
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h
  exact Rat.le_antisymm hle1 hle2

@[expose] public def PropMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (bW tW rW : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo,
      ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi, st0.cert.tmp_lo,
      st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode, st0.pPoolPHi,
      st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
      st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
      st0.nodesExplored] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
    array64 ps.pHi pb.hiWs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pBetaCand bW ⋆
    array64 st0.pThetaCand tW ⋆ array64 st0.pRCand rW ⋆ array (t := i8) st0.pCurAssign curBs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem sep_propMem_eq {P0 X Y LP LN RH LO HI G L0 ST BC TC RC CA R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ L0 ⋆ ST ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ R) =
      (P0 ⋆ ST ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0 ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ (G ⋆ R)) := by
  let M := X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI
  have h1 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) = (P0 ⋆ M) := by simp only [M, sep_assoc]
  have h2 : (P0 ⋆ ST ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) = (P0 ⋆ ST ⋆ M) := by
    simp only [M, sep_assoc]
  rw [h1, h2]
  rw [sep_assoc P0 M G, sep_comm M G, ← sep_assoc P0 G M,
    sep_assoc (P0 ⋆ G) M L0, sep_assoc (P0 ⋆ G) (M ⋆ L0) ST,
    sep_comm (M ⋆ L0) ST, ← sep_assoc (P0 ⋆ G) ST (M ⋆ L0),
    sep_assoc P0 G ST, sep_comm G ST, ← sep_assoc P0 ST G]
  let H := P0 ⋆ ST
  let T := M ⋆ L0
  change (H ⋆ G ⋆ T ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ R) = (H ⋆ M ⋆ L0 ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ (G ⋆ R))
  have hT : (H ⋆ M ⋆ L0) = (H ⋆ T) := by simp only [T, sep_assoc]
  rw [hT]
  rw [sep_assoc H G T, sep_comm G T, ← sep_assoc H T G,
    sep_assoc (H ⋆ T) G BC, sep_comm G BC, ← sep_assoc (H ⋆ T) BC G,
    sep_assoc (H ⋆ T ⋆ BC) G TC, sep_comm G TC, ← sep_assoc (H ⋆ T ⋆ BC) TC G,
    sep_assoc (H ⋆ T ⋆ BC ⋆ TC) G RC, sep_comm G RC, ← sep_assoc (H ⋆ T ⋆ BC ⋆ TC) RC G,
    sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC) G CA, sep_comm G CA,
    ← sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC) CA G,
    sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC ⋆ CA) G R]

public theorem propMem_iff_spec {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    (bW tW rW : List (BitVec 64)) {R : Mem 64 → Prop} (m : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr st0 ⋆
      array64 st0.pBetaCand bW ⋆ array64 st0.pThetaCand tW ⋆ array64 st0.pRCand rW ⋆
      array (t := i8) st0.pCurAssign curBs ⋆ R) m ↔
    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenL0CardStateMem
    BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords PropMem
  simp only [List.cons_append, List.nil_append]
  rw [sep_propMem_eq]

@[expose] public def PropColMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (jBV : BitVec 64) (bU tW rU : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat) ⋆
  array64 st0.pRCand rU ⋆ array64 st0.pBetaCand bU ⋆
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo,
    ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi, st0.cert.tmp_lo,
    st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode, st0.pPoolPHi,
    st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
    st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
    st0.nodesExplored] ⋆
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand tW ⋆ array (t := i8) st0.pCurAssign curBs ⋆
  (array64 ps.pX (pb.xWs.take (jBV.toNat * ps.n.toNat)) ⋆
   array64 (ps.pX + jBV * ps.n * 8#64 + BitVec.ofNat 64 (8 * ps.n.toNat))
     ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).drop ps.n.toNat) ⋆
   (if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem sep_propCol_eq {P0 ST Xcol Xpre Xpost Y LP LN RH LO HI L0 BC TC RC CA G R :
    Mem 64 → Prop} :
    (P0 ⋆ ST ⋆ (Xcol ⋆ (Xpre ⋆ Xpost)) ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0 ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆
      (G ⋆ R)) =
      (Xcol ⋆ RC ⋆ BC ⋆ P0 ⋆ ST ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0 ⋆ TC ⋆ CA ⋆
        (Xpre ⋆ Xpost ⋆ G ⋆ R)) := by
  let PS := P0 ⋆ ST
  let XP := Xpre ⋆ Xpost
  let Mid := Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0
  have hL : (P0 ⋆ ST ⋆ (Xcol ⋆ XP) ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0) =
      (PS ⋆ (Xcol ⋆ XP) ⋆ Mid) := by simp only [PS, Mid, sep_assoc]
  have hR : (Xcol ⋆ RC ⋆ BC ⋆ P0 ⋆ ST ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0) =
      ((Xcol ⋆ RC ⋆ BC) ⋆ PS ⋆ Mid) := by simp only [PS, Mid, sep_assoc]
  have hTail : (Xpre ⋆ Xpost ⋆ G ⋆ R) = (XP ⋆ (G ⋆ R)) := by simp only [XP, sep_assoc]
  rw [hL, hR, hTail]
  rw [← sep_assoc PS Xcol XP, sep_comm PS Xcol, sep_assoc Xcol PS XP, ← sep_assoc Xcol PS XP,
    sep_assoc (Xcol ⋆ PS) XP Mid, sep_comm XP Mid, ← sep_assoc (Xcol ⋆ PS) Mid XP]
  let PM := PS ⋆ Mid
  have hPM1 : (Xcol ⋆ PS ⋆ Mid) = (Xcol ⋆ PM) := by simp only [PM, sep_assoc]
  have hPM2 : ((Xcol ⋆ RC ⋆ BC) ⋆ PS ⋆ Mid) = ((Xcol ⋆ RC ⋆ BC) ⋆ PM) := by
    simp only [PM, sep_assoc]
  rw [hPM1, hPM2]
  rw [sep_assoc (Xcol ⋆ PM) XP BC, sep_comm XP BC, ← sep_assoc (Xcol ⋆ PM) BC XP,
    sep_assoc (Xcol ⋆ PM ⋆ BC) XP TC, sep_comm XP TC, ← sep_assoc (Xcol ⋆ PM ⋆ BC) TC XP,
    sep_assoc (Xcol ⋆ PM ⋆ BC ⋆ TC) XP RC, sep_comm XP RC,
    ← sep_assoc (Xcol ⋆ PM ⋆ BC ⋆ TC) RC XP,
    sep_assoc (Xcol ⋆ PM ⋆ BC ⋆ TC ⋆ RC) XP CA, sep_comm XP CA,
    ← sep_assoc (Xcol ⋆ PM ⋆ BC ⋆ TC ⋆ RC) CA XP,
    sep_assoc (Xcol ⋆ PM ⋆ BC ⋆ TC ⋆ RC ⋆ CA) XP (G ⋆ R)]
  apply congrArg (· ⋆ (XP ⋆ (G ⋆ R)))
  apply congrArg (· ⋆ CA)
  rw [sep_assoc Xcol PM BC, sep_comm PM BC, ← sep_assoc Xcol BC PM,
    sep_assoc (Xcol ⋆ BC) PM TC, sep_assoc (Xcol ⋆ BC) (PM ⋆ TC) RC,
    sep_comm (PM ⋆ TC) RC, ← sep_assoc (Xcol ⋆ BC) RC (PM ⋆ TC),
    sep_assoc Xcol BC RC, sep_comm BC RC, ← sep_assoc Xcol RC BC,
    ← sep_assoc (Xcol ⋆ RC ⋆ BC) PM TC]

public theorem propMem_iff_colMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {jBV : BitVec 64} (bU tW rU : List (BitVec 64)) {R : Mem 64 → Prop} (m : Mem 64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0) (hjLt : jBV.toNat < P.p) :
    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R m ↔
    PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXsplit := array64_col_split (pX := ps.pX) hXLen hjLt hPn P.hn.2 hL0Val.2.2.1
  unfold PropMem PropColMem; rw [hPn, hXsplit, sep_propCol_eq]

c0_subexpr! propCPhaseSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
c0_subexpr! propCTailSub from propCPhaseSub at [to_group 1, body 0, to_jnz 1, jnzF]
c0_subexpr! propCNudgeSub from propCTailSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0]
c0_subexpr! propCNudgeCoordSub from propCNudgeSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1]
private c0_subexpr! propCNudgeStoreSub from propCNudgeCoordSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]
c0_subexpr! propCPruneSub from propCPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
c0_subexpr! propCLeafRefSub from propCPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT]
c0_subexpr! propCCoordSub from propCPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_group 1]
c0_subexpr! propCCoordUpdSub from propCCoordSub at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1]

/-! ## 1b. `O(1)` `PropMem` & `PropColMem` Load / Store Combinators -/

private theorem sep_pull_l1 {A B T : Mem 64 → Prop} :
    (A ⋆ B ⋆ T) = (B ⋆ (A ⋆ T)) := by rw [sep_comm A B, sep_assoc]

private theorem sep_pull_l2 {A B C T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ T) = (B ⋆ (A ⋆ C ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) T]

private theorem sep_pull_l3 {A B C D T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ T) = (B ⋆ (A ⋆ C ⋆ D ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D, sep_assoc B (A ⋆ C ⋆ D) T]

private theorem sep_pull_l4 {A B C D E T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ T) = (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D, sep_assoc B (A ⋆ C ⋆ D) E,
    sep_assoc B (A ⋆ C ⋆ D ⋆ E) T]

private theorem sep_pull_l5 {A B C1 C2 C3 C4 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ T) = (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C1, sep_assoc B (A ⋆ C1) C2, sep_assoc B (A ⋆ C1 ⋆ C2) C3,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3) C4, sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4) T]

private theorem sep_pull_l6 {A B C1 C2 C3 C4 C5 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ T) = (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C1, sep_assoc B (A ⋆ C1) C2, sep_assoc B (A ⋆ C1 ⋆ C2) C3,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3) C4, sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4) C5,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5) T]

private theorem sep_pull_l7 {A B C1 C2 C3 C4 C5 C6 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C1, sep_assoc B (A ⋆ C1) C2, sep_assoc B (A ⋆ C1 ⋆ C2) C3,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3) C4, sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4) C5,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5) C6,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6) T]

private theorem sep_pull_l8 {A B C1 C2 C3 C4 C5 C6 C7 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C1, sep_assoc B (A ⋆ C1) C2, sep_assoc B (A ⋆ C1 ⋆ C2) C3,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3) C4, sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4) C5,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5) C6,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6) C7,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7) T]

private theorem sep_pull_l10 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9) = (A ⋆ B ⋆ S) := by
    simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9) = (A ⋆ S) := by
    simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l11 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10) = (A ⋆ B ⋆ S) := by
    simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10) = (A ⋆ S) := by
    simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l12 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11) = (A ⋆ B ⋆ S) := by
    simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11) = (A ⋆ S) := by
    simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l13 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12) =
      (A ⋆ B ⋆ S) := by simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12) = (A ⋆ S) := by
    simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

-- `PropMem` load/store helpers
private theorem wp_pm_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo,
      ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold PropMem at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hm, hk⟩

private theorem wp_pm_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 24)
    (hv : ([st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi, st0.cert.tmp_lo,
      st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode, st0.pPoolPHi,
      st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
      st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
      st0.nodesExplored] : List (BitVec 64))[i]'(list_lt 24 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold PropMem at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 24 rfl hi) (sep_pull_l13 ▸ hm), hk⟩

private theorem wp_pm_ld_x {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = ps.pX + idx * 8#64) (hi : idx.toNat < pb.xWs.length)
    (hk : wp Γ Q X (k (pb.xWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropMem at hm
  exact ⟨pb.xWs[idx.toNat]'hi,
    (ha.trans (bv64_addr_idx8 ps.pX idx)) ▸ loadVal_array64 hi (sep_pull_l12 ▸ hm), hk⟩

private theorem wp_pm_ld_y {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = ps.pY + i * 8#64) (hi : i.toNat < pb.yWs.length)
    (hk : wp Γ Q X (k (pb.yWs[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropMem at hm
  exact ⟨pb.yWs[i.toNat]'hi,
    (ha.trans (bv64_addr_idx8 ps.pY i)) ▸ loadVal_array64 hi (sep_pull_l11 ▸ hm), hk⟩

private theorem wp_pm_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = st0.pBetaCand + j * 8#64) (hj : j.toNat < bW.length)
    (hk : wp Γ Q X (k (bW[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropMem at hm
  exact ⟨bW[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 st0.pBetaCand j)) ▸ loadVal_array64 hj (sep_pull_l4 ▸ hm), hk⟩

private theorem wp_pm_ld_cur {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = st0.pCurAssign + j) (hj : j.toNat < curBs.length)
    (hk : wp Γ Q X (k (curBs[j.toNat]'hj)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold PropMem at hm
  have haddr : st0.pCurAssign + j = st0.pCurAssign + BitVec.ofNat 64 (1 * j.toNat) := by
    rw [Nat.one_mul, BitVec.ofNat_toNat]; rfl
  exact ⟨curBs[j.toNat]'hj,
    (ha.trans haddr) ▸ loadVal_array (t := i8) (by decide) hj (sep_pull_l1 ▸ hm), hk⟩

private theorem wp_pm_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = st0.pRCand + i * 8#64) (hi : i.toNat < rW.length)
    (hk : ∀ m', PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW
      (rW.set i.toNat v.val) R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PropMem at hm
  let haddr := ha.trans (bv64_addr_idx8 st0.pRCand i)
  let hs := store_f64_array64 v.val hi (sep_pull_l2 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold PropMem; exact sep_pull_l2.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_pm_st_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = st0.pThetaCand + i * 8#64) (hi : i.toNat < tW.length)
    (hk : ∀ m', PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW
      (tW.set i.toNat v.val) rW R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PropMem at hm
  let haddr := ha.trans (bv64_addr_idx8 st0.pThetaCand i)
  let hs := store_f64_array64 v.val hi (sep_pull_l3 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold PropMem; exact sep_pull_l3.symm ▸ (haddr ▸ hs.2))⟩

-- `PropColMem` load/store helpers
private theorem wp_pcm_ld_colX {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pX + jBV * ps.n * 8#64 + i * 8#64)
    (hi : i.toNat < ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length)
    (hk : wp Γ Q X (k (((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat)[i.toNat]'hi)) m) :
    wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm; simp only [sep_assoc] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 _ i)) ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_pcm_ld_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = st0.pRCand + i * 8#64) (hi : i.toNat < rU.length)
    (hk : wp Γ Q X (k (rU[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨rU[i.toNat]'hi,
    (ha.trans (bv64_addr_idx8 st0.pRCand i)) ▸ loadVal_array64 hi (sep_pull_l13 ▸ hm), hk⟩

private theorem wp_pcm_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = st0.pBetaCand + jBV * 8#64) (hj : jBV.toNat < bU.length)
    (hk : ∀ m', PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV
      (bU.set jBV.toNat v.val) tW rU R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PropColMem at hm
  let haddr := ha.trans (bv64_addr_idx8 st0.pBetaCand jBV)
  let hs := store_f64_array64 v.val hj (sep_pull_l12 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold PropColMem; exact sep_pull_l12.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_pcm_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo,
      ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold PropColMem at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (sep_pull_l11 ▸ hm), hk⟩

private theorem wp_pcm_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 24)
    (hv : ([st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi, st0.cert.tmp_lo,
      st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode, st0.pPoolPHi,
      st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
      st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
      st0.nodesExplored] : List (BitVec 64))[i]'(list_lt 24 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold PropColMem at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 24 rfl hi) (sep_pull_l10 ▸ hm), hk⟩

private theorem wp_pcm_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pLamPos + jBV * 8#64) (hj : jBV.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨pb.lpWs[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos jBV)) ▸ loadVal_array64 hj (sep_pull_l8 ▸ hm), hk⟩

private theorem wp_pcm_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pLamNeg + jBV * 8#64) (hj : jBV.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨pb.lnWs[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg jBV)) ▸ loadVal_array64 hj (sep_pull_l7 ▸ hm), hk⟩

private theorem wp_pcm_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pRho + jBV * 8#64) (hj : jBV.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨pb.rhoWs[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pRho jBV)) ▸ loadVal_array64 hj (sep_pull_l6 ▸ hm), hk⟩

private theorem wp_pcm_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pLo + jBV * 8#64) (hj : jBV.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨pb.loWs[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLo jBV)) ▸ loadVal_array64 hj (sep_pull_l5 ▸ hm), hk⟩

private theorem wp_pcm_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = ps.pHi + jBV * 8#64) (hj : jBV.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨pb.hiWs[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pHi jBV)) ▸ loadVal_array64 hj (sep_pull_l4 ▸ hm), hk⟩

/-! ## 2. Exact-Card Leaf Nudge WP (`propC_nudge_coord_wp`, `propC_nudge_wp`) -/

private theorem propC_nudge_dot_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {hlo : ∀ q, P.lo q = some (loVal q)}
    {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {a : Fin P.p → NodeState}
    {β_ccd : RVec P.p} {rC : List (BitVec 64)} {i : Nat} (hiLt : i < P.n) (jFin : Fin P.p)
    (hpMax : P.p ≤ l0CardMaxP)
    (hβBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β_ccd)
    (hrF : ∀ k : Fin P.n, f64IsFinite (rC.getD k.val 0#64) = true)
    (hrRef : ∀ k : Fin P.n, (f64ValRat (rC.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β_ccd k).abs ≤
      l0LeafDeltaR0 Rg)
    {x2 xr xW rW rX2p rX2 rXrp rXr : BitVec 64}
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hxrF : f64IsFinite xr = true)
    (h0Z : i = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0)
    (hx2E : (f64ValRat x2 - rangeSum 0 i (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) i - 1) * rangeSum 0 i (fun k => (P.X k jFin * P.X k jFin).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxrE : (f64ValRat xr -
        rangeSum 0 i (fun k => P.X k jFin * f64ValRat (rC.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) i - 1) *
        rangeSum 0 i (fun k => (P.X k jFin * f64ValRat (rC.getD k.val 0#64)).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = P.X ⟨i, hiLt⟩ jFin)
    (hrEq : rW = rC.getD i 0#64)
    (hrX2p : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d xW)) rX2p)
    (hrX2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d rX2p)) rX2)
    (hrXrp : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d rW)) rXrp)
    (hrXr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d rXrp)) rXr) :
    f64IsFinite rX2 = true ∧ 0 ≤ f64ValRat rX2 ∧ f64IsFinite rXr = true ∧
    (f64ValRat rX2 - rangeSum 0 (i + 1) (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) * rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 ∧
    (f64ValRat rXr -
        rangeSum 0 (i + 1) (fun k => P.X k jFin * f64ValRat (rC.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) *
        rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rC.getD k.val 0#64)).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 := by
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a; let R_a := leafRegimeOf Pl0 Rg a
  have hBds := l0_card_base_pow2_bounds Rg hpMax
  have hX2Le : rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) ≤
      (P.n : Rat) * ratSq Rg.M_X := by
    rw [show (P.n : Rat) * ratSq Rg.M_X = (P.n : Rat) * (Rg.M_X * Rg.M_X) from rfl,
      ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_; split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (Rg.hX k jFin)
    · exact Rat.mul_nonneg Rg.hMX Rg.hMX
  have hrHat : ∀ k : Fin P.n, (f64ValRat (rC.getD k.val 0#64)).abs ≤ l0LeafMrHat Rg := fun k => by
    have ht := rat_abs_add_le (f64ValRat (rC.getD k.val 0#64) - B_a.res β_ccd k) (B_a.res β_ccd k)
    rw [Rat.sub_add_cancel] at ht
    have hδLe : l0LeafDeltaR0 Rg ≤ l0LeafDeltaRMax Rg := by
      unfold l0LeafDeltaR0 l0LeafDeltaRMax
      have ha := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
        (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      have h4 : 4 * (P.p : Rat) * u64 * Rg.M_r ≤ 24 * (P.p : Rat) * u64 * Rg.M_r := by
        have hm := Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 24) ha
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 4, ← Rat.mul_assoc 24, ← Rat.mul_assoc 24] at hm
      have h4e : 4 * (P.p : Rat) * eta64 ≤ 12 * (P.p : Rat) * eta64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 12) hb
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 12] at hm
      exact r_add_le h4 h4e
    have h2 : (B_a.res β_ccd k).abs ≤ Rg.M_r := (regime_res_abs_le_Mr R_a hβBox k).2
    have h3 := Rat.le_trans (hrRef k) hδLe
    unfold l0LeafMrHat
    rw [Rat.add_comm Rg.M_r]
    exact Rat.le_trans ht (r_add_le h3 h2)
  have hXrLe : rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rC.getD k.val 0#64)).abs) ≤
      (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg := by
    rw [Rat.mul_assoc (P.n : Rat), ← finSum_const (n := P.n)]
    unfold rangeSum; refine finSum_le fun k => ?_; split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (hrHat k)
    · exact Rat.mul_nonneg Rg.hMX (l0LeafMrHat_nonneg Rg)
  have hXr636 : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg ≤ pow2Z 636 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX
      (maxDim_le_pow2Z20 Rg.hDims.2.1) Rg.hNoOverflow.1 (c := 220) (by decide)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX)
      (l0LeafMrHat_nonneg Rg) h1 hBds.2.2.2.1 (c := 636) (by decide)
  have hS1 := rn_dot_step (x := fun k => P.X k jFin) (y := fun k => P.X k jFin) hiLt P.hn.2
    (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
    (Rat.le_trans hBds.2.2.2.2.1 (pow2Z_le_of_le (by decide))) hX2Le hx2F
    (fun h => (h0Z h).1) hx2E hxF hxV hxF hxV hrX2p hrX2
  have hS2 := rn_dot_step (x := fun k => P.X k jFin)
    (y := fun k => f64ValRat (rC.getD k.val 0#64)) hiLt P.hn.2
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) (l0LeafMrHat_nonneg Rg))
    (Rat.le_trans hXr636 (pow2Z_le_of_le (by decide))) hXrLe hxrF (fun h => (h0Z h).2) hxrE
    hxF hxV (by rw [hrEq]; exact hrF ⟨i, hiLt⟩) (by rw [hrEq]) hrXrp hrXr
  exact ⟨hS1.2.1, hS1.2.2.2 hx2NN (ratSq_nonneg _), hS2.2.1, hS1.2.2.1, hS2.2.2.1⟩

private theorem propC_nudge_store_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr minEBV jBV iBV e1 : BitVec 64} {Jnext : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws bC tC rC : List (BitVec 64)}
    {curBs : List (BitVec 8)} {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mN : Mem 64}
    (hminEEq : minEBV = 0x07B0000000000000#64)
    (hjLo : jBV.toNat < pb.loWs.length) (hjHi : jBV.toNat < pb.hiWs.length)
    (hjBC : jBV.toNat < bC.length)
    (hloF : f64IsFinite (pb.loWs[jBV.toNat]'hjLo) = true)
    (hhiF : f64IsFinite (pb.hiWs[jBV.toNat]'hjHi) = true)
    (hhiNonNeg : 0 ≤ f64ValRat (pb.hiWs[jBV.toNat]'hjHi))
    (hloNonPos : f64ValRat (pb.loWs[jBV.toNat]'hjLo) ≤ 0)
    (hnotZ : ¬(f64ValRat (pb.loWs[jBV.toNat]'hjLo) = 0 ∧
      f64ValRat (pb.hiWs[jBV.toNat]'hjHi) = 0))
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bC tC rC R mN)
    (hDone : ∀ mU : Mem 64,
      let e2 := if !f64IsFinite e1 || fcmpLeaf .lt .d e1 0x07B0000000000000#64
        then 0x07B0000000000000#64 else e1
      let bNew :=
        if fcmpLeaf .gt .d (pb.hiWs[jBV.toNat]'hjHi) 0#64 then
          if fcmpLeaf .gt .d e2 (pb.hiWs[jBV.toNat]'hjHi) then pb.hiWs[jBV.toNat]'hjHi else e2
        else
          let ne := e2 ^^^ 0x8000000000000000#64
          if fcmpLeaf .lt .d ne (pb.loWs[jBV.toNat]'hjLo) then pb.loWs[jBV.toNat]'hjLo else ne
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV
        (bC.set jBV.toNat bNew) tC rC R mU → Jnext (iBV, ()) mU) :
    wp Γ Q X (propCNudgeStoreSub probPtr stPtr minEBV jBV (Jnext, ()) iBV e1) mN := by
  subst hminEEq; dsimp only [propCNudgeStoreSub]
  refine wp_join_same (ts := [f64])
    (fun (e2, ()) => e2 =
      if !f64IsFinite e1 || fcmpLeaf .lt .d e1 0x07B0000000000000#64
      then 0x07B0000000000000#64 else e1)
    ?_ (fun Je2 hJe2 => ?_)
  · rintro _ ⟨e2, ⟨⟩⟩ he2Eq
    let bNew :=
      if fcmpLeaf .gt .d (pb.hiWs[jBV.toNat]'hjHi) 0#64 then
        if fcmpLeaf .gt .d e2 (pb.hiWs[jBV.toNat]'hjHi) then pb.hiWs[jBV.toNat]'hjHi else e2
      else
        let ne := e2 ^^^ 0x8000000000000000#64
        if fcmpLeaf .lt .d ne (pb.loWs[jBV.toNat]'hjLo) then pb.loWs[jBV.toNat]'hjLo else ne
    refine wp_join_group (ts := [f64])
      (P := fun _ mU => PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV
        (bC.set jBV.toNat bNew) tC rC R mU) ?_ ?_
    · rintro _ _ mU hmU
      fsteps_straight; exact hDone mU (he2Eq ▸ hmU)
    · intro Jst hJst
      fsteps_straight
      refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_hi hmCol rfl hjHi ?_
      fsteps_straight
      refine wp_jnz_split (fun hhiGt => ?_) (fun hhiNg => ?_)
      · dsimp only [Arg.val] at hhiGt
        change fcmpLeaf .gt .d (pb.hiWs[jBV.toNat]'hjHi) 0#64 = true at hhiGt
        fsteps_straight
        refine wp_join_same (ts := [f64]) (fun (eV, ()) => eV = bNew)
          (fun _ (eV, ()) heV => by
            subst heV
            fsteps_straight
            refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pcm_st_beta hmCol rfl hjBC fun mU hmU => ?_
            fsteps_straight; exact hJst (bNew, ()) mU hmU)
          (fun Je3 hJe3 => by
            fsteps_straight
            refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pcm_ld_hi hmCol rfl hjHi ?_
            fsteps_straight
            refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
            · dsimp only [Arg.val] at hgt
              fsteps_straight
              refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pcm_ld_hi hmCol rfl hjHi ?_
              fsteps_straight
              exact hJe3 _ (by dsimp only [bNew]; simp only [hhiGt, hgt, ↓reduceIte])
            · dsimp only [Arg.val] at hng
              fsteps_straight
              exact hJe3 _ (by
                dsimp only [bNew]; simp only [hhiGt, hng, Bool.false_eq_true, ↓reduceIte]))
      · dsimp only [Arg.val] at hhiNg
        change fcmpLeaf .gt .d (pb.hiWs[jBV.toNat]'hjHi) 0#64 = false at hhiNg
        have hloLt0 : fcmpLeaf .lt .d (pb.loWs[jBV.toNat]'hjLo) 0#64 = true := by
          have hhi0 : f64ValRat (pb.hiWs[jBV.toNat]'hjHi) = 0 := by
            have hle0 : f64ValRat (pb.hiWs[jBV.toNat]'hjHi) ≤ 0 :=
              Classical.byContradiction fun hc =>
                Bool.noConfusion (((fcmpLeaf_eq_rat_gt hhiF f64IsFinite_zero).mpr
                  (by rw [f64ValRat_zero]; exact Rat.not_le.mp hc)).symm.trans hhiNg)
            exact Rat.le_antisymm hle0 hhiNonNeg
          have hloLtR : f64ValRat (pb.loWs[jBV.toNat]'hjLo) < 0 :=
            Classical.byContradiction fun hc =>
              hnotZ ⟨Rat.le_antisymm hloNonPos (Rat.not_lt.mp hc), hhi0⟩
          exact (fcmpLeaf_eq_rat_lt hloF f64IsFinite_zero).mpr
            (by rw [f64ValRat_zero]; exact hloLtR)
        fsteps_straight
        refine wp_join_group (ts := [])
          (P := fun () mU =>
            PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV
              (bC.set jBV.toNat bNew) tC rC R mU) ?_ ?_
        · rintro _ ⟨⟩ mU hmU; fsteps_straight; exact hJst (e2, ()) mU hmU
        · intro Jlo hJlo
          fsteps_straight
          refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pcm_ld_lo hmCol rfl hjLo ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun hF => by
              dsimp only [Arg.val] at hF
              exact Bool.noConfusion (hloLt0.symm.trans hF))
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun (eV, ()) => eV = bNew)
            (fun _ (eV, ()) heV => by
              subst heV
              fsteps_straight
              refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pcm_st_beta hmCol rfl hjBC fun mU hmU => ?_
              fsteps_straight; exact hJlo () mU hmU)
            (fun Je4 hJe4 => by
              fsteps_straight
              refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pcm_ld_lo hmCol rfl hjLo ?_
              fsteps_straight
              refine wp_jnz_split (fun hlt => ?_) (fun hnl => ?_)
              · dsimp only [Arg.val] at hlt
                fsteps_straight
                refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_pcm_ld_lo hmCol rfl hjLo ?_
                fsteps_straight
                exact hJe4 _ (by
                  dsimp only [bNew]
                  simp only [hhiNg, hlt, Bool.false_eq_true, ↓reduceIte])
              · dsimp only [Arg.val] at hnl
                fsteps_straight
                exact hJe4 _ (by
                  dsimp only [bNew]
                  simp only [hhiNg, hnl, Bool.false_eq_true, ↓reduceIte]))
  · clear hmCol
    fsteps_straight
    refine wp_jnz_split (fun hfin => ?_) (fun hnf => ?_)
    · dsimp only [Arg.val] at hfin
      have hf := f64IsFinite_of_expMask_bne hfin
      fsteps_straight
      refine wp_jnz_split (fun hlt => ?_) (fun hnl => ?_)
      · dsimp only [Arg.val] at hlt
        fsteps_straight
        exact hJe2 _ (by simp only [hlt, Bool.or_true, ↓reduceIte])
      · dsimp only [Arg.val] at hnl
        fsteps_straight
        exact hJe2 _ (by simp only [hf, hnl, Bool.not_true, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte])
    · dsimp only [Arg.val] at hnf
      have hnf' := f64IsFinite_false_of_expMask_bne_false hnf
      fsteps_straight
      exact hJe2 _ (by simp only [hnf', Bool.not_false, Bool.true_or, ↓reduceIte])

private theorem propC_nudge_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV jBV xjPtr tolBV minEBV denomPBV : BitVec 64}
    {Jnext : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bC tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mN : Mem 64}
    {β_ccd : RVec P.p}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hminEEq : minEBV = 0x07B0000000000000#64)
    (hdenPF : f64IsFinite denomPBV = true)
    (hdenPV : f64ValRat denomPBV = 4 * ((P.p + 1 : Nat) : Rat))
    (htolF : f64IsFinite tolBV = true) (htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hjLt : jBV.toNat < P.p)
    (hf1 : decodeAssign P.p curBs ⟨jBV.toNat, hjLt⟩ = .fixed1)
    (hnotZ : ¬(loVal ⟨jBV.toNat, hjLt⟩ = 0 ∧ hiVal ⟨jBV.toNat, hjLt⟩ = 0))
    (hβBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas β_ccd)
    (hrF : ∀ k : Fin P.n, f64IsFinite (rC.getD k.val 0#64) = true)
    (hrRef : ∀ k : Fin P.n, (f64ValRat (rC.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res β_ccd k).abs ≤ l0LeafDeltaR0 Rg)
    (hbCL : bC.length = P.p) (_htCL : tC.length = P.n) (hrCL : rC.length = P.n)
    (hmN : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
    (hNext : ∀ (iOut bNew : BitVec 64) (mU : Mem 64),
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite bNew = true → f64ValRat bNew ≠ 0 →
      B_a.lo jF ≤ f64ValRat bNew → f64ValRat bNew ≤ B_a.hi jF →
      (f64ValRat bNew).abs ≤ 1 → (P.p : Rat) * (f64ValRat bNew).abs ≤ 1 →
      ((B_a.corr β_ccd jF).abs + max (B_a.lamPos jF) (B_a.lamNeg jF) + B_a.colSq jF + B_a.rho jF) *
          (f64ValRat bNew).abs ≤
        ((3 / 2) * f64ValRat tolBV + 4 * l0CardNudgeErr Rg) / (4 * ((P.p + 1 : Nat) : Rat)) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs (bC.set jBV.toNat bNew) tC rC R mU →
      Jnext (iOut, ()) mU) :
    wp Γ Q X (propCNudgeCoordSub probPtr stPtr tolBV nBV minEBV denomPBV jBV (Jnext, ()) xjPtr)
      mN := by
  subst hnBV hxjEq hminEEq; let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a; let R_a := leafRegimeOf Pl0 Rg a
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  have hmCol := (propMem_iff_colMem bC tC rC mN hVal hl0 hjLt).mp hmN; clear hmN
  dsimp only [propCNudgeCoordSub]
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, x2, xr, ()) => i.toNat ≤ P.n ∧ f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧
      f64IsFinite xr = true ∧ (i.toNat = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0) ∧
      (f64ValRat x2 - rangeSum 0 i.toNat (fun k => P.X k jF * P.X k jF)).abs ≤
        (ratPow (1 + u64) i.toNat - 1) * rangeSum 0 i.toNat (fun k => (P.X k jF * P.X k jF).abs) +
          (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64 ∧
      (f64ValRat xr -
          rangeSum 0 i.toNat (fun k => P.X k jF * f64ValRat (rC.getD k.val 0#64))).abs ≤
        (ratPow (1 + u64) i.toNat - 1) *
          rangeSum 0 i.toNat (fun k => (P.X k jF * f64ValRat (rC.getD k.val 0#64)).abs) +
          (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64)
    (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => ?_) (fun Ji (i, x2, xr, ()) hinvI ihI => ?_)
  · fsteps_straight
    have hz0 : f64ValRat 0#64 = 0 := f64ValRat_zero
    refine hJi (0#64, 0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero,
      by rw [hz0]; exact Rat.le_refl, f64IsFinite_zero, fun _ => ⟨hz0, hz0⟩, ?_, ?_⟩
    · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, rangeSum_zero_eq,
        hz0, ratPow_zero, r_sub_self, show (0 : Rat).abs = 0 by decide,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul,
        Rat.add_zero]
      exact Rat.le_refl
    · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, rangeSum_zero_eq,
        hz0, ratPow_zero, r_sub_self, show (0 : Rat).abs = 0 by decide,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul,
        Rat.add_zero]
      exact Rat.le_refl
  · rcases hinvI with ⟨hiLe, hx2F, hx2NN, hxrF, h0Z, hx2E, hxrE⟩
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
    · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
      have hi1 := bv64_add1_lt_dim hiLt hPnMax
      fsteps_straight
      refine wp_pcm_ld_colX i hmCol rfl (hcolLen.symm ▸ hiLt) ?_
      fsteps_straight
      rename_i rX2p hrX2p hrX2; revert r hrX2; intro rX2 hrX2
      refine wp_pcm_ld_st 13 st0.pRCand hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_r i hmCol rfl (hrCL.symm ▸ hiLt) ?_
      fsteps_straight
      rename_i rXrp hrXrp hrXr; revert r hrXr; intro rXr hrXr
      have hStep := propC_nudge_dot_step (hl0 := hl0) (hlo := hlo) (hhi := hhi)
        (hcurv := hcurv) (Rg := Rg) (a := a)
        (xW := ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take
          ps.n.toNat)[i.toNat]'(hcolLen.symm ▸ hiLt))
        (rW := rC[i.toNat]'(hrCL.symm ▸ hiLt)) hiLt jF hPpMax hβBox hrF hrRef
        hx2F hx2NN hxrF h0Z hx2E hxrE
        (by
          rw [getElem_eq_getD _ 0#64 (hcolLen.symm ▸ hiLt) rfl, hPn, col_take_getD hiLt]
          exact (hxVal ⟨i.toNat, hiLt⟩ jF).1)
        (by
          rw [getElem_eq_getD _ 0#64 (hcolLen.symm ▸ hiLt) rfl, hPn, col_take_getD hiLt]
          exact (hxVal ⟨i.toNat, hiLt⟩ jF).2)
        (getElem_eq_getD rC 0#64 (hrCL.symm ▸ hiLt) rfl)
        hrX2p hrX2 hrXrp hrXr
      refine ihI (i + 1#64, rX2, rXr, ())
        (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt) ?_
      dsimp only; rw [hi1]
      exact ⟨hiLt, hStep.1, hStep.2.1, hStep.2.2.1,
        fun h => absurd h (Nat.succ_ne_zero _), hStep.2.2.2.1, hStep.2.2.2.2⟩
    · have hiEq : i.toNat = P.n := bv64_eq_of_le_not_ult hPn hiLe hiGeB
      rw [hiEq] at hx2E hxrE
      have hx2Fin := rn_dot_finish (x := fun k => P.X k jF) (y := fun k => P.X k jF) P.hn.2 hx2E
      have hxrFin := rn_dot_finish (x := fun k => P.X k jF)
        (y := fun k => f64ValRat (rC.getD k.val 0#64)) P.hn.2 hxrE
      have hlpE := getElem_eq_getD pb.lpWs 0#64 (hLpL.symm ▸ hjLt) rfl
      have hlnE := getElem_eq_getD pb.lnWs 0#64 (hLnL.symm ▸ hjLt) rfl
      have hrhoE := getElem_eq_getD pb.rhoWs 0#64 (hRhoL.symm ▸ hjLt) rfl
      have hloE := getElem_eq_getD pb.loWs 0#64 (hLoL.symm ▸ hjLt) rfl
      have hhiE := getElem_eq_getD pb.hiWs 0#64 (hHiL.symm ▸ hjLt) rfl
      have ⟨hloF0, hloV0⟩ := decodeLo_some_eq (hlo jF ▸ hCoord.2.2.2.2.2.2.1)
      have ⟨hhiF0, hhiV0⟩ := decodeHi_some_eq (hhi jF ▸ hCoord.2.2.2.2.2.2.2)
      have hne0 : a jF ≠ .fixed0 := by dsimp only [a]; rw [hf1]; decide
      have hloV : f64ValRat (pb.loWs[jBV.toNat]'(hLoL.symm ▸ hjLt)) = B_a.lo jF := by
        dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0]; exact hloE ▸ hloV0
      have hhiV : f64ValRat (pb.hiWs[jBV.toNat]'(hHiL.symm ▸ hjLt)) = B_a.hi jF := by
        dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0]; exact hhiE ▸ hhiV0
      have h0in : B_a.lo jF ≤ 0 ∧ 0 ≤ B_a.hi jF := by
        dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0, ite_eq_right hne0]
        exact Pl0.hzero jF
      have hnotZa : ¬(B_a.lo jF = 0 ∧ B_a.hi jF = 0) := by
        dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0, ite_eq_right hne0]; exact hnotZ
      have htolPos : 0 < f64ValRat tolBV := tol_pos_of_nudgeMinTol Rg htolMin
      fsteps_straight
      refine wp_pcm_ld_prob 5 ps.pLamPos hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_lp hmCol rfl (hLpL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_pcm_ld_prob 6 ps.pLamNeg hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_ln hmCol rfl (hLnL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (lamM, ()) => lamM =
          if fcmpLeaf .gt .d (pb.lpWs[jBV.toNat]'(hLpL.symm ▸ hjLt))
            (pb.lnWs[jBV.toNat]'(hLnL.symm ▸ hjLt)) then pb.lpWs[jBV.toNat]'(hLpL.symm ▸ hjLt)
          else pb.lnWs[jBV.toNat]'(hLnL.symm ▸ hjLt))
        ?_ (fun Jlm hJlm => by
          clear hmCol
          fsteps_straight
          refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
          · dsimp only [Arg.val] at hgt; fsteps_straight
            exact hJlm _ (by simp only [hgt, ↓reduceIte])
          · dsimp only [Arg.val] at hng; fsteps_straight
            exact hJlm _ (by simp only [hng, Bool.false_eq_true, ↓reduceIte]))
      rintro _ ⟨lamM, ⟨⟩⟩ hlamEq
      fsteps_straight
      rename_i s1W hs1Rel s2W hs2Rel hs3Rel; revert r hs3Rel; intro s3W hs3Rel
      refine wp_pcm_ld_prob 7 ps.pRho hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_rho hmCol rfl (hRhoL.symm ▸ hjLt) ?_
      fsteps_straight
      rename_i hljRel; revert r hljRel; intro ljW hljRel
      have hljStep := fun (denW scaledW : BitVec 64) hdenRel hscRel =>
        l0_card_nudge_coord_step R_a hPpMax jF hβBox h0in hnotZa hrRef
          hx2F hx2NN hx2Fin hxrF hxrFin (hlpE ▸ hCoord.1) (hlpE ▸ hCoord.2.1)
          (hlnE ▸ hCoord.2.2.1) (hlnE ▸ hCoord.2.2.2.1) (hrhoE ▸ hCoord.2.2.2.2.1)
          (hrhoE ▸ hCoord.2.2.2.2.2.1) (hloE ▸ hloF0) hloV (hhiE ▸ hhiF0) hhiV
          htolF htolMin hdenPF hdenPV
          (s1W := s1W) (s2W := s2W) (s3W := s3W) (ljW := ljW)
          (denW := denW) (scaledW := scaledW)
          ⟨hs1Rel, hlamEq ▸ hs2Rel, hs3Rel, hljRel, hdenRel, hscRel⟩
      have hljFinPos : f64IsFinite ljW = true ∧ 0 < f64ValRat ljW := by
        obtain ⟨d0, hd0⟩ := floatResultRel_exists_d (UnpackedFloat.mul .binary64
          (unpackFloat .d denomPBV) (unpackFloat .d ljW))
        obtain ⟨s0, hs0⟩ := floatResultRel_exists_d (UnpackedFloat.div .binary64
          (unpackFloat .d tolBV) (unpackFloat .d d0))
        have h := hljStep d0 s0 hd0 hs0; exact ⟨h.1, h.2.1⟩
      have hljNotBad := (f64IsFinite_iff_expMask ljW).mp hljFinPos.1
      have htolNotBad := (f64IsFinite_iff_expMask tolBV).mp htolF
      have htolGt0 : fcmpLeaf .gt .d tolBV 0#64 = true :=
        (fcmpLeaf_eq_rat_gt htolF f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact htolPos)
      have hljGt0 : fcmpLeaf .gt .d ljW 0#64 = true :=
        (fcmpLeaf_eq_rat_gt hljFinPos.1 f64IsFinite_zero).mpr
          (by rw [f64ValRat_zero]; exact hljFinPos.2)
      refine wp_join_same (ts := [f64])
        (fun (e1, ()) => ∃ denW scaledW : BitVec 64,
          floatResultRel .d (UnpackedFloat.mul .binary64
            (unpackFloat .d denomPBV) (unpackFloat .d ljW)) denW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d tolBV) (unpackFloat .d denW)) scaledW ∧
          e1 = if f64IsFinite scaledW &&
            fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
          then scaledW else 0x3D719799812DEA11#64)
        ?_ (fun Je1 hJe1 => ?_)
      · rintro _ ⟨e1, ⟨⟩⟩ ⟨denW, scaledW, hdenRel, hscRel, he1Eq⟩
        have hAll := hljStep denW scaledW hdenRel hscRel
        have hbNewRes := he1Eq ▸ hAll.2.2.2.2.2
        exact propC_nudge_store_wp rfl (hLoL.symm ▸ hjLt) (hHiL.symm ▸ hjLt) (hbCL.symm ▸ hjLt)
          (hloE ▸ hloF0) (hhiE ▸ hhiF0) (hhiV ▸ h0in.2) (hloV ▸ h0in.1) (hloV ▸ hhiV ▸ hnotZa)
          hmCol fun mU hmU => hNext i _ mU hbNewRes.1 hbNewRes.2.1 hbNewRes.2.2.1
            hbNewRes.2.2.2.1 hbNewRes.2.2.2.2.1 hbNewRes.2.2.2.2.2.1
            hbNewRes.2.2.2.2.2.2 ((propMem_iff_colMem _ tC rC mU hVal hl0 hjLt).mpr hmU)
      · clear hmCol
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun h => absurd (bne_eq_false_iff_eq.mp h) htolNotBad)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun h => Bool.noConfusion (htolGt0.symm.trans h))
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun h => absurd (bne_eq_false_iff_eq.mp h) hljNotBad)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun h => Bool.noConfusion (hljGt0.symm.trans h))
        fsteps_straight
        rename_i hdenRel; revert r hdenRel; intro denW hdenRel
        obtain ⟨s0, hs0⟩ := floatResultRel_exists_d (UnpackedFloat.div .binary64
          (unpackFloat .d tolBV) (unpackFloat .d denW))
        have hdenP := hljStep denW s0 hdenRel hs0
        have hdenNotBad := (f64IsFinite_iff_expMask denW).mp hdenP.2.2.1
        have hdenGt0 : fcmpLeaf .gt .d denW 0#64 = true :=
          (fcmpLeaf_eq_rat_gt hdenP.2.2.1 f64IsFinite_zero).mpr
            (by rw [f64ValRat_zero]; exact hdenP.2.2.2.1)
        refine wp_join_same (ts := [f64])
          (fun (eD, ()) => ∃ scaledW : BitVec 64,
            floatResultRel .d (UnpackedFloat.div .binary64
              (unpackFloat .d tolBV) (unpackFloat .d denW)) scaledW ∧
            eD = if f64IsFinite scaledW &&
              fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
            then scaledW else 0x3D719799812DEA11#64)
          (fun _ (eD, ()) ⟨scaledW, hscRel, heDEq⟩ =>
            hJe1 (eD, ()) ⟨denW, scaledW, hdenRel, hscRel, heDEq⟩)
          (fun Jd hJd => by
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun h => absurd (bne_eq_false_iff_eq.mp h) hdenNotBad)
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun h => Bool.noConfusion (hdenGt0.symm.trans h))
            fsteps_straight
            rename_i hscRel; revert r hscRel; intro scaledW hscRel
            have hscF := (hljStep denW scaledW hdenRel hscRel).2.2.2.2.1
            have hscNotBad := (f64IsFinite_iff_expMask scaledW).mp hscF
            refine wp_join_same (ts := [f64])
              (fun (eS, ()) => eS =
                if f64IsFinite scaledW &&
                  fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
                then scaledW else 0x3D719799812DEA11#64)
              (fun _ (eS, ()) heS => hJd (eS, ()) ⟨scaledW, hscRel, heS⟩)
              (fun Js hJs => by
                fsteps_straight
                refine wp_jnz_split (fun _ => ?_)
                  (fun h => absurd (bne_eq_false_iff_eq.mp h) hscNotBad)
                fsteps_straight
                refine wp_jnz_split (fun hlt => ?_) (fun hnl => ?_)
                · dsimp only [Arg.val] at hlt
                  change fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64 = true at hlt
                  fsteps_straight
                  exact hJs _ (by simp only [hscF, hlt, Bool.true_and, ↓reduceIte])
                · dsimp only [Arg.val] at hnl
                  change fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64 = false at hnl
                  fsteps_straight
                  exact hJs _ (by
                    simp only [hscF, hnl, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; rfl)))

private theorem propC_nudge_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV iInit tolBV : BitVec 64}
    {Jexit : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bW tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mL : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (htolF : f64IsFinite tolBV = true) (htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hassLen : P.p ≤ curBs.length)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htCL : tC.length = P.n) (hrCL : rC.length = P.n)
    (hbFin0 : ∀ j : Fin P.p, f64IsFinite (bW.getD j.val 0#64) = true)
    (hbBox0 : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun j => f64ValRat (bW.getD j.val 0#64)))
    (hrF : ∀ k : Fin P.n, f64IsFinite (rC.getD k.val 0#64) = true)
    (hrRef : ∀ k : Fin P.n, (f64ValRat (rC.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun j => f64ValRat (bW.getD j.val 0#64)) k).abs ≤
      l0LeafDeltaR0 Rg)
    (hmL : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (hExit : ∀ (jOut iOut : BitVec 64) (bE : List (BitVec 64)) (mE : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β_ccd : RVec P.p := fun j => f64ValRat (bW.getD j.val 0#64)
      let β' : RVec P.p := fun j => f64ValRat (bE.getD j.val 0#64)
      bE.length = P.p →
      (∀ j : Fin P.p, f64IsFinite (bE.getD j.val 0#64) = true) →
      B_a.BoxFeas β' →
      (∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      B_a.obj β' - B_a.obj β_ccd ≤ (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE →
      Jexit (jOut, iOut, ()) mE) :
    wp Γ Q X (propCNudgeSub probPtr stPtr tolBV nBV pBV iInit (Jexit, ())) mL := by
  subst hnBV hpBV; let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a; let R_a := leafRegimeOf Pl0 Rg a
  let β_ccd : RVec P.p := fun j => f64ValRat (bW.getD j.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1; have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have htolNN : 0 ≤ f64ValRat tolBV := Rat.le_of_lt (tol_pos_of_nudgeMinTol Rg htolMin)
  dsimp only [propCNudgeSub]
  fsteps_straight
  rename_i hdenRel; revert r hdenRel; intro denomPBV hdenRel
  have hp1Lt : (ps.p + 1).toNat = P.p + 1 := by
    rw [bv64_add1_toNat ps.p (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hPp.symm ▸ hPpMax) 1)
      (by decide)), hPp]
  have ⟨hp1F, hp1V⟩ := uitofp64_exact_lt_2_53 (P.p + 1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hPpMax 1) (by decide))
  have hdenEx := denom_p_exact hPpMax (hp1Lt ▸ hp1F) (by rw [hp1Lt]; exact hp1V) hdenRel
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j, _iCur, ()) mN =>
      j.toNat ≤ P.p ∧ ∃ bC : List (BitVec 64), bC.length = P.p ∧
        (∀ q : Fin P.p, f64IsFinite (bC.getD q.val 0#64) = true) ∧
        B_a.BoxFeas (fun q => f64ValRat (bC.getD q.val 0#64)) ∧
        (∀ q : Fin P.p, j.toNat ≤ q.val → bC.getD q.val 0#64 = bW.getD q.val 0#64) ∧
        (∀ q : Fin P.p, q.val < j.toNat → a q = .fixed1 → f64ValRat (bC.getD q.val 0#64) ≠ 0) ∧
        (∀ q : Fin P.p, f64ValRat (bC.getD q.val 0#64) = β_ccd q ∨ β_ccd q = 0) ∧
        (∀ q : Fin P.p, f64ValRat (bC.getD q.val 0#64) ≠ β_ccd q →
          (f64ValRat (bC.getD q.val 0#64)).abs ≤ 1 ∧
          (P.p : Rat) * (f64ValRat (bC.getD q.val 0#64)).abs ≤ 1 ∧
          ((B_a.corr β_ccd q).abs + max (B_a.lamPos q) (B_a.lamNeg q) + B_a.colSq q +
            B_a.rho q) * (f64ValRat (bC.getD q.val 0#64)).abs ≤
            ((3 / 2) * f64ValRat tolBV + 4 * l0CardNudgeErr Rg) /
              (4 * ((P.p + 1 : Nat) : Rat))) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
    (fun (j, _iCur, ()) => P.p - j.toNat)
    (fun Jn hJn => by
      fsteps_straight
      exact hJn (0#64, iInit, ()) mL ⟨Nat.zero_le _, bW, hbL, hbFin0, hbBox0, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ => Or.inl rfl,
        fun _ h => absurd rfl h, hmL⟩)
    (fun Jn (j, iCur, ()) mN hinvN ihN => ?_)
  rcases hinvN with ⟨hjLe, bC, hbCL, hbCF, hbCBox, hbTail, hbNz, hbZE, hbBd, hmN⟩
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
    have hj1 := bv64_add1_lt_cardP hjLt hPpMax
    let jF : Fin P.p := ⟨j.toNat, hjLt⟩
    have hjCur : j.toNat < curBs.length := Nat.lt_of_lt_of_le hjLt hassLen
    fsteps_straight
    refine wp_group_1 fun J hJ => ?_
    have hStepN : ∀ (iOut : BitVec 64) (bU : List (BitVec 64)) (mU : Mem 64),
        bU.length = P.p → (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
        B_a.BoxFeas (fun q => f64ValRat (bU.getD q.val 0#64)) →
        (∀ q : Fin P.p, j.toNat + 1 ≤ q.val → bU.getD q.val 0#64 = bW.getD q.val 0#64) →
        (∀ q : Fin P.p, q.val < j.toNat + 1 → a q = .fixed1 →
          f64ValRat (bU.getD q.val 0#64) ≠ 0) →
        (∀ q : Fin P.p, f64ValRat (bU.getD q.val 0#64) = β_ccd q ∨ β_ccd q = 0) →
        (∀ q : Fin P.p, f64ValRat (bU.getD q.val 0#64) ≠ β_ccd q →
          (f64ValRat (bU.getD q.val 0#64)).abs ≤ 1 ∧
          (P.p : Rat) * (f64ValRat (bU.getD q.val 0#64)).abs ≤ 1 ∧
          ((B_a.corr β_ccd q).abs + max (B_a.lamPos q) (B_a.lamNeg q) + B_a.colSq q +
            B_a.rho q) * (f64ValRat (bU.getD q.val 0#64)).abs ≤
            ((3 / 2) * f64ValRat tolBV + 4 * l0CardNudgeErr Rg) /
              (4 * ((P.p + 1 : Nat) : Rat))) →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU →
        J (iOut, ()) mU := by
      intro iOut bU mU hL hF hBx hTl hNz hZE hBd' hmU
      refine hJ iOut mU ?_; clear hJ
      fsteps_straight
      refine ihN (j + 1#64, iOut, ()) mU
        (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt) ?_
      dsimp only; rw [hj1]; exact ⟨hjLt, bU, hL, hF, hBx, hTl, hNz, hZE, hBd', hmU⟩
    clear hJ
    fsteps_straight
    refine wp_pm_ld_st 17 st0.pCurAssign hmN rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_cur j hmN rfl hjCur ?_
    fsteps_straight
    refine wp_jnz_split (fun hf1Eq => ?_) (fun hf1Ne => ?_)
    · dsimp only [Arg.val] at hf1Eq
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmN rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta j hmN rfl (hbCL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_jnz_split (fun hbEq0 => ?_) (fun hbNe0 => ?_)
      · dsimp only [Arg.val] at hbEq0
        change fcmpLeaf .eq .d (bC[j.toNat]'(hbCL.symm ▸ hjLt)) 0#64 = true at hbEq0
        have hf1 : a jF = .fixed1 := by
          dsimp only [a, decodeAssign, jF]
          have h1 : curBs[j.toNat]'hjCur = 2#8 :=
            (bv8_zext32_eq_iff _ 2 (by decide)).mp (beq_iff_eq.mp hf1Eq)
          rw [← getElem_eq_getD curBs 0#8 hjCur rfl, h1]; rfl
        have hb0 : β_ccd jF = 0 := by
          dsimp only [β_ccd, jF]; rw [← hbTail jF (Nat.le_refl _),
            ← getElem_eq_getD bC 0#64 (hbCL.symm ▸ hjLt) rfl]
          have hbf : f64IsFinite (bC[j.toNat]'(hbCL.symm ▸ hjLt)) = true := by
            rw [getElem_eq_getD bC 0#64 (hbCL.symm ▸ hjLt) rfl]; exact hbCF jF
          exact (fcmpLeaf_eq_zero_iff' hbf).mp hbEq0
        have hNextN : ∀ (iOut bNew : BitVec 64) (mU : Mem 64),
            f64IsFinite bNew = true → f64ValRat bNew ≠ 0 →
            B_a.lo jF ≤ f64ValRat bNew → f64ValRat bNew ≤ B_a.hi jF →
            (f64ValRat bNew).abs ≤ 1 → (P.p : Rat) * (f64ValRat bNew).abs ≤ 1 →
            ((B_a.corr β_ccd jF).abs + max (B_a.lamPos jF) (B_a.lamNeg jF) +
              B_a.colSq jF + B_a.rho jF) * (f64ValRat bNew).abs ≤
              ((3 / 2) * f64ValRat tolBV + 4 * l0CardNudgeErr Rg) /
                (4 * ((P.p + 1 : Nat) : Rat)) →
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs
              (bC.set j.toNat bNew) tC rC R mU → J (iOut, ()) mU := by
          intro iOut bNew mU hbNF hbNNz hbNLo hbNHi hbN1 hpbN1 hbNBd hmU
          refine hStepN iOut (bC.set j.toNat bNew) mU (by rw [List.length_set]; exact hbCL)
            (fun q => by
              by_cases hqj : q.val = j.toNat
              · rw [hqj, getD_set_self bC j.toNat bNew 0#64 (hbCL.symm ▸ hjLt)]; exact hbNF
              · rw [getD_set_ne bC j.toNat q.val bNew 0#64 hqj]; exact hbCF q)
            (fun q => by
              dsimp only; by_cases hqj : q.val = j.toNat
              · have hqe : q = jF := Fin.ext hqj; subst hqe
                rw [getD_set_self bC j.toNat bNew 0#64 (hbCL.symm ▸ hjLt)]; exact ⟨hbNLo, hbNHi⟩
              · rw [getD_set_ne bC j.toNat q.val bNew 0#64 hqj]; exact hbCBox q)
            (fun q hq => by
              rw [getD_set_ne bC j.toNat q.val bNew 0#64 (Nat.ne_of_gt hq)]
              exact hbTail q (Nat.le_of_succ_le hq))
            (fun q hq hqf1 => by
              by_cases hqj : q.val = j.toNat
              · rw [hqj, getD_set_self bC j.toNat bNew 0#64 (hbCL.symm ▸ hjLt)]; exact hbNNz
              · rw [getD_set_ne bC j.toNat q.val bNew 0#64 hqj]
                exact hbNz q (nat_lt_of_lt_succ_ne hq hqj) hqf1)
            (fun q => by
              by_cases hqj : q.val = j.toNat
              · have hqe : q = jF := Fin.ext hqj; subst hqe; exact Or.inr hb0
              · rw [getD_set_ne bC j.toNat q.val bNew 0#64 hqj]; exact hbZE q)
            (fun q hne => by
              by_cases hqj : q.val = j.toNat
              · have hqe : q = jF := Fin.ext hqj; subst hqe
                rw [getD_set_self bC j.toNat bNew 0#64 (hbCL.symm ▸ hjLt)]
                exact ⟨hbN1, hpbN1, hbNBd⟩
              · rw [getD_set_ne bC j.toNat q.val bNew 0#64 hqj] at hne ⊢
                exact hbBd q hne)
            hmU
        fsteps_straight
        refine wp_pm_ld_prob 3 ps.pX hmN rfl (by decide) rfl ?_
        fsteps_straight
        exact propC_nudge_coord_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
          (hcurv := hcurv) (Rg := Rg) (β_ccd := β_ccd) rfl rfl rfl hdenEx.1 hdenEx.2
          htolF htolMin hVal hjLt hf1 (hnotZ jF hf1) hbBox0 hrF hrRef hbCL htCL hrCL
          hmN hNextN
      · dsimp only [Arg.val] at hbNe0
        change fcmpLeaf .eq .d (bC[j.toNat]'(hbCL.symm ▸ hjLt)) 0#64 = false at hbNe0
        fsteps_straight
        refine hStepN iCur bC mN hbCL hbCF hbCBox (fun q hq => hbTail q (Nat.le_of_succ_le hq))
          (fun q hq hqf1 => ?_) hbZE hbBd hmN
        by_cases hqj : q.val = j.toNat
        · have hqe : q = jF := Fin.ext hqj; subst hqe
          have hbf : f64IsFinite (bC[j.toNat]'(hbCL.symm ▸ hjLt)) = true := by
            rw [getElem_eq_getD bC 0#64 (hbCL.symm ▸ hjLt) rfl]; exact hbCF jF
          rw [← getElem_eq_getD bC 0#64 (hbCL.symm ▸ hjLt) rfl]; intro hz
          exact Bool.noConfusion (((fcmpLeaf_eq_zero_iff' hbf).mpr hz).symm.trans hbNe0)
        · exact hbNz q (nat_lt_of_lt_succ_ne hq hqj) hqf1
    · dsimp only [Arg.val] at hf1Ne
      fsteps_straight
      refine hStepN iCur bC mN hbCL hbCF hbCBox (fun q hq => hbTail q (Nat.le_of_succ_le hq))
        (fun q hq hqf1 => ?_) hbZE hbBd hmN
      by_cases hqj : q.val = j.toNat
      · have hqe : q = jF := Fin.ext hqj; subst hqe
        exfalso; dsimp only [a, decodeAssign, jF] at hqf1
        rw [← getElem_eq_getD curBs 0#8 hjCur rfl] at hqf1
        have h2 : curBs[j.toNat]'hjCur = 2#8 := by
          unfold decodeNodeState at hqf1; split at hqf1; cases hqf1
          split at hqf1; assumption; cases hqf1
        have hne : (curBs[j.toNat]'hjCur).zeroExtend 32 ≠ 2#32 := beq_eq_false_iff_ne.mp hf1Ne
        exact hne ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h2)
      · exact hbNz q (nat_lt_of_lt_succ_ne hq hqj) hqf1
  · have hjEq : j.toNat = P.p := bv64_eq_of_le_not_ult hPp hjLe hjGeB
    fsteps_straight
    exact hExit j iCur bC mN hbCL hbCF hbCBox (fun q hqf1 => hbNz q (hjEq.symm ▸ q.isLt) hqf1)
      (l0_card_nudge_obj_le B_a R_a htolNN hbZE hbBd) hmN

/-! ## 3. Public Support-`K` & Full-`p` Tail Refresh + Nudge (`propC_tail_k_wp`, `propC_tail_wp`) -/

public theorem propC_deltaR0K_le_deltaR0 {n p K : Nat} {B : BwenProblem n p}
    (Rg : BwenBoxRegime B) (hKp : K ≤ p) :
    l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ≤ l0LeafDeltaR0 Rg := by
  unfold l0LeafDeltaR0K l0LeafDeltaR0 l0LeafMrK BwenBoxRegime.M_r
  have hKpR : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hMrK : Rg.M_y + (K : Rat) * (Rg.M_X * Rg.M_β) ≤
      Rg.M_y + (p : Rat) * (Rg.M_X * Rg.M_β) :=
    (Rat.add_le_add_left (c := Rg.M_y)).mpr
      (Rat.mul_le_mul_of_nonneg_right hKpR (Rat.mul_nonneg Rg.hMX Rg.hMβ))
  have hMrKNN : 0 ≤ Rg.M_y + (K : Rat) * (Rg.M_X * Rg.M_β) :=
    r_add_nonneg Rg.hMy
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.mul_nonneg Rg.hMX Rg.hMβ))
  have h4pNN : (0 : Rat) ≤ 4 * (p : Rat) := Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p))
  have h1 := Rat.mul_le_mul_of_nonneg_left hMrK (Rat.mul_nonneg h4pNN (Rat.le_of_lt u64_pos))
  rw [Rat.mul_assoc (K : Rat) Rg.M_X Rg.M_β, Rat.mul_assoc (p : Rat) Rg.M_X Rg.M_β]
  have h4Ku : 4 * (K : Rat) * u64 ≤ 4 * (p : Rat) * u64 :=
    Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hKpR (by decide))
      (Rat.le_of_lt u64_pos)
  have h2 := Rat.mul_le_mul_of_nonneg_right h4Ku hMrKNN
  have h3 : 4 * (K : Rat) * eta64 ≤ 4 * (p : Rat) * eta64 :=
    Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hKpR (by decide))
      (Rat.le_of_lt eta64_pos)
  exact r_add_le (Rat.le_trans h2 h1) h3

private theorem propC_k0_res_err {n p : Nat} {B : BwenProblem n p}
    (Rg : BwenBoxRegime B) {β : RVec p} (hCard0 : supportCount β ≤ 0) (i : Fin n) {ri : BitVec 64}
    (hriY : f64ValRat ri = B.y i) :
    (f64ValRat ri - B.res β i).abs ≤ l0LeafDeltaR0K 0 Rg.M_y Rg.M_X Rg.M_β := by
  have hβAll0 : ∀ q : Fin p, β q = 0 := fun q =>
    Classical.byContradiction fun hne => by
      have hsc0 : supportCount β = 0 := Nat.eq_zero_of_le_zero hCard0
      have hall := (finCount_eq_zero_iff _).mp hsc0 q
      simp [hne] at hall
  have hresY : B.res β i = B.y i := by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun q => by rw [hβAll0 q, Rat.mul_zero]),
      finSum_zero, r_sub_zero]
  rw [hriY, hresY, r_sub_self, show (0 : Rat).abs = 0 by decide]
  unfold l0LeafDeltaR0K
  rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul,
    Rat.zero_mul, Rat.add_zero]
  exact Rat.le_refl

public theorem propC_tail_k_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV xExtra tolBV : BitVec 64} {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} (K : Nat)
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hu0 : uBV = 0#64) (hM1 : st0.poolM = 1#64)
    (htolF : f64IsFinite tolBV = true)
    (htolMin : exactCard = true → l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hKp : K ≤ P.p) (hassLen : P.p ≤ curBs.length)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hbFin0 : ∀ j : Fin P.p, f64IsFinite (bW.getD j.val 0#64) = true)
    (hbBox0 : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun j => f64ValRat (bW.getD j.val 0#64)))
    (hCard : supportCount (fun j : Fin P.p => f64ValRat (bW.getD j.val 0#64)) ≤ K)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β_ccd : RVec P.p := fun j => f64ValRat (bW.getD j.val 0#64)
      let β' : RVec P.p := fun j => f64ValRat (b'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (t'.getD i.val 0#64)
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      (∀ j : Fin P.p, f64IsFinite (b'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (t'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) →
      (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) →
      B_a.obj β' - B_a.obj β_ccd ≤
        (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propCTailSub probPtr stPtr uBV tolBV nBV pBV exactCard xExtra) m0 := by
  subst hnBV hpBV hu0; let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a; let R_a := leafRegimeOf Pl0 Rg a
  let β_ccd : RVec P.p := fun j => f64ValRat (bW.getD j.val 0#64)
  let nzCnt : Nat → Nat := fun jN =>
    finCount (fun q : Fin P.p => decide (q.val < jN) && decide (β_ccd q ≠ 0))
  have hnzLeJ : ∀ jN, jN ≤ P.p → nzCnt jN ≤ jN := fun jN hjN => by
    have hle : nzCnt jN ≤ finCount (fun q : Fin P.p => decide (q.val < jN)) :=
      finCount_le fun q hq => by simp only [Bool.and_eq_true] at hq; exact hq.1
    have hfc : ∀ m ≤ P.p, finCount (fun q : Fin P.p => decide (q.val < m)) = m := by
      intro m hm; induction m with
      | zero =>
        rw [finCount_congr (g := fun _ => false) (fun _ => by simp)]; exact finCount_false
      | succ m ihm =>
        have hst := finCount_range_step (p := P.p) (fun _ => true) (j := m) hm
        simp only [Bool.and_true, ↓reduceIte] at hst; rw [hst, ihm (Nat.le_of_succ_le hm)]
    rw [hfc jN hjN] at hle; exact hle
  have hnzLeK : ∀ jN, nzCnt jN ≤ K := fun jN =>
    Nat.le_trans (finCount_le fun q hq => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      dsimp only [β_ccd] at hq; simp only [hq.2, ↓reduceIte]) hCard
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [propCTailSub]
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (_jCur, i, ()) mL =>
      i.toNat ≤ P.n ∧ ∃ (rC tC : List (BitVec 64)), rC.length = P.n ∧ tC.length = P.n ∧
        (∀ k : Fin P.n, k.val < i.toNat → rC.getD k.val 0#64 = tC.getD k.val 0#64 ∧
          f64IsFinite (tC.getD k.val 0#64) = true ∧
          (f64ValRat (tC.getD k.val 0#64) - B_a.res β_ccd k).abs ≤
            l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ∧
          (f64ValRat (tC.getD k.val 0#64) - B_a.res β_ccd k).abs ≤ l0LeafDeltaR0 Rg) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (fun (_jCur, i, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      fsteps_straight
      exact hJt (xExtra, 0#64, ()) m0 ⟨Nat.zero_le _, rW, tW, hrL, htL,
        fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)
    (fun Jt (jCur, i, ()) mL hinv ih => ?_)
  rcases hinv with ⟨hiLe, rC, tC, hrCL, htCL, hRows, hmL⟩
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hi1 := bv64_add1_lt_dim hiLt hPnMax
    let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
    have hyE := getElem_eq_getD pb.yWs 0#64 (hYLen.symm ▸ hiLt) rfl
    have hyF : f64IsFinite (pb.yWs[i.toNat]'(hYLen.symm ▸ hiLt)) = true := hyE ▸ (hyVal iFin).1
    have hyV : f64ValRat (pb.yWs[i.toNat]'(hYLen.symm ▸ hiLt)) = P.y iFin := hyE ▸ (hyVal iFin).2
    fsteps_straight
    refine wp_pm_ld_prob 4 ps.pY hmL rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_y i hmL rfl (hYLen.symm ▸ hiLt) ?_
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, f64])
      (fun (j, ri, ()) => j.toNat ≤ P.p ∧ f64IsFinite ri = true ∧
        (nzCnt j.toNat = 0 → ri = pb.yWs.getD i.toNat 0#64) ∧
        (f64ValRat ri - (P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β_ccd q))).abs ≤
          (ratPow (1 + u64) (nzCnt j.toNat + 1) - 1) *
            ((P.y iFin).abs + rangeSum 0 j.toNat (fun q => (P.X iFin q * β_ccd q).abs)) +
            (nzCnt j.toNat : Rat) * ratPow (1 + u64) (nzCnt j.toNat) * eta64)
      (fun (j, _, ()) => P.p - j.toNat)
      (fun Jj hJj => by
        fsteps_straight
        have hnz0 : nzCnt 0 = 0 := finCount_range_zero _
        refine hJj (0#64, pb.yWs[i.toNat]'(hYLen.symm ▸ hiLt), ()) ⟨Nat.zero_le _, hyF,
          fun _ => hyE, ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, hnz0, rangeSum_zero_eq, rangeSum_zero_eq,
          hyV, r_sub_zero, r_sub_self, show (0 : Rat).abs = 0 by decide, ratPow_succ, ratPow_zero,
          Rat.mul_one, show (1 + u64) - 1 = u64 by
            rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero],
          Rat.add_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_mul,
          Rat.add_zero]
        exact Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (P.y iFin)))
      (fun Jj (j, ri, ()) ⟨hjLe, hriF, hri0, hriE⟩ ihJ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
      have hj1 := bv64_add1_lt_cardP hjLt hPpMax
      let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
      have hidxNat : (j * ps.n + i).toNat = j.toNat * P.n + i.toNat := by
        have hjn : j.toNat * P.n ≤ 16384 * 1048576 :=
          Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hjLt) hPpMax) hPnMax
        have hjnLt : j.toNat * P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
        have hsumLt : j.toNat * P.n + i.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add hjn (Nat.le_trans (Nat.le_of_lt hiLt) hPnMax))
            (by decide)
        rw [BitVec.toNat_add, BitVec.toNat_mul, hPn, Nat.mod_eq_of_lt hjnLt,
          Nat.mod_eq_of_lt hsumLt]
      have hltIdx : (j * ps.n + i).toNat < pb.xWs.length := by
        rw [hidxNat, hXLen, Nat.mul_comm P.n P.p]
        have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
        rw [Nat.succ_mul] at h1
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt (j.toNat * P.n)) h1
      have hbE := getElem_eq_getD bW 0#64 (hbL.symm ▸ hjLt) rfl
      have hxE : pb.xWs[(j * ps.n + i).toNat]'hltIdx =
          pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
        getElem_eq_getD pb.xWs 0#64 hltIdx hidxNat
      have hnzStep :=
        finCount_range_step (p := P.p) (fun q : Fin P.p => decide (β_ccd q ≠ 0)) hjLt
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta j hmL rfl (hbL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_group_1 fun J hJ => ?_
      have hJri : ∀ (riN : BitVec 64), f64IsFinite riN = true →
          (nzCnt (j.toNat + 1) = 0 → riN = pb.yWs.getD i.toNat 0#64) →
          (f64ValRat riN - (P.y iFin - rangeSum 0 (j.toNat + 1)
            (fun q => P.X iFin q * β_ccd q))).abs ≤
            (ratPow (1 + u64) (nzCnt (j.toNat + 1) + 1) - 1) * ((P.y iFin).abs +
              rangeSum 0 (j.toNat + 1) (fun q => (P.X iFin q * β_ccd q).abs)) +
              (nzCnt (j.toNat + 1) : Rat) * ratPow (1 + u64) (nzCnt (j.toNat + 1)) * eta64 →
          J (riN, ()) mL := by
        intro riN hF h0 hE
        refine hJ riN mL ?_; clear hJ
        fsteps_straight
        refine ihJ (j + 1#64, riN, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt) ?_
        dsimp only; rw [hj1]; exact ⟨hjLt, hF, h0, hE⟩
      clear hJ
      fsteps_straight
      refine wp_jnz_split (fun hbjNe => ?_) (fun hbjEq => ?_)
      · dsimp only [Arg.val] at hbjNe
        change fcmpLeaf .ne .d (bW[j.toNat]'(hbL.symm ▸ hjLt)) 0#64 = true at hbjNe
        fsteps_straight
        refine wp_pm_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_pm_ld_x (j * ps.n + i) hmL rfl hltIdx ?_
        fsteps_straight
        rename_i hpRel hsRel; revert r hsRel; intro ri' hsRel
        have hbjNe0 : β_ccd jFin ≠ 0 := by
          dsimp only [β_ccd, jFin]; rw [← hbE]
          exact (fcmpLeaf_ne_zero_iff' (hbE ▸ hbFin0 jFin)).mp hbjNe
        have hnzInc : nzCnt (j.toNat + 1) = nzCnt j.toNat + 1 := by
          dsimp only [nzCnt]; rw [hnzStep, decide_eq_true hbjNe0]; simp only [↓reduceIte]
        have hMr415 := (l0_card_base_pow2_bounds Rg hPpMax).1
        have hSt := card_refresh_step
          (xW := pb.xWs[(j * ps.n + i).toNat]'hltIdx)
          (bW := bW[j.toNat]'(hbL.symm ▸ hjLt)) hjLt (hnzLeJ j.toNat hjLe) hPpMax Rg.M_r_nonneg
          (Rat.le_trans hMr415 (pow2Z_le_of_le (by decide)))
          (partial_abs_le_Mr R_a hbBox0 iFin (j.toNat + 1)) hriF hriE
          (by rw [hxE]; exact (hxVal iFin jFin).1)
          (by rw [hxE]; exact (hxVal iFin jFin).2)
          (by rw [hbE]; exact hbFin0 jFin) (by rw [hbE])
          hpRel hsRel
        exact hJri ri' hSt.2.1
          (fun h0 => absurd (hnzInc.symm.trans h0) (Nat.succ_ne_zero _))
          (by rw [hnzInc]; exact hSt.2.2)
      · dsimp only [Arg.val] at hbjEq
        change fcmpLeaf .ne .d (bW[j.toNat]'(hbL.symm ▸ hjLt)) 0#64 = false at hbjEq
        fsteps_straight
        have hbF : f64IsFinite (bW[j.toNat]'(hbL.symm ▸ hjLt)) = true := hbE ▸ hbFin0 jFin
        have hb0 : β_ccd jFin = 0 := by
          dsimp only [β_ccd]; rw [← hbE]; exact val_zero_of_not_ne hbF hbjEq
        have hnzEq : nzCnt (j.toNat + 1) = nzCnt j.toNat := by
          dsimp only [nzCnt]; rw [hnzStep, decide_eq_false (fun h => h hb0)]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hJri ri hriF (fun h0 => hri0 (hnzEq.symm.trans h0))
          (by rw [hnzEq]; exact card_refresh_skip_cnt hjLt hb0 hriE)
    · have hjEq : j.toNat = P.p := bv64_eq_of_le_not_ult hPp hjLe hjGeB
      rw [hjEq] at hri0 hriE
      have hKbd : (f64ValRat ri - B_a.res β_ccd iFin).abs ≤
          l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β := by
        by_cases hK0 : K = 0
        · subst hK0
          have hnz0 : nzCnt P.p = 0 := Nat.eq_zero_of_le_zero (hnzLeK P.p)
          exact propC_k0_res_err R_a hCard iFin (by rw [hri0 hnz0, (hyVal iFin).2]; rfl)
        · exact card_refresh_finish_K R_a hPpMax (Nat.pos_of_ne_zero hK0) (hnzLeK P.p) hKp
            hbBox0 hCard iFin hriE
      have hPbd : (f64ValRat ri - B_a.res β_ccd iFin).abs ≤ l0LeafDeltaR0 Rg :=
        Rat.le_trans hKbd (propC_deltaR0K_le_deltaR0 Rg hKp)
      fsteps_straight
      refine wp_pm_ld_st 13 st0.pRCand hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_st_r i hmL rfl (hrCL.symm ▸ hiLt) fun mL1 hmL1 => ?_
      fsteps_straight
      refine wp_pm_ld_st 12 st0.pThetaCand hmL1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_st_t i hmL1 rfl (htCL.symm ▸ hiLt) fun mL2 hmL2 => ?_
      fsteps_straight
      refine ih (j, i + 1#64, ()) mL2
        (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
        ⟨hi1 ▸ hiLt, rC.set i.toNat ri, tC.set i.toNat ri,
         by rw [List.length_set]; exact hrCL, by rw [List.length_set]; exact htCL,
         fun k hk => ?_, hmL2⟩
      rw [hi1] at hk; by_cases hki : k.val = i.toNat
      · have hke : k = iFin := Fin.ext hki; subst hke
        rw [getD_set_self rC i.toNat ri 0#64 (hrCL.symm ▸ hiLt),
          getD_set_self tC i.toNat ri 0#64 (htCL.symm ▸ hiLt)]
        exact ⟨rfl, hriF, hKbd, hPbd⟩
      · rw [getD_set_ne rC i.toNat k.val ri 0#64 hki,
          getD_set_ne tC i.toNat k.val ri 0#64 hki]
        exact hRows k (nat_lt_of_lt_succ_ne hk hki)
  · have hiEq : i.toNat = P.n := bv64_eq_of_le_not_ult hPn hiLe hiGeB
    have hAllR : ∀ k : Fin P.n, rC.getD k.val 0#64 = tC.getD k.val 0#64 ∧
        f64IsFinite (tC.getD k.val 0#64) = true ∧
        (f64ValRat (tC.getD k.val 0#64) - B_a.res β_ccd k).abs ≤
          l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ∧
        (f64ValRat (tC.getD k.val 0#64) - B_a.res β_ccd k).abs ≤ l0LeafDeltaR0 Rg :=
      fun k => hRows k (hiEq.symm ▸ k.isLt)
    fsteps_straight
    refine wp_group_2 fun J hJ => ?_
    have hExitU : ∀ (jOut iOut : BitVec 64) (bE : List (BitVec 64)) (mE : Mem 64),
        bE.length = P.p → (∀ j : Fin P.p, f64IsFinite (bE.getD j.val 0#64) = true) →
        B_a.BoxFeas (fun j => f64ValRat (bE.getD j.val 0#64)) →
        (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 →
          f64ValRat (bE.getD j.val 0#64) ≠ 0) →
        B_a.obj (fun j => f64ValRat (bE.getD j.val 0#64)) - B_a.obj β_ccd ≤
          (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE →
        J (jOut, iOut, ()) mE := by
      intro jOut iOut bE mE hbEL hbEF hbEBx hNz hObj hmE
      refine hJ jOut iOut mE ?_; clear hJ
      fsteps_straight
      exact hQ bE tC rC mE hbEL htCL hrCL hbEF (fun k => (hAllR k).2.1) hbEBx hNz
        (fun k => (hAllR k).2.2.1) (fun k => (hAllR k).2.2.2) hObj hmE
    clear hJ
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun h => Bool.noConfusion h)
    fsteps_straight
    refine wp_group_unit fun Jn hJn => ?_
    cases exactCard
    · fsteps_straight
      refine wp_jnz_split (fun h => Bool.noConfusion h) (fun _ => ?_)
      fsteps_straight
      refine wp_pm_ld_st 20 st0.poolM hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun h => by rw [hM1] at h; cases h) (fun _ => ?_)
      fsteps_straight
      exact hExitU jCur i bW mL hbL hbFin0 hbBox0 (fun h => nomatch h)
        (by
          dsimp only [β_ccd]
          simp only [Bool.false_eq_true, ↓reduceIte, r_sub_self]
          exact Rat.le_refl) hmL
    · have hDoNudge : Jn () mL := by
        refine hJn mL ?_; clear hJn
        let hExitT := fun (jOut iOut : BitVec 64) (bE : List (BitVec 64)) (mE : Mem 64)
            hbEL hbEF hbEBx hNz hObj hmE =>
          hExitU jOut iOut bE mE hbEL hbEF hbEBx (fun _ => hNz)
            (by simp only [↓reduceIte]; exact hObj) hmE
        have hrF' : ∀ k : Fin P.n, f64IsFinite (rC.getD k.val 0#64) = true :=
          fun k => (hAllR k).1 ▸ (hAllR k).2.1
        have hrRef' : ∀ k : Fin P.n,
            (f64ValRat (rC.getD k.val 0#64) - B_a.res β_ccd k).abs ≤ l0LeafDeltaR0 Rg :=
          fun k => (hAllR k).1 ▸ (hAllR k).2.2.2
        exact propC_nudge_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
          (hcurv := hcurv) (Rg := Rg) rfl rfl htolF (htolMin rfl) hVal
          hassLen hnotZ hbL htCL hrCL hbFin0 hbBox0 hrF' hrRef' hmL hExitT
      clear hJn
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoNudge)
        (fun h => Bool.noConfusion h)

public theorem propC_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV xExtra tolBV : BitVec 64} {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hu0 : uBV = 0#64) (hM1 : st0.poolM = 1#64)
    (htolF : f64IsFinite tolBV = true) (htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P) (hassLen : P.p ≤ curBs.length)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hbFin0 : ∀ j : Fin P.p, f64IsFinite (bW.getD j.val 0#64) = true)
    (hbBox0 : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun j => f64ValRat (bW.getD j.val 0#64)))
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β_ccd : RVec P.p := fun j => f64ValRat (bW.getD j.val 0#64)
      let β' : RVec P.p := fun j => f64ValRat (b'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (t'.getD i.val 0#64)
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      (∀ j : Fin P.p, f64IsFinite (b'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (t'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) →
      B_a.obj β' - B_a.obj β_ccd ≤
        (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propCTailSub probPtr stPtr uBV tolBV nBV pBV exactCard xExtra) m0 :=
  propC_tail_k_wp P.p hnBV hpBV hu0 hM1 htolF (fun _ => htolMin) hVal (Nat.le_refl P.p) hassLen
    hnotZ hbL htL hrL hbFin0 hbBox0 (finCount_le_card _) hm0
    (fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 _ h8 h9 hm' =>
      hQ b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm')

#assert_std3 propC_tail_k_wp
#assert_std3 propC_tail_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp
