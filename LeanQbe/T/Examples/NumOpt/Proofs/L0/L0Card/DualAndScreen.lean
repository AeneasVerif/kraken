/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.DualAndScreen`: WP Proofs for `compute_conj`, `select_mu`,
  `node_dual_lower`, & `screen_node`

Verifies the 4 dual-bound and simultaneous screening functions of `bwen_l0_card_solver.h`
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides):
1. `bwen_l0_card_compute_conj_wp`: certifies `ConjBounds P (decodeAssign P.p assignBs) θ cjWs'`.
2. `bwen_l0_card_select_mu_wp`: memory-safety WP proof for untrusted `O(p)` Quickselect `μ`.
3. `bwen_l0_card_node_dual_lower_wp`: certifies `L0CardNodeDualCert` (`μ`-shifted `TopSum_r` dual).
4. `bwen_l0_card_screen_node_wp`: certifies strengthened simultaneous `FIXED0` + `FIXED1` screening!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 0. Shared Pure Arithmetic, Struct-Word, & Direct Memory Stepping Helpers -/

private theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt hk32] at h1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h1
  · intro h
    subst h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk32]

private theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

private theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl, sep_emp]
  ac_rfl

private theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).drop 9 =
      [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
       st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
       st.poolLen, st.minDLo, st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

private noncomputable def cardStateWords (st0 : BwenL0CardStateStruct)
    (c : BwenCertOutStruct) : List (BitVec 64) :=
  [c.D_lo, c.P_hi, c.gap_hi, c.rad_hi, c.tmp_lo, c.tmp_hi, c.certified, c.screenedCount,
   c.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
   st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
   st0.poolLen, st0.minDLo, st0.nodesExplored]

private theorem cardStateMem_eq_words (stPtr : BitVec 64) (st0 : BwenL0CardStateStruct)
    (c : BwenCertOutStruct) :
    BwenL0CardStateMem stPtr { st0 with cert := c } = array64 stPtr (cardStateWords st0 c) := rfl

private def probBufTail (ps : BwenProbStruct) (pb : ProbBufs) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
  array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws)

private theorem probMem_split_head (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs) :
    ProbMem probPtr ps pb = (array64 probPtr ps.toWords ⋆ probBufTail ps pb) := by
  unfold ProbMem BwenProbMem probBufTail; ac_rfl

private theorem probWords_lt (ps : BwenProbStruct) (i : Nat) (hi : i < 13) :
    i < ps.toWords.length := hi

private theorem certOut_lt (c : BwenCertOutStruct) (i : Nat) (hi : i < 9) :
    i < c.toWords.length := hi

private theorem cardStateWords_lt (st0 : BwenL0CardStateStruct) (c : BwenCertOutStruct)
    (i : Nat) (hi : i < 24) : i < (cardStateWords st0 c).length := hi

private theorem cardStateWords_set_err (st0 : BwenL0CardStateStruct) (c : BwenCertOutStruct)
    (e : BitVec 64) :
    (cardStateWords st0 c).set 8 e = cardStateWords st0 { c with errCode := e } := rfl

private theorem cardStateWords_set_dlo (st0 : BwenL0CardStateStruct) (c : BwenCertOutStruct)
    (d : BitVec 64) :
    (cardStateWords st0 c).set 0 d = cardStateWords st0 { c with D_lo := d } := rfl

private theorem certOut_set_err (c : BwenCertOutStruct) (e : BitVec 64) :
    c.toWords.set 8 e = ({ c with errCode := e } : BwenCertOutStruct).toWords := rfl

private theorem certOut_set_dlo (c : BwenCertOutStruct) (d : BitVec 64) :
    c.toWords.set 0 d = ({ c with D_lo := d } : BwenCertOutStruct).toWords := rfl

private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i8 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array (t := i8) (by decide) hi hm, hk⟩

private theorem wp_st_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩

private theorem wp_st_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩

private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array (t := i8) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem addr_mul8_arg (base idx : BitVec 64) :
    (Arg.var (t := i64) (base + idx * 8#64)).val = base + BitVec.ofNat 64 (8 * idx.toNat) :=
  addr_mul8 base idx idx.toNat rfl

private theorem addr_i8_arg (base idx : BitVec 64) :
    (Arg.var (t := i64) (base + idx)).val = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  dsimp only [Arg.val]; rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem addr_base_arg (base : BitVec 64) :
    (Arg.var (t := i64) base).val = base + BitVec.ofNat 64 (8 * 0) := by
  dsimp only [Arg.val]; exact (BitVec.add_zero base).symm

private theorem bv64_add1_of_lt_maxP {x p : BitVec 64} (hp : p.toNat ≤ l0CardMaxP)
    (h : x.toNat < p.toNat) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans h hp) (by decide))

private theorem bv64_add1_of_le_maxP {x p : BitVec 64} (hp : p.toNat ≤ l0CardMaxP)
    (h : x.toNat ≤ p.toNat) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans h hp) 1) (by decide))

private theorem bv64_add1_of_lt_maxDim {x : BitVec 64} {n : Nat} (hn : n ≤ bwenMaxDim)
    (h : x.toNat < n) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans h hn) (by decide))

private theorem bv64_add1_of_lt_bv {x b : BitVec 64} (h : x.toNat < b.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt h b.isLt)

private theorem bv64_sub1_toNat {b : BitVec 64} (h : 0 < b.toNat) :
    (b - 1#64).toNat = b.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by exact h : (1#64 : BitVec 64).toNat ≤ b.toNat))]
  rfl

private theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

private theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq
  unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_
  dsimp only
  have hget : ((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64 =
      xWs.getD (j.val * P.n + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      i.isLt, ↓reduceIte]
  rw [hget, hx i]

private theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))

private theorem col_ptr_eq {pX j psN : BitVec 64} {n p : Nat}
    (hPn : psN.toNat = n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hj : j.toNat < p) :
    pX + BitVec.ofNat 64 (8 * (j.toNat * n)) = pX + j * psN * 8#64 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjLe : j.toNat ≤ 16384 := Nat.le_trans (Nat.le_of_lt hj) hpMax
  have hjnLe : j.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul hjLe hnMax
  have hjn64 : j.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hjnLe (by decide)
  have h8jn64 : 8 * (j.toNat * n) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hjnLe) (by decide)
  have hjn864 : j.toNat * n * 8 < 2 ^ 64 := Nat.mul_comm 8 _ ▸ h8jn64
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
  rw [Nat.mod_eq_of_lt h8jn64, Nat.mod_eq_of_lt hjn64,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt hjn864, Nat.mul_comm]

private theorem finCount_range_step {p : Nat} (f : Fin p → Bool) {j : Nat} (hj : j < p) :
    finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => (decide (k.val < j)) && f k) +
        (if f ⟨j, hj⟩ then 1 else 0) := by
  have hdisj : ∀ k : Fin p, ((decide (k.val < j)) && f k) = true →
      ((decide (k.val = j)) && f k) = false := by
    intro k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have hne : k.val ≠ j := Nat.ne_of_lt hk.1
    simp [hne]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · have h2 : k.val < j + 1 := Nat.lt_succ_of_lt h1
        have h3 : k.val ≠ j := Nat.ne_of_lt h1
        simp [h1, h2, h3]
      · by_cases h2 : k.val = j
        · simp [h2]
        · have h3 : ¬(k.val < j + 1) := fun hlt =>
            match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
            | Or.inl h => h1 h
            | Or.inr h => h2 h
          simp only [h1, h2, h3, decide_false, Bool.false_and, Bool.false_or]
  have hSingle : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
      if f ⟨j, hj⟩ then 1 else 0 := by
    have hc : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
        finCount (fun k : Fin p => if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) :=
      finCount_congr fun k => by
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · have hv : k.val ≠ j := fun h => hkj (Fin.ext h)
          simp [hkj, hv]
    rw [hc]
    have hu := finCount_update (fun (_ : Fin p) => false) ⟨j, hj⟩ (f ⟨j, hj⟩)
    rw [finCount_false] at hu
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu
    rw [hu, Nat.zero_add]
  rw [hOr, finCount_add_disjoint _ _ hdisj, hSingle]

private theorem finCount_range_zero {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < 0)) && f k) = 0 := by
  have hc : finCount (fun k : Fin p => (decide (k.val < 0)) && f k) =
      finCount (fun (_ : Fin p) => false) :=
    finCount_congr fun k => by simp
  rw [hc]; exact finCount_false

private theorem finCount_range_full {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < p)) && f k) = finCount f :=
  finCount_congr fun k => by simp [k.isLt]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact rat_add_le_add h1 (Rat.neg_le_neg_iff.mpr h2)

private theorem rat_max0_le_of_le {x y : Rat} (hy : 0 ≤ y) (hxy : x ≤ y) : max (0 : Rat) x ≤ y := by
  change (if (0 : Rat) ≤ x then x else 0) ≤ y
  by_cases h : (0 : Rat) ≤ x
  · rw [ite_eq_left h]; exact hxy
  · rw [ite_eq_right h]; exact hy

private theorem rat_max0_eq_zero_of_le {x : Rat} (hx : x ≤ 0) : max (0 : Rat) x = 0 := by
  change (if (0 : Rat) ≤ x then x else 0) = 0
  by_cases h : (0 : Rat) ≤ x
  · rw [ite_eq_left h]; exact Rat.le_antisymm hx h
  · rw [ite_eq_right h]

private theorem rat_sub_sub_le {c l μ s d : Rat} (hs : s ≤ l + μ) (hd : c - s ≤ d) :
    c - l - μ ≤ d := by
  have h1 : c - l - μ = c - (l + μ) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  rw [h1]
  exact Rat.le_trans (rat_sub_le_sub Rat.le_refl hs) hd

private theorem sub_step1_lt {b : Nat} {x : BitVec 64}
    (h1 : (x + 1#64).toNat = x.toNat + 1) (hlt : x.toNat < b) :
    b - (x + 1#64).toNat < b - x.toNat :=
  h1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide))

private theorem ndl_final_bound_alg
    {dLo baseLo subHi dualFitLo flBV cjBV rMuHi fitR flR cjR rmuR : Rat}
    (hSubDLe : dLo ≤ baseLo - subHi) (hBaseLe : baseLo ≤ dualFitLo + flBV)
    (hSubGe : cjBV + rMuHi ≤ subHi) (hMulGe : rmuR ≤ rMuHi)
    (hDualFitLe : dualFitLo ≤ fitR) (hFlLe : flBV ≤ flR) (hCjGe : cjR ≤ cjBV) :
    dLo ≤ fitR - rmuR + flR - cjR := by
  have h1 : baseLo ≤ fitR + flR := Rat.le_trans hBaseLe (rat_add_le_add hDualFitLe hFlLe)
  have h2 : cjR + rmuR ≤ subHi := Rat.le_trans (rat_add_le_add hCjGe hMulGe) hSubGe
  have h3 : baseLo - subHi ≤ (fitR + flR) - (cjR + rmuR) := rat_sub_le_sub h1 h2
  have h4 : (fitR + flR) - (cjR + rmuR) = fitR - rmuR + flR - cjR := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc fitR flR (-cjR + -rmuR), Rat.add_comm (-cjR) (-rmuR),
      ← Rat.add_assoc flR (-rmuR) (-cjR), Rat.add_comm flR (-rmuR),
      ← Rat.add_assoc fitR (-rmuR + flR) (-cjR), ← Rat.add_assoc fitR (-rmuR) flR]
  exact Rat.le_trans hSubDLe (h4 ▸ h3)

private theorem ndl_fit_bound_alg {fitLo ytLo halfTtHi ttHi ytR ttR : Rat}
    (hFitLe : fitLo ≤ ytLo - halfTtHi) (hHalfGe : (1 / 2 : Rat) * ttHi ≤ halfTtHi)
    (hytLe : ytLo ≤ ytR) (httGe : ttR ≤ ttHi) :
    fitLo ≤ ytR - (1 / 2 : Rat) * ttR := by
  have hHalfNN : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt (pow2Z_neg_one ▸ pow2Z_pos (-1))
  have h1 : (1 / 2 : Rat) * ttR ≤ halfTtHi :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left httGe hHalfNN) hHalfGe
  exact Rat.le_trans hFitLe (rat_sub_le_sub hytLe h1)

private theorem rat_lt_of_le_lt_le {a b c d : Rat} (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ d) :
    a < d :=
  Rat.not_le.mp fun hda =>
    Rat.not_lt.mpr (Rat.le_trans h3 (Rat.le_trans hda h1)) h2

private theorem screen_fix0_alg {cj gap lam mu lhs rhs : Rat}
    (hlhs : cj + gap ≤ lhs) (hlt : lhs < rhs) (hrhs : rhs ≤ lam + mu) :
    cj + gap < lam + mu :=
  rat_lt_of_le_lt_le hlhs hlt hrhs

private theorem screen_fix1_alg {cj gap lam mu rhsHi cutHi : Rat}
    (hrhs : lam + mu ≤ rhsHi) (hcut : rhsHi + gap ≤ cutHi) (hlt : cutHi < cj) :
    lam + mu + gap < cj :=
  rat_lt_of_le_lt_le (Rat.le_trans (Rat.add_le_add_right.mpr hrhs) hcut) hlt Rat.le_refl

/-! ## 1. `bwen_l0_card_compute_conj_wp` -/

private theorem cc_ret_err_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {errCode : BitVec 64}
    (hm : (BwenCertOutMem outPtr out0 ⋆ R) m)
    (hQ : ∀ m', (BwenCertOutMem outPtr
        { out0 with D_lo := ivNInfBits, errCode := errCode } ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var outPtr, Arg.imm 64, ()) }
        fun p => .store (t := i64) (Arg.imm errCode) (Arg.var p.fst)
          (.let_ { sig := [i64], code := OpCode.bitcast i64 f64 (by decide),
                   args := (Arg.imm 18442240474082181120, ()) }
            fun p => .store (t := f64) (Arg.var p.fst) (Arg.var outPtr)
              (.ret (Arg.imm false, ())))) m := by
  unfold BwenCertOutMem at hm
  fsteps_straight
  refine wp_st_i64_eq outPtr out0.toWords
    ({ out0 with errCode := errCode } : BwenCertOutStruct).toWords
    8 hm rfl (certOut_lt out0 8 (by decide)) (certOut_set_err out0 errCode) fun _ hm1 => ?_
  fsteps_straight
  refine wp_st_f64_eq outPtr _
    ({ out0 with D_lo := ivNInfBits, errCode := errCode } : BwenCertOutStruct).toWords
    0 hm1 (addr_base_arg outPtr) (certOut_lt _ 0 (by decide))
    (certOut_set_dlo _ ivNInfBits) fun _ hm2 => ?_
  fsteps_straight
  exact hQ _ hm2

public theorem bwen_l0_card_compute_conj_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0CardComputeConjSpec xs m Q X →
      Func.wp Γ bwen_l0_card_compute_conj_body xs m Q X := by
  rintro ⟨probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, cjWs, assignBs, out0, R, hm, hVal, hpMax, hassLen, _hassLt,
      hthetaLen, hcjLen, hQ⟩
  unfold Func.wp bwen_l0_card_compute_conj_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let assign := decodeAssign P.p assignBs
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmProb : (array64 probPtr ps.toWords ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
       array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
       array64 ps.pHi pb.hiWs ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆
       array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
       array64 cjPtr cjWs ⋆ BwenCertOutMem outPtr out0 ⋆ R)) mem := by
    unfold ProbMem BwenProbMem at hm; exact fperm% hm
  fsteps_straight
  refine wp_ld_i64_eq probPtr ps.toWords 0 ps.n hmProb (addr_base_arg probPtr)
    (probWords_lt ps 0 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq probPtr ps.toWords 1 ps.p hmProb rfl (probWords_lt ps 1 (by decide)) rfl ?_
  fsteps_straight
  -- Loop 1: verify all `theta[0..n)` are finite
  refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ P.n ∧
      ∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true)
    (fun (i, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      fsteps_straight; apply hJt; exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jt (i, ()) hinvT ihT => ?_)
  rcases hinvT with ⟨hiLe, hok⟩
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < P.n := hPn ▸ hiLt0
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_of_lt_maxDim hPnMax hiLt
    fsteps_straight
    refine wp_ld_f64 thetaPtr thetaWs i.toNat
      (fperm% hm : (array64 thetaPtr thetaWs ⋆ _) mem) (addr_mul8_arg thetaPtr i)
      (hthetaLen.symm ▸ hiLt) ?_
    fsteps_straight
    fguard => hthF0 _
    · fsteps_straight
      refine ihT (i + 1#64, ()) (sub_step1_lt hi1 hiLt)
        ⟨hi1 ▸ hiLt, fun k hk => ?_⟩
      rw [hi1] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · exact hok k hlt
      · have hE : thetaWs[i.toNat]'(hthetaLen.symm ▸ hiLt) = thetaWs.getD k.val 0#64 :=
          getElem_eq_getD thetaWs 0#64 (hthetaLen.symm ▸ hiLt) heq.symm
        rw [← hE]; exact (f64IsFinite_iff_expMask _).mpr hthF0
    · fsteps_straight
      refine cc_ret_err_wp (fperm% hm : (BwenCertOutMem outPtr out0 ⋆ _) mem) fun m' hm' =>
        hQ false cjWs _ m' hcjLen (fperm% hm') (fun h => nomatch h)
  · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGe0)
    have hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true :=
      fun k => hok k (hiEq.symm ▸ k.isLt)
    fsteps_straight
    -- Loop 2: compute per-coordinate conjugate `cj_buf[0..p)`
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) mL =>
        ∃ (cjCur : List (BitVec 64)) (outL : BwenCertOutStruct),
          (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
            array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ BwenCertOutMem outPtr outL ⋆ R) mL ∧
          j.toNat ≤ P.p ∧ cjCur.length = P.p ∧
          ∀ k : Fin P.p, k.val < j.toNat → assign k ≠ .fixed0 →
            f64IsFinite (cjCur.getD k.val 0#64) = true ∧
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjCur.getD k.val 0#64))
      (fun (j, ()) _ => P.p - j.toNat)
      (fun Jt hJt => by
        fsteps_straight; apply hJt
        exact ⟨cjWs, out0, hm, Nat.zero_le _, hcjLen, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun Jt (j, ()) mL hinvL ihL => ?_)
    rcases hinvL with ⟨cjCur, outL, hmL, hjLe, hcjCurL, hBounds⟩
    fguard => hjLt0 hjGe0
    · have hjLt : j.toNat < P.p := hPp ▸ hjLt0
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_of_lt_maxP (hPp ▸ hpMax) (hPp.symm ▸ hjLt)
      have hjAss : j.toNat < assignBs.length := Nat.lt_of_lt_of_le hjLt hassLen
      have hassJ : assignBs[j.toNat]'hjAss = assignBs.getD j.toNat 0#8 :=
        getElem_eq_getD assignBs 0#8 hjAss rfl
      fsteps_straight
      apply wp_unroll_group; intro Jnext hJnext
      have hJstep : ∀ (cjN : List (BitVec 64)) (outN : BwenCertOutStruct) (mN : Mem 64),
          cjN.length = P.p →
          (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
            array64 thetaPtr thetaWs ⋆ array64 cjPtr cjN ⋆ BwenCertOutMem outPtr outN ⋆ R) mN →
          (∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
            f64IsFinite (cjN.getD k.val 0#64) = true ∧
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjN.getD k.val 0#64)) →
          Jnext () mN := by
        intro cjN outN mN hcjNL hmN hBN
        apply hJnext () mN; fsteps_straight
        exact ihL (j + 1#64, ()) mN (sub_step1_lt hj1 hjLt)
          ⟨cjN, outN, hmN, hj1 ▸ hjLt, hcjNL, hj1 ▸ hBN⟩
      clear hJnext
      fsteps_straight
      refine wp_ld_i8 assignPtr assignBs j.toNat
        (fperm% hmL : (array (t := i8) assignPtr assignBs ⋆ _) mL) (addr_i8_arg assignPtr j)
        hjAss ?_
      fsteps_straight
      fguard => hf0z _
      · -- `assign[j] == FIXED0`: store `cj_buf[j] = 0.0`
        have hf0 : assignBs[j.toNat]'hjAss = 1#8 := (bv8_zext32_eq_iff _ 1 (by decide)).mp hf0z
        fsteps_straight
        refine wp_st_f64 cjPtr cjCur j.toNat
          (fperm% hmL : (array64 cjPtr cjCur ⋆ _) mL) (addr_mul8_arg cjPtr j)
          (hcjCurL.symm ▸ hjLt) fun m1 hm1 => ?_
        fsteps_straight
        refine hJstep (cjCur.set j.toNat 0#64) outL m1 (by simp [hcjCurL]) (fperm% hm1)
          fun k hk hne => ?_
        rw [list_set_getD_eq _ _ _ _ _ (hcjCurL.symm ▸ hjLt)]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hkj
        · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hBounds k hlt hne
        · exfalso
          have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
          subst hkf; apply hne
          dsimp only [assign, decodeAssign]; rw [← hassJ, hf0]; rfl
      · -- `assign[j] != FIXED0`: `iv_dot_f64` + `bwen_coord_conj_hi_p`
        fsteps_straight
        have hmProbL : (array64 probPtr ps.toWords ⋆
            (probBufTail ps pb ⋆ array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
              array64 cjPtr cjCur ⋆ BwenCertOutMem outPtr outL ⋆ R)) mL := by
          rw [probMem_split_head] at hmL; exact fperm% hmL
        refine wp_ld_i64_eq probPtr ps.toWords 3 ps.pX hmProbL rfl
          (probWords_lt ps 3 (by decide)) rfl ?_
        fsteps_straight
        let colJ := (pb.xWs.drop (j.toNat * P.n)).take P.n
        have hColLen : colJ.length = P.n := col_take_len hXLen hjLt
        have hDotPre :
            (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
              (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
               array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
               ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
               array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) mL := by
          rw [bwenCertOutMem_split_tmp] at hmL; exact fperm% hmL
        have hDotRead : ∀ mR,
            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
             array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
             ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
             array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R) mR →
            (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) colJ ⋆ Ra) mR) ∧
            (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
          intro mR hmR
          refine ⟨?_, ⟨_, fperm% hmR⟩⟩
          have hjn_le : j.toNat * P.n ≤ pb.xWs.length := by
            rw [hXLen, Nat.mul_comm]; exact Nat.mul_le_mul_left P.n (Nat.le_of_lt hjLt)
          have hdrop_ge : P.n ≤ (pb.xWs.drop (j.toNat * P.n)).length := by
            rw [List.length_drop, hXLen, Nat.mul_comm P.n P.p]
            have h1 := Nat.mul_le_mul_right P.n hjLt
            rw [Nat.succ_mul] at h1
            exact Nat.le_sub_of_add_le' h1
          have haddr := col_ptr_eq (pX := ps.pX) hPn hPnMax hpMax hjLt
          unfold ProbMem BwenProbMem at hmR
          rw [array64_split_at ps.pX pb.xWs (j.toNat * P.n) hjn_le,
            array64_split_at (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
              (pb.xWs.drop (j.toNat * P.n)) P.n hdrop_ge, haddr] at hmR
          exact ⟨_, fperm% hmR⟩
        refine head_wp_call (vs :=
          (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
          (hDot _ mL _ X ⟨colJ, thetaWs, outL.tmp_lo, outL.tmp_hi, _, hDotPre, hDotRead,
            hPn.symm ▸ hColLen, hPn.symm ▸ hthetaLen,
            Nat.lt_of_le_of_lt (hPn.symm ▸ hPnMax) (by decide),
            fun okDot lo1 hi1 m1 hm1 hokDot => ?_⟩)
        let out1 : BwenCertOutStruct := { outL with tmp_lo := lo1, tmp_hi := hi1 }
        have hm1P : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
            array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
            BwenCertOutMem outPtr out1 ⋆ R) m1 := by
          rw [bwenCertOutMem_split_tmp]; exact fperm% hm1
        fsteps_straight
        fguard => hokT _
        · obtain ⟨hlo1F, hhi1F, _, hDotLo, hDotHi⟩ := hokDot hokT
          have hDotEq := dot_col_eq_xtVec (thetaWs := thetaWs) (j := ⟨j.toNat, hjLt⟩) hPn
            (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)
          rw [hDotEq] at hDotLo hDotHi
          fsteps_straight
          have hm1Out : (array64 outPtr out1.toWords ⋆
              (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) m1 := by
            unfold BwenCertOutMem at hm1P; exact fperm% hm1P
          refine wp_ld_f64_eq outPtr out1.toWords 4 lo1 hm1Out rfl
            (certOut_lt out1 4 (by decide)) rfl ?_
          fsteps_straight
          refine wp_ld_f64_eq outPtr out1.toWords 5 hi1 hm1Out rfl
            (certOut_lt out1 5 (by decide)) rfl ?_
          fsteps_straight
          refine head_wp_call (vs := (probPtr, j, lo1, hi1, ())) rfl
            (hCoord _ m1 _ X ⟨ps, pb, P, _, (fperm% hm1P : (ProbMem probPtr ps pb ⋆ _) m1),
              hVal, hjLt, fun cjBit hcjSpec => ?_⟩)
          fsteps_straight
          fguard => hcjF0 _
          · have hcjF : f64IsFinite cjBit = true := (f64IsFinite_iff_expMask _).mpr hcjF0
            obtain ⟨_, _, hFen⟩ := hcjSpec hcjF
            fsteps_straight
            refine wp_st_f64 cjPtr cjCur j.toNat
              (fperm% hm1P : (array64 cjPtr cjCur ⋆ _) m1) (addr_mul8_arg cjPtr j)
              (hcjCurL.symm ▸ hjLt) fun m2 hm2 => ?_
            fsteps_straight
            refine hJstep (cjCur.set j.toNat cjBit) out1 m2 (by simp [hcjCurL]) (fperm% hm2)
              fun k hk hne => ?_
            rw [list_set_getD_eq _ _ _ _ _ (hcjCurL.symm ▸ hjLt)]
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hkj
            · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hBounds k hlt hne
            · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
              subst hkf; simp only [↓reduceIte]
              exact ⟨hcjF, fun z hlo hhi =>
                hFen (P.xtVec θ ⟨j.toNat, hjLt⟩) z hDotLo hDotHi hlo hhi⟩
          · fsteps_straight
            refine cc_ret_err_wp (fperm% hm1P : (BwenCertOutMem outPtr out1 ⋆ _) m1) fun m2 hm2 =>
              hQ false cjCur _ m2 hcjCurL (fperm% hm2) (fun h => nomatch h)
        · fsteps_straight
          refine cc_ret_err_wp (fperm% hm1P : (BwenCertOutMem outPtr out1 ⋆ _) m1) fun m2 hm2 =>
            hQ false cjCur _ m2 hcjCurL (fperm% hm2) (fun h => nomatch h)
    · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGe0)
      fsteps_straight
      exact hQ true cjCur outL mL hcjCurL hmL fun _ =>
        ⟨hThetaFin, fun k hne => hBounds k (hjEq.symm ▸ k.isLt) hne⟩

/-! ## 2. `bwen_l0_card_select_mu_wp` (Pure Memory Safety) -/

private theorem mid_in_range {loBV hiBV : BitVec 64} (hloLtHi : loBV.toNat < hiBV.toNat) :
    (loBV + ((hiBV - loBV) >>> 1)).toNat < hiBV.toNat := by
  have hsub : (hiBV - loBV).toNat = hiBV.toNat - loBV.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hloLtHi))
  have hsh : ((hiBV - loBV) >>> 1).toNat = (hiBV.toNat - loBV.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
  have hhalf : (hiBV.toNat - loBV.toNat) / 2 < hiBV.toNat - loBV.toNat :=
    Nat.div_lt_self (Nat.sub_pos_of_lt hloLtHi) (by decide)
  have hsumLt : loBV.toNat + (hiBV.toNat - loBV.toNat) / 2 < hiBV.toNat := by
    have h1 := Nat.add_lt_add_left hhalf loBV.toNat
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hloLtHi)] at h1
  have hadd : (loBV + ((hiBV - loBV) >>> 1)).toNat =
      loBV.toNat + ((hiBV - loBV) >>> 1).toNat :=
    bv64_add_toNat _ _ (hsh ▸ Nat.lt_trans hsumLt hiBV.isLt)
  rw [hadd, hsh]; exact hsumLt

public theorem bwen_l0_card_select_mu_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardSelectMuSpec xs m Q X →
      Func.wp Γ bwen_l0_card_select_mu_body xs m Q X := by
  rintro ⟨lam0Ptr, assignPtr, cjPtr, gPtr, pBV, rBV, ⟨⟩⟩ mem Q X
    ⟨lam0Ws, cjWs, gWs, assignBs, R, hm, hp1, hpM, hlamL, hassLe, _hassLt, hcjL, hgL, hQ⟩
  unfold Func.wp bwen_l0_card_select_mu_body
  let p := pBV.toNat
  fsteps_straight
  -- Loop 1: collect positive `g = cj[j] - lam0[j]` for `UNDEC` coordinates
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cntBV, jBV, ()) mL =>
      ∃ gCur : List (BitVec 64),
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 cjPtr cjWs ⋆ array64 gPtr gCur ⋆ R) mL ∧
        gCur.length = p ∧ cntBV.toNat ≤ jBV.toNat ∧ jBV.toNat ≤ p)
    (fun (_, jBV, ()) _ => p - jBV.toNat)
    (fun Jt hJt => by
      fsteps_straight; apply hJt; exact ⟨gWs, hm, hgL, Nat.le_refl _, Nat.zero_le _⟩)
    (fun Jt (cntBV, jBV, ()) mL hinvL ihL => ?_)
  rcases hinvL with ⟨gCur, hmL, hgCurL, hcntLeJ, hjLe⟩
  fguard => hjLt hjGe
  · have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 := bv64_add1_of_lt_maxP hpM hjLt
    have hc1 : (cntBV + 1#64).toNat = cntBV.toNat + 1 :=
      bv64_add1_of_lt_maxP hpM (Nat.lt_of_le_of_lt hcntLeJ hjLt)
    fsteps_straight
    apply wp_unroll_group; intro Jcnt hJcnt
    have hStepCnt : ∀ (cN : BitVec 64) (mN : Mem 64) (gN : List (BitVec 64)),
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN →
        gN.length = p → cN.toNat ≤ jBV.toNat + 1 → Jcnt (cN, ()) mN := by
      intro cN mN gN hmN hgNL hcLe
      apply hJcnt (cN, ()) mN; fsteps_straight
      exact ihL (cN, jBV + 1#64, ()) mN (sub_step1_lt hj1 hjLt)
        ⟨gN, hmN, hgNL, hj1 ▸ hcLe, hj1 ▸ hjLt⟩
    clear hJcnt
    fsteps_straight
    refine wp_ld_i8 assignPtr assignBs jBV.toNat
      (fperm% hmL : (array (t := i8) assignPtr assignBs ⋆ _) mL) (addr_i8_arg assignPtr jBV)
      (Nat.lt_of_lt_of_le hjLt hassLe) ?_
    fsteps_straight
    fguard => _ _
    · fsteps_straight
      refine wp_ld_f64 cjPtr cjWs jBV.toNat
        (fperm% hmL : (array64 cjPtr cjWs ⋆ _) mL) (addr_mul8_arg cjPtr jBV)
        (hcjL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_ld_f64 lam0Ptr lam0Ws jBV.toNat
        (fperm% hmL : (array64 lam0Ptr lam0Ws ⋆ _) mL) (addr_mul8_arg lam0Ptr jBV)
        (hlamL.symm ▸ hjLt) ?_
      fsteps_straight
      apply wp_unroll_group; intro Jin hJin
      have hStepIn : ∀ (cN : BitVec 64) (mN : Mem 64) (gN : List (BitVec 64)),
          (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
            array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN →
          gN.length = p → cN.toNat ≤ jBV.toNat + 1 → Jin (cN, ()) mN :=
        fun cN mN gN hmN hgNL hcLe =>
        hJin (cN, ()) mN (by fsteps_straight; exact hStepCnt cN mN gN hmN hgNL hcLe)
      clear hJin
      fsteps_straight
      fguard => _ _
      · fsteps_straight
        fguard => _ _
        · fsteps_straight
          refine wp_st_f64 gPtr gCur cntBV.toNat
            (fperm% hmL : (array64 gPtr gCur ⋆ _) mL) (addr_mul8_arg gPtr cntBV)
            (hgCurL.symm ▸ Nat.lt_of_le_of_lt hcntLeJ hjLt) fun m1 hm1 => ?_
          fsteps_straight
          exact hStepIn (cntBV + 1#64) m1 _ (fperm% hm1) (by simp [hgCurL])
            (hc1 ▸ Nat.add_le_add_right hcntLeJ 1)
        · fsteps_straight; exact hStepIn cntBV mL gCur hmL hgCurL (Nat.le_succ_of_le hcntLeJ)
      · fsteps_straight; exact hStepIn cntBV mL gCur hmL hgCurL (Nat.le_succ_of_le hcntLeJ)
    · fsteps_straight; exact hStepCnt cntBV mL gCur hmL hgCurL (Nat.le_succ_of_le hcntLeJ)
  · -- Exit collect loop (`j = p`): check `cnt <= r` then Quickselect
    have hcntLe : cntBV.toNat ≤ p := Nat.le_trans hcntLeJ hjLe
    fsteps_straight
    fguard => _ hrLt
    · fsteps_straight; exact hQ 0#64 gCur mL hgCurL hmL
    · fsteps_straight
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (loBV, hiBV, iterBV, ()) mQ =>
          ∃ gW : List (BitVec 64),
            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
              array64 cjPtr cjWs ⋆ array64 gPtr gW ⋆ R) mQ ∧
            gW.length = p ∧ loBV.toNat ≤ rBV.toNat ∧ rBV.toNat < hiBV.toNat ∧
            hiBV.toNat ≤ cntBV.toNat ∧ iterBV.toNat ≤ cntBV.toNat)
        (fun (_, _, iterBV, ()) _ => cntBV.toNat - iterBV.toNat)
        (fun Jq hJq => by
          fsteps_straight; apply hJq
          exact ⟨gCur, hmL, hgCurL, Nat.zero_le _, hrLt, Nat.le_refl _, Nat.zero_le _⟩)
        (fun Jq (loBV, hiBV, iterBV, ()) mQ hinvQ ihQ => ?_)
      rcases hinvQ with ⟨gW, hmQ, hgWL, hloLeR, hrLtHi, hhiLeCnt, hiterLe⟩
      have hloLtHi : loBV.toNat < hiBV.toNat := Nat.lt_of_le_of_lt hloLeR hrLtHi
      have hhiLeP : hiBV.toNat ≤ p := Nat.le_trans hhiLeCnt hcntLe
      have hhiPos : 0 < hiBV.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hloLtHi
      have hhiM1 : (hiBV - 1#64).toNat = hiBV.toNat - 1 := bv64_sub1_toNat hhiPos
      have hhiM1Lt : (hiBV - 1#64).toNat < p :=
        Nat.lt_of_lt_of_le (hhiM1 ▸ Nat.sub_lt hhiPos (by decide)) hhiLeP
      fsteps_straight
      apply wp_unroll_group; intro Jex hJex
      have hExit : Jex () mQ := by
        apply hJex () mQ; fsteps_straight
        refine wp_ld_f64 gPtr gW rBV.toNat
          (fperm% hmQ : (array64 gPtr gW ⋆ _) mQ) (addr_mul8_arg gPtr rBV)
          (hgWL.symm ▸ Nat.lt_of_lt_of_le hrLt hcntLe) ?_
        fsteps_straight
        fguard => _ _
        · fsteps_straight
          fguard => _ _
          · fsteps_straight; exact hQ _ gW mQ hgWL hmQ
          · fsteps_straight; exact hQ 0#64 gW mQ hgWL hmQ
        · fsteps_straight; exact hQ 0#64 gW mQ hgWL hmQ
      clear hJex
      fsteps_straight
      fguard => _ _
      rotate_left 1
      · exact hExit
      fsteps_straight
      fguard => hiterLt _
      rotate_left 1
      · exact hExit
      fsteps_straight
      have hmidLt : (loBV + ((hiBV - loBV) >>> 1)).toNat < p :=
        Nat.lt_of_lt_of_le (mid_in_range hloLtHi) hhiLeP
      refine wp_ld_f64 gPtr gW (loBV + ((hiBV - loBV) >>> 1)).toNat
        (fperm% hmQ : (array64 gPtr gW ⋆ _) mQ) (addr_mul8_arg gPtr _) (hgWL.symm ▸ hmidLt) ?_
      fsteps_straight
      refine wp_ld_f64 gPtr gW (hiBV - 1#64).toNat
        (fperm% hmQ : (array64 gPtr gW ⋆ _) mQ) (addr_mul8_arg gPtr _) (hgWL.symm ▸ hhiM1Lt) ?_
      fsteps_straight
      refine wp_st_f64 gPtr gW (loBV + ((hiBV - loBV) >>> 1)).toNat
        (fperm% hmQ : (array64 gPtr gW ⋆ _) mQ) (addr_mul8_arg gPtr _) (hgWL.symm ▸ hmidLt)
        fun m1 hm1 => ?_
      fsteps_straight
      refine wp_st_f64 gPtr _ (hiBV - 1#64).toNat hm1 (addr_mul8_arg gPtr _)
        (by simp [hgWL]; exact hhiM1Lt) fun m2 hm2 => ?_
      fsteps_straight
      -- Inner partition loop `while (k + 1 < hi)`
      refine wp_loop_inv (ts := [i64, i64])
        (fun (storeBV, kBV, ()) mP =>
          ∃ gP : List (BitVec 64),
            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
              array64 cjPtr cjWs ⋆ array64 gPtr gP ⋆ R) mP ∧
            gP.length = p ∧ loBV.toNat ≤ storeBV.toNat ∧
            storeBV.toNat ≤ kBV.toNat ∧ kBV.toNat < hiBV.toNat)
        (fun (_, kBV, ()) _ => hiBV.toNat - kBV.toNat)
        (fun Jp hJp => by
          fsteps_straight; apply hJp
          exact ⟨_, fperm% hm2, by simp [hgWL], Nat.le_refl _, Nat.le_refl _, hloLtHi⟩)
        (fun Jp (storeBV, kBV, ()) mP hinvP ihP => ?_)
      rcases hinvP with ⟨gP, hmP, hgPL, hloLeS, hsLeK, hkLtHi⟩
      have hk1 : (kBV + 1#64).toNat = kBV.toNat + 1 :=
        bv64_add1_of_lt_maxP hpM (Nat.lt_of_lt_of_le hkLtHi hhiLeP)
      have hs1 : (storeBV + 1#64).toNat = storeBV.toNat + 1 :=
        bv64_add1_of_lt_maxP hpM (Nat.lt_of_le_of_lt hsLeK (Nat.lt_of_lt_of_le hkLtHi hhiLeP))
      fsteps_straight
      fguard => hk1Lt0 _
      · have hk1Lt : kBV.toNat + 1 < hiBV.toNat := hk1 ▸ hk1Lt0
        fsteps_straight
        apply wp_unroll_group; intro Jps hJps
        have hPartStep : ∀ (sN : BitVec 64) (mN : Mem 64) (gN : List (BitVec 64)),
            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
              array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN →
            gN.length = p → loBV.toNat ≤ sN.toNat → sN.toNat ≤ kBV.toNat + 1 →
            Jps (sN, ()) mN := by
          intro sN mN gN hmN hgNL h1 h2
          apply hJps (sN, ()) mN; fsteps_straight
          exact ihP (sN, kBV + 1#64, ()) mN (sub_step1_lt hk1 hkLtHi)
            ⟨gN, hmN, hgNL, h1, hk1 ▸ h2, hk1 ▸ hk1Lt⟩
        clear hJps
        fsteps_straight
        have hkLtP : kBV.toNat < p := Nat.lt_of_lt_of_le hkLtHi hhiLeP
        have hsLtP : storeBV.toNat < p := Nat.lt_of_le_of_lt hsLeK hkLtP
        refine wp_ld_f64 gPtr gP kBV.toNat
          (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr kBV) (hgPL.symm ▸ hkLtP) ?_
        fsteps_straight
        fguard => _ _
        · fsteps_straight
          refine wp_ld_f64 gPtr gP storeBV.toNat
            (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr storeBV)
            (hgPL.symm ▸ hsLtP) ?_
          fsteps_straight
          refine wp_ld_f64 gPtr gP kBV.toNat
            (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr kBV) (hgPL.symm ▸ hkLtP) ?_
          fsteps_straight
          refine wp_st_f64 gPtr gP storeBV.toNat
            (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr storeBV) (hgPL.symm ▸ hsLtP)
            fun m3 hm3 => ?_
          fsteps_straight
          refine wp_st_f64 gPtr _ kBV.toNat hm3 (addr_mul8_arg gPtr kBV)
            (by simp [hgPL]; exact hkLtP) fun m4 hm4 => ?_
          fsteps_straight
          exact hPartStep (storeBV + 1#64) m4 _ (fperm% hm4) (by simp [hgPL])
            (hs1 ▸ Nat.le_succ_of_le hloLeS) (hs1 ▸ Nat.add_le_add_right hsLeK 1)
        · fsteps_straight; exact hPartStep storeBV mP gP hmP hgPL hloLeS (Nat.le_succ_of_le hsLeK)
      · -- Exit partition loop: swap `g[hi - 1]` and `g[store]`
        have hsLtHi : storeBV.toNat < hiBV.toNat := Nat.lt_of_le_of_lt hsLeK hkLtHi
        have hsLtP : storeBV.toNat < p := Nat.lt_of_lt_of_le hsLtHi hhiLeP
        have hit1 : (iterBV + 1#64).toNat = iterBV.toNat + 1 :=
          bv64_add1_of_lt_maxP hpM (Nat.lt_of_lt_of_le hiterLt hcntLe)
        fsteps_straight
        refine wp_ld_f64 gPtr gP storeBV.toNat
          (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr storeBV)
          (hgPL.symm ▸ hsLtP) ?_
        fsteps_straight
        refine wp_st_f64 gPtr gP (hiBV - 1#64).toNat
          (fperm% hmP : (array64 gPtr gP ⋆ _) mP) (addr_mul8_arg gPtr _) (hgPL.symm ▸ hhiM1Lt)
          fun m3 hm3 => ?_
        fsteps_straight
        refine wp_st_f64 gPtr _ storeBV.toNat hm3 (addr_mul8_arg gPtr storeBV)
          (by simp [hgPL]; exact hsLtP) fun m4 hm4 => ?_
        fsteps_straight
        apply wp_unroll_group; intro Jrg hJrg
        have hRangeStep : ∀ (loN hiN : BitVec 64),
            loN.toNat ≤ rBV.toNat → rBV.toNat < hiN.toNat → hiN.toNat ≤ cntBV.toNat →
            Jrg (loN, hiN, ()) m4 := by
          intro loN hiN h1 h2 h3
          apply hJrg (loN, hiN, ()) m4; fsteps_straight
          exact ihQ (loN, hiN, iterBV + 1#64, ()) m4 (sub_step1_lt hit1 hiterLt)
            ⟨_, fperm% hm4, by simp [hgPL], h1, h2, h3, hit1 ▸ hiterLt⟩
        clear hJrg
        fsteps_straight
        fguard => heqR hneR
        · fsteps_straight
          have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 := bv64_add1_of_lt_bv hrLt
          rw [heqR]
          exact hRangeStep rBV (rBV + 1#64) (Nat.le_refl _) (hr1 ▸ Nat.lt_succ_self _)
            (hr1 ▸ hrLt)
        · fsteps_straight
          apply wp_unroll_group; intro Jrg2 hJrg2
          have hRangeStep2 : ∀ (loN hiN : BitVec 64),
              loN.toNat ≤ rBV.toNat → rBV.toNat < hiN.toNat → hiN.toNat ≤ cntBV.toNat →
              Jrg2 (loN, hiN, ()) m4 := fun loN hiN h1 h2 h3 =>
            hJrg2 (loN, hiN, ()) m4 (by fsteps_straight; exact hRangeStep loN hiN h1 h2 h3)
          clear hJrg2
          fsteps_straight
          fguard => hsLtR hsGeR
          · fsteps_straight
            exact hRangeStep2 (storeBV + 1#64) hiBV (hs1 ▸ hsLtR) hrLtHi hhiLeCnt
          · fsteps_straight
            have hsNeR : storeBV.toNat ≠ rBV.toNat := fun h => hneR (BitVec.eq_of_toNat_eq h)
            have hsGtR : rBV.toNat < storeBV.toNat :=
              Nat.lt_of_le_of_ne hsGeR (Ne.symm hsNeR)
            exact hRangeStep2 loBV storeBV hloLeR hsGtR
              (Nat.le_trans (Nat.le_of_lt hsLtHi) hhiLeCnt)

/-! ## 3. `bwen_l0_card_node_dual_lower_wp` -/

private theorem card_ndl_ret_err_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {stPtr : BitVec 64} {st0 : BwenL0CardStateStruct} {c : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64} {errCode : BitVec 64}
    (hm : (array64 stPtr (cardStateWords st0 c) ⋆ R) m)
    (hQ : ∀ m', (array64 stPtr
        (cardStateWords st0 { c with D_lo := ivNInfBits, errCode := errCode }) ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var stPtr, Arg.imm 64, ()) }
        fun p => .store (t := i64) (Arg.imm errCode) (Arg.var p.fst)
          (.let_ { sig := [i64], code := OpCode.bitcast i64 f64 (by decide),
                   args := (Arg.imm 18442240474082181120, ()) }
            fun p => .store (t := f64) (Arg.var p.fst) (Arg.var stPtr)
              (.ret (Arg.imm false, ())))) m := by
  fsteps_straight
  refine wp_st_i64_eq stPtr (cardStateWords st0 c)
    (cardStateWords st0 { c with errCode := errCode })
    8 hm rfl (cardStateWords_lt st0 c 8 (by decide))
    (cardStateWords_set_err st0 c errCode) fun _ hm1 => ?_
  fsteps_straight
  refine wp_st_f64_eq stPtr _
    (cardStateWords st0 { c with D_lo := ivNInfBits, errCode := errCode })
    0 hm1 (addr_base_arg stPtr) (cardStateWords_lt st0 _ 0 (by decide))
    (cardStateWords_set_dlo st0 _ ivNInfBits) fun _ hm2 => ?_
  fsteps_straight
  exact hQ _ hm2

private theorem ndl_epilogue_cert {P : UnifiedProb} {lam0 : RVec P.p}
    {thetaWs cjWs : List (BitVec 64)} {curBs : List (BitVec 8)}
    {kBV k1BV muBit dualFitLo flLo cjHi rMuHi subHi baseLo dLoBit : BitVec 64}
    (hPpMax : P.p ≤ l0CardMaxP) (hkLe : kBV.toNat ≤ P.p) (hk1LeK : k1BV.toNat ≤ kBV.toNat)
    (hk1EqFull : k1BV.toNat = nodeFixed1Count (decodeAssign P.p curBs))
    (hConj : ConjBounds P (decodeAssign P.p curBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs)
    (hMuF : f64IsFinite muBit = true) (hMuNN : 0 ≤ f64ValRat muBit)
    (hDualFitLe : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hFlLe : f64ValRat flLo ≤
      rangeSum 0 P.p (fun k : Fin P.p => if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0))
    (hCjGe : rangeSum 0 P.p (fun k : Fin P.p =>
      match decodeAssign P.p curBs k with
      | .fixed0 => 0
      | .fixed1 => f64ValRat (cjWs.getD k.val 0#64)
      | .undec => max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - f64ValRat muBit)) ≤
      f64ValRat cjHi)
    (hrMuF : f64IsFinite rMuHi = true) (hdLoF : f64IsFinite dLoBit = true)
    (hMul : f64IsFinite rMuHi = true →
      f64IsFinite (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64
        ((kBV - k1BV).toNat : Int))) = true ∧ f64IsFinite muBit = true ∧
      f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64
        ((kBV - k1BV).toNat : Int))) * f64ValRat muBit ≤ f64ValRat rMuHi)
    (hAddSub : f64IsFinite subHi = true → f64IsFinite cjHi = true ∧ f64IsFinite rMuHi = true ∧
      f64ValRat cjHi + f64ValRat rMuHi ≤ f64ValRat subHi)
    (hAddBase : f64IsFinite baseLo = true → f64IsFinite dualFitLo = true ∧ f64IsFinite flLo = true ∧
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo)
    (hSubD : f64IsFinite dLoBit = true → f64IsFinite baseLo = true ∧ f64IsFinite subHi = true ∧
      f64ValRat dLoBit ≤ f64ValRat baseLo - f64ValRat subHi) :
    f64IsFinite dLoBit = true ∧ f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
    L0CardNodeDualCert P lam0 (decodeAssign P.p curBs) kBV.toNat
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (cjWs.getD j.val 0#64)) := by
  have hrSub : (kBV - k1BV).toNat = kBV.toNat - k1BV.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hk1LeK)
  have hrLt53 : kBV.toNat - k1BV.toNat < 2 ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hkLe hPpMax)) (by decide)
  have hrExact := uitofp64_exact_lt_2_53 (kBV.toNat - k1BV.toNat) hrLt53
  obtain ⟨hBaseF, hSubF, hSubDLe⟩ := hSubD hdLoF
  obtain ⟨_, _, hBaseLe⟩ := hAddBase hBaseF
  obtain ⟨_, _, hSubGe⟩ := hAddSub hSubF
  obtain ⟨_, _, hMulGe⟩ := hMul hrMuF
  have hrEq : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64
      ((kBV - k1BV).toNat : Int))) =
      ((kBV.toNat - nodeFixed1Count (decodeAssign P.p curBs) : Nat) : Rat) := by
    rw [hrSub, ← hk1EqFull]; exact hrExact.2
  rw [hrEq] at hMulGe
  have hFlFull : finSum (fun k : Fin P.p =>
      if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0) =
      rangeSum 0 P.p (fun k : Fin P.p =>
        if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  have hCjFull : finSum (fun k : Fin P.p =>
      match decodeAssign P.p curBs k with
      | .fixed0 => 0
      | .fixed1 => f64ValRat (cjWs.getD k.val 0#64)
      | .undec => max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - f64ValRat muBit)) =
      rangeSum 0 P.p (fun k : Fin P.p =>
        match decodeAssign P.p curBs k with
        | .fixed0 => 0
        | .fixed1 => f64ValRat (cjWs.getD k.val 0#64)
        | .undec => max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - f64ValRat muBit)) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  refine ⟨hdLoF, hMuF, hMuNN, fun k hk => (hConj k hk).2, hMuNN, hk1EqFull ▸ hk1LeK, ?_⟩
  have hres := ndl_final_bound_alg hSubDLe hBaseLe hSubGe hMulGe hDualFitLe hFlLe hCjGe
  rw [← hFlFull, ← hCjFull] at hres
  exact hres

public theorem bwen_l0_card_node_dual_lower_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenL0CardNodeDualLowerSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, kBV, muBit, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, cjWs, curBs, st0, R, hm, hVal, hL0Val,
      hlamLen, hthetaLen, hcjLen, hcurLen, _hcurLt, hkLe, hlamVal, hThetaFin, hConj, hQ⟩
  unfold Func.wp bwen_l0_card_node_dual_lower_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let assign := decodeAssign P.p curBs
  let μ : Rat := f64ValRat muBit
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
      f64ValRat (pb.yWs.getD i.val 0#64) = P.y i :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRetErr : ∀ (c : BwenCertOutStruct) (e : BitVec 64) (mE : Mem 64),
      (array64 stPtr (cardStateWords st0 { c with D_lo := ivNInfBits, errCode := e }) ⋆
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
         array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) mE →
      Q (false, ()) mE := by
    intro c e mE hmE
    refine hQ false { c with D_lo := ivNInfBits, errCode := e } mE ?_ (fun h => nomatch h)
    rw [cardStateMem_eq_words]; exact fperm% hmE
  have hmProb : (array64 probPtr ps.toWords ⋆
      (probBufTail ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
    rw [probMem_split_head] at hm; exact fperm% hm
  have hmSt0 : (array64 stPtr (cardStateWords st0 st0.cert) ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
       array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
    rw [cardStateMem_eq_words] at hm; exact fperm% hm
  fsteps_straight
  refine wp_ld_i64_eq probPtr ps.toWords 0 ps.n hmProb (addr_base_arg probPtr)
    (probWords_lt ps 0 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq probPtr ps.toWords 1 ps.p hmProb rfl (probWords_lt ps 1 (by decide)) rfl ?_
  fsteps_straight
  apply wp_unroll_group; intro Jerr0 hJerr0
  have hErr0 : Jerr0 () mem := by
    apply hJerr0 () mem; fsteps_straight
    exact card_ndl_ret_err_wp hmSt0 (hRetErr st0.cert bwenErrDualNonfin)
  clear hJerr0
  fsteps_straight
  fguard => hMuF0 _
  rotate_left 1
  · exact hErr0
  fsteps_straight
  fguard => hMuGe0 _
  rotate_left 1
  · exact hErr0
  have hMuF : f64IsFinite muBit = true := (f64IsFinite_iff_expMask _).mpr hMuF0
  have hMuNN : 0 ≤ f64ValRat muBit := (fcmpLeaf_ge_zero_iff hMuF).mp hMuGe0
  fsteps_straight
  refine wp_ld_i64_eq probPtr ps.toWords 4 ps.pY hmProb rfl (probWords_lt ps 4 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr (cardStateWords st0 st0.cert) 12 st0.pThetaCand hmSt0 rfl
    (cardStateWords_lt st0 st0.cert 12 (by decide)) rfl ?_
  fsteps_straight
  have hmDot :
      (cell64 (stPtr + 32#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 40#64) st0.cert.tmp_hi ⋆
        (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
         array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode] ⋆
         array64 (stPtr + 72#64)
           [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
            st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
            st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
         ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
         array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
         array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
    rw [cardStateMem_split_cert, bwenCertOutMem_split_tmp] at hm; exact fperm% hm
  have hDotRead : ∀ mR,
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
       array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode] ⋆
       array64 (stPtr + 72#64)
         [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
       ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
       array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
       array (t := i8) st0.pCurAssign curBs ⋆ R) mR →
      (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
      (∃ Rb, (array64 st0.pThetaCand thetaWs ⋆ Rb) mR) := by
    intro mR hmR
    refine ⟨?_, ⟨_, fperm% hmR⟩⟩
    unfold ProbMem BwenProbMem at hmR; exact ⟨_, fperm% hmR⟩
  refine head_wp_call (vs := (ps.pY, st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
    (hDot _ mem _ X ⟨pb.yWs, thetaWs, st0.cert.tmp_lo, st0.cert.tmp_hi, _, hmDot, hDotRead,
      hPn.symm ▸ hYLen, hPn.symm ▸ hthetaLen, Nat.lt_of_le_of_lt (hPn.symm ▸ hPnMax) (by decide),
      fun okDot ytLo ytHi m1 hm1 hokDot => ?_⟩)
  let c1 : BwenCertOutStruct := { st0.cert with tmp_lo := ytLo, tmp_hi := ytHi }
  have hm1St : (array64 stPtr (cardStateWords st0 c1) ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
       array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
    rw [← cardStateMem_eq_words, cardStateMem_split_cert, bwenCertOutMem_split_tmp]
    exact fperm% hm1
  fsteps_straight
  fguard => hokDotT _
  rotate_left 1
  · fsteps_straight; exact card_ndl_ret_err_wp hm1St (hRetErr c1 bwenErrDualNonfin)
  obtain ⟨hytLoF, _, _, hytLe, _⟩ := hokDot hokDotT
  rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hytLe
  fsteps_straight
  refine wp_ld_f64_eq stPtr (cardStateWords st0 c1) 4 ytLo hm1St rfl
    (cardStateWords_lt st0 c1 4 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr (cardStateWords st0 c1) 12 st0.pThetaCand hm1St rfl
    (cardStateWords_lt st0 c1 12 (by decide)) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
    (hNorm _ m1 _ X ⟨thetaWs, ytLo, ytHi, _, (fperm% hm1 : (cell64 (stPtr + 32#64) ytLo ⋆
      cell64 (stPtr + 40#64) ytHi ⋆ array64 st0.pThetaCand thetaWs ⋆ _) m1),
      hPn.symm ▸ hthetaLen, Nat.lt_of_le_of_lt (hPn.symm ▸ hPnMax) (by decide),
      fun okNorm ttLo ttHi m2 hm2 hokNorm => ?_⟩)
  let c2 : BwenCertOutStruct := { st0.cert with tmp_lo := ttLo, tmp_hi := ttHi }
  have hm2St : (array64 stPtr (cardStateWords st0 c2) ⋆
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
       array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) m2 := by
    rw [← cardStateMem_eq_words, cardStateMem_split_cert, bwenCertOutMem_split_tmp]
    exact fperm% hm2
  fsteps_straight
  fguard => hokNormT _
  rotate_left 1
  · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
  obtain ⟨_, httHiF, _, _, _, httGe⟩ := hokNorm hokNormT
  rw [normSq_congr_dim hPn thetaWs] at httGe
  fsteps_straight
  refine wp_ld_f64_eq stPtr (cardStateWords st0 c2) 5 ttHi hm2St rfl
    (cardStateWords_lt st0 c2 5 (by decide)) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (0x3fe0000000000000#64, ttHi, ())) rfl
    (hMulHi _ m2 _ X fun halfTtHi hHalfMul => ?_)
  fsteps_straight
  refine head_wp_call (vs := (ytLo, halfTtHi, ())) rfl
    (hSubLo _ m2 _ X fun dualFitLo hFitSub => ?_)
  fsteps_straight
  fguard => hFitF0 _
  rotate_left 1
  · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
  have hFitF : f64IsFinite dualFitLo = true := (f64IsFinite_iff_expMask _).mpr hFitF0
  obtain ⟨_, hHalfF, hFitLe⟩ := hFitSub hFitF
  obtain ⟨_, _, hHalfGe⟩ := hHalfMul hHalfF
  change f64ValRat 0x3fe0000000000000#64 * f64ValRat ttHi ≤ f64ValRat halfTtHi at hHalfGe
  rw [f64ValRat_half] at hHalfGe
  have hDualFitLe : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ :=
    ndl_fit_bound_alg hFitLe hHalfGe hytLe httGe
  fsteps_straight
  -- Main loop over `j = 0..p-1` accumulating `fixed_lam0_lo`, `conj_hi`, `k1`
  refine wp_loop_inv_same (ts := [f64, f64, i64, i64])
    (fun (flLo, cjHi, k1BV, j, ()) =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      k1BV.toNat =
        finCount (fun k : Fin P.p => (decide (k.val < j.toNat)) && (assign k == .fixed1)) ∧
      k1BV.toNat ≤ j.toNat ∧
      f64ValRat flLo ≤
        rangeSum 0 j.toNat (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) ∧
      rangeSum 0 j.toNat (fun k : Fin P.p =>
        match assign k with
        | .fixed0 => 0
        | .fixed1 => C k
        | .undec => max 0 (C k - lam0 k - μ)) ≤ f64ValRat cjHi)
    (fun (_, _, _, j, ()) => P.p - j.toNat)
    (fun Jt hJt => by
      fsteps_straight; apply hJt
      refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
        (finCount_range_zero _).symm, Nat.le_refl _, ?_, ?_⟩
      · change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; unfold rangeSum
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
        exact Rat.le_refl
      · change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]; unfold rangeSum
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
        exact Rat.le_refl)
    (fun Jt (flLo, cjHi, k1BV, j, ()) hinvL ihL => ?_)
  rcases hinvL with ⟨hjLe, hFlF, hCjF, hk1Eq, hk1Le, hFlLe, hCjGe⟩
  fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < P.p := hPp ▸ hjLt0
    have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
      bv64_add1_of_lt_maxP (hPp ▸ hPpMax) (hPp.symm ▸ hjLt)
    have hk1_1 : (k1BV + 1#64).toNat = k1BV.toNat + 1 :=
      bv64_add1_of_lt_maxP (hPp ▸ hPpMax) (Nat.lt_of_le_of_lt hk1Le (hPp.symm ▸ hjLt))
    have hjCur : j.toNat < curBs.length := Nat.lt_of_lt_of_le hjLt hcurLen
    have hCurJ : curBs[j.toNat]'hjCur = curBs.getD j.toNat 0#8 :=
      getElem_eq_getD curBs 0#8 hjCur rfl
    have hCjJ : cjWs[j.toNat]'(hcjLen.symm ▸ hjLt) = cjWs.getD j.toNat 0#64 :=
      getElem_eq_getD cjWs 0#64 (hcjLen.symm ▸ hjLt) rfl
    have hLamJ : lam0Ws[j.toNat]'(hlamLen.symm ▸ hjLt) = lam0Ws.getD j.toNat 0#64 :=
      getElem_eq_getD lam0Ws 0#64 (hlamLen.symm ▸ hjLt) rfl
    have hlV : f64ValRat (lam0Ws[j.toNat]'(hlamLen.symm ▸ hjLt)) = lam0 ⟨j.toNat, hjLt⟩ := by
      rw [hLamJ]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
    have hcV : f64ValRat (cjWs[j.toNat]'(hcjLen.symm ▸ hjLt)) = C ⟨j.toNat, hjLt⟩ := by
      dsimp only [C]; rw [hCjJ]
    fsteps_straight
    refine wp_ld_i64_eq stPtr (cardStateWords st0 c2) 17 st0.pCurAssign hm2St rfl
      (cardStateWords_lt st0 c2 17 (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i8 st0.pCurAssign curBs j.toNat
      (fperm% hm2St : (array (t := i8) st0.pCurAssign curBs ⋆ _) m2)
      (addr_i8_arg st0.pCurAssign j) hjCur ?_
    fsteps_straight
    apply wp_unroll_group; intro Jstep hJstep
    have hStepOk : ∀ (flN cjN k1N : BitVec 64),
        k1N.toNat =
          finCount (fun k : Fin P.p => (decide (k.val < j.toNat + 1)) && (assign k == .fixed1)) →
        k1N.toNat ≤ j.toNat + 1 →
        (f64IsFinite flN = true → f64ValRat flN ≤ rangeSum 0 (j.toNat + 1)
          (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0)) →
        (f64IsFinite cjN = true → rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
          match assign k with
          | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) ≤
          f64ValRat cjN) →
        Jstep (flN, cjN, k1N, ()) m2 := by
      intro flN cjN k1N hk1N hk1Nle hFlN hCjN
      apply hJstep (flN, cjN, k1N, ()) m2; fsteps_straight
      apply wp_unroll_group; intro Jerr hJerr
      have hErrJ : Jerr () m2 := by
        apply hJerr () m2; fsteps_straight
        exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
      clear hJerr
      fsteps_straight
      fguard => hfn0 _
      rotate_left 1
      · exact hErrJ
      fsteps_straight
      fguard => hcn0 _
      rotate_left 1
      · exact hErrJ
      fsteps_straight
      have hfn : f64IsFinite flN = true := (f64IsFinite_iff_expMask _).mpr hfn0
      have hcn : f64IsFinite cjN = true := (f64IsFinite_iff_expMask _).mpr hcn0
      exact ihL (flN, cjN, k1N, j + 1#64, ()) (sub_step1_lt hj1 hjLt)
        ⟨hj1 ▸ hjLt, hfn, hcn, hj1 ▸ hk1N, hj1 ▸ hk1Nle, hj1 ▸ hFlN hfn, hj1 ▸ hCjN hcn⟩
    clear hJstep
    fsteps_straight
    fguard => hf1z hne2z
    · -- `s == FIXED1` (2u)
      have hf1 : curBs[j.toNat]'hjCur = 2#8 := (bv8_zext32_eq_iff _ 2 (by decide)).mp hf1z
      have hassF1 : assign ⟨j.toNat, hjLt⟩ = .fixed1 := by
        dsimp only [assign, decodeAssign]; rw [← hCurJ, hf1]; rfl
      fsteps_straight
      refine wp_ld_i64_eq stPtr (cardStateWords st0 c2) 15 st0.pCjBuf hm2St rfl
        (cardStateWords_lt st0 c2 15 (by decide)) rfl ?_
      fsteps_straight
      refine wp_ld_f64 st0.pCjBuf cjWs j.toNat
        (fperm% hm2St : (array64 st0.pCjBuf cjWs ⋆ _) m2) (addr_mul8_arg st0.pCjBuf j)
        (hcjLen.symm ▸ hjLt) ?_
      fsteps_straight
      fguard => _ _
      rotate_left 1
      · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
      fsteps_straight
      refine wp_ld_f64 lam0Ptr lam0Ws j.toNat
        (fperm% hm2St : (array64 lam0Ptr lam0Ws ⋆ _) m2) (addr_mul8_arg lam0Ptr j)
        (hlamLen.symm ▸ hjLt) ?_
      fsteps_straight
      refine head_wp_call (vs := (flLo, lam0Ws[j.toNat]'(hlamLen.symm ▸ hjLt), ())) rfl
        (hAddLo _ m2 _ X fun flN hAddL => ?_)
      fsteps_straight
      refine head_wp_call (vs := (cjHi, cjWs[j.toNat]'(hcjLen.symm ▸ hjLt), ())) rfl
        (hAddHi _ m2 _ X fun cjN hAddH => ?_)
      fsteps_straight
      refine hStepOk flN cjN (k1BV + 1#64) ?_ (hk1_1 ▸ Nat.add_le_add_right hk1Le 1)
        (fun hflNF => ?_) (fun hcjNF => ?_)
      · rw [hk1_1, hk1Eq, finCount_range_step _ hjLt, hassF1]; rfl
      · obtain ⟨_, _, hle⟩ := hAddL hflNF
        rw [rangeSum_step (Nat.zero_le _) hjLt, hassF1]; simp only [↓reduceIte]
        exact Rat.le_trans hle (hlV ▸ rat_add_le_add hFlLe Rat.le_refl)
      · obtain ⟨_, _, hle⟩ := hAddH hcjNF
        rw [rangeSum_step (Nat.zero_le _) hjLt, hassF1]
        exact Rat.le_trans (hcV ▸ rat_add_le_add hCjGe Rat.le_refl) hle
    · -- `s != FIXED1`
      have hne2 : curBs[j.toNat]'hjCur ≠ 2#8 := fun h =>
        hne2z ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h)
      have hneF1 : assign ⟨j.toNat, hjLt⟩ ≠ .fixed1 := by
        dsimp only [assign, decodeAssign]; rw [← hCurJ]; unfold decodeNodeState
        by_cases h1 : curBs[j.toNat]'hjCur = 1#8
        · rw [ite_eq_left h1]; intro h; cases h
        · rw [ite_eq_right h1, ite_eq_right hne2]; intro h; cases h
      have hbeqF1 : (assign ⟨j.toNat, hjLt⟩ == .fixed1) = false :=
        Bool.eq_false_iff.mpr fun h => hneF1 (beq_iff_eq.mp h)
      fsteps_straight
      apply wp_unroll_group; intro J2 hJ2
      have hJ2Ok : ∀ cjN : BitVec 64,
          (f64IsFinite cjN = true → rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
            match assign k with
            | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) ≤
            f64ValRat cjN) → J2 (cjN, ()) m2 := by
        intro cjN hCjN
        apply hJ2 (cjN, ()) m2; fsteps_straight
        refine hStepOk flLo cjN k1BV ?_ (Nat.le_succ_of_le hk1Le) (fun _ => ?_) hCjN
        · rw [hk1Eq, finCount_range_step _ hjLt, hbeqF1]; rfl
        · rw [rangeSum_step (Nat.zero_le _) hjLt, ite_eq_right hneF1, Rat.add_zero]; exact hFlLe
      clear hJ2
      fsteps_straight
      fguard => hne1z hf0z
      · -- `s != FIXED0` (`UNDEC`)
        have hne1 : curBs[j.toNat]'hjCur ≠ 1#8 := fun h =>
          hne1z ((bv8_zext32_eq_iff _ 1 (by decide)).mpr h)
        have hassU : assign ⟨j.toNat, hjLt⟩ = .undec := by
          dsimp only [assign, decodeAssign]; rw [← hCurJ]; unfold decodeNodeState
          rw [ite_eq_right hne1, ite_eq_right hne2]
        fsteps_straight
        refine wp_ld_i64_eq stPtr (cardStateWords st0 c2) 15 st0.pCjBuf hm2St rfl
          (cardStateWords_lt st0 c2 15 (by decide)) rfl ?_
        fsteps_straight
        refine wp_ld_f64 st0.pCjBuf cjWs j.toNat
          (fperm% hm2St : (array64 st0.pCjBuf cjWs ⋆ _) m2) (addr_mul8_arg st0.pCjBuf j)
          (hcjLen.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_ld_f64 lam0Ptr lam0Ws j.toNat
          (fperm% hm2St : (array64 lam0Ptr lam0Ws ⋆ _) m2) (addr_mul8_arg lam0Ptr j)
          (hlamLen.symm ▸ hjLt) ?_
        fsteps_straight
        refine head_wp_call (vs := (lam0Ws[j.toNat]'(hlamLen.symm ▸ hjLt), muBit, ())) rfl
          (hAddLo _ m2 _ X fun shiftLo hShiftAdd => ?_)
        fsteps_straight
        apply wp_unroll_group; intro JerrU hJerrU
        have hErrU : JerrU () m2 := by
          apply hJerrU () m2; fsteps_straight
          exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
        clear hJerrU
        fsteps_straight
        fguard => _ _
        rotate_left 1
        · exact hErrU
        fsteps_straight
        fguard => hshF0 _
        rotate_left 1
        · exact hErrU
        have hshF : f64IsFinite shiftLo = true := (f64IsFinite_iff_expMask _).mpr hshF0
        obtain ⟨_, _, hshLe⟩ := hShiftAdd hshF
        fsteps_straight
        refine head_wp_call (vs := (cjWs[j.toNat]'(hcjLen.symm ▸ hjLt), shiftLo, ())) rfl
          (hSubHi _ m2 _ X fun diffHi hDiffSub => ?_)
        fsteps_straight
        fguard => hdifF0 _
        rotate_left 1
        · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
        have hdifF : f64IsFinite diffHi = true := (f64IsFinite_iff_expMask _).mpr hdifF0
        obtain ⟨_, _, hdifGe⟩ := hDiffSub hdifF
        have hSubBound : C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat, hjLt⟩ - μ ≤ f64ValRat diffHi :=
          rat_sub_sub_le (hlV ▸ hshLe) (hcV ▸ hdifGe)
        fsteps_straight
        apply wp_unroll_group; intro J3 hJ3
        have hJ3Ok : ∀ cjN : BitVec 64,
            (f64IsFinite cjN = true → rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
              match assign k with
              | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) ≤
              f64ValRat cjN) → J3 (cjN, ()) m2 := fun cjN hP =>
          hJ3 (cjN, ()) m2 (by fsteps_straight; exact hJ2Ok cjN hP)
        clear hJ3
        fsteps_straight
        fguard => hgt hng
        · fsteps_straight
          refine head_wp_call (vs := (cjHi, diffHi, ())) rfl
            (hAddHi _ m2 _ X fun cjN hAddH => ?_)
          fsteps_straight
          refine hJ3Ok cjN fun hcjNF => ?_
          obtain ⟨_, _, hle⟩ := hAddH hcjNF
          have hgt0 : 0 < f64ValRat diffHi := by
            have := (fcmpLeaf_eq_rat_gt hdifF f64IsFinite_zero).mp hgt
            rwa [f64ValRat_zero] at this
          rw [rangeSum_step (Nat.zero_le _) hjLt, hassU]
          exact Rat.le_trans
            (rat_add_le_add hCjGe (rat_max0_le_of_le (Rat.le_of_lt hgt0) hSubBound)) hle
        · fsteps_straight
          refine hJ3Ok cjHi fun _ => ?_
          have hle0 : f64ValRat diffHi ≤ 0 := by
            by_cases h : f64ValRat diffHi ≤ 0
            · exact h
            · exfalso
              have hpos : (0 : Rat) < f64ValRat diffHi := Rat.not_le.mp h
              have := (fcmpLeaf_eq_rat_gt hdifF f64IsFinite_zero).mpr
                (by rw [f64ValRat_zero]; exact hpos)
              exact Bool.false_ne_true (hng.symm.trans this)
          rw [rangeSum_step (Nat.zero_le _) hjLt, hassU,
            rat_max0_eq_zero_of_le (Rat.le_trans hSubBound hle0), Rat.add_zero]
          exact hCjGe
      · -- `s == FIXED0` (1u)
        have hf0 : curBs[j.toNat]'hjCur = 1#8 := (bv8_zext32_eq_iff _ 1 (by decide)).mp hf0z
        have hassF0 : assign ⟨j.toNat, hjLt⟩ = .fixed0 := by
          dsimp only [assign, decodeAssign]; rw [← hCurJ, hf0]; rfl
        fsteps_straight
        refine hJ2Ok cjHi fun _ => ?_
        rw [rangeSum_step (Nat.zero_le _) hjLt, hassF0, Rat.add_zero]; exact hCjGe
  · -- Exit loop (`j = p`): compute `r * mu`, `sub_hi`, `base_lo`, `D_lo`
    have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGe0)
    have hk1EqFull : k1BV.toNat = nodeFixed1Count assign := by
      rw [hk1Eq, hjEq, finCount_range_full]; rfl
    rw [hjEq] at hFlLe hCjGe
    fsteps_straight
    fguard => _ hk1LeK
    · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualInfeas)
    fsteps_straight
    refine head_wp_call (vs := (_, muBit, ())) rfl
      (hMulHi _ m2 _ X fun rMuHi hMul => ?_)
    fsteps_straight
    fguard => hrMuF0 _
    rotate_left 1
    · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
    have hrMuF : f64IsFinite rMuHi = true := (f64IsFinite_iff_expMask _).mpr hrMuF0
    fsteps_straight
    refine head_wp_call (vs := (cjHi, rMuHi, ())) rfl
      (hAddHi _ m2 _ X fun subHi hAddSub => ?_)
    fsteps_straight
    refine head_wp_call (vs := (dualFitLo, flLo, ())) rfl
      (hAddLo _ m2 _ X fun baseLo hAddBase => ?_)
    fsteps_straight
    refine head_wp_call (vs := (baseLo, subHi, ())) rfl
      (hSubLo _ m2 _ X fun dLoBit hSubD => ?_)
    fsteps_straight
    fguard => hdLoF0 _
    rotate_left 1
    · fsteps_straight; exact card_ndl_ret_err_wp hm2St (hRetErr c2 bwenErrDualNonfin)
    fsteps_straight
    refine wp_st_f64_eq stPtr (cardStateWords st0 c2)
      (cardStateWords st0 { c2 with D_lo := dLoBit })
      0 hm2St (addr_base_arg stPtr) (cardStateWords_lt st0 c2 0 (by decide))
      (cardStateWords_set_dlo st0 c2 dLoBit) fun m3 hm3 => ?_
    fsteps_straight
    have hdLoF : f64IsFinite dLoBit = true := (f64IsFinite_iff_expMask _).mpr hdLoF0
    dsimp only [Arg.val] at hMul
    refine hQ true { c2 with D_lo := dLoBit } m3 ?_ fun _ =>
      ndl_epilogue_cert hPpMax hkLe hk1LeK hk1EqFull hConj hMuF hMuNN hDualFitLe hFlLe hCjGe
        hrMuF hdLoF hMul hAddSub hAddBase hSubD
    rw [cardStateMem_eq_words]; exact fperm% hm3

/-! ## 4. `bwen_l0_card_screen_node_wp` (Simultaneous `FIXED0` & `FIXED1` Screening) -/

private def ScreenSound (p : Nat) (lam0Ws cjWs : List (BitVec 64))
    (assignBs aCur : List (BitVec 8)) (muBit gapHiBit : BitVec 64) : Prop :=
  let a0 := decodeAssign p assignBs
  ∀ k : Fin p,
    let a' := decodeAssign p aCur
    a' k = a0 k ∨
    (a0 k = .undec ∧ a' k = .fixed0 ∧
     f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
     f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
     f64IsFinite (cjWs.getD k.val 0#64) = true ∧
     f64ValRat (cjWs.getD k.val 0#64) + f64ValRat gapHiBit <
       f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit) ∨
    (a0 k = .undec ∧ a' k = .fixed1 ∧
     f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
     f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
     f64IsFinite (cjWs.getD k.val 0#64) = true ∧
     f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit + f64ValRat gapHiBit <
       f64ValRat (cjWs.getD k.val 0#64))

private theorem screen_tail_set {p j : Nat} {aCur assignBs : List (BitVec 8)} {v : BitVec 8}
    (hj : j < aCur.length)
    (hTail : ∀ k : Nat, j ≤ k → k < p → aCur.getD k 0#8 = assignBs.getD k 0#8) :
    ∀ k : Nat, j + 1 ≤ k → k < p → (aCur.set j v).getD k 0#8 = assignBs.getD k 0#8 := by
  intro k hk1 hk2
  rw [list_set_getD_eq _ _ _ _ _ hj, ite_eq_right (Nat.ne_of_gt hk1)]
  exact hTail k (Nat.le_of_succ_le hk1) hk2

private theorem screen_sound_set_fix0 {p j : Nat} (hj : j < p)
    {lam0Ws cjWs : List (BitVec 64)} {assignBs aCur : List (BitVec 8)} {muBit gapHiBit : BitVec 64}
    (hjLen : j < aCur.length)
    (ha0U : decodeAssign p assignBs ⟨j, hj⟩ = .undec)
    (hMuF : f64IsFinite muBit = true) (hMuNN : 0 ≤ f64ValRat muBit)
    (hGapF : f64IsFinite gapHiBit = true) (hGapNN : 0 ≤ f64ValRat gapHiBit)
    (hcjF : f64IsFinite (cjWs.getD j 0#64) = true)
    (hlt : f64ValRat (cjWs.getD j 0#64) + f64ValRat gapHiBit <
      f64ValRat (lam0Ws.getD j 0#64) + f64ValRat muBit)
    (hSound : ScreenSound p lam0Ws cjWs assignBs aCur muBit gapHiBit) :
    ScreenSound p lam0Ws cjWs assignBs (aCur.set j 1#8) muBit gapHiBit := by
  intro k
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj
    subst hkf
    refine Or.inr (Or.inl ⟨ha0U, ?_, hMuF, hMuNN, hGapF, hGapNN, hcjF, hlt⟩)
    dsimp only [decodeAssign]
    rw [list_set_getD_eq _ _ _ _ _ hjLen]; simp [decodeNodeState]
  · have heq : decodeAssign p (aCur.set j 1#8) k = decodeAssign p aCur k := by
      dsimp only [decodeAssign]
      rw [list_set_getD_eq _ _ _ _ _ hjLen, ite_eq_right hkj]
    dsimp only; rw [heq]; exact hSound k

private theorem screen_sound_set_fix1 {p j : Nat} (hj : j < p)
    {lam0Ws cjWs : List (BitVec 64)} {assignBs aCur : List (BitVec 8)} {muBit gapHiBit : BitVec 64}
    (hjLen : j < aCur.length)
    (ha0U : decodeAssign p assignBs ⟨j, hj⟩ = .undec)
    (hMuF : f64IsFinite muBit = true) (hMuNN : 0 ≤ f64ValRat muBit)
    (hGapF : f64IsFinite gapHiBit = true) (hGapNN : 0 ≤ f64ValRat gapHiBit)
    (hcjF : f64IsFinite (cjWs.getD j 0#64) = true)
    (hlt : f64ValRat (lam0Ws.getD j 0#64) + f64ValRat muBit + f64ValRat gapHiBit <
      f64ValRat (cjWs.getD j 0#64))
    (hSound : ScreenSound p lam0Ws cjWs assignBs aCur muBit gapHiBit) :
    ScreenSound p lam0Ws cjWs assignBs (aCur.set j 2#8) muBit gapHiBit := by
  intro k
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj
    subst hkf
    refine Or.inr (Or.inr ⟨ha0U, ?_, hMuF, hMuNN, hGapF, hGapNN, hcjF, hlt⟩)
    dsimp only [decodeAssign]
    rw [list_set_getD_eq _ _ _ _ _ hjLen]; simp [decodeNodeState]
  · have heq : decodeAssign p (aCur.set j 2#8) k = decodeAssign p aCur k := by
      dsimp only [decodeAssign]
      rw [list_set_getD_eq _ _ _ _ _ hjLen, ite_eq_right hkj]
    dsimp only; rw [heq]; exact hSound k

public theorem bwen_l0_card_screen_node_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) :
    ∀ xs m Q X, bwenL0CardScreenNodeSpec xs m Q X →
      Func.wp Γ bwen_l0_card_screen_node_body xs m Q X := by
  rintro ⟨lam0Ptr, assignPtr, cjPtr, pBV, muBit, gapHiBit, ⟨⟩⟩ mem Q X
    ⟨lam0Ws, cjWs, assignBs, R, hm, hp1, hpM, hlamL, hcjL, hassLe, _hassLt, hlamFin, hQ⟩
  unfold Func.wp bwen_l0_card_screen_node_body
  let p := pBV.toNat
  have hRetZero : Q (0#64, ()) mem := hQ 0#64 assignBs mem rfl hm (fun _ => Or.inl rfl)
  fsteps_straight
  fguard => hMuF0 _
  rotate_left 1
  · fsteps_straight; exact hRetZero
  fsteps_straight
  fguard => hMuGe0 _
  rotate_left 1
  · fsteps_straight; exact hRetZero
  fsteps_straight
  fguard => hGapF0 _
  rotate_left 1
  · fsteps_straight; exact hRetZero
  fsteps_straight
  fguard => hGapGe0 _
  rotate_left 1
  · fsteps_straight; exact hRetZero
  have hMuF : f64IsFinite muBit = true := (f64IsFinite_iff_expMask _).mpr hMuF0
  have hMuNN : 0 ≤ f64ValRat muBit := (fcmpLeaf_ge_zero_iff hMuF).mp hMuGe0
  have hGapF : f64IsFinite gapHiBit = true := (f64IsFinite_iff_expMask _).mpr hGapF0
  have hGapNN : 0 ≤ f64ValRat gapHiBit := (fcmpLeaf_ge_zero_iff hGapF).mp hGapGe0
  fsteps_straight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_fixedBV, jBV, ()) mL =>
      ∃ aCur : List (BitVec 8),
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aCur ⋆ array64 cjPtr cjWs ⋆ R) mL ∧
        aCur.length = assignBs.length ∧ jBV.toNat ≤ p ∧
        (∀ k : Nat, jBV.toNat ≤ k → k < p → aCur.getD k 0#8 = assignBs.getD k 0#8) ∧
        ScreenSound p lam0Ws cjWs assignBs aCur muBit gapHiBit)
    (fun (_, jBV, ()) _ => p - jBV.toNat)
    (fun Jt hJt => by
      fsteps_straight; apply hJt
      exact ⟨assignBs, hm, rfl, Nat.zero_le _, fun _ _ _ => rfl, fun _ => Or.inl rfl⟩)
    (fun Jt (fixedBV, jBV, ()) mL hinvL ihL => ?_)
  rcases hinvL with ⟨aCur, hmL, haL, hjLe, hTail, hSound⟩
  fguard => hjLt _
  · have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 := bv64_add1_of_lt_maxP hpM hjLt
    have hjCur : jBV.toNat < aCur.length := haL.symm ▸ Nat.lt_of_lt_of_le hjLt hassLe
    have hCurJ : aCur[jBV.toNat]'hjCur = assignBs.getD jBV.toNat 0#8 := by
      rw [getElem_eq_getD aCur 0#8 hjCur rfl]; exact hTail jBV.toNat (Nat.le_refl _) hjLt
    have hCjJ : cjWs[jBV.toNat]'(hcjL.symm ▸ hjLt) = cjWs.getD jBV.toNat 0#64 :=
      getElem_eq_getD cjWs 0#64 (hcjL.symm ▸ hjLt) rfl
    have hLamJ : lam0Ws[jBV.toNat]'(hlamL.symm ▸ hjLt) = lam0Ws.getD jBV.toNat 0#64 :=
      getElem_eq_getD lam0Ws 0#64 (hlamL.symm ▸ hjLt) rfl
    fsteps_straight
    apply wp_unroll_group; intro Js hJs
    have hStep : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
        aN.length = assignBs.length →
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆ array64 cjPtr cjWs ⋆ R) mN →
        (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p → aN.getD k 0#8 = assignBs.getD k 0#8) →
        ScreenSound p lam0Ws cjWs assignBs aN muBit gapHiBit →
        Js (fN, ()) mN := by
      intro fN aN mN haNL hmN hTailN hSoundN
      apply hJs (fN, ()) mN; fsteps_straight
      exact ihL (fN, jBV + 1#64, ()) mN (sub_step1_lt hj1 hjLt)
        ⟨aN, hmN, haNL, hj1 ▸ hjLt, hj1 ▸ hTailN, hSoundN⟩
    have hKeep : Js (fixedBV, ()) mL :=
      hStep fixedBV aCur mL haL hmL (fun k hk1 hk2 => hTail k (Nat.le_of_succ_le hk1) hk2) hSound
    clear hJs
    fsteps_straight
    refine wp_ld_i8 assignPtr aCur jBV.toNat
      (fperm% hmL : (array (t := i8) assignPtr aCur ⋆ _) mL) (addr_i8_arg assignPtr jBV) hjCur ?_
    fsteps_straight
    fguard => hu0z _
    rotate_left 1
    · exact hKeep
    have hu0 : aCur[jBV.toNat]'hjCur = 0#8 := (bv8_zext32_eq_iff _ 0 (by decide)).mp hu0z
    have ha0U : decodeAssign p assignBs ⟨jBV.toNat, hjLt⟩ = .undec := by
      dsimp only [decodeAssign]; rw [← hCurJ, hu0]; rfl
    fsteps_straight
    refine wp_ld_f64 cjPtr cjWs jBV.toNat
      (fperm% hmL : (array64 cjPtr cjWs ⋆ _) mL) (addr_mul8_arg cjPtr jBV) (hcjL.symm ▸ hjLt) ?_
    fsteps_straight
    apply wp_unroll_group; intro Js2 hJs2
    have hStep2 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
        aN.length = assignBs.length →
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆ array64 cjPtr cjWs ⋆ R) mN →
        (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p → aN.getD k 0#8 = assignBs.getD k 0#8) →
        ScreenSound p lam0Ws cjWs assignBs aN muBit gapHiBit →
        Js2 (fN, ()) mN := fun fN aN mN haNL hmN hTailN hSoundN =>
      hJs2 (fN, ()) mN (by fsteps_straight; exact hStep fN aN mN haNL hmN hTailN hSoundN)
    have hKeep2 : Js2 (fixedBV, ()) mL :=
      hStep2 fixedBV aCur mL haL hmL (fun k hk1 hk2 => hTail k (Nat.le_of_succ_le hk1) hk2) hSound
    clear hJs2
    fsteps_straight
    fguard => hcjF0 _
    rotate_left 1
    · exact hKeep2
    have hcjF : f64IsFinite (cjWs[jBV.toNat]'(hcjL.symm ▸ hjLt)) = true :=
      (f64IsFinite_iff_expMask _).mpr hcjF0
    fsteps_straight
    refine head_wp_call (vs := (cjWs[jBV.toNat]'(hcjL.symm ▸ hjLt), gapHiBit, ())) rfl
      (hAddHi _ mL _ X fun lhsHi hLhsAdd => ?_)
    fsteps_straight
    refine wp_ld_f64 lam0Ptr lam0Ws jBV.toNat
      (fperm% hmL : (array64 lam0Ptr lam0Ws ⋆ _) mL) (addr_mul8_arg lam0Ptr jBV)
      (hlamL.symm ▸ hjLt) ?_
    fsteps_straight
    refine head_wp_call (vs := (lam0Ws[jBV.toNat]'(hlamL.symm ▸ hjLt), muBit, ())) rfl
      (hAddLo _ mL _ X fun rhsLo hRhsAdd => ?_)
    fsteps_straight
    apply wp_unroll_group; intro Js3 hJs3
    have hStep3 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
        aN.length = assignBs.length →
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆ array64 cjPtr cjWs ⋆ R) mN →
        (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p → aN.getD k 0#8 = assignBs.getD k 0#8) →
        ScreenSound p lam0Ws cjWs assignBs aN muBit gapHiBit →
        Js3 (fN, ()) mN := fun fN aN mN haNL hmN hTailN hSoundN =>
      hJs3 (fN, ()) mN (by fsteps_straight; exact hStep2 fN aN mN haNL hmN hTailN hSoundN)
    clear hJs3
    fsteps_straight
    apply wp_unroll_group; intro Jfix1 hJfix1
    have hDoFix1 : Jfix1 () mL := by
      apply hJfix1 () mL; fsteps_straight
      refine wp_ld_f64 lam0Ptr lam0Ws jBV.toNat
        (fperm% hmL : (array64 lam0Ptr lam0Ws ⋆ _) mL) (addr_mul8_arg lam0Ptr jBV)
        (hlamL.symm ▸ hjLt) ?_
      fsteps_straight
      refine head_wp_call (vs := (lam0Ws[jBV.toNat]'(hlamL.symm ▸ hjLt), muBit, ())) rfl
        (hAddHi _ mL _ X fun rhsHi hRhsHiAdd => ?_)
      fsteps_straight
      refine head_wp_call (vs := (rhsHi, gapHiBit, ())) rfl
        (hAddHi _ mL _ X fun cutHi hCutHiAdd => ?_)
      fsteps_straight
      apply wp_unroll_group; intro Js4 hJs4
      have hStep4 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
          aN.length = assignBs.length →
          (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆ array64 cjPtr cjWs ⋆ R) mN →
          (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p → aN.getD k 0#8 = assignBs.getD k 0#8) →
          ScreenSound p lam0Ws cjWs assignBs aN muBit gapHiBit →
          Js4 (fN, ()) mN := fun fN aN mN haNL hmN hTailN hSoundN =>
        hJs4 (fN, ()) mN (by fsteps_straight; exact hStep3 fN aN mN haNL hmN hTailN hSoundN)
      have hKeep4 : Js4 (fixedBV, ()) mL :=
        hStep4 fixedBV aCur mL haL hmL (fun k hk1 hk2 => hTail k (Nat.le_of_succ_le hk1) hk2) hSound
      clear hJs4
      fsteps_straight
      fguard => hrhsHiF0 _
      rotate_left 1
      · exact hKeep4
      fsteps_straight
      fguard => hcutF0 _
      rotate_left 1
      · exact hKeep4
      fsteps_straight
      fguard => hltBV _
      rotate_left 1
      · exact hKeep4
      have hrhsHiF : f64IsFinite rhsHi = true := (f64IsFinite_iff_expMask _).mpr hrhsHiF0
      have hcutF : f64IsFinite cutHi = true := (f64IsFinite_iff_expMask _).mpr hcutF0
      have hltRat := (fcmpLeaf_eq_rat_lt hcutF hcjF).mp hltBV
      obtain ⟨_, _, hrhsHiGe⟩ := hRhsHiAdd hrhsHiF
      obtain ⟨_, _, hcutGe⟩ := hCutHiAdd hcutF
      fsteps_straight
      refine wp_st_i8 assignPtr aCur jBV.toNat
        (fperm% hmL : (array (t := i8) assignPtr aCur ⋆ _) mL) (addr_i8_arg assignPtr jBV)
        hjCur fun m1 hm1 => ?_
      fsteps_straight
      exact hStep4 (fixedBV + 1#64) (aCur.set jBV.toNat 2#8) m1 (by simp [haL]) (fperm% hm1)
        (screen_tail_set hjCur hTail)
        (screen_sound_set_fix1 hjLt hjCur ha0U hMuF hMuNN hGapF hGapNN (hCjJ ▸ hcjF)
          (screen_fix1_alg (hLamJ ▸ hrhsHiGe) hcutGe (hCjJ ▸ hltRat)) hSound)
    clear hJfix1
    fsteps_straight
    fguard => hlhsF0 _
    rotate_left 1
    · exact hDoFix1
    fsteps_straight
    fguard => hrhsF0 _
    rotate_left 1
    · exact hDoFix1
    fsteps_straight
    fguard => hltBV _
    rotate_left 1
    · exact hDoFix1
    have hlhsF : f64IsFinite lhsHi = true := (f64IsFinite_iff_expMask _).mpr hlhsF0
    have hrhsF : f64IsFinite rhsLo = true := (f64IsFinite_iff_expMask _).mpr hrhsF0
    have hltRat := (fcmpLeaf_eq_rat_lt hlhsF hrhsF).mp hltBV
    obtain ⟨_, _, hlhsGe⟩ := hLhsAdd hlhsF
    obtain ⟨_, _, hrhsLe⟩ := hRhsAdd hrhsF
    fsteps_straight
    refine wp_st_i8 assignPtr aCur jBV.toNat
      (fperm% hmL : (array (t := i8) assignPtr aCur ⋆ _) mL) (addr_i8_arg assignPtr jBV)
      hjCur fun m1 hm1 => ?_
    fsteps_straight
    exact hStep3 (fixedBV + 1#64) (aCur.set jBV.toNat 1#8) m1 (by simp [haL]) (fperm% hm1)
      (screen_tail_set hjCur hTail)
      (screen_sound_set_fix0 hjLt hjCur ha0U hMuF hMuNN hGapF hGapNN (hCjJ ▸ hcjF)
        (screen_fix0_alg (hCjJ ▸ hlhsGe) hltRat (hLamJ ▸ hrhsLe)) hSound)
  · fsteps_straight; exact hQ fixedBV aCur mL haL hmL hSound

#assert_std3 bwen_l0_card_compute_conj_wp
#assert_std3 bwen_l0_card_select_mu_wp
#assert_std3 bwen_l0_card_node_dual_lower_wp
#assert_std3 bwen_l0_card_screen_node_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen
