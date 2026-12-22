/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.NodePropose`: Memory-Safety WP Proof for `bwen_l0_card_node_propose`

Proves pure memory safety + bounded-fuel termination for the untrusted node/leaf proposal helper
`bwen_l0_card_node_propose` (`<= std3`, zero `sorry`). All incumbent updates, pruning, and
screening are independently verified in `DfsTopM`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Zero-Bloat Arithmetic, Separation, & Direct WP Helpers -/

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

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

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

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem wp_group_2 {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cont : Tup Val [t1, t2] → Expr Val Cont rs}
    {body : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t1, t2],
      (∀ v1 v2 m', wp Γ Q X (cont (v1, v2, ())) m' → J (v1, v2, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v1 v2 m' hm' => hJ (v1, v2, ()) m' hm')

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem col_take_len' {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) : ((xWs.drop (j * n)).take n).length = n := by
  rw [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))

private theorem array64_col_split' {pX : BitVec 64} {xWs : List (BitVec 64)}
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

/-! ## 1. Pure Column-Split & State-Heap Helpers -/

private def PropMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (bW tW rW : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
      st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode,
      st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
      st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
      st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆
    array64 st0.pBetaCand bW ⋆ array64 st0.pThetaCand tW ⋆ array64 st0.pRCand rW ⋆
    array (t := i8) st0.pCurAssign curBs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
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
  let H := P0 ⋆ ST; let T := M ⋆ L0
  change (H ⋆ G ⋆ T ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ R) = (H ⋆ M ⋆ L0 ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆ (G ⋆ R))
  have hT : (H ⋆ M ⋆ L0) = (H ⋆ T) := by simp only [T, sep_assoc]
  rw [hT, sep_assoc H G T, sep_comm G T, ← sep_assoc H T G,
    sep_assoc (H ⋆ T) G BC, sep_comm G BC, ← sep_assoc (H ⋆ T) BC G,
    sep_assoc (H ⋆ T ⋆ BC) G TC, sep_comm G TC, ← sep_assoc (H ⋆ T ⋆ BC) TC G,
    sep_assoc (H ⋆ T ⋆ BC ⋆ TC) G RC, sep_comm G RC, ← sep_assoc (H ⋆ T ⋆ BC ⋆ TC) RC G,
    sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC) G CA, sep_comm G CA,
    ← sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC) CA G, sep_assoc (H ⋆ T ⋆ BC ⋆ TC ⋆ RC ⋆ CA) G R]

private theorem propMem_iff_spec {probPtr lam0Ptr stPtr : BitVec 64}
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

private def PropColMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (jBV : BitVec 64) (bU tW rU : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat) ⋆
  array64 st0.pRCand rU ⋆ array64 st0.pBetaCand bU ⋆
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
    st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode,
    st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
    st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
    st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand tW ⋆
  array (t := i8) st0.pCurAssign curBs ⋆
  (array64 ps.pX (pb.xWs.take (jBV.toNat * ps.n.toNat)) ⋆
   array64 (ps.pX + jBV * ps.n * 8#64 + BitVec.ofNat 64 (8 * ps.n.toNat))
     ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).drop ps.n.toNat) ⋆
   (if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem sep_propCol_eq {P0 ST Xcol Xpre Xpost Y LP LN RH LO HI L0 BC TC RC CA G R :
    Mem 64 → Prop} :
    (P0 ⋆ ST ⋆ (Xcol ⋆ (Xpre ⋆ Xpost)) ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0 ⋆ BC ⋆ TC ⋆ RC ⋆ CA ⋆
      (G ⋆ R)) =
      (Xcol ⋆ RC ⋆ BC ⋆ P0 ⋆ ST ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0 ⋆ TC ⋆ CA ⋆
        (Xpre ⋆ Xpost ⋆ G ⋆ R)) := by
  let PS := P0 ⋆ ST; let XP := Xpre ⋆ Xpost; let Mid := Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ L0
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
  rw [hPM1, hPM2, sep_assoc (Xcol ⋆ PM) XP BC, sep_comm XP BC, ← sep_assoc (Xcol ⋆ PM) BC XP,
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

private theorem propMem_iff_colMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {jBV : BitVec 64} (bU tW rU : List (BitVec 64)) {R : Mem 64 → Prop} (m : Mem 64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0) (hjLt : jBV.toNat < P.p) :
    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R m ↔
    PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXsplit := array64_col_split' (pX := ps.pX) hXLen hjLt hPn P.hn.2 hL0Val.2.2.1
  unfold PropMem PropColMem; rw [hPn, hXsplit, sep_propCol_eq]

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

private theorem wp_pm_ld_prob0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = probPtr) (hk : wp Γ Q X (k ps.n) m) : wp Γ Q X (.load i64 a k) m :=
  wp_pm_ld_prob 0 ps.n hm (by rw [ha]; simp) (by decide) rfl hk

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

private theorem wp_pm_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bW tW rW : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m)
    (ha : a.val = st0.pBetaCand + j * 8#64) (hj : j.toNat < bW.length)
    (hk : ∀ m', PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs
      (bW.set j.toNat v.val) tW rW R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PropMem at hm
  let haddr := ha.trans (bv64_addr_idx8 st0.pBetaCand j)
  let hs := store_f64_array64 v.val hj (sep_pull_l4 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold PropMem; exact sep_pull_l4.symm ▸ (haddr ▸ hs.2))⟩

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

private theorem wp_pcm_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} (i : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = st0.pRCand + i * 8#64) (hi : i.toNat < rU.length)
    (hk : ∀ m', PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW
      (rU.set i.toNat v.val) R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PropColMem at hm
  let haddr := ha.trans (bv64_addr_idx8 st0.pRCand i)
  let hs := store_f64_array64 v.val hi (sep_pull_l13 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold PropColMem; exact sep_pull_l13.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_pcm_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = st0.pBetaCand + jBV * 8#64) (hj : jBV.toNat < bU.length)
    (hk : wp Γ Q X (k (bU[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨bU[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 st0.pBetaCand jBV)) ▸ loadVal_array64 hj (sep_pull_l12 ▸ hm), hk⟩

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

private theorem wp_pcm_ld_lam0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr lam0Ptr stPtr jBV : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws bU tW rU : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m)
    (ha : a.val = lam0Ptr + jBV * 8#64) (hj : jBV.toNat < lam0Ws.length)
    (hk : wp Γ Q X (k (lam0Ws[jBV.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PropColMem at hm
  exact ⟨lam0Ws[jBV.toNat]'hj,
    (ha.trans (bv64_addr_idx8 lam0Ptr jBV)) ▸ loadVal_array64 hj (sep_pull_l3 ▸ hm), hk⟩

/-! ## 2. Opaque-`k` Structural Slices (`c0_subexpr_slice!`) -/

private c0_subexpr_slice! propEntrySlice from bwen_l0_card_node_propose_body at []
  cut [kPhase at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! propPhaseSlice from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [kTail at [to_group 1, body 0, to_jnz 1, jnzF],
       kPrune at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0,
         to_jnz 1, jnzF],
       kLeafRef at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0,
         to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT],
       kCoord at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0,
         to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
         to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT, to_group 1]]

private c0_subexpr_slice! propTailSlice from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF]
  cut [kNudge at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT,
    to_group 1, body 0]]

private c0_subexpr_slice! propNudgeSlice from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0]
  cut [kNudgeCoord at [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
    to_jnz 1, jnzT, to_group 1]]

private c0_subexpr_slice! propNudgeCoordSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1]
  cut []

private c0_subexpr_slice! propPruneSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
  cut []

private c0_subexpr_slice! propLeafRefSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT]
  cut []

private c0_subexpr_slice! propCoordSlice from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_group 1]
  cut [kUpd at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1]]

private c0_subexpr_slice! propCoordUpdSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_group 1, to_group 1, body 0, to_jnz 1, jnzF, to_group 1]
  cut []

/-! ## 3. Tail Phase (Residual Refresh & Leaf `FIXED1` Nudge) -/

private theorem prop_nudge_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV jBV xjPtr tolBV minEBV denomPBV : BitVec 64}
    {Jnext : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bC tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mN : Mem 64}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hjLt : jBV.toNat < P.p)
    (hbCL : bC.length = P.p) (hrCL : rC.length = P.n)
    (hmN : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
    (hNext : ∀ (iOut : BitVec 64) (mU : Mem 64),
      (∃ bU : List (BitVec 64), bU.length = P.p ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU) →
      Jnext (iOut, ()) mU) :
    wp Γ Q X (propNudgeCoordSub probPtr stPtr tolBV nBV minEBV denomPBV jBV (Jnext, ()) xjPtr)
      mN := by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len' hXLen hjLt
  have hmCol := (propMem_iff_colMem bC tC rC mN hVal hL0Val hjLt).mp hmN; clear hmN
  dsimp only [propNudgeCoordSub]
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, _, _, ()) => i.toNat ≤ P.n) (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => by fsteps_straight; exact hJi _ (Nat.zero_le _))
    (fun Ji (i, _x2, _xr, ()) hiLe ihI => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hi1 := bv64_add1_lt_dim hiLt hPnMax
    fsteps_straight
    refine wp_pcm_ld_colX i hmCol rfl (hcolLen.symm ▸ hiLt) ?_
    fsteps_straight
    refine wp_pcm_ld_st 13 st0.pRCand hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_r i hmCol rfl (hrCL.symm ▸ hiLt) ?_
    fsteps_straight
    exact ihI (i + 1#64, _, _, ()) (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      (by dsimp only; rw [hi1]; exact hiLt)
  · fsteps_straight
    refine wp_pcm_ld_prob 5 ps.pLamPos hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_lp hmCol rfl (hLpL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_pcm_ld_prob 6 ps.pLamNeg hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_ln hmCol rfl (hLnL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Jlm hJlm => by
      fsteps_straight
      exact wp_jnz_split (fun _ => by fsteps_straight; exact hJlm _)
        (fun _ => by fsteps_straight; exact hJlm _))
    fsteps_straight
    refine wp_pcm_ld_prob 7 ps.pRho hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_rho hmCol rfl (hRhoL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Je1 hJe1 => by
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe1 _)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe1 _)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe1 _)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe1 _)
      fsteps_straight
      refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by fsteps_straight; exact hJe1 _)
        (fun Jd hJd => by
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJd _)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJd _)
          fsteps_straight
          refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by fsteps_straight; exact hJd _)
            (fun Js hJs => by
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs _)
              fsteps_straight
              exact wp_jnz_split (fun _ => by fsteps_straight; exact hJs _)
                (fun _ => by fsteps_straight; exact hJs _))))
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Je2 hJe2 => by
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe2 _)
      fsteps_straight
      exact wp_jnz_split (fun _ => by fsteps_straight; exact hJe2 _)
        (fun _ => by fsteps_straight; exact hJe2 _))
    fsteps_straight
    refine wp_join_group (ts := [f64])
      (P := fun _ mU => ∃ bU : List (BitVec 64), bU.length = P.p ∧
        PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tC rC R mU) ?_ ?_
    · rintro _ _ mU ⟨bU, hbUL, hmU⟩
      fsteps_straight
      exact hNext i mU ⟨bU, hbUL, (propMem_iff_colMem bU tC rC mU hVal hL0Val hjLt).mpr hmU⟩
    · intro Jst hJst
      fsteps_straight
      refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_hi hmCol rfl (hHiL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_join_same_uncond (ts := [f64]) (fun _ (eV, ()) => by
          fsteps_straight
          refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pcm_st_beta hmCol rfl (hbCL.symm ▸ hjLt) fun mU hmU => ?_
          fsteps_straight
          exact hJst (eV, ()) mU ⟨bC.set jBV.toNat eV, by rw [List.length_set]; exact hbCL, hmU⟩)
          (fun Je3 hJe3 => by
            fsteps_straight
            refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pcm_ld_hi hmCol rfl (hHiL.symm ▸ hjLt) ?_
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe3 _)
            fsteps_straight
            refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pcm_ld_hi hmCol rfl (hHiL.symm ▸ hjLt) ?_
            fsteps_straight; exact hJe3 _)
      · fsteps_straight
        refine wp_join_group (ts := [])
          (P := fun () mU => ∃ bU : List (BitVec 64), bU.length = P.p ∧
            PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tC rC R mU) ?_ ?_
        · rintro _ ⟨⟩ mU hP; fsteps_straight; exact hJst _ mU hP
        · intro Jlo hJlo
          fsteps_straight
          refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pcm_ld_lo hmCol rfl (hLoL.symm ▸ hjLt) ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by
            fsteps_straight; exact hJlo () mN ⟨bC, hbCL, hmCol⟩)
          fsteps_straight
          refine wp_join_same_uncond (ts := [f64]) (fun _ (eV, ()) => by
            fsteps_straight
            refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_pcm_st_beta hmCol rfl (hbCL.symm ▸ hjLt) fun mU hmU => ?_
            fsteps_straight
            exact hJlo () mU ⟨bC.set jBV.toNat eV, by rw [List.length_set]; exact hbCL, hmU⟩)
            (fun Je4 hJe4 => by
              fsteps_straight
              refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pcm_ld_lo hmCol rfl (hLoL.symm ▸ hjLt) ?_
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe4 _)
              fsteps_straight
              refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pcm_ld_lo hmCol rfl (hLoL.symm ▸ hjLt) ?_
              fsteps_straight; exact hJe4 _)

private theorem prop_nudge_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV iInit : BitVec 64} {Jexit : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mL : Mem 64}
    {kNC : Val f64 → Val f64 → Val i64 → Tup Cont [[i64]] → Val i64 → Expr Val Cont []}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbL : bW.length = P.p)
    (hmL : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (hExit : ∀ (jOut iOut : BitVec 64) (mE : Mem 64),
      (∃ bE : List (BitVec 64), bE.length = P.p ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE) →
      Jexit (jOut, iOut, ()) mE)
    (hkNC : ∀ (minEBV denomPBV jBV : BitVec 64) (Jn : Cont [i64]) (bC : List (BitVec 64))
      (mN : Mem 64), jBV.toNat < P.p → bC.length = P.p →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN →
      (∀ (iOut : BitVec 64) (mU : Mem 64),
        (∃ bU : List (BitVec 64), bU.length = P.p ∧
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU) →
        Jn (iOut, ()) mU) →
      wp Γ Q X (kNC minEBV denomPBV jBV (Jn, ()) (ps.pX + jBV * ps.n * 8#64)) mN) :
    wp Γ Q X (propNudgeSlice probPtr stPtr nBV pBV iInit (Jexit, ()) kNC) mL := by
  subst hnBV hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  dsimp only [propNudgeSlice]
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j, _iCur, ()) mN => j.toNat ≤ P.p ∧ ∃ bC : List (BitVec 64), bC.length = P.p ∧
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
    (fun (j, _iCur, ()) => P.p - j.toNat)
    (fun Jn hJn => by fsteps_straight; exact hJn _ mL ⟨Nat.zero_le _, bW, hbL, hmL⟩)
    (fun Jn (j, iCur, ()) mN hinvN ihN => ?_)
  rcases hinvN with ⟨hjLe, bC, hbCL, hmN⟩
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
    fsteps_straight; exact hExit j iCur mN ⟨bC, hbCL, hmN⟩)
  have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
  have hj1 := bv64_add1_lt_cardP hjLt hPpMax
  fsteps_straight
  refine wp_group_1 fun J hJ => ?_
  have hStepN : ∀ (iOut : BitVec 64) (mU : Mem 64),
      (∃ bU : List (BitVec 64), bU.length = P.p ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU) →
      J (iOut, ()) mU := fun iOut mU ⟨bU, hbUL, hmU⟩ => by
    refine hJ iOut mU ?_; clear hJ
    fsteps_straight
    exact ihN (j + 1#64, iOut, ()) mU (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨by rw [hj1]; exact hjLt, bU, hbUL, hmU⟩
  have hKeepN : J (iCur, ()) mN := hStepN iCur mN ⟨bC, hbCL, hmN⟩
  clear hJ
  fsteps_straight
  refine wp_pm_ld_st 17 st0.pCurAssign hmN rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pm_ld_cur j hmN rfl (Nat.lt_of_lt_of_le hjLt hassLen) ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepN)
  fsteps_straight
  refine wp_pm_ld_st 11 st0.pBetaCand hmN rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pm_ld_beta j hmN rfl (hbCL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepN)
  fsteps_straight
  refine wp_pm_ld_prob 3 ps.pX hmN rfl (by decide) rfl ?_
  fsteps_straight
  exact hkNC _ _ j J bC mN hjLt hbCL hmN hStepN

private theorem prop_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr stPtr uBV nBV pBV xExtra lam0Ptr : BitVec 64} {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kNudge : Val i64 → Tup Cont [[i64, i64]] → Expr Val Cont []}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m')
    (hkNudge : ∀ (iInit : BitVec 64) (Je : Cont [i64, i64]) (tC rC : List (BitVec 64))
      (mL : Mem 64), tC.length = P.n → rC.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL →
      (∀ (jOut iOut : BitVec 64) (mE : Mem 64),
        (∃ bE : List (BitVec 64), bE.length = P.p ∧
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE) →
        Je (jOut, iOut, ()) mE) →
      wp Γ Q X (kNudge iInit (Je, ())) mL) :
    wp Γ Q X (propTailSlice probPtr stPtr uBV nBV pBV exactCard xExtra kNudge) m0 := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [propTailSlice]
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (_jCur, i, ()) mL => i.toNat ≤ P.n ∧ ∃ (rC tC : List (BitVec 64)),
      rC.length = P.n ∧ tC.length = P.n ∧
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (fun (_jCur, i, ()) => P.n - i.toNat)
    (fun Jt hJt => by fsteps_straight; exact hJt _ m0 ⟨Nat.zero_le _, rW, tW, hrL, htL, hm0⟩)
    (fun Jt (jCur, i, ()) mL hinv ih => ?_)
  rcases hinv with ⟨hiLe, rC, tC, hrCL, htCL, hmL⟩
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hi1 := bv64_add1_lt_dim hiLt hPnMax
    fsteps_straight
    refine wp_pm_ld_prob 4 ps.pY hmL rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_y i hmL rfl (hYLen.symm ▸ hiLt) ?_
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, f64])
      (fun (j, _, ()) => j.toNat ≤ P.p) (fun (j, _, ()) => P.p - j.toNat)
      (fun Jj hJj => by fsteps_straight; exact hJj _ (Nat.zero_le _))
      (fun Jj (j, ri, ()) hjLe ihJ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
    · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
      have hj1 := bv64_add1_lt_cardP hjLt hPpMax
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
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta j hmL rfl (hbL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_group_1 fun J hJ => ?_
      have hJri : ∀ (riN : BitVec 64), J (riN, ()) mL := fun riN => by
        refine hJ riN mL ?_; clear hJ
        fsteps_straight
        exact ihJ (j + 1#64, riN, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          (by dsimp only; rw [hj1]; exact hjLt)
      clear hJ
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJri ri)
      fsteps_straight
      refine wp_pm_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_x (j * ps.n + i) hmL rfl hltIdx ?_
      fsteps_straight; exact hJri _
    · fsteps_straight
      refine wp_pm_ld_st 13 st0.pRCand hmL rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_st_r i hmL rfl (hrCL.symm ▸ hiLt) fun mL1 hmL1 => ?_
      fsteps_straight
      refine wp_pm_ld_st 12 st0.pThetaCand hmL1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_st_t i hmL1 rfl (htCL.symm ▸ hiLt) fun mL2 hmL2 => ?_
      fsteps_straight
      exact ih (j, i + 1#64, ()) mL2 (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
        ⟨by rw [hi1]; exact hiLt, rC.set i.toNat ri, tC.set i.toNat ri,
         by rw [List.length_set]; exact hrCL, by rw [List.length_set]; exact htCL, hmL2⟩
  · fsteps_straight
    refine wp_group_2 fun J hJ => ?_
    have hExitU : ∀ (jOut iOut : BitVec 64) (mE : Mem 64),
        (∃ bE : List (BitVec 64), bE.length = P.p ∧
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE) →
        J (jOut, iOut, ()) mE := fun jOut iOut mE ⟨bE, hbEL, hmE⟩ => by
      refine hJ jOut iOut mE ?_; clear hJ
      fsteps_straight; exact hQ bE tC rC mE hbEL htCL hrCL hmE
    have hSkipU : J (jCur, i, ()) mL := hExitU jCur i mL ⟨bW, hbL, hmL⟩
    clear hJ
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hSkipU)
    fsteps_straight
    refine wp_group_unit fun Jn hJn => ?_
    have hDoNudge : Jn () mL := by
      refine hJn mL ?_; clear hJn
      exact hkNudge i J tC rC mL htCL hrCL hmL hExitU
    clear hJn
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoNudge) (fun _ => ?_)
    fsteps_straight
    refine wp_pm_ld_st 20 st0.poolM hmL rfl (by decide) rfl ?_
    fsteps_straight
    exact wp_jnz_split (fun _ => by fsteps_straight; exact hDoNudge)
      (fun _ => by fsteps_straight; exact hSkipU)

/-! ## 4. Coordinate-Update & Column-Dot Phases (`prop_coord_upd_wp`, `prop_coord_wp`) -/

private theorem prop_coord_upd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]} {xjPtr iDot x2 xr curv : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P)
    (hlamLen : lam0Ws.length = P.p) (hjLt : jBV.toNat < P.p)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCoordUpdSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ())
      xjPtr iDot x2 xr curv) mJ := by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len' hXLen hjLt
  dsimp only [propCoordUpdSub]
  refine wp_group_2 fun J1 hJ1 => ?_
  have hC1 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      J1 (iN, mdN, ()) mU := fun iN mdN bU rU mU hbU hrU hmU =>
    hJ1 iN mdN mU (by fsteps_straight; exact hCont iN mdN bU rU mU hbU hrU hmU)
  have hKeep1 : J1 (iDot, maxDBV, ()) mJ := hC1 iDot maxDBV bJ rJ mJ hbJL hrJL hmCol
  clear hJ1
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep1)
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep1)
  fsteps_straight
  refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_ld_beta hmCol rfl (hbJL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_pcm_ld_prob 5 ps.pLamPos hmCol rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_ld_lp hmCol rfl (hLpL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_pcm_ld_prob 6 ps.pLamNeg hmCol rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_ld_ln hmCol rfl (hLnL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Jz1 hJz1 => by
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJz1 _) (fun _ => ?_)
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by fsteps_straight; exact hJz1 _)
      (fun Jz1b hJz1b => by
        fsteps_straight
        exact wp_jnz_split (fun _ => by fsteps_straight; exact hJz1b _)
          (fun _ => by fsteps_straight; exact hJz1b _)))
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Jlo hJlo => by
    fsteps_straight
    refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_lo hmCol rfl (hLoL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJlo _)
    fsteps_straight
    refine wp_pcm_ld_prob 8 ps.pLo hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_lo hmCol rfl (hLoL.symm ▸ hjLt) ?_
    fsteps_straight; exact hJlo _)
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ _ => ?_) (fun Jhi hJhi => by
    fsteps_straight
    refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_hi hmCol rfl (hHiL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJhi _)
    fsteps_straight
    refine wp_pcm_ld_prob 9 ps.pHi hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_hi hmCol rfl (hHiL.symm ▸ hjLt) ?_
    fsteps_straight; exact hJhi _)
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ (bnew, ()) => ?_) (fun Jbn hJbn => by
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJbn _)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJbn _)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJbn _)
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by
      fsteps_straight
      refine wp_pcm_ld_lam0 hmCol rfl (hlamLen.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by fsteps_straight; exact hJbn _)
        (fun Jb2 hJb2 => by
          fsteps_straight
          exact wp_jnz_split (fun _ => by fsteps_straight; exact hJb2 _)
            (fun _ => by fsteps_straight; exact hJb2 _)))
      (fun Jpen hJpen => by
        fsteps_straight
        exact wp_jnz_split (fun _ => by fsteps_straight; exact hJpen _)
          (fun _ => by fsteps_straight; exact hJpen _)))
  fsteps_straight
  refine wp_group_2 fun J2 hJ2 => ?_
  have hC2 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      J2 (iN, mdN, ()) mU := fun iN mdN bU rU mU hbU hrU hmU =>
    hJ2 iN mdN mU (by fsteps_straight; exact hC1 iN mdN bU rU mU hbU hrU hmU)
  have hKeep2 : J2 (iDot, maxDBV, ()) mJ := hC2 iDot maxDBV bJ rJ mJ hbJL hrJL hmCol
  clear hJ2
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ (mdN, ()) => ?_) (fun Jmd hJmd => by
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJmd _)
    fsteps_straight
    exact wp_jnz_split (fun _ => by fsteps_straight; exact hJmd _)
      (fun _ => by fsteps_straight; exact hJmd _))
  fsteps_straight
  refine wp_pcm_ld_st 11 st0.pBetaCand hmCol rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_st_beta hmCol rfl (hbJL.symm ▸ hjLt) fun mJ1 hmJ1 => ?_
  let bJ' := bJ.set jBV.toNat bnew
  have hbJ'L : bJ'.length = P.p := by rw [List.length_set]; exact hbJL
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) mR => i.toNat ≤ P.n ∧ ∃ rU : List (BitVec 64), rU.length = P.n ∧
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ' tW rU R mR)
    (fun (i, ()) => P.n - i.toNat)
    (fun Jr hJr => by fsteps_straight; exact hJr _ mJ1 ⟨Nat.zero_le _, rJ, hrJL, hmJ1⟩)
    (fun Jr (i, ()) mR hinvR ihR => ?_)
  rcases hinvR with ⟨hiLeR, rU, hrUL, hmR⟩
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => by
    fsteps_straight; exact hC2 i mdN bJ' rU mR hbJ'L hrUL hmR)
  have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
  have hi1 := bv64_add1_lt_dim hiLt hPnMax
  fsteps_straight
  refine wp_pcm_ld_st 13 st0.pRCand hmR rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_ld_st 13 st0.pRCand hmR rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pcm_ld_r i hmR rfl (hrUL.symm ▸ hiLt) ?_
  fsteps_straight
  refine wp_pcm_ld_colX i hmR rfl (hcolLen.symm ▸ hiLt) ?_
  fsteps_straight
  refine wp_pcm_st_r i hmR rfl (hrUL.symm ▸ hiLt) fun mR1 hmR1 => ?_
  fsteps_straight
  exact ihR (i + 1#64, ()) mR1 (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
    ⟨by rw [hi1]; exact hiLt, _, by rw [List.length_set]; exact hrUL, hmR1⟩

private theorem prop_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV jBV xjPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    {kUpd : Val i64 → Val f64 → Val f64 → Val f64 → Expr Val Cont []}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hjLt : jBV.toNat < P.p) (hrJL : rJ.length = P.n)
    (hmJ : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
    (hkUpd : ∀ (iDot x2 xr curv : BitVec 64),
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ →
      wp Γ Q X (kUpd iDot x2 xr curv) mJ) :
    wp Γ Q X (propCoordSlice probPtr stPtr nBV jBV xjPtr kUpd) mJ := by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len' hXLen hjLt
  have hmCol := (propMem_iff_colMem bJ tW rJ mJ hVal hL0Val hjLt).mp hmJ; clear hmJ
  dsimp only [propCoordSlice]
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, _, _, ()) => i.toNat ≤ P.n) (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => by fsteps_straight; exact hJi _ (Nat.zero_le _))
    (fun Ji (i, x2, xr, ()) hiLe ihI => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hi1 := bv64_add1_lt_dim hiLt hPnMax
    fsteps_straight
    refine wp_pcm_ld_colX i hmCol rfl (hcolLen.symm ▸ hiLt) ?_
    fsteps_straight
    refine wp_pcm_ld_st 13 st0.pRCand hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_r i hmCol rfl (hrJL.symm ▸ hiLt) ?_
    fsteps_straight
    exact ihI (i + 1#64, _, _, ()) (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      (by dsimp only; rw [hi1]; exact hiLt)
  · fsteps_straight
    refine wp_pcm_ld_prob 7 ps.pRho hmCol rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_rho hmCol rfl (hRhoL.symm ▸ hjLt) ?_
    fsteps_straight
    exact hkUpd i x2 xr _ hmCol

/-! ## 5. Excess-Support Prune Phase (`prop_prune_wp`) -/

private theorem prop_prune_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr stPtr uBV nBV pBV kBV : BitVec 64} {Jph : Cont [i64, i64, i64]}
    {phaseBV jSw iSw : BitVec 64} {lam0Ptr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bS tW rS : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mSw : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbSL : bS.length = P.p) (hrSL : rS.length = P.n)
    (hmSw : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
    (hCont : ∀ (jE iE : BitVec 64) (bE rE : List (BitVec 64)) (mE : Mem 64),
      bE.length = P.p → rE.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tW rE R mE →
      Jph (jE, iE, phaseBV + 1, ()) mE) :
    wp Γ Q X (propPruneSub probPtr stPtr uBV nBV pBV kBV (Jph, ()) phaseBV jSw iSw) mSw := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [propPruneSub]
  refine wp_group_2 fun Jp hJp => ?_
  have hEndPhase : ∀ (jE iE : BitVec 64) (mEnd : Mem 64),
      (∃ bE rE : List (BitVec 64), bE.length = P.p ∧ rE.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tW rE R mEnd) →
      Jp (jE, iE, ()) mEnd := fun jE iE mEnd ⟨bE, rE, hbEL, hrEL, hmEnd⟩ => by
    refine hJp jE iE mEnd ?_; clear hJp
    fsteps_straight; exact hCont jE iE bE rE mEnd hbEL hrEL hmEnd
  have hSkipPrune : Jp (jSw, iSw, ()) mSw := hEndPhase jSw iSw mSw ⟨bS, rS, hbSL, hrSL, hmSw⟩
  clear hJp
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hSkipPrune)
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hSkipPrune)
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, i64])
    (fun (jBV, _, ()) => jBV.toNat ≤ P.p) (fun (jBV, _, ()) => P.p - jBV.toNat)
    (fun Jnz hJnz => by fsteps_straight; exact hJnz _ (Nat.zero_le _))
    (fun Jnz (jBV, _nzBV, ()) hjLe ihNz => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
  · have hjLt : jBV.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
    have hj1 := bv64_add1_lt_cardP hjLt hPpMax
    fsteps_straight
    refine wp_group_1 fun Jn hJn => ?_
    have hNzNext : ∀ nzN : BitVec 64, Jn (nzN, ()) mSw := fun nzN => by
      refine hJn nzN mSw ?_; clear hJn
      fsteps_straight
      exact ihNz (jBV + 1#64, nzN, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        (by dsimp only; rw [hj1]; exact hjLt)
    clear hJn
    fsteps_straight
    refine wp_pm_ld_st 11 st0.pBetaCand hmSw rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_beta jBV hmSw rfl (hbSL.symm ▸ hjLt) ?_
    fsteps_straight
    exact wp_jnz_split (fun _ => by fsteps_straight; exact hNzNext _)
      (fun _ => by fsteps_straight; exact hNzNext _)
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64, i64, i64, i64])
      (fun (_, _, _nzC, diBV, ()) mD => diBV.toNat ≤ P.p ∧
        ∃ bD rD : List (BitVec 64), bD.length = P.p ∧ rD.length = P.n ∧
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bD tW rD R mD)
      (fun (_, _, _, diBV, ()) => P.p - diBV.toNat)
      (fun Jd hJd => by fsteps_straight; exact hJd _ mSw ⟨Nat.zero_le _, bS, rS, hbSL, hrSL, hmSw⟩)
      (fun Jd (jD, iD, nzC, diBV, ()) mD hinvD ihD => ?_)
    rcases hinvD with ⟨hdiLe, bD, rD, hbDL, hrDL, hmD⟩
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hEndPhase jD iD mD ⟨bD, rD, hbDL, hrDL, hmD⟩)
    fsteps_straight
    refine wp_jnz_split (fun hdiLtB => ?_) (fun _ => by
      fsteps_straight; exact hEndPhase jD iD mD ⟨bD, rD, hbDL, hrDL, hmD⟩)
    have hdiLt : diBV.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hdiLtB
    have hdi1 := bv64_add1_lt_cardP hdiLt hPpMax
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, i64, f64])
      (fun (jBV, minJ, _, ()) => jBV.toNat ≤ P.p ∧ minJ.toNat ≤ P.p)
      (fun (jBV, _, _, ()) => P.p - jBV.toNat)
      (fun Jm hJm => by fsteps_straight; exact hJm _ ⟨Nat.zero_le _, hPp ▸ Nat.le_refl _⟩)
      (fun Jm (jBV, minJ, minMag, ()) hinvM ihM => ?_)
    rcases hinvM with ⟨hjLeM, hminLe⟩
    fsteps_straight
    refine wp_jnz_split (fun hjLtMB => ?_) (fun _ => ?_)
    · have hjLtM : jBV.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtMB
      have hj1M := bv64_add1_lt_cardP hjLtM hPpMax
      fsteps_straight
      refine wp_group_2 fun Jmn hJmn => ?_
      have hStepMin : ∀ (mN mgN : BitVec 64), mN.toNat ≤ P.p → Jmn (mN, mgN, ()) mD :=
        fun mN mgN hmLe => by
          refine hJmn mN mgN mD ?_; clear hJmn
          fsteps_straight
          exact ihM (jBV + 1#64, mN, mgN, ())
            (by dsimp only; rw [hj1M]; exact nat_sub_succ_lt hjLtM)
            ⟨by rw [hj1M]; exact hjLtM, hmLe⟩
      have hKeepMin : Jmn (minJ, minMag, ()) mD := hStepMin minJ minMag hminLe
      clear hJmn
      fsteps_straight
      refine wp_pm_ld_st 17 st0.pCurAssign hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_cur jBV hmD rfl (Nat.lt_of_lt_of_le hjLtM hassLen) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepMin)
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta jBV hmD rfl (hbDL.symm ▸ hjLtM) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepMin)
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta jBV hmD rfl (hbDL.symm ▸ hjLtM) ?_
      fsteps_straight
      refine wp_group_2 fun Jm2 hJm2 => ?_
      have hStepMin2 : ∀ (mN mgN : BitVec 64), mN.toNat ≤ P.p → Jm2 (mN, mgN, ()) mD :=
        fun mN mgN hmLe => hJm2 mN mgN mD (by fsteps_straight; exact hStepMin mN mgN hmLe)
      have hKeepMin2 : Jm2 (minJ, minMag, ()) mD := hStepMin2 minJ minMag hminLe
      clear hJm2
      fsteps_straight
      refine wp_jnz_split (fun _ => by
        fsteps_straight; exact hStepMin2 jBV _ (Nat.le_of_lt hjLtM)) (fun _ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepMin2)
      fsteps_straight
      exact wp_jnz_split (fun _ => by fsteps_straight; exact hStepMin2 jBV _ (Nat.le_of_lt hjLtM))
        (fun _ => by fsteps_straight; exact hKeepMin2)
    · fsteps_straight
      refine wp_group_2 fun Ja hJa => ?_
      have hAfterMin : ∀ (iN nzN : BitVec 64) (mU : Mem 64),
          (∃ bU rU : List (BitVec 64), bU.length = P.p ∧ rU.length = P.n ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU) →
          Ja (iN, nzN, ()) mU := fun iN nzN mU ⟨bU, rU, hbUL, hrUL, hmU⟩ => by
        refine hJa iN nzN mU ?_; clear hJa
        fsteps_straight
        exact ihD (jBV, iN, nzN, diBV + 1#64, ()) mU
          (by dsimp only; rw [hdi1]; exact nat_sub_succ_lt hdiLt)
          ⟨by rw [hdi1]; exact hdiLt, bU, rU, hbUL, hrUL, hmU⟩
      have hSkipMin : Ja (iD, nzC, ()) mD := hAfterMin iD nzC mD ⟨bD, rD, hbDL, hrDL, hmD⟩
      clear hJa
      fsteps_straight
      refine wp_jnz_split (fun hminLtB => ?_) (fun _ => by fsteps_straight; exact hSkipMin)
      have hminLt : minJ.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hminLtB
      let bD' := bD.set minJ.toNat 0#64
      have hbD'L : bD'.length = P.p := by rw [List.length_set]; exact hbDL
      have hcolMLen : ((pb.xWs.drop (minJ.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
        rw [hPn]; exact col_take_len' hXLen hminLt
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_beta minJ hmD rfl (hbDL.symm ▸ hminLt) ?_
      fsteps_straight
      refine wp_pm_ld_st 11 st0.pBetaCand hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_st_beta minJ hmD rfl (hbDL.symm ▸ hminLt) fun mD1 hmD1 => ?_
      fsteps_straight
      refine wp_pm_ld_prob 3 ps.pX hmD1 rfl (by decide) rfl ?_
      fsteps_straight
      have hmCol1 := (propMem_iff_colMem bD' tW rD mD1 hVal hL0Val hminLt).mp hmD1
      refine wp_loop_inv_mu (ts := [i64])
        (fun (i, ()) mR => i.toNat ≤ P.n ∧ ∃ rU : List (BitVec 64), rU.length = P.n ∧
          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs minJ bD' tW rU R mR)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jr hJr => by fsteps_straight; exact hJr _ mD1 ⟨Nat.zero_le _, rD, hrDL, hmCol1⟩)
        (fun Jr (i, ()) mR hinvR ihR => ?_)
      rcases hinvR with ⟨hiLeR, rU, hrUL, hmR⟩
      fsteps_straight
      refine wp_jnz_split (fun hiLtB => ?_) (fun _ => by
        fsteps_straight
        exact hAfterMin i (nzC - 1#64) mR
          ⟨bD', rU, hbD'L, hrUL, (propMem_iff_colMem bD' tW rU mR hVal hL0Val hminLt).mpr hmR⟩)
      have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
      have hi1 := bv64_add1_lt_dim hiLt hPnMax
      fsteps_straight
      refine wp_pcm_ld_st 13 st0.pRCand hmR rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_st 13 st0.pRCand hmR rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pcm_ld_r i hmR rfl (hrUL.symm ▸ hiLt) ?_
      fsteps_straight
      refine wp_pcm_ld_colX i hmR rfl (hcolMLen.symm ▸ hiLt) ?_
      fsteps_straight
      refine wp_pcm_st_r i hmR rfl (hrUL.symm ▸ hiLt) fun mR1 hmR1 => ?_
      fsteps_straight
      exact ihR (i + 1#64, ()) mR1 (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
        ⟨by rw [hi1]; exact hiLt, _, by rw [List.length_set]; exact hrUL, hmR1⟩

/-! ## 6. Leaf Refresh, Main Phase Loop, & Entry (`bwen_l0_card_node_propose_wp`) -/

private theorem prop_leaf_ref_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV : BitVec 64} {Jref : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bS tW rS : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mSw : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hbSL : bS.length = P.p) (hrSL : rS.length = P.n)
    (hmSw : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
    (hAfter : ∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64),
      rR.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
      Jref (jR, iR, ()) mR) :
    wp Γ Q X (propLeafRefSub probPtr stPtr nBV pBV (Jref, ())) mSw := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [propLeafRefSub]
  refine wp_loop_inv_mu (ts := [i64])
    (fun (iC, ()) mC => iC.toNat ≤ P.n ∧ ∃ rC : List (BitVec 64), rC.length = P.n ∧
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rC R mC)
    (fun (iC, ()) => P.n - iC.toNat)
    (fun Jc hJc => by fsteps_straight; exact hJc _ mSw ⟨Nat.zero_le _, rS, hrSL, hmSw⟩)
    (fun Jc (iC, ()) mC ⟨hiLe, rC, hrCL, hmC⟩ ihC => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : iC.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hi1 := bv64_add1_lt_dim hiLt hPnMax
    fsteps_straight
    refine wp_pm_ld_st 13 st0.pRCand hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_prob 4 ps.pY hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_y iC hmC rfl (hYLen.symm ▸ hiLt) ?_
    fsteps_straight
    refine wp_pm_st_r iC hmC rfl (hrCL.symm ▸ hiLt) fun mC1 hmC1 => ?_
    fsteps_straight
    exact ihC (iC + 1#64, ()) mC1 (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      ⟨by rw [hi1]; exact hiLt, _, by rw [List.length_set]; exact hrCL, hmC1⟩
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64, i64])
      (fun (jR, _, ()) mR => jR.toNat ≤ P.p ∧ ∃ rR : List (BitVec 64), rR.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR)
      (fun (jR, _, ()) => P.p - jR.toNat)
      (fun Jr hJr => by fsteps_straight; exact hJr _ mC ⟨Nat.zero_le _, rC, hrCL, hmC⟩)
      (fun Jr (jR, iR, ()) mR ⟨hjLe, rR, hrRL, hmR⟩ ihR => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
      fsteps_straight; exact hAfter jR iR rR mR hrRL hmR)
    have hjLt : jR.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
    have hj1 := bv64_add1_lt_cardP hjLt hPpMax
    fsteps_straight
    refine wp_pm_ld_st 11 st0.pBetaCand hmR rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_ld_beta jR hmR rfl (hbSL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_group_1 fun Jc hJc => ?_
    have hJcol : ∀ (iN : BitVec 64) (rN : List (BitVec 64)) (mN : Mem 64), rN.length = P.n →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rN R mN →
        Jc (iN, ()) mN := fun iN rN mN hrNL hmN =>
      hJc iN mN (by
        fsteps_straight
        exact ihR (jR + 1#64, iN, ()) mN (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨by rw [hj1]; exact hjLt, rN, hrNL, hmN⟩)
    clear hJc
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJcol iR rR mR hrRL hmR)
    fsteps_straight
    refine wp_pm_ld_prob 3 ps.pX hmR rfl (by decide) rfl ?_
    fsteps_straight
    have hxColLen : ((pb.xWs.drop (jR.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
      rw [hPn]; exact col_take_len' hXLen hjLt
    have hmSplit := (propMem_iff_colMem bS tW rR mR hVal hL0Val hjLt).mp hmR; clear hmR
    refine wp_loop_inv_mu (ts := [i64])
      (fun (iK, ()) mK => iK.toNat ≤ P.n ∧ ∃ rK : List (BitVec 64), rK.length = P.n ∧
        PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jR bS tW rK R mK)
      (fun (iK, ()) => P.n - iK.toNat)
      (fun Jk hJk => by fsteps_straight; exact hJk _ mR ⟨Nat.zero_le _, rR, hrRL, hmSplit⟩)
      (fun Jk (iK, ()) mK ⟨hiKLe, rK, hrKL, hmK⟩ ihK => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hiKLtB => ?_) (fun _ => by
      fsteps_straight
      exact hJcol iK rK mK hrKL ((propMem_iff_colMem bS tW rK mK hVal hL0Val hjLt).mpr hmK))
    have hiKLt : iK.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiKLtB
    have hiK1 := bv64_add1_lt_dim hiKLt hPnMax
    fsteps_straight
    refine wp_pcm_ld_st 13 st0.pRCand hmK rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_st 13 st0.pRCand hmK rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pcm_ld_r iK hmK rfl (hrKL.symm ▸ hiKLt) ?_
    fsteps_straight
    refine wp_pcm_ld_colX iK hmK rfl (hxColLen.symm ▸ hiKLt) ?_
    fsteps_straight
    refine wp_pcm_st_r iK hmK rfl (hrKL.symm ▸ hiKLt) fun mK1 hmK1 => ?_
    fsteps_straight
    exact ihK (iK + 1#64, ()) mK1 (by dsimp only; rw [hiK1]; exact nat_sub_succ_lt hiKLt)
      ⟨by rw [hiK1]; exact hiKLt, _, by rw [List.length_set]; exact hrKL, hmK1⟩

private theorem prop_phase_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV x1 x2 maxSw0BV nPhasesBV : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kTail : Val i64 → Expr Val Cont []}
    {kPrune : Tup Cont [[i64, i64, i64]] → Val i64 → Val i64 → Val i64 → Expr Val Cont []}
    {kLeafRef : Tup Cont [[i64, i64]] → Expr Val Cont []}
    {kCoord : Val i64 → Val i64 → Val f64 → Val i8 → Tup Cont [[i64, f64]] → Val i64 →
      Expr Val Cont []}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbL : bW.length = P.p) (hrL : rW.length = P.n)
    (hMaxSw0 : maxSw0BV.toNat ≤ l0CardMaxLeafIt) (hNPhases : nPhasesBV.toNat ≤ 2)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hkTail : ∀ (jOut : BitVec 64) (bP rP : List (BitVec 64)) (mP : Mem 64),
      bP.length = P.p → rP.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP →
      wp Γ Q X (kTail jOut) mP)
    (hkPrune : ∀ (Jph : Cont [i64, i64, i64]) (phaseBV jSw iSw : BitVec 64)
      (bS rS : List (BitVec 64)) (mSw : Mem 64), bS.length = P.p → rS.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw →
      (∀ (jE iE : BitVec 64) (bE rE : List (BitVec 64)) (mE : Mem 64),
        bE.length = P.p → rE.length = P.n →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tW rE R mE →
        Jph (jE, iE, phaseBV + 1, ()) mE) →
      wp Γ Q X (kPrune (Jph, ()) phaseBV jSw iSw) mSw)
    (hkLeafRef : ∀ (Jref : Cont [i64, i64]) (bS rS : List (BitVec 64)) (mSw : Mem 64),
      bS.length = P.p → rS.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw →
      (∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64), rR.length = P.n →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
        Jref (jR, iR, ()) mR) →
      wp Γ Q X (kLeafRef (Jref, ())) mSw)
    (hkCoord : ∀ (phaseBV jBV maxDBV : BitVec 64) (sBV : BitVec 8) (Jiter : Cont [i64, f64])
      (bJ rJ : List (BitVec 64)) (mJ : Mem 64), jBV.toNat < P.p → bJ.length = P.p →
      rJ.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ →
      (∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
        bU.length = P.p → rU.length = P.n →
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU →
        Jiter (iN, mdN, ()) mU) →
      wp Γ Q X (kCoord phaseBV jBV maxDBV sBV (Jiter, ()) (ps.pX + jBV * ps.n * 8#64)) mJ) :
    wp Γ Q X (propPhaseSlice probPtr stPtr uBV nBV pBV x1 x2
      maxSw0BV nPhasesBV kTail kPrune kLeafRef kCoord) m0 := by
  subst hnBV hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1; have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  dsimp only [propPhaseSlice]
  refine wp_loop_inv_mu (ts := [i64, i64, i64])
    (fun (_, _, phaseBV, ()) mP => phaseBV.toNat ≤ nPhasesBV.toNat ∧
      ∃ (bP rP : List (BitVec 64)), bP.length = P.p ∧ rP.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP)
    (fun (_, _, phaseBV, ()) => nPhasesBV.toNat - phaseBV.toNat)
    (fun Jph hJph => by fsteps_straight; exact hJph _ m0 ⟨Nat.zero_le _, bW, rW, hbL, hrL, hm0⟩)
    (fun Jph (jPh, _iPh, phaseBV, ()) mP hinvP ihP => ?_)
  rcases hinvP with ⟨hphLe, bP, rP, hbPL, hrPL, hmP⟩
  fsteps_straight
  refine wp_jnz_split (fun hphLtB => ?_) (fun _ => by
    fsteps_straight; exact hkTail jPh bP rP mP hbPL hrPL hmP)
  have hphLt : phaseBV.toNat < nPhasesBV.toNat := decide_eq_true_iff.mp hphLtB
  have hph1 := bv64_add1_toNat phaseBV
    (Nat.lt_of_le_of_lt (Nat.le_trans hphLt hNPhases) (by decide))
  fsteps_straight
  refine wp_group_1 fun Jms hJms => ?_
  have hAfterMaxSw : ∀ (maxSwBV : BitVec 64), maxSwBV.toNat ≤ l0CardMaxLeafIt →
      Jms (maxSwBV, ()) mP := fun maxSwBV hMaxSwLe => by
    refine hJms maxSwBV mP ?_; clear hJms
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64, i64, i64])
      (fun (_, _, swBV, ()) mSw => swBV.toNat ≤ maxSwBV.toNat ∧
        ∃ (bS rS : List (BitVec 64)), bS.length = P.p ∧ rS.length = P.n ∧
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
      (fun (_, _, swBV, ()) => maxSwBV.toNat - swBV.toNat)
      (fun Jsw hJsw => by fsteps_straight; exact hJsw _ mP ⟨Nat.zero_le _, bP, rP, hbPL, hrPL, hmP⟩)
      (fun Jsw (jSw, iSw, swBV, ()) mSw hinvSw ihSw => ?_)
    rcases hinvSw with ⟨hswLe, bS, rS, hbSL, hrSL, hmSw⟩
    fsteps_straight
    refine wp_jnz_split (fun hswLtB => ?_) (fun _ => ?_)
    · have hswLt : swBV.toNat < maxSwBV.toNat := decide_eq_true_iff.mp hswLtB
      have hsw1 := bv64_add1_toNat swBV
        (Nat.lt_of_le_of_lt (Nat.le_trans hswLt hMaxSwLe) (by decide))
      fsteps_straight
      refine wp_group_2 fun Jref hJref => ?_
      have hAfterRef : ∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64),
          rR.length = P.n →
          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
          Jref (jR, iR, ()) mR := fun jR iR rR mR hrRL hmR => by
        refine hJref jR iR mR ?_; clear hJref
        fsteps_straight
        refine wp_loop_inv_mu (ts := [i64, i64, f64])
          (fun (jBV, _, _, ()) mJ => jBV.toNat ≤ P.p ∧
            ∃ (bJ rJ : List (BitVec 64)), bJ.length = P.p ∧ rJ.length = P.n ∧
              PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
          (fun (jBV, _, _, ()) => P.p - jBV.toNat)
          (fun Jj hJj => by
            fsteps_straight; exact hJj _ mR ⟨Nat.zero_le _, bS, rR, hbSL, hrRL, hmR⟩)
          (fun Jj (jBV, iJ, maxDBV, ()) mJ hinvJ ihJ => ?_)
        rcases hinvJ with ⟨hjLe, bJ, rJ, hbJL, hrJL, hmJ⟩
        fsteps_straight
        refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
        · have hjLt : jBV.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
          have hj1 := bv64_add1_lt_cardP hjLt hPpMax
          fsteps_straight
          refine wp_pm_ld_st 17 st0.pCurAssign hmJ rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pm_ld_cur jBV hmJ rfl (Nat.lt_of_lt_of_le hjLt hassLen) ?_
          fsteps_straight
          refine wp_group_1 fun Jact hJact => ?_
          have hAfterActive : ∀ (act : BitVec 32), Jact (act, ()) mJ := fun act => by
            refine hJact act mJ ?_; clear hJact
            fsteps_straight
            refine wp_group_2 fun Jiter hJiter => ?_
            have hJit : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
                bU.length = P.p → rU.length = P.n →
                PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU →
                Jiter (iN, mdN, ()) mU := fun iN mdN bU rU mU hbU hrU hmU =>
              hJiter iN mdN mU (by
                fsteps_straight
                exact ihJ (jBV + 1#64, iN, mdN, ()) mU
                  (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                  ⟨by rw [hj1]; exact hjLt, bU, rU, hbU, hrU, hmU⟩)
            have hKeepJ : Jiter (iJ, maxDBV, ()) mJ := hJit iJ maxDBV bJ rJ mJ hbJL hrJL hmJ
            clear hJiter
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeepJ)
            fsteps_straight
            refine wp_pm_ld_prob 3 ps.pX hmJ rfl (by decide) rfl ?_
            fsteps_straight
            exact hkCoord phaseBV jBV maxDBV _ Jiter bJ rJ mJ hjLt hbJL hrJL hmJ hJit
          clear hJact
          fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hAfterActive _) (fun _ => ?_)
          fsteps_straight
          refine wp_group_1 fun Ja2 hJa2 => ?_
          have hAct2 : ∀ a2 : Bool, Ja2 (a2, ()) mJ := fun a2 =>
            hJa2 a2 mJ (by fsteps_straight; exact hAfterActive _)
          clear hJa2
          fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hAct2 _) (fun _ => ?_)
          fsteps_straight
          refine wp_pm_ld_st 11 st0.pBetaCand hmJ rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pm_ld_beta jBV hmJ rfl (hbJL.symm ▸ hjLt) ?_
          fsteps_straight
          exact wp_jnz_split (fun _ => by fsteps_straight; exact hAct2 _)
            (fun _ => by fsteps_straight; exact hAct2 _)
        · fsteps_straight
          refine wp_group_1 fun Jsn hJsn => ?_
          have hSwNext : ∀ swN : BitVec 64, swN.toNat ≤ maxSwBV.toNat →
              maxSwBV.toNat - swN.toNat < maxSwBV.toNat - swBV.toNat →
              Jsn (swN, ()) mJ := fun swN hle hlt =>
            hJsn swN mJ (by
              fsteps_straight; exact ihSw (jBV, iJ, swN, ()) mJ hlt ⟨hle, bJ, rJ, hbJL, hrJL, hmJ⟩)
          clear hJsn
          fsteps_straight
          exact wp_jnz_split
            (fun _ => by
              fsteps_straight
              exact hSwNext maxSwBV (Nat.le_refl _)
                (by rw [Nat.sub_self]; exact Nat.sub_pos_of_lt hswLt))
            (fun _ => by
              fsteps_straight
              exact hSwNext (swBV + 1) (by rw [hsw1]; exact hswLt)
                (by rw [hsw1]; exact nat_sub_succ_lt hswLt))
      clear hJref
      fsteps_straight
      exact wp_jnz_split
        (fun _ => by fsteps_straight; exact hkLeafRef Jref bS rS mSw hbSL hrSL hmSw hAfterRef)
        (fun _ => by fsteps_straight; exact hAfterRef jSw iSw rS mSw hrSL hmSw)
    · fsteps_straight
      exact hkPrune Jph phaseBV jSw iSw bS rS mSw hbSL hrSL hmSw
        fun jE iE bE rE mE hbEL hrEL hmE =>
          ihP (jE, iE, phaseBV + 1, ()) mE (by dsimp only; rw [hph1]; exact nat_sub_succ_lt hphLt)
            ⟨by rw [hph1]; exact hphLt, bE, rE, hbEL, hrEL, hmE⟩
  clear hJms
  fsteps_straight
  exact wp_jnz_split (fun _ => by fsteps_straight; exact hAfterMaxSw maxSw0BV hMaxSw0)
    (fun _ => by fsteps_straight; exact hAfterMaxSw 12#64 (by unfold l0CardMaxLeafIt; decide))

private theorem prop_decomp (probPtr lam0Ptr stPtr uBV sweepsBV : Val i64) (tolBV : Val f64) :
    bwen_l0_card_node_propose_body Val Cont (probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ()) =
      propEntrySlice probPtr stPtr uBV sweepsBV
        (fun nBV pBV kBV exactCard x1 x2 maxSw0BV nPhasesBV =>
          propPhaseSlice probPtr stPtr uBV nBV pBV x1 x2 maxSw0BV nPhasesBV
            (fun xExtra =>
              propTailSlice probPtr stPtr uBV nBV pBV exactCard xExtra
                (fun iInit Jexit =>
                  propNudgeSlice probPtr stPtr nBV pBV iInit Jexit
                    (fun minE denP jBV Jn xj =>
                      propNudgeCoordSub probPtr stPtr tolBV nBV minE denP jBV Jn xj)))
            (fun Jph ph jSw iSw => propPruneSub probPtr stPtr uBV nBV pBV kBV Jph ph jSw iSw)
            (fun Jref => propLeafRefSub probPtr stPtr nBV pBV Jref)
            (fun ph jBV md sBV Jiter xj =>
              propCoordSlice probPtr stPtr nBV jBV xj
                (fun iDot x2 xr curv =>
                  propCoordUpdSub probPtr lam0Ptr stPtr nBV ph jBV md sBV Jiter xj
                    iDot x2 xr curv))) := rfl

public theorem bwen_l0_card_node_propose_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardNodeProposeSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaCandWs, thetaCandWs, rCandWs, curBs, st0, R,
      hm, hVal, hL0Val, hlamLen, hbLen, htLen, hrLen, hassLen, _hassLt, hQ⟩
  unfold Func.wp
  rw [prop_decomp]
  dsimp only [propEntrySlice]
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmP0 := (propMem_iff_spec betaCandWs thetaCandWs rCandWs mem).mp hm
  have hQ' : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m' :=
    fun b' t' r' m' hb' ht' hr' hm' =>
      hQ b' t' r' m' hb' ht' hr' ((propMem_iff_spec b' t' r' m').mpr hm')
  clear hm
  fsteps_straight
  refine wp_pm_ld_prob0 hmP0 rfl ?_
  fsteps_straight
  refine wp_pm_ld_prob 1 ps.p hmP0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_pm_ld_st 19 st0.cardK hmP0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (j, ()) m1 => j.toNat ≤ P.p ∧ ∃ b1 : List (BitVec 64), b1.length = P.p ∧
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs rCandWs R m1)
    (fun (j, ()) => P.p - j.toNat)
    (fun J1 hJ1 => by fsteps_straight; exact hJ1 _ mem ⟨Nat.zero_le _, betaCandWs, hbLen, hmP0⟩)
    (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hjLe, b1, hb1L, hm1⟩
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
    have hj1 := bv64_add1_lt_cardP hjLt hPpMax
    fsteps_straight
    refine wp_pm_ld_st 11 st0.pBetaCand hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_pm_st_beta j hm1 rfl (hb1L.symm ▸ hjLt) fun m1' hm1' => ?_
    fsteps_straight
    exact ih1 (j + 1#64, ()) m1' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨by rw [hj1]; exact hjLt, _, by rw [List.length_set]; exact hb1L, hm1'⟩
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) m2 => i.toNat ≤ P.n ∧ ∃ r2 : List (BitVec 64), r2.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs r2 R m2)
      (fun (i, ()) => P.n - i.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ m1 ⟨Nat.zero_le _, rCandWs, hrLen, hm1⟩)
      (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hiLe, r2, hr2L, hm2⟩
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
    · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
      have hi1 := bv64_add1_lt_dim hiLt hPnMax
      fsteps_straight
      refine wp_pm_ld_st 13 st0.pRCand hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_prob 4 ps.pY hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pm_ld_y i hm2 rfl (hYLen.symm ▸ hiLt) ?_
      fsteps_straight
      refine wp_pm_st_r i hm2 rfl (hr2L.symm ▸ hiLt) fun m2' hm2' => ?_
      fsteps_straight
      exact ih2 (i + 1#64, ()) m2' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
        ⟨by rw [hi1]; exact hiLt, _, by rw [List.length_set]; exact hr2L, hm2'⟩
    · fsteps_straight
      refine wp_join_same_uncond (ts := [i64]) (fun _ (sw0, ()) => ?_) (fun J0 hJ0 => by
        fsteps_straight
        exact wp_jnz_split (fun _ => by fsteps_straight; exact hJ0 _)
          (fun _ => by fsteps_straight; exact hJ0 _))
      fsteps_straight
      refine wp_join_same_uncond (ts := [i64]) (fun _ (sw1, ()) => ?_) (fun J1 hJ1 => by
        fsteps_straight
        exact wp_jnz_split (fun _ => by fsteps_straight; exact hJ1 _)
          (fun _ => by fsteps_straight; exact hJ1 _))
      fsteps_straight
      refine wp_join_same (ts := [i64]) (fun (sw2, ()) => sw2.toNat ≤ l0CardMaxLeafIt)
        (fun _ (sw2, ()) hSw2Le => ?_) (fun J2 hJ2 => by
          fsteps_straight
          exact wp_jnz_split
            (fun _ => by fsteps_straight; exact hJ2 _ (by unfold l0CardMaxLeafIt; decide))
            (fun hleB => by
              dsimp only [Arg.val] at hleB
              have hle : sw1.toNat ≤ l0CardMaxLeafIt :=
                Nat.not_lt.mp (decide_eq_false_iff_not.mp hleB)
              fsteps_straight; exact hJ2 _ hle))
      fsteps_straight
      refine wp_join_same (ts := [i64]) (fun (np, ()) => np.toNat ≤ 2)
        (fun _ (np, ()) hnp => ?_) (fun Jnp hJnp => by
          fsteps_straight
          exact wp_jnz_split (fun _ => by fsteps_straight; exact hJnp _ (by decide))
            (fun _ => by fsteps_straight; exact hJnp _ (by decide)))
      simp only [Blocks.get]
      refine prop_phase_wp rfl rfl hVal hL0Val hassLen hb1L hr2L hSw2Le hnp hm2 ?_ ?_ ?_ ?_
      · intro _ bP rP mP hbPL hrPL hmP
        refine prop_tail_wp rfl rfl hVal hL0Val hbPL htLen hrPL hmP hQ' ?_
        intro _ _ tC rC mL _ hrCL hmL hEx
        refine prop_nudge_wp rfl rfl hVal hL0Val hassLen hbPL hmL hEx ?_
        intro _ _ _ _ _ _ hjLt hbCL hmN hNext
        exact prop_nudge_coord_wp rfl rfl hVal hL0Val hjLt hbCL hrCL hmN hNext
      · intro _ _ _ _ _ _ _ hbSL hrSL hmSw hC
        exact prop_prune_wp rfl rfl hVal hL0Val hassLen hbSL hrSL hmSw hC
      · intro _ _ _ _ hbSL hrSL hmSw hA
        exact prop_leaf_ref_wp rfl rfl hVal hL0Val hbSL hrSL hmSw hA
      · intro _ _ _ _ _ _ _ _ hjLt hbJL hrJL hmJ hC
        refine prop_coord_wp rfl rfl hVal hL0Val hjLt hrJL hmJ ?_
        intro _ _ _ _ hmCol
        exact prop_coord_upd_wp rfl rfl hVal hlamLen hjLt hbJL hrJL hmCol
          fun iN mdN bU rU mU hbU hrU hmU =>
            hC iN mdN bU rU mU hbU hrU
              ((propMem_iff_colMem bU thetaCandWs rU mU hVal hL0Val hjLt).mpr hmU)

#assert_std3 bwen_l0_card_node_propose_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose
