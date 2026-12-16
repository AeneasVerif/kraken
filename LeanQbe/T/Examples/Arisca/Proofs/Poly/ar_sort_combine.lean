/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_sort_combine` (`Arisca.Proofs.Poly.ar_sort_combine`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-! ## 1. Loop Invariants & Pure/Call Helpers -/

private theorem CombineInv.start {nOut : Nat} {srcPool qm : List (BitVec 32)}
    {ql qh : List (BitVec 64)} {aArr : List (BitVec 32)} {qn : Nat}
    {qlPtr qhPtr ixPtr : BitVec 64} {Rcmb : Mem 64 → Prop} {m : Mem 64}
    (hperm : PermN aArr qn)
    (hm : (array64 qlPtr ql ⋆ array64 qhPtr qh ⋆ array (t := i32) ixPtr aArr ⋆ Rcmb) m) :
    CombineInv nOut srcPool qm ql qh aArr qn qlPtr qhPtr ixPtr Rcmb 0 0 m :=
  ⟨ql, qh, aArr, rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _,
    fun _ hp => by omega, fun _ _ _ => rfl, by simp, fun _ hp => by omega,
    fun _ _ => ⟨rfl, rfl⟩, (fun σ => by
      have h1 : polyEvalIdxOf nOut σ srcPool qm ql qh aArr 0 qn =
          ((List.range qn).map (fun k => (aArr.getD k 0#32).toNat)).foldl
            (fun acc idx => acc + termEval nOut σ srcPool qm ql qh idx) 0#nOut := by
        simp [polyEvalIdxOf, List.foldl_map]
      have h2 : polyEval nOut σ srcPool qm ql qh qn =
          (List.range qn).foldl
            (fun acc idx => acc + termEval nOut σ srcPool qm ql qh idx) 0#nOut := by
        simp [polyEval, polyEvalRange]
      simp only [polyEvalIdxOf_nil, Nat.sub_zero, BitVec.zero_add]
      rw [h1, h2]; exact foldl_add_perm _ hperm), hm⟩

private theorem bv64_zext32_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem merge_lo2w_toNat {lo w : BitVec 64} (h64b : lo.toNat + 2 * w.toNat < 2 ^ 64) :
    (lo + 2#64 * w).toNat = lo.toNat + 2 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by omega : 2 * w.toNat < 2 ^ 64), Nat.mod_eq_of_lt h64b]

private theorem wp_call_qm_mcmp {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    {a1 a2 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {poolBase poolPtr : BitVec 64} {srcPool qm : List (BitVec 32)} {qn idxA idxB : Nat}
    {Rmc : Mem 64 → Prop} {m : Mem 64}
    (hQmOk : ∀ i < qn,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hpool : poolPtr = poolBase) (hA_qn : idxA < qn) (hB_qn : idxB < qn)
    (hA_qm : idxA < qm.length) (hB_qm : idxB < qm.length)
    (ha1 : a1.val = poolPtr + BitVec.setWidth 64 (qm[idxA]'hA_qm) * 4)
    (ha2 : a2.val = poolPtr + BitVec.setWidth 64 (qm[idxB]'hB_qm) * 4)
    (hm : (array (t := i32) poolBase srcPool ⋆ Rmc) m)
    (hk : ∀ cmp : BitVec 32,
      (cmp = 0#32 → symListAt srcPool (qm.getD idxA 0#32).toNat =
        symListAt srcPool (qm.getD idxB 0#32).toNat) → wp Γ Q X (k (cmp, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "ar_mcmp" [i64, i64] [i32] (a1, a2, ()) k .auto) m :=
  FC.Head.head_wp_call rfl (hMcmp _ _ _ _
    ⟨poolBase, srcPool, (qm.getD idxA 0#32).toNat, (qm.getD idxB 0#32).toNat, Rmc,
      ha1.trans (qm_pool_ptr_eq poolPtr poolBase qm hA_qm hpool),
      ha2.trans (qm_pool_ptr_eq poolPtr poolBase qm hB_qm hpool),
      (hQmOk idxA hA_qn).1, (hQmOk idxB hB_qn).1, (hQmOk idxA hA_qn).2, hm, hk⟩)

private def SortInitInv (s : ArCtxState) (ix : List (BitVec 32)) (Rix : Mem 64 → Prop)
    (rem : Nat) (xs : Tup Val [i32]) (m1 : Mem 64) : Prop :=
  let (i, _) := xs
  ∃ a1 : List (BitVec 32), a1.length = ix.length ∧ i.toNat ≤ s.qn.toNat ∧
    rem = s.qn.toNat - i.toNat ∧ (∀ t < i.toNat, (a1.getD t 0#32).toNat = t) ∧
    (array (t := i32) s.ix a1 ⋆ Rix) m1

private def InsBlockInv (s : ArCtxState) (ix : List (BitVec 32))
    (Rix : Mem 64 → Prop) (irem : Nat) (xs : Tup Val [i32]) (m2 : Mem 64) : Prop :=
  let (i2, _) := xs
  ∃ a2 : List (BitVec 32), a2.length = ix.length ∧ PermN a2 s.qn.toNat ∧
    irem = s.qn.toNat - min i2.toNat s.qn.toNat ∧ i2.toNat < s.qn.toNat + 16 ∧
    (array (t := i32) s.ix a2 ⋆ Rix) m2

private def InsJInv (s : ArCtxState) (ix : List (BitVec 32)) (i2 e : BitVec 32)
    (Rix : Mem 64 → Prop) (jrem : Nat) (xs : Tup Val [i32]) (m3 : Mem 64) : Prop :=
  let (j2, _) := xs
  ∃ a3 : List (BitVec 32), a3.length = ix.length ∧ PermN a3 s.qn.toNat ∧
    i2.toNat + 1 ≤ j2.toNat ∧ j2.toNat ≤ e.toNat + 1 ∧
    jrem = (e.toNat + 1) - min j2.toNat (e.toNat + 1) ∧ (array (t := i32) s.ix a3 ⋆ Rix) m3

private def InsQInv (s : ArCtxState) (ix : List (BitVec 32)) (i2 j2 x : BitVec 32)
    (Rix : Mem 64 → Prop) (qrem : Nat) (xs : Tup Val [i32]) (m4 : Mem 64) : Prop :=
  let (q2, _) := xs
  ∃ a4 : List (BitVec 32), a4.length = ix.length ∧ i2.toNat ≤ q2.toNat ∧
    q2.toNat ≤ j2.toNat ∧ qrem = q2.toNat ∧ PermN (a4.set q2.toNat x) s.qn.toNat ∧
    (array (t := i32) s.ix a4 ⋆ Rix) m4

private def MergeWInv (s : ArCtxState) (ix ix2 : List (BitVec 32))
    (Rmerge : Mem 64 → Prop) (wrem : Nat) (xs : Tup Val [i64, i64, i64]) (mW : Mem 64) : Prop :=
  let (aPtr, bPtr, w, _) := xs
  ∃ aArr bArr : List (BitVec 32),
    ((aPtr = s.ix ∧ bPtr = s.ix2 ∧ aArr.length = ix.length ∧ bArr.length = ix2.length) ∨
     (aPtr = s.ix2 ∧ bPtr = s.ix ∧ aArr.length = ix2.length ∧ bArr.length = ix.length)) ∧
    PermN aArr s.qn.toNat ∧ 16 ≤ w.toNat ∧ w.toNat ≤ 2 * max 16 s.qn.toNat ∧
    wrem = 2 * max 16 s.qn.toNat - w.toNat ∧
    (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bArr ⋆ Rmerge) mW

private def MergeLoInv (aPtr bPtr : BitVec 64) (aArr bArr : List (BitVec 32)) (qn : Nat)
    (w : BitVec 64) (Rmerge : Mem 64 → Prop) (lorem : Nat) (xs : Tup Val [i64])
    (mL : Mem 64) : Prop :=
  let (lo, _) := xs
  ∃ bCur : List (BitVec 32),
    bCur.length = bArr.length ∧ lo.toNat ≤ qn + 2 * w.toNat ∧
    lorem = (qn + 2 * w.toNat) - lo.toNat ∧
    ((List.range (min lo.toNat qn)).map (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat qn)).map (fun t => (aArr.getD t 0#32).toNat)) ∧
    (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bCur ⋆ Rmerge) mL

private def MergeChunkLoopInv (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi : Nat) (Rmerge : Mem 64 → Prop) (pqrem : Nat) (xs : Tup Val [i32, i32, i32])
    (mM : Mem 64) : Prop :=
  let (p, q, o, _) := xs
  pqrem = (hi - lo) - (o.toNat - lo) ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi p.toNat q.toNat o.toNat Rmerge mM

private def MergePInv (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi q : Nat) (Rmerge : Mem 64 → Prop) (prem : Nat) (xs : Tup Val [i32, i32])
    (mP : Mem 64) : Prop :=
  let (p1, o1, _) := xs
  prem = mid - p1.toNat ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi p1.toNat q o1.toNat Rmerge mP

private def MergeQInv (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi : Nat) (Rmerge : Mem 64 → Prop) (qrem : Nat) (xs : Tup Val [i32, i32])
    (mQ : Mem 64) : Prop :=
  let (q1, o2, _) := xs
  qrem = hi - q1.toNat ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi mid q1.toNat o2.toNat Rmerge mQ

private def CombineLoopInv (nOut qn : Nat) (srcPool qm : List (BitVec 32))
    (ql qh : List (BitVec 64)) (aArr : List (BitVec 32)) (qlPtr qhPtr ixPtr : BitVec 64)
    (Rcmb : Mem 64 → Prop) (irem : Nat) (xs : Tup Val [i32, i32]) (mC : Mem 64) : Prop :=
  let (i, k, _) := xs
  irem = qn - i.toNat ∧
  CombineInv nOut srcPool qm ql qh aArr qn qlPtr qhPtr ixPtr Rcmb k.toNat i.toNat mC

private def CombineJInv (nOut qn i : Nat) (srcPool qm : List (BitVec 32))
    (ql qh : List (BitVec 64)) (aArr : List (BitVec 32)) (h0 : BitVec 32)
    (mC : Mem 64) (jrem : Nat) (xs : Tup Val [i64, i64, i32]) (mJ : Mem 64) : Prop :=
  let (l, h, j, _) := xs
  mJ = mC ∧ i + 1 ≤ j.toNat ∧ j.toNat ≤ qn ∧ jrem = qn - j.toNat ∧
  (∀ σ : Nat → Bool,
    (if monoValL σ (symListAt srcPool (qm.getD h0.toNat 0#32).toNat)
      then coeff128 nOut l h else 0#nOut) +
      polyEvalIdxOf nOut σ srcPool qm ql qh aArr j.toNat (qn - j.toNat) =
      polyEvalIdxOf nOut σ srcPool qm ql qh aArr i (qn - i))

private theorem sort_combine_init_step {a1 : List (BitVec 32)} {i : BitVec 32}
    (ha1_id : ∀ t < i.toNat, (a1.getD t 0#32).toNat = t) (hi_ix : i.toNat < a1.length) :
    ∀ t < i.toNat + 1, ((a1.set i.toNat i).getD t 0#32).toNat = t := by
  intro t ht; rw [getD_set_eq a1 0#32 i hi_ix]
  by_cases hti : t = i.toNat
  · subst hti; simp
  · simp only [hti, ↓reduceIte]; exact ha1_id t (by omega)

private theorem sort_combine_vqm1_lt {a4 : List (BitVec 32)} {q2 x : BitVec 32} {qn : Nat}
    (hq_lt : q2.toNat < a4.length) (hqm1_lt : q2.toNat - 1 < a4.length) (hq_pos : 1 ≤ q2.toNat)
    (hperm4 : PermN (a4.set q2.toNat x) qn) (hhi : q2.toNat ≤ qn) :
    (a4[q2.toNat - 1]'hqm1_lt).toNat < qn := by
  have hv_eq := (getD_eq_getElem a4 0#32 hqm1_lt).symm
  have hget : ((a4.set q2.toNat x).getD (q2.toNat - 1) 0#32).toNat =
      (a4[q2.toNat - 1]'hqm1_lt).toNat := by
    rw [getD_set_eq a4 0#32 x hq_lt]
    simp only [show q2.toNat - 1 ≠ q2.toNat by omega, ↓reduceIte, hv_eq]
  rw [← hget]; exact hperm4.mem_lt (by omega)

private theorem sort_combine_ins_next {s : ArCtxState} {ix : List (BitVec 32)}
    {i2 j2 q2 x : BitVec 32} {a4 : List (BitVec 32)} {Rix : Mem 64 → Prop} {m' : Mem 64}
    (ha4_len : a4.length = ix.length) (hqn_ix : s.qn.toNat ≤ ix.length)
    (hj_qn : j2.toNat < s.qn.toNat) (hq_j : q2.toNat ≤ j2.toNat) (hq_gt : i2.toNat < q2.toNat)
    (hqm1 : (q2 - 1#32).toNat = q2.toNat - 1) (hqm1_lt : q2.toNat - 1 < a4.length)
    (hperm4 : PermN (a4.set q2.toNat x) s.qn.toNat)
    (hm' : (array (t := i32) s.ix (a4.set q2.toNat (a4[q2.toNat - 1]'hqm1_lt)) ⋆ Rix) m') :
    InsQInv s ix i2 j2 x Rix (q2.toNat - 1) (q2 - 1#32, ⟨⟩) m' := by
  refine ⟨_, by simp [ha4_len], by omega, by omega, hqm1.symm, ?_, hm'⟩
  rw [hqm1]; exact hperm4.insert_shift (by omega) (by omega) (by omega)
    (getD_eq_getElem a4 0#32 hqm1_lt).symm

private theorem sort_combine_w_next {s : ArCtxState} {aPtr bPtr w lo : BitVec 64}
    {ix ix2 aArr bArr bCur : List (BitVec 32)} {Rmerge : Mem 64 → Prop} {mL : Mem 64}
    (hptrs : (aPtr = s.ix ∧ bPtr = s.ix2 ∧ aArr.length = ix.length ∧ bArr.length = ix2.length) ∨
      (aPtr = s.ix2 ∧ bPtr = s.ix ∧ aArr.length = ix2.length ∧ bArr.length = ix.length))
    (hpermA : PermN aArr s.qn.toNat) (hb_len : bCur.length = bArr.length)
    (hlo_ge : s.qn.toNat ≤ lo.toNat)
    (hprevL : ((List.range (min lo.toNat s.qn.toNat)).map
      (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat s.qn.toNat)).map (fun t => (aArr.getD t 0#32).toNat)))
    (hw_lo : 16 ≤ w.toNat) (hw_w2 : (w * 2#64).toNat = 2 * w.toNat)
    (hw2_bd : (w * 2#64).toNat ≤ 2 * max 16 s.qn.toNat)
    (hmL : (array (t := i32) bPtr bCur ⋆ array (t := i32) aPtr aArr ⋆ Rmerge) mL) :
    MergeWInv s ix ix2 Rmerge (2 * max 16 s.qn.toNat - (w * 2#64).toNat)
      (bPtr, aPtr, w * 2#64, ⟨⟩) mL := by
  rw [Nat.min_eq_right hlo_ge] at hprevL
  refine ⟨bCur, aArr, ?_, hprevL.trans hpermA, by rw [hw_w2]; omega, hw2_bd, rfl, hmL⟩
  rcases hptrs with ⟨ha, hb, hal, hbl⟩ | ⟨ha, hb, hal, hbl⟩ <;> simp [ha, hb, hal, hbl, hb_len]

private theorem sort_combine_lo_next {aPtr bPtr w lo : BitVec 64}
    {aArr bArr bCur bQ : List (BitVec 32)} {midNat hiNat qn : Nat}
    {Rmerge : Mem 64 → Prop} {mQ : Mem 64}
    (hbQ_len : bQ.length = bArr.length) (h64b : lo.toNat + 2 * w.toNat < 2 ^ 64)
    (hlo_mid : lo.toNat ≤ midNat) (hmid_hi : midNat ≤ hiNat) (hhi_qn : hiNat ≤ qn)
    (hhi_v : hiNat = min (lo.toNat + 2 * w.toNat) qn)
    (hprevL : ((List.range (min lo.toNat qn)).map (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat qn)).map (fun t => (aArr.getD t 0#32).toNat)))
    (hkeepQ : ∀ t < lo.toNat, bQ.getD t 0#32 = bCur.getD t 0#32)
    (hpermQ : ((List.range (hiNat - lo.toNat)).map
        (fun t => (bQ.getD (lo.toNat + t) 0#32).toNat)).Perm
      ((List.range (hiNat - lo.toNat)).map (fun t => (aArr.getD (lo.toNat + t) 0#32).toNat)))
    (hmQ : (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bQ ⋆ Rmerge) mQ) :
    MergeLoInv aPtr bPtr aArr bArr qn w Rmerge
      ((qn + 2 * w.toNat) - (lo + 2#64 * w).toNat) (lo + 2#64 * w, ⟨⟩) mQ := by
  have hlo2w := merge_lo2w_toNat h64b
  refine ⟨bQ, hbQ_len, by rw [hlo2w]; omega, rfl, ?_, hmQ⟩
  rw [hlo2w]; exact merge_lo_next_perm (mid := midNat) (le_trans hlo_mid hmid_hi) (by omega)
    hhi_v hprevL hkeepQ (by simpa [Nat.sub_self] using hpermQ)

private theorem sort_combine_jj_step {nOut qn : Nat}
    {srcPool qm : List (BitVec 32)} {ql qh qlC qhC : List (BitVec 64)}
    {aArr aC : List (BitVec 32)} {h0 : BitVec 32} {mC : Mem 64}
    {i j : BitVec 32} {l h nl nh : BitVec 64} {hj_aC : j.toNat < aC.length}
    (hj_lt : j.toNat < qn) (hj_lo : i.toNat + 1 ≤ j.toNat)
    (haj_ql : (aC[j.toNat]'hj_aC).toNat < qlC.length)
    (haj_qh : (aC[j.toNat]'hj_aC).toNat < qhC.length)
    (haj_eq : aC[j.toNat]'hj_aC = aArr.getD j.toNat 0#32)
    (haj_unmod : qlC.getD (aArr.getD j.toNat 0#32).toNat 0#64 =
        ql.getD (aArr.getD j.toNat 0#32).toNat 0#64 ∧
      qhC.getD (aArr.getD j.toNat 0#32).toNat 0#64 =
        qh.getD (aArr.getD j.toNat 0#32).toNat 0#64)
    (hsym : symListAt srcPool (qm.getD (aArr.getD j.toNat 0#32).toNat 0#32).toNat =
      symListAt srcPool (qm.getD h0.toNat 0#32).toNat)
    (hcadd : coeff128 nOut nl nh =
      coeff128 nOut l h + coeff128 nOut (qlC[(aC[j.toNat]'hj_aC).toNat]'haj_ql)
        (qhC[(aC[j.toNat]'hj_aC).toNat]'haj_qh))
    (hjp1 : (j + 1#32).toNat = j.toNat + 1)
    (hjSum : ∀ σ : Nat → Bool,
      (if monoValL σ (symListAt srcPool (qm.getD h0.toNat 0#32).toNat)
        then coeff128 nOut l h else 0#nOut) +
        polyEvalIdxOf nOut σ srcPool qm ql qh aArr j.toNat (qn - j.toNat) =
      polyEvalIdxOf nOut σ srcPool qm ql qh aArr i.toNat (qn - i.toNat)) :
    CombineJInv nOut qn i.toNat srcPool qm ql qh aArr h0 mC
      (qn - (j + 1#32).toNat) (nl, nh, j + 1#32, ⟨⟩) mC := by
  have hcadd' : coeff128 nOut nl nh = coeff128 nOut l h +
      coeff128 nOut (ql.getD (aArr.getD j.toNat 0#32).toNat 0#64)
        (qh.getD (aArr.getD j.toNat 0#32).toNat 0#64) := by
    rw [hcadd, ← getD_eq_getElem qlC 0#64 haj_ql, ← getD_eq_getElem qhC 0#64 haj_qh,
      haj_eq, haj_unmod.1, haj_unmod.2]
  refine ⟨rfl, by omega, by omega, rfl, fun σ => ?_⟩
  rw [hjp1]; exact combine_cadd_step hj_lt hsym hcadd' (hjSum σ)

/-! ## 2. Phase Sub-AST Extractors -/

private c0_subexpr! sortCombineMergeExpr from ar_sort_combine_body at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, letSkip 1, loadSkip 1,
   group, body 0, letSkip 1, jnzF, group, body 0, letSkip 1, jnzF]

private c0_subexpr! sortCombineCombineExpr from sortCombineMergeExpr at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! sortCombineMergeChunkExpr from sortCombineMergeExpr at
  [to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1]

private c0_subexpr! sortCombineMergeTailExpr from sortCombineMergeChunkExpr at
  [body 0, to_group 1, body 0, to_group 1]

private c0_subexpr! sortCombineInsExpr from ar_sort_combine_body at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, letSkip 1, loadSkip 1,
   group, body 0, letSkip 1, jnzF, group]

private c0_subexpr! sortCombineInsJExpr from sortCombineInsExpr at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1]

private theorem sort_combine_ins_j_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    {cx poolPtr : BitVec 64} {Q : Post [i32]} {X : XPost} {s : ArCtxState}
    {srcPool qm ix ix2 a2 : List (BitVec 32)} {ql qh : List (BitVec 64)}
    {Rix Rbase : Mem 64 → Prop} {J2 : Cont [i32]} {i2 e : BitVec 32} {m2 : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat) (hix_len : s.qcap.toNat ≤ ix.length)
    (hqm_len : s.qcap.toNat ≤ qm.length)
    (hpool_eq : poolPtr = s.pool.getD s.pc.toNat 0#64)
    (hQmOk : ∀ i < s.qn.toNat,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRix : Rix = arCtxMem cx s ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆
      array64 s.ql ql ⋆ array64 s.qh qh ⋆ array (t := i32) s.ix2 ix2 ⋆ Rbase)
    (he_le : e.toNat ≤ s.qn.toNat)
    (hi2p1 : (i2 + 1#32).toNat = i2.toNat + 1)
    (hi2_e : i2.toNat + 1 ≤ e.toNat)
    (ha2_len : a2.length = ix.length) (hperm2 : PermN a2 s.qn.toNat)
    (hm2 : (array (t := i32) s.ix a2 ⋆ Rix) m2)
    (hDone : ∀ (a3 : List (BitVec 32)) (m3 : Mem 64),
      a3.length = ix.length → PermN a3 s.qn.toNat → (array (t := i32) s.ix a3 ⋆ Rix) m3 →
      J2 (i2 + 16#32, ⟨⟩) m3) :
    wp Γ Q X (sortCombineInsJExpr s.ix poolPtr s.qm (J2, ()) i2 e (i2 + 1#32)) m2 := by
  delta sortCombineInsJExpr
  refine wp_loop_group (InsJInv s ix i2 e Rix) ?_ ?_
  · intro J3 jrem ⟨j2, ⟨⟩⟩ m3 hrec3 ⟨a3, ha3_len, hperm3, hj_lo, hj_hi, hjrem, hm3⟩
    clear hm2
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hj_lt : j2.toNat < e.toNat := by omega
          have hj_ix : j2.toNat < a3.length := by omega
          have hj_p1 := bv32_succ_toNat (v := j2) (by have := s.qn.isLt; omega)
          let x := a3[j2.toNat]'hj_ix
          have hx_lt : x.toNat < s.qn.toNat := by
            dsimp only [x]; rw [← getD_eq_getElem a3 0#32 hj_ix]; exact hperm3.mem_lt (by omega)
          have hx_qm : x.toNat < qm.length := by omega
        fsteps_nogrp
        ftactic =>
          refine wp_loop_group (InsQInv s ix i2 j2 x Rix) ?_ ?_
          · intro J4 qrem ⟨q2, ⟨⟩⟩ m4 hrec4 ⟨a4, ha4_len, hq_lo, hq_hi, hqrem, hperm4, hm4⟩
            clear hm3
            refine wp_join_group (fun (_ : Tup Val []) mE => mE = m4) ?_ ?_
            · rintro JE ⟨⟩ mE hmE; subst mE
              have hq_lt : q2.toNat < a4.length := by omega
              sym =>
                peel_blocks; fsteps_nogrp
                ftactic =>
                  exact hrec3 ((e.toNat + 1) - min (j2 + 1#32).toNat (e.toNat + 1))
                    (j2 + 1#32, ⟨⟩) _ (by omega)
                    ⟨a4.set q2.toNat x, by simp [ha4_len], hperm4,
                      by omega, by omega, rfl, by rename_i hm_s; fold_pk at hm_s; fperm hm_s⟩
            · intro JE hJE
              sym =>
                peel_blocks; fstep; fstep
                · ftactic =>
                    have hq_gt : i2.toNat < q2.toNat := by omega
                    have hqm1 : (q2 - 1#32).toNat = q2.toNat - 1 := by wnf_omega
                    have hq_lt : q2.toNat < a4.length := by omega
                    have hqm1_lt : q2.toNat - 1 < a4.length := by omega
                    have hv_lt := sort_combine_vqm1_lt hq_lt hqm1_lt
                      (by omega) hperm4 (by omega)
                    have hv_qm : (a4[q2.toNat - 1]'hqm1_lt).toNat < qm.length := by omega
                    rw [hRix] at hm4
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_qm_mcmp hMcmp hQmOk hpool_eq hv_lt hx_lt hv_qm hx_qm ?_ ?_
                      (Rmc := arCtxMem cx s ⋆ array (t := i32) s.qm qm ⋆
                        array64 s.ql ql ⋆ array64 s.qh qh ⋆ array (t := i32) s.ix a4 ⋆
                        array (t := i32) s.ix2 ix2 ⋆ Rbase)
                      (by fperm hm4) fun cmp _ => ?_
                    · rfl
                    · rfl
                    · sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hrec4 (q2.toNat - 1) (q2 - 1#32, ⟨⟩) _ (by omega)
                              (sort_combine_ins_next ha4_len (by omega) (by omega) hq_hi hq_gt
                                hqm1 hqm1_lt hperm4
                                (by rw [hRix]; rename_i hm_s; fold_pk at hm_s; fperm hm_s))
                        · ftactic => exact rfl
                · fsteps_nogrp; ftactic => exact rfl
          · intro J4 hJ4
            exact hJ4 j2.toNat (j2, ⟨⟩) m3 ⟨a3, ha3_len, by omega, le_refl _, rfl,
              by rw [List.set_getElem_self hj_ix]; exact hperm3, hm3⟩
      · fsteps_nogrp
        ftactic => exact hDone a3 m3 ha3_len hperm3 hm3
  · intro J3 hJ3
    exact hJ3 ((e.toNat + 1) - min (i2 + 1#32).toNat (e.toNat + 1))
      (i2 + 1#32, ⟨⟩) m2 ⟨a2, ha2_len, hperm2, by omega, by omega, rfl, hm2⟩

/-! ## 3. Phase 3: Deduplicate / Combine (`sort_combine_combine_phase`) -/

private theorem sort_combine_combine_phase (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx : Val i64} {Q : Post [i32]} {X : XPost} {s : ArCtxState}
    {srcPool qm : List (BitVec 32)} {ql qh : List (BitVec 64)}
    {aArr bArr : List (BitVec 32)} {Rbase : Mem 64 → Prop}
    {poolPtr aPtr bPtr : BitVec 64} {mW : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hql_len : s.qcap.toNat ≤ ql.length)
    (hqh_len : s.qcap.toNat ≤ qh.length) (ha_len : s.qcap.toNat ≤ aArr.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi)
    (hQmOk : ∀ i < s.qn.toNat,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hpool_eq : poolPtr = s.pool.getD s.pc.toNat 0#64)
    (hpermA : PermN aArr s.qn.toNat)
    (hmW : (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) s.qm qm ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
      array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bArr ⋆ Rbase) mW)
    (hPost : ∀ (k : BitVec 32) (qlC qhC : List (BitVec 64)) (aC : List (BitVec 32)) (mC : Mem 64),
      let sMid : ArCtxState := { s with ix := aPtr, ix2 := bPtr }
      k.toNat ≤ s.qn.toNat → qlC.length = ql.length → qhC.length = qh.length →
      aC.length = aArr.length →
      (∀ p < k.toNat, (aC.getD p 0#32).toNat < s.qn.toNat) →
      ((List.range k.toNat).map (fun p => (aC.getD p 0#32).toNat)).Nodup →
      (∀ σ : Nat → Bool,
        polyEvalIdxOf s.modW σ srcPool qm qlC qhC aC 0 k.toNat =
          polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
      (array64 s.ql qlC ⋆ array64 s.qh qhC ⋆ array (t := i32) sMid.ix aC ⋆
        arCtxMem cx sMid ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) s.qm qm ⋆ array (t := i32) sMid.ix2 bArr ⋆ Rbase) mC →
      Q (k, ⟨⟩) mC) :
    wp Γ Q X (sortCombineCombineExpr cx s.qn poolPtr s.qm aPtr bPtr) mW := by
  have hl_s : ArCtxLengthsOk s := arCtxMem_lengths4 ((by fperm hmW) :
    (arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) s.qm qm ⋆ (array64 s.ql ql ⋆ array64 s.qh qh ⋆
        array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bArr ⋆ Rbase)) mW)
  delta sortCombineCombineExpr
  sym => fsteps_nogrp; ftactic =>
      let sMid : ArCtxState := { s with ix := aPtr, ix2 := bPtr }
      let Rcmb0 := array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) s.qm qm ⋆ array (t := i32) sMid.ix2 bArr ⋆ Rbase
      let Rcmb := arCtxMem cx sMid ⋆ Rcmb0
      refine wp_loop_group (CombineLoopInv s.modW s.qn.toNat srcPool qm ql qh
          aArr s.ql s.qh sMid.ix Rcmb) ?_ ?_
      · intro JC irem ⟨i, k, ⟨⟩⟩ mC hrecC ⟨hirem, qlC, qhC, aC, hqlC_len, hqhC_len,
            haC_len, hk_i, hi_qn, hsrcA, hrestA, hndA, hltA, hqlUnmod, hevalC, hmC⟩
        sym =>
          peel_blocks; fstep; fstep
          · ftactic =>
              have hi_lt : i.toNat < s.qn.toNat := by omega
              have hi_aC : i.toNat < aC.length := by omega
              have hip1 : (i + 1#32).toNat = i.toNat + 1 :=
                bv32_succ_toNat (by have := s.qn.isLt; omega)
              let h0 := aC[i.toNat]'hi_aC
              have hh0_eq : h0 = aArr.getD i.toNat 0#32 := by
                dsimp only [h0]; rw [← getD_eq_getElem aC 0#32 hi_aC]
                exact hrestA i.toNat (le_refl _) hi_lt
              have hh0_lt : h0.toNat < s.qn.toNat := by rw [hh0_eq]; exact hpermA.mem_lt hi_lt
              have hh0_ql : h0.toNat < qlC.length := by omega
              have hh0_qh : h0.toNat < qhC.length := by omega
              dsimp only [Rcmb, Rcmb0, sMid] at hmC
            fsteps_nogrp
            ftactic =>
              refine wp_loop_group
                (CombineJInv s.modW s.qn.toNat i.toNat srcPool qm ql qh aArr h0 mC) ?_ ?_
              · rintro JJ jrem ⟨l, h, j, ⟨⟩⟩ mJ hrecJ ⟨hmJ, hj_lo, hj_qn, hjrem, hjSum⟩
                subst mJ
                refine wp_join_group (fun (_ : Tup Val []) mE => mE = mC) ?_ ?_
                · rintro JE ⟨⟩ mE hmE; subst mE
                  sym =>
                    peel_blocks; fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (fun ⟨k', _⟩ mK =>
                          CombineLoopInv s.modW s.qn.toNat srcPool qm ql qh aArr s.ql s.qh
                            sMid.ix Rcmb (s.qn.toNat - j.toNat) (j, k', ⟨⟩) mK) ?_ ?_
                      · rintro JK ⟨k', ⟨⟩⟩ mK hinvK
                        sym =>
                          peel_blocks; fsteps_nogrp
                          ftactic =>
                            exact hrecC (s.qn.toNat - j.toNat) (j, k', ⟨⟩) mK (by omega) hinvK
                      · intro JK hJK
                        sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group (fun (_ : Tup Val []) mD => mD = mC) ?_ ?_
                            · rintro JD ⟨⟩ mD hmD; subst mD
                              have hk_aC : k.toNat < aC.length := by omega
                              have hkp1 : (k + 1#32).toNat = k.toNat + 1 :=
                                bv32_succ_toNat (by have := s.qn.isLt; omega)
                              sym =>
                                peel_blocks; fsteps_nogrp
                                ftactic =>
                                  refine ⟨rfl, ?_⟩
                                  rw [show (k + 1).toNat = k.toNat + 1 from hkp1]
                                  exact CombineInv.step_emit hqlC_len hqhC_len haC_len hk_i
                                    hi_lt hj_lo hj_qn hh0_eq hpermA (by omega) (by omega)
                                    hk_aC hsrcA hrestA hndA hltA hqlUnmod hjSum hevalC
                                    (by dsimp only [Rcmb, Rcmb0]
                                        rename_i hm_s; (iterate 3 fold_pk at hm_s)
                                        rw [arCtxMem_eq_bytes (‹ArCtxLengthsOk sMid ∧ _›).1]
                                        dsimp only [sMid] at *
                                        simp only [toArCtx_set_ql] at hm_s; fperm hm_s)
                            · intro JD hJD
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact rfl
                                · ftactic => exact rfl
                                · ftactic =>
                                    exact ⟨rfl, CombineInv.step_skip hqlC_len hqhC_len haC_len
                                      hk_i hj_lo hj_qn (by simpa) (by simpa) hsrcA hrestA hndA
                                      hltA hqlUnmod hjSum hevalC
                                      (by dsimp only [Rcmb, Rcmb0]
                                          rw [arCtxMem_eq_bytes (‹ArCtxLengthsOk sMid ∧ _›).1]
                                          dsimp only [sMid] at *
                                          simp only [toArCtx_set_ql] at *; fperm)⟩
                · intro JE hJE
                  sym =>
                    peel_blocks; fstep; fstep
                    · ftactic =>
                        have hj_lt : j.toNat < s.qn.toNat := by omega
                        have hj_aC : j.toNat < aC.length := by omega
                        have haj_eq : aC[j.toNat]'hj_aC = aArr.getD j.toNat 0#32 := by
                          rw [← getD_eq_getElem aC 0#32 hj_aC]
                          exact hrestA j.toNat (by omega) hj_lt
                        have haj_lt : (aC[j.toNat]'hj_aC).toNat < s.qn.toNat := by
                          rw [haj_eq]; exact hpermA.mem_lt hj_lt
                        have haj_qm : (aC[j.toNat]'hj_aC).toNat < qm.length := by omega
                        have hh0_qm : h0.toNat < qm.length := by omega
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_qm_mcmp hMcmp hQmOk hpool_eq haj_lt hh0_lt
                          haj_qm hh0_qm ?_ ?_
                          (Rmc := arCtxMem cx sMid ⋆ array64 s.ql qlC ⋆ array64 s.qh qhC ⋆
                            array (t := i32) aPtr aC ⋆ array (t := i32) s.qm qm ⋆
                            array (t := i32) bPtr bArr ⋆ Rbase) ?_ fun cmp hcmp => ?_
                        · rfl
                        · rfl
                        · rw [arCtxMem_eq_bytes (‹ArCtxLengthsOk sMid ∧ _›).1]
                          dsimp only [sMid] at *; simp only [toArCtx_set_ql] at *; fperm
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hsym : symListAt srcPool
                                    (qm.getD (aArr.getD j.toNat 0#32).toNat 0#32).toNat =
                                    symListAt srcPool (qm.getD h0.toNat 0#32).toNat := by
                                  simpa [haj_eq] using hcmp (by simpa)
                                have haj_ql : (aC[j.toNat]'hj_aC).toNat < qlC.length := by omega
                                have haj_qh : (aC[j.toNat]'hj_aC).toNat < qhC.length := by omega
                                have hjp1 : (j + 1#32).toNat = j.toNat + 1 :=
                                  bv32_succ_toNat (by have := s.qn.isLt; omega)
                              fsteps_nogrp
                              ftactic =>
                                refine FC.Head.head_wp_call rfl (hCadd _ _ _ _
                                  ⟨sMid, array64 s.ql qlC ⋆ array64 s.qh qhC ⋆
                                    array (t := i32) aPtr aC ⋆
                                    array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
                                    array (t := i32) s.qm qm ⋆ array (t := i32) bPtr bArr ⋆ Rbase,
                                    hMasks,
                                    by dsimp only [Arg.val]
                                       rw [arCtxMem_eq_bytes (‹ArCtxLengthsOk sMid ∧ _›).1]
                                       dsimp only [sMid] at *
                                       simp only [toArCtx_set_ql] at *; fperm,
                                    fun nl nh hcadd => ?_⟩)
                                sym => fsteps_nogrp; ftactic =>
                                    exact hrecJ (s.qn.toNat - (j + 1#32).toNat)
                                      (nl, nh, j + 1#32, ⟨⟩) mC (by omega)
                                      (sort_combine_jj_step hj_lt (by omega) haj_ql haj_qh haj_eq
                                        (combine_idx_unmod hpermA hj_lt hsrcA (by omega) hqlUnmod)
                                        hsym hcadd hjp1 hjSum)
                            · ftactic => exact rfl
                    · fsteps_nogrp; ftactic => exact rfl
              · intro JJ hJJ
                refine hJJ (s.qn.toNat - (i + 1#32).toNat)
                  (_, _, i + 1#32, ⟨⟩) mC ⟨rfl, by omega, by omega, rfl, fun σ => ?_⟩
                simp only [hip1]
                exact CombineInv.hJ0_eval hh0_eq (by omega) hh0_ql hh0_qh
                  (by rw [hh0_eq]; exact combine_idx_unmod hpermA hi_lt hsrcA (le_refl _) hqlUnmod)
          · ftactic =>
              have hi_eq : i.toNat = s.qn.toNat := by omega
              dsimp only [Rcmb, Rcmb0] at hmC
            fsteps_nogrp
            ftactic =>
              exact hPost k qlC qhC aC mC (by omega) hqlC_len hqhC_len haC_len hltA hndA
                (fun σ => by simpa [hi_eq, Nat.sub_self, polyEvalIdxOf_nil] using hevalC σ)
                (by fperm hmC)
      · intro JC hJC
        exact hJC s.qn.toNat (0#32, 0#32, ⟨⟩) _
          ⟨rfl, CombineInv.start hpermA
            (by dsimp only [Rcmb, Rcmb0]
                rw [arCtxMem_eq_bytes (by dsimp only [sMid]; have := (‹ArCtxLengthsOk s ∧ _›).1
                                          ar_ctx_lengths)]
                dsimp only [sMid]; simp only [toArCtx_set_ix, toArCtx_set_ix2] at *; fperm)⟩

/-! ## 4. Phase 2: Iterative Bottom-Up Merge (`sort_combine_merge_phase`) -/

private theorem sort_combine_merge_tail_wp (Γ : T.Env)
    {Q : Post [i32]} {X : XPost} {s : ArCtxState} {aPtr bPtr w lo : BitVec 64}
    {aArr bArr bCur : List (BitVec 32)} {Rmerge : Mem 64 → Prop} {JL : Cont [i64]}
    {mid hi p q o : BitVec 32} {bM : List (BitVec 32)} {mM : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (ha_cap : s.qcap.toNat ≤ aArr.length) (hb_cap : s.qcap.toNat ≤ bArr.length)
    (h64b : lo.toNat + 2 * w.toNat < 2 ^ 64)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat)
    (hhi_qn : hi.toNat ≤ s.qn.toNat) (hhi_v : hi.toNat = min (lo.toNat + 2 * w.toNat) s.qn.toNat)
    (hprevL : ((List.range (min lo.toNat s.qn.toNat)).map
      (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat s.qn.toNat)).map (fun t => (aArr.getD t 0#32).toNat)))
    (hbM_len : bM.length = bArr.length) (hlo_p : lo.toNat ≤ p.toNat) (hp_mid : p.toNat ≤ mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_hi : q.toNat ≤ hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (hkeepM : ∀ t < lo.toNat, bM.getD t 0#32 = bCur.getD t 0#32)
    (hpermM : ((List.range (o.toNat - lo.toNat)).map
        (fun t => (bM.getD (lo.toNat + t) 0#32).toNat) ++
      (List.range (mid.toNat - p.toNat)).map (fun t => (aArr.getD (p.toNat + t) 0#32).toNat) ++
      (List.range (hi.toNat - q.toNat)).map
        (fun t => (aArr.getD (q.toNat + t) 0#32).toNat)).Perm
      ((List.range (hi.toNat - lo.toNat)).map (fun t => (aArr.getD (lo.toNat + t) 0#32).toNat)))
    (hmM : (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bM ⋆ Rmerge) mM)
    (hDoneL : ∀ (_bQ : List (BitVec 32)) (mQ : Mem 64),
      MergeLoInv aPtr bPtr aArr bArr s.qn.toNat w Rmerge
        ((s.qn.toNat + 2 * w.toNat) - (lo + 2#64 * w).toNat) (lo + 2#64 * w, ⟨⟩) mQ →
      JL (lo + 2#64 * w, ⟨⟩) mQ) :
    wp Γ Q X (sortCombineMergeTailExpr aPtr bPtr w (JL, ()) lo mid hi p q o) mM := by
  have hlo_2w_nat := merge_lo2w_toNat h64b
  delta sortCombineMergeTailExpr
  refine wp_loop_group (MergePInv aPtr bPtr aArr bArr bCur lo.toNat mid.toNat hi.toNat
      q.toNat Rmerge) ?_ ?_
  · intro JP prem ⟨p1, o1, ⟨⟩⟩ mP hrecP
      ⟨hprem, bP, hbP_len, hlo_p1, hp1_mid, _, _, ho1_eq, hkeepP, hpermP, hmP⟩
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hp1_lt : p1.toNat < mid.toNat := by omega
          have ho1_lt : o1.toNat < bP.length := by omega
          have hp1_a : p1.toNat < aArr.length := by omega
          have ho1_p1 : (o1 + 1#32).toNat = o1.toNat + 1 :=
            bv32_succ_toNat (by have := s.qn.isLt; omega)
          have hp1_p1 : (p1 + 1#32).toNat = p1.toNat + 1 :=
            bv32_succ_toNat (by have := s.qn.isLt; omega)
        fsteps_nogrp
        ftactic =>
          refine hrecP (mid.toNat - (p1 + 1#32).toNat) (p1 + 1#32, o1 + 1#32, ⟨⟩) _
            (by rw [hp1_p1]; omega) ⟨rfl, ?_⟩
          rw [ho1_p1, hp1_p1]
          exact MergeChunkInv.step_p hbP_len hlo_p1 hp1_lt hmid_q hq_hi ho1_eq ho1_lt hp1_a
            hkeepP hpermP (by rename_i hm_s; fold_pk at hm_s; fperm hm_s)
      · ftactic =>
          have hp1_eq : p1.toNat = mid.toNat := by omega
        fsteps_nogrp
        ftactic =>
          refine wp_loop_group (MergeQInv aPtr bPtr aArr bArr bCur lo.toNat mid.toNat hi.toNat
              Rmerge) ?_ ?_
          · intro JQ qrem ⟨q1, o2, ⟨⟩⟩ mQ hrecQ
              ⟨hqrem, bQ, hbQ_len, _, _, hmid_q1, hq1_hi, ho2_eq, hkeepQ, hpermQ, hmQ⟩
            clear hmP
            sym =>
              peel_blocks; fstep; fstep
              · ftactic =>
                  have hq1_lt : q1.toNat < hi.toNat := by omega
                  have ho2_lt : o2.toNat < bQ.length := by omega
                  have hq1_a : q1.toNat < aArr.length := by omega
                  have ho2_p1 := bv32_succ_toNat (v := o2) (by have := s.qn.isLt; omega)
                  have hq1_p1 := bv32_succ_toNat (v := q1) (by have := s.qn.isLt; omega)
                fsteps_nogrp
                ftactic =>
                  refine hrecQ (hi.toNat - (q1 + 1#32).toNat) (q1 + 1#32, o2 + 1#32, ⟨⟩) _
                    (by rw [hq1_p1]; omega) ⟨rfl, ?_⟩
                  rw [ho2_p1, hq1_p1]
                  exact MergeChunkInv.step_q hbQ_len hlo_mid (le_refl _) hmid_q1 hq1_lt ho2_eq
                    ho2_lt hq1_a hkeepQ hpermQ (by rename_i hm_s; fold_pk at hm_s; fperm hm_s)
              · fsteps_nogrp
                ftactic =>
                  have hq1_eq : q1.toNat = hi.toNat := by omega
                  exact hDoneL bQ mQ (sort_combine_lo_next hbQ_len h64b hlo_mid hmid_hi hhi_qn
                    hhi_v hprevL hkeepQ (by
                      rw [show o2.toNat = hi.toNat by omega, hq1_eq] at hpermQ
                      simpa [Nat.sub_self] using hpermQ) hmQ)
          · intro JQ hJQ
            exact hJQ (hi.toNat - q.toNat) (q, o1, ⟨⟩) mP ⟨rfl, bP, hbP_len, hlo_mid, le_refl _,
              hmid_q, hq_hi, by omega, hkeepP, by rw [hp1_eq] at hpermP; exact hpermP, hmP⟩
  · intro JP hJP
    exact hJP (mid.toNat - p.toNat) (p, o, ⟨⟩) mM ⟨rfl, bM, hbM_len, hlo_p, hp_mid, hmid_q,
      hq_hi, ho_eq, hkeepM, hpermM, hmM⟩

private theorem sort_combine_merge_chunk_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    {Q : Post [i32]} {X : XPost} {s : ArCtxState} {poolPtr aPtr bPtr w lo : BitVec 64}
    {srcPool qm aArr bArr bCur : List (BitVec 32)} {R0 Rmerge : Mem 64 → Prop} {JL : Cont [i64]}
    {mid hi : BitVec 32} {mL : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hqm_len : s.qcap.toNat ≤ qm.length) (ha_cap : s.qcap.toNat ≤ aArr.length)
    (hb_cap : s.qcap.toNat ≤ bArr.length) (hpool_eq : poolPtr = s.pool.getD s.pc.toNat 0#64)
    (hQmOk : ∀ i < s.qn.toNat,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRmerge : Rmerge =
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆ R0)
    (hpermA : PermN aArr s.qn.toNat) (hb_len : bCur.length = bArr.length)
    (h64b : lo.toNat + 2 * w.toNat < 2 ^ 64)
    (hlo32 : (lo.setWidth 32).toNat = lo.toNat)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat)
    (hhi_qn : hi.toNat ≤ s.qn.toNat) (hhi_v : hi.toNat = min (lo.toNat + 2 * w.toNat) s.qn.toNat)
    (hprevL : ((List.range (min lo.toNat s.qn.toNat)).map
      (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat s.qn.toNat)).map (fun t => (aArr.getD t 0#32).toNat)))
    (hmL : (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bCur ⋆ Rmerge) mL)
    (hDoneL : ∀ (_bQ : List (BitVec 32)) (mQ : Mem 64),
      MergeLoInv aPtr bPtr aArr bArr s.qn.toNat w Rmerge
        ((s.qn.toNat + 2 * w.toNat) - (lo + 2#64 * w).toNat) (lo + 2#64 * w, ⟨⟩) mQ →
      JL (lo + 2#64 * w, ⟨⟩) mQ) :
    wp Γ Q X (sortCombineMergeChunkExpr poolPtr s.qm aPtr bPtr w (JL, ()) lo mid hi
      (BitVec.setWidth 32 lo) (BitVec.setWidth 32 lo)) mL := by
  delta sortCombineMergeChunkExpr
  refine wp_loop_group (MergeChunkLoopInv aPtr bPtr aArr bArr bCur lo.toNat mid.toNat hi.toNat
      Rmerge) ?_ ?_
  · intro JM pqrem ⟨p, q, o, ⟨⟩⟩ mM hrecM
      ⟨hpqrem, bM, hbM_len, hlo_p, hp_mid, hmid_q, hq_hi, ho_eq, hkeepM, hpermM, hmM⟩
    clear hmL
    refine wp_join_group (fun (_ : Tup Val []) mJ => mJ = mM) ?_ ?_
    · rintro JJ ⟨⟩ mJ hmJ; subst mJ
      refine FC.Ext.wp_congr_expr rfl ?_
      exact sort_combine_merge_tail_wp Γ hqn_le hqcap32 ha_cap hb_cap h64b hlo_mid hmid_hi hhi_qn
        hhi_v hprevL hbM_len hlo_p hp_mid hmid_q hq_hi ho_eq hkeepM hpermM hmM hDoneL
    · intro JJ hJJ
      sym =>
        peel_blocks; fstep; fstep
        · fstep; fstep
          · ftactic =>
              have hp_lt : p.toNat < mid.toNat := by omega
              have hq_lt : q.toNat < hi.toNat := by omega
              have ho_lt : o.toNat < bM.length := by omega
              have hp_a : p.toNat < aArr.length := by omega
              have hq_a : q.toNat < aArr.length := by omega
              have ho_p1 := bv32_succ_toNat (v := o) (by have := s.qn.isLt; omega)
              have hp_p1 := bv32_succ_toNat (v := p) (by have := s.qn.isLt; omega)
              have hq_p1 := bv32_succ_toNat (v := q) (by have := s.qn.isLt; omega)
              have ha_p_lt : (aArr[p.toNat]'hp_a).toNat < s.qn.toNat := by
                rw [← getD_eq_getElem aArr 0#32 hp_a]; exact hpermA.mem_lt (by omega)
              have ha_q_lt : (aArr[q.toNat]'hq_a).toNat < s.qn.toNat := by
                rw [← getD_eq_getElem aArr 0#32 hq_a]; exact hpermA.mem_lt (by omega)
              have hp_qm : (aArr[p.toNat]'hp_a).toNat < qm.length := by omega
              have hq_qm : (aArr[q.toNat]'hq_a).toNat < qm.length := by omega
              rw [hRmerge] at hmM
            fsteps
            ftactic =>
              refine wp_call_qm_mcmp hMcmp hQmOk hpool_eq ha_p_lt ha_q_lt hp_qm hq_qm ?_ ?_
                (Rmc := array (t := i32) s.qm qm ⋆ array (t := i32) aPtr aArr ⋆
                  array (t := i32) bPtr bM ⋆ R0) ?_ fun cmp _ => ?_
              · rfl
              · rfl
              · fperm
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine hrecM ((hi.toNat - lo.toNat) - ((o + 1#32).toNat - lo.toNat))
                        (p + 1#32, q, o + 1#32, ⟨⟩) _ (by rw [ho_p1]; omega) ⟨rfl, ?_⟩
                      rw [ho_p1, hp_p1]
                      exact MergeChunkInv.step_p hbM_len hlo_p hp_lt hmid_q hq_hi ho_eq ho_lt
                        hp_a hkeepM hpermM
                        (by rw [hRmerge]; rename_i hm_s; fold_pk at hm_s; fperm hm_s)
                  · ftactic =>
                      refine hrecM ((hi.toNat - lo.toNat) - ((o + 1#32).toNat - lo.toNat))
                        (p, q + 1#32, o + 1#32, ⟨⟩) _ (by rw [ho_p1]; omega) ⟨rfl, ?_⟩
                      rw [ho_p1, hq_p1]
                      exact MergeChunkInv.step_q hbM_len hlo_p hp_mid hmid_q hq_lt ho_eq ho_lt
                        hq_a hkeepM hpermM
                        (by rw [hRmerge]; rename_i hm_s; fold_pk at hm_s; fperm hm_s)
          · fsteps_nogrp; ftactic => exact rfl
        · fsteps_nogrp; ftactic => exact rfl
  · intro JM hJM
    exact hJM (hi.toNat - lo.toNat) (lo.setWidth 32, mid, lo.setWidth 32, ⟨⟩) mL
      ⟨by rw [hlo32]; omega, bCur, hb_len, by rw [hlo32]; exact le_refl _,
        by rw [hlo32]; exact hlo_mid, le_refl _, hmid_hi, by rw [hlo32]; omega, fun _ _ => rfl,
        by simp only [hlo32, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append]
           rw [show hi.toNat - lo.toNat = (mid.toNat - lo.toNat) + (hi.toNat - mid.toNat) by omega,
             List.range_add, List.map_append, List.map_map]
           rw [show ((fun t => (aArr.getD (lo.toNat + t) 0#32).toNat) ∘
               (fun x => mid.toNat - lo.toNat + x)) =
               (fun x => (aArr.getD (mid.toNat + x) 0#32).toNat) by
             funext x; dsimp; congr 2; omega], hmL⟩

private theorem sort_combine_merge_phase (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    {cx : Val i64} {Q : Post [i32]} {X : XPost} {s : ArCtxState}
    {srcPool qm ix ix2 a2 : List (BitVec 32)} {R0 : Mem 64 → Prop}
    {poolPtr : BitVec 64} {m2 : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hqm_len : s.qcap.toNat ≤ qm.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (hix2_len : s.qcap.toNat ≤ ix2.length)
    (hQmOk : ∀ i < s.qn.toNat,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hpool_eq : poolPtr = s.pool.getD s.pc.toNat 0#64)
    (ha2_len : a2.length = ix.length) (hperm2 : PermN a2 s.qn.toNat)
    (hm2 : (array (t := i32) s.ix a2 ⋆ array (t := i32) s.ix2 ix2 ⋆
      (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) s.qm qm ⋆ R0)) m2)
    (hDone : ∀ (aPtr bPtr : BitVec 64) (aArr bArr : List (BitVec 32)) (mW : Mem 64),
      ((aPtr = s.ix ∧ bPtr = s.ix2 ∧ aArr.length = ix.length ∧ bArr.length = ix2.length) ∨
       (aPtr = s.ix2 ∧ bPtr = s.ix ∧ aArr.length = ix2.length ∧ bArr.length = ix.length)) →
      s.qcap.toNat ≤ aArr.length → PermN aArr s.qn.toNat →
      (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bArr ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) s.qm qm ⋆ R0) mW →
      wp Γ Q X (sortCombineCombineExpr cx s.qn poolPtr s.qm aPtr bPtr) mW) :
    wp Γ Q X (sortCombineMergeExpr cx s.qn s.ix s.ix2 poolPtr s.qm) m2 := by
  let Rmerge : Mem 64 → Prop :=
    array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆ R0
  have hRmerge : Rmerge =
    array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆ R0 := rfl
  delta sortCombineMergeExpr
  sym => fsteps_nogrp; ftactic =>
      refine wp_loop_group (MergeWInv s ix ix2 Rmerge) ?_ ?_
      · intro JW wrem ⟨aPtr, bPtr, w, ⟨⟩⟩ mW hrecW
          ⟨aArr, bArr, hptrs, hpermA, hw_lo, hw_bd, hwrem, hmW⟩
        have ha_qcap : s.qcap.toNat ≤ aArr.length ∧ s.qcap.toNat ≤ bArr.length := by
          rcases hptrs with ⟨_, _, ha, hb⟩ | ⟨_, _, ha, hb⟩ <;> omega
        sym =>
          peel_blocks; fstep; fstep; fstep
          · ftactic =>
              have hw_lt : w.toNat < s.qn.toNat := by have := s.qn.isLt; omega
              have hw_w2 : (w * 2#64).toNat = 2 * w.toNat := by
                rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                  Nat.mul_comm, Nat.mod_eq_of_lt (by omega : 2 * w.toNat < 2 ^ 64)]
              have hw2_bd : (w * 2#64).toNat ≤ 2 * max 16 s.qn.toNat := by rw [hw_w2]; omega
              refine wp_loop_group (MergeLoInv aPtr bPtr aArr bArr s.qn.toNat w Rmerge) ?_ ?_
              · intro JL lorem ⟨lo, ⟨⟩⟩ mL hrecL ⟨bCur, hb_len, hlo_bd, hlorem, hprevL, hmL⟩
                clear hmW
                sym =>
                  peel_blocks; fsteps_nogrp
                  · ftactic =>
                      have hqn64 : s.qn.toNat < 2 ^ 64 := lt_trans s.qn.isLt (by decide)
                      have h2_64 : (2 : BitVec 64).toNat = 2 := rfl
                      have ⟨h64a, h64b, hmid_eq, hhi_eq⟩ :=
                        merge_slice_bounds (by omega : lo.toNat < s.qn.toNat) hw_bd (by omega)
                      have hlo_w_nat : (lo + w).toNat = lo.toNat + w.toNat := by
                        rw [BitVec.toNat_add, Nat.mod_eq_of_lt h64a]
                      have hlo_2w_nat := merge_lo2w_toNat h64b
                      have hlo32 : (lo.setWidth 32).toNat = lo.toNat := by
                        have := s.qn.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                      refine wp_join_group (fun ⟨mid, _⟩ mM1 =>
                          mM1 = mL ∧ mid.toNat = min (lo.toNat + w.toNat) s.qn.toNat) ?_ ?_
                      · rintro J1 ⟨mid, ⟨⟩⟩ mM1 ⟨hmM1, hmid_v⟩; subst mM1
                        sym =>
                          peel_blocks; fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (fun ⟨hi, _⟩ mM2 =>
                                mM2 = mL ∧ hi.toNat = min (lo.toNat + 2 * w.toNat) s.qn.toNat)
                              ?_ ?_
                            · rintro J2 ⟨hi, ⟨⟩⟩ mM2 ⟨hmM2, hhi_v⟩; subst mM2
                              have hlo_mid : lo.toNat ≤ mid.toNat := by omega
                              have hmid_hi : mid.toNat ≤ hi.toNat := by omega
                              have hhi_qn : hi.toNat ≤ s.qn.toNat := by omega
                              sym =>
                                peel_blocks; fsteps_nogrp
                                ftactic =>
                                  change wp Γ Q X (sortCombineMergeChunkExpr poolPtr s.qm aPtr bPtr
                                    w (JL, ()) lo mid hi (BitVec.setWidth 32 lo)
                                    (BitVec.setWidth 32 lo)) mL
                                  exact sort_combine_merge_chunk_wp Γ hMcmp hqn_le hqcap32 hqm_len
                                    ha_qcap.1 ha_qcap.2 hpool_eq hQmOk hRmerge hpermA hb_len
                                    h64b hlo32 hlo_mid hmid_hi hhi_qn hhi_v hprevL
                                    hmL fun _ mQ hinvQ =>
                                      hrecL ((s.qn.toNat + 2 * w.toNat) - (lo + 2#64 * w).toNat)
                                        (lo + 2#64 * w, ⟨⟩) mQ (by rw [hlo_2w_nat]; omega) hinvQ
                            · intro J2 hJ2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hlt : lo + 2#64 * w < BitVec.setWidth 64 s.qn := by
                                      wnf_omega
                                    exact ⟨rfl, by rw [← hhi_eq]; simp only [hlt, ↓reduceIte]; rfl⟩
                                · ftactic =>
                                    have hlt : ¬ (lo + 2#64 * w < BitVec.setWidth 64 s.qn) := by
                                      wnf_omega
                                    exact ⟨rfl, by rw [← hhi_eq]; simp only [hlt, ↓reduceIte]⟩
                      · intro J1 hJ1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hlt : lo + w < BitVec.setWidth 64 s.qn := by
                                rw [BitVec.lt_def, bv64_zext32_toNat, hlo_w_nat]; omega
                              exact ⟨rfl, by rw [← hmid_eq]; simp only [hlt, ↓reduceIte]⟩
                          · ftactic =>
                              have hlt : ¬ (lo + w < BitVec.setWidth 64 s.qn) := by
                                rw [BitVec.lt_def, bv64_zext32_toNat, hlo_w_nat]; omega
                              exact ⟨rfl, by rw [← hmid_eq]; simp only [hlt, ↓reduceIte]⟩
                  · fsteps_nogrp
                    ftactic =>
                      have hqn64 : s.qn.toNat < 2 ^ 64 := lt_trans s.qn.isLt (by decide)
                      exact hrecW (2 * max 16 s.qn.toNat - (w * 2#64).toNat)
                        (bPtr, aPtr, w * 2#64, ⟨⟩) mL (by rw [hw_w2]; omega)
                        (sort_combine_w_next hptrs hpermA hb_len (by omega) hprevL hw_lo hw_w2
                          hw2_bd (by fperm hmL))
              · intro JL hJL
                exact hJL (s.qn.toNat + 2 * w.toNat) (0#64, ⟨⟩) mW
                  ⟨bArr, rfl, by simp, rfl, by simp [Nat.min_eq_left (Nat.zero_le _)], hmW⟩
          · ftactic =>
              rw [hRmerge] at hmW
              exact hDone aPtr bPtr aArr bArr mW hptrs ha_qcap.1 hpermA (by fperm hmW)
      · intro JW hJW
        exact hJW (2 * max 16 s.qn.toNat - 16) (s.ix, s.ix2, 16#64, ⟨⟩) m2
          ⟨a2, ix2, Or.inl ⟨rfl, rfl, ha2_len, rfl⟩, hperm2, by decide,
            by simp [Nat.max_def]; split <;> omega, rfl, hm2⟩

private theorem sort_combine_ins_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx poolPtr : BitVec 64} {Q : Post [i32]} {X : XPost} {s : ArCtxState}
    {srcPool tm0 tm1 qm ix ix2 bx vqOff vq pool0 pool1 a1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 qs ql qh : List (BitVec 64)}
    {vqSkip : List (BitVec 8)} {Rix Rbase R restTQ : Mem 64 → Prop} {m1 : Mem 64}
    (hqn_le : s.qn.toNat ≤ s.qcap.toNat)
    (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hql_len : s.qcap.toNat ≤ ql.length)
    (hqh_len : s.qcap.toNat ≤ qh.length) (hix_len : s.qcap.toNat ≤ ix.length)
    (hix2_len : s.qcap.toNat ≤ ix2.length) (hMasks : MasksOk s.modW s.mlo s.mhi)
    (hQmOk : ∀ i < s.qn.toNat,
      MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hpool_pc : poolPtr = s.pool.getD s.pc.toNat 0#64)
    (hRix : Rix = arCtxMem cx s ⋆
      array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆
      array64 s.ql ql ⋆ array64 s.qh qh ⋆ array (t := i32) s.ix2 ix2 ⋆ Rbase)
    (hfoc : ∀ s' ql' qh' ix' ix2' : _,
      s'.tm = s.tm → s'.ts = s.ts → s'.tl = s.tl → s'.th = s.th → s'.pool = s.pool →
      s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql → s'.qh = s.qh →
      s'.bx = s.bx → s'.vq_off = s.vq_off → s'.vq = s.vq → s'.vq_skip = s.vq_skip →
      (s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧ ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
      (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧ ix'.length = ix2.length ∧ ix2'.length = ix.length) →
      tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s' qm qs ql' qh' ix' ix2' bx vqOff vq vqSkip =
      (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) s.qm qm ⋆ array64 s.ql ql' ⋆ array64 s.qh qh' ⋆
        array (t := i32) s'.ix ix' ⋆ array (t := i32) s'.ix2 ix2' ⋆ restTQ))
    (hRbase : Rbase = restTQ ⋆ R)
    (ha1_len : a1.length = ix.length) (hperm1 : PermN a1 s.qn.toNat)
    (hm1 : (array (t := i32) s.ix a1 ⋆ Rix) m1)
    (hQ : ∀ (k : BitVec 32) (sMid : ArCtxState) (qlC qhC : List (BitVec 64))
        (aC bArr : List (BitVec 32)) (mC : Mem 64),
      k.toNat ≤ s.qn.toNat → qlC.length = ql.length → qhC.length = qh.length →
      s.qcap.toNat ≤ aC.length → s.qcap.toNat ≤ bArr.length →
      ((sMid.ix = s.ix ∧ sMid.ix2 = s.ix2 ∧
          aC.length = ix.length ∧ bArr.length = ix2.length) ∨
       (sMid.ix = s.ix2 ∧ sMid.ix2 = s.ix ∧
          aC.length = ix2.length ∧ bArr.length = ix.length)) →
      sMid = { s with ix := sMid.ix, ix2 := sMid.ix2 } →
      (∀ p < k.toNat, (aC.getD p 0#32).toNat < s.qn.toNat) →
      ((List.range k.toNat).map (fun p => (aC.getD p 0#32).toNat)).Nodup →
      (∀ σ : Nat → Bool,
        polyEvalIdxOf s.modW σ srcPool qm qlC qhC aC 0 k.toNat =
          polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
      (arCtxMem cx sMid ⋆
        tMem sMid tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem sMid qm qs qlC qhC aC bArr bx vqOff vq vqSkip ⋆ R) mC →
      Q (k, ⟨⟩) mC) :
    wp Γ Q X (sortCombineInsExpr cx s.qn s.ix s.ix2 poolPtr s.qm) m1 := by
  delta sortCombineInsExpr
  refine wp_loop_group (InsBlockInv s ix Rix) ?_ ?_
  · intro J2 irem ⟨i2, ⟨⟩⟩ m2 hrec2 ⟨a2, ha2_len, hperm2, hirem, hi2_bd, hm2⟩
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hi2_lt : i2.toNat < s.qn.toNat := by omega
          have he_eq := ins_e_val hi2_lt (by omega)
          have hi2p16 : (i2 + 16#32).toNat = i2.toNat + 16 := by
            rw [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl,
              Nat.mod_eq_of_lt (by omega)]
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun ⟨e, _⟩ m' =>
              m' = m2 ∧ e.toNat = min (i2.toNat + 16) s.qn.toNat) ?_ ?_
          · rintro J ⟨e, ⟨⟩⟩ m' ⟨hm', he_val⟩; subst m'
            have he_le : e.toNat ≤ s.qn.toNat := by rw [he_val]; exact Nat.min_le_right _ _
            have hi2p1 := bv32_succ_toNat (v := i2) (by have := s.qn.isLt; omega)
            sym =>
              peel_blocks; fsteps_nogrp
              ftactic =>
                change wp Γ Q X (sortCombineInsJExpr s.ix poolPtr s.qm (J2, ()) i2 e (i2 + 1#32)) m2
                exact sort_combine_ins_j_wp Γ hMcmp hqn_le hix_len hqm_len hpool_pc hQmOk
                  hRix he_le hi2p1 (by omega) ha2_len hperm2 hm2
                  fun a3 m3 ha3_len hperm3 hm3 =>
                    hrec2 (s.qn.toNat - min (i2 + 16#32).toNat s.qn.toNat) (i2 + 16#32, ⟨⟩) m3
                      (by omega) ⟨a3, ha3_len, hperm3, rfl, by omega, hm3⟩
          · intro J hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : s.qn - i2 < 16#32 := by wnf_omega
                  exact ⟨rfl, by rw [← he_eq]; simp only [hlt, ↓reduceIte]⟩
              · ftactic =>
                  have hlt : ¬ (s.qn - i2 < 16#32) := by wnf_omega
                  exact ⟨rfl, by rw [← he_eq]; simp only [hlt, ↓reduceIte]; rfl⟩
      · ftactic =>
          rw [hRix] at hm2
          refine FC.Ext.wp_congr_expr
            (e₂ := sortCombineMergeExpr cx s.qn s.ix s.ix2 poolPtr s.qm) (by c0_ast_rfl) ?_
          refine sort_combine_merge_phase Γ hMcmp
            (R0 := arCtxMem cx s ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ Rbase)
            hqn_le hqcap32 hqm_len hix_len hix2_len hQmOk hpool_pc ha2_len hperm2
            (by fperm hm2)
            fun aPtr bPtr aArr bArr mW hptrs ha_qcap hpermA hmW => ?_
          refine sort_combine_combine_phase Γ hMcmp hCadd
            (bArr := bArr) (Rbase := Rbase) hqn_le hqm_len hql_len hqh_len ha_qcap
            hMasks hQmOk hpool_pc hpermA (by fperm hmW)
            fun k qlC qhC aC mC hk hqlC hqhC haC hltA hndA heval hmC => ?_
          let sMid : ArCtxState := { s with ix := aPtr, ix2 := bPtr }
          have hb_qcap : s.qcap.toNat ≤ bArr.length := by
            rcases hptrs with ⟨_, _, _, hb⟩ | ⟨_, _, _, hb⟩ <;> omega
          have hptrs' : (sMid.ix = s.ix ∧ sMid.ix2 = s.ix2 ∧
              aC.length = ix.length ∧ bArr.length = ix2.length) ∨
            (sMid.ix = s.ix2 ∧ sMid.ix2 = s.ix ∧
              aC.length = ix2.length ∧ bArr.length = ix.length) := by
            rcases hptrs with ⟨ha, hb, hal, hbl⟩ | ⟨ha, hb, hal, hbl⟩ <;>
              simp [sMid, ha, hb, haC, hal, hbl]
          have hfoc' := hfoc sMid qlC qhC aC bArr rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl rfl hptrs'
          have hm_ret : (arCtxMem cx sMid ⋆
              tMem sMid tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
              qMem sMid qm qs qlC qhC aC bArr bx vqOff vq vqSkip ⋆ R) mC := by
            suffices h : ((tMem sMid tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
                qMem sMid qm qs qlC qhC aC bArr bx vqOff vq vqSkip) ⋆
                (arCtxMem cx sMid ⋆ R)) mC from (by fperm h)
            rw [hRbase] at hmC; rw [hfoc']; fperm hmC
          exact hQ k sMid qlC qhC aC bArr mC hk hqlC hqhC (by rw [haC]; exact ha_qcap) hb_qcap
            hptrs' rfl hltA hndA heval hm_ret
  · intro J2 hJ2
    exact hJ2 s.qn.toNat (0#32, ⟨⟩) m1 ⟨a1, ha1_len, hperm1, rfl, by simp, hm1⟩

/-! ## 5. Top-Level WP Soundness (`ar_sort_combine_wp`) -/

public theorem ar_sort_combine_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X) :
    ∀ xs m Q X, arSortCombineSpec xs m Q X → Func.wp Γ ar_sort_combine_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
      qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip, R,
      hpc, hqn_le, hqcap32, hpool0_len, hpool1_len, hqm_len, hqs_len, hql_len, hqh_len,
      hix_len, hix2_len, hMasks, hQmOk, hm, hQ⟩
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  obtain ⟨restTQ, hm_split, hfoc⟩ := tqMem_focus_ix s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1
    qm qs ql qh ix ix2 bx vqOff vq vqSkip hpc
  let Rbase : Mem 64 → Prop := restTQ ⋆ R
  have mkHm0 : True → (arCtxMem cx s ⋆ (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) s.qm qm ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
      array (t := i32) s.ix ix ⋆ array (t := i32) s.ix2 ix2 ⋆ Rbase)) m := fun _ => by
    have h' : ((tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip) ⋆ (arCtxMem cx s ⋆ R)) m :=
      by fperm hm
    rw [hm_split] at h'; dsimp only [srcPool, Rbase]; fperm h'
  obtain ⟨R0_opq, hm0_only⟩ : ∃ R0_opq : Mem 64 → Prop, (arCtxMem cx s ⋆ R0_opq) m :=
    ⟨_, mkHm0 trivial⟩
  clear hm; rw [arCtxMem_iff_tables] at hm0_only; obtain ⟨hl_s, hm_tbl⟩ := hm0_only
  dsimp only [ArCtxState.u32Blk, ArCtxState.blk2, arCtxTablesMem, arCtxNonTablesEval] at hm_tbl
  have hpool_len2 : s.pool.length = 2 := hl_s.pool
  have hpool_pc : s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) =
      s.pool.getD s.pc.toNat 0#64 :=
    (getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hpc)).symm
  sym => fsteps_nogrp; ftactic =>
      have hm0 := mkHm0 trivial; clear hm_tbl mkHm0
      let Rix : Mem 64 → Prop := arCtxMem cx s ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆
        array64 s.ql ql ⋆ array64 s.qh qh ⋆ array (t := i32) s.ix2 ix2 ⋆ Rbase
      have hRix : Rix = arCtxMem cx s ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆ array (t := i32) s.qm qm ⋆
        array64 s.ql ql ⋆ array64 s.qh qh ⋆ array (t := i32) s.ix2 ix2 ⋆ Rbase := rfl
      refine wp_loop_group (SortInitInv s ix Rix) ?_ ?_
      · intro J1 rem ⟨i, ⟨⟩⟩ m1 hrec1 ⟨a1, ha1_len, hi_le, hrem1, ha1_id, hm1⟩
        clear hm0
        sym =>
          peel_blocks; fstep; fstep
          · ftactic =>
              have hi_lt : i.toNat < s.qn.toNat := by omega
              have hi_ix : i.toNat < a1.length := by omega
              have hip1 := bv32_succ_toNat (v := i) (by have := s.qn.isLt; omega)
            fsteps_nogrp
            ftactic =>
              exact hrec1 (s.qn.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) _ (by omega)
                ⟨a1.set i.toNat i, by simp [ha1_len], by omega, rfl,
                  by rw [hip1]; exact sort_combine_init_step ha1_id hi_ix,
                  by rename_i hm_s; fold_pk at hm_s; fperm hm_s⟩
          · ftactic =>
              have hi_eq : i.toNat = s.qn.toNat := by omega
              have hperm1 : PermN a1 s.qn.toNat := permN_range_id (by simpa [hi_eq] using ha1_id)
            fsteps_nogrp
            ftactic =>
              refine FC.Ext.wp_congr_expr
                (e₂ := sortCombineInsExpr cx s.qn s.ix s.ix2
                  (s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc)) s.qm) (by c0_ast_rfl) ?_
              exact sort_combine_ins_wp Γ hMcmp hCadd hqn_le hqcap32 hqm_len hql_len hqh_len
                hix_len hix2_len hMasks hQmOk hpool_pc hRix hfoc rfl
                ha1_len hperm1 hm1 hQ
      · intro J1 hJ1
        exact hJ1 s.qn.toNat (0#32, ⟨⟩) m
          ⟨ix, rfl, Nat.zero_le _, rfl, fun _ ht => by simp at ht,
            by rw [hRix]; fperm hm0⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
