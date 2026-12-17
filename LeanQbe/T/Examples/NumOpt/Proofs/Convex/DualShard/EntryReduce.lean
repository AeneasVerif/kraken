/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntryReduce`: Partition Reducer Entrypoint WP Proof (`<= std3`)

Verifies `bwen_dual_shard_reduce_bytes` (`bwen_dual_shard.h`) completely within the default
heartbeat budget, establishing `BwenDsReduceWitness` directly for composition with
`Helpers.compose_workers_and_reduce`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

private theorem dsOutMem_split4_168 (p : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (p + 168#64) o =
      (array64 (p + 168#64) [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (p + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (p + 256#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase] ⋆
       array64 (p + 312#64) [o.certified, o.screenedCount, o.errCode]) := by
  rw [dsOutMem_split4, BitVec.add_assoc p 168#64 32#64, BitVec.add_assoc p 168#64 88#64,
    BitVec.add_assoc p 168#64 144#64]
  rfl

private theorem bwenProbMem_split3 (p : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem p ps =
      (array64 p [ps.n, ps.p, ps.nGroups] ⋆
       array64 (p + 24#64) [ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
         ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]) := by
  unfold BwenProbMem
  rw [array64_split_at p ps.toWords 3 (show 3 ≤ 13 by decide)]
  rfl

private theorem array64_3_bytes (p w0 w1 w2 : BitVec 64) :
    array64 p [w0, w1, w2] =
      (bytes p (Int.toBytes 8 w0.toInt) ⋆ bytes (p + 8#64) (Int.toBytes 8 w1.toInt) ⋆
       bytes (p + 16#64) (Int.toBytes 8 w2.toInt)) := by
  simp only [array64_cons, array64_nil, sep_emp, cell64_eq_bytes]; sep_perm!

private theorem array64_4_bytes (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (bytes p (Int.toBytes 8 w0.toInt) ⋆ bytes (p + 8#64) (Int.toBytes 8 w1.toInt) ⋆
       bytes (p + 16#64) (Int.toBytes 8 w2.toInt) ⋆
       bytes (p + 24#64) (Int.toBytes 8 w3.toInt)) := by
  simp only [array64_cons, array64_nil, sep_emp, cell64_eq_bytes]; sep_perm!

private theorem array64_7_bytes (p w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6] =
      (bytes p (Int.toBytes 8 w0.toInt) ⋆ bytes (p + 8#64) (Int.toBytes 8 w1.toInt) ⋆
       bytes (p + 16#64) (Int.toBytes 8 w2.toInt) ⋆ bytes (p + 24#64) (Int.toBytes 8 w3.toInt) ⋆
       bytes (p + 32#64) (Int.toBytes 8 w4.toInt) ⋆ bytes (p + 40#64) (Int.toBytes 8 w5.toInt) ⋆
       bytes (p + 48#64) (Int.toBytes 8 w6.toInt)) := by
  simp only [array64_cons, array64_nil, sep_emp, cell64_eq_bytes]; sep_perm!

private theorem array64_8_bytes (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (bytes p (Int.toBytes 8 w0.toInt) ⋆ bytes (p + 8#64) (Int.toBytes 8 w1.toInt) ⋆
       bytes (p + 16#64) (Int.toBytes 8 w2.toInt) ⋆ bytes (p + 24#64) (Int.toBytes 8 w3.toInt) ⋆
       bytes (p + 32#64) (Int.toBytes 8 w4.toInt) ⋆ bytes (p + 40#64) (Int.toBytes 8 w5.toInt) ⋆
       bytes (p + 48#64) (Int.toBytes 8 w6.toInt) ⋆
       bytes (p + 56#64) (Int.toBytes 8 w7.toInt)) := by
  simp only [array64_cons, array64_nil, sep_emp, cell64_eq_bytes]; sep_perm!

private theorem array64_8_slot4_bytes (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (bytes (p + 32#64) (Int.toBytes 8 w4.toInt) ⋆
       array64 p [w0, w1, w2, w3] ⋆ array64 (p + 40#64) [w5, w6, w7]) := by
  rw [array64_split_at p [w0, w1, w2, w3, w4, w5, w6, w7] 4 (show 4 ≤ 8 by decide)]
  simp only [List.take, List.drop, array64_cons, cell64_eq_bytes]
  sep_perm!

private theorem array64_8_slots67_bytes (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (bytes (p + 48#64) (Int.toBytes 8 w6.toInt) ⋆ bytes (p + 56#64) (Int.toBytes 8 w7.toInt) ⋆
       array64 p [w0, w1, w2, w3, w4, w5]) := by
  rw [array64_split_at p [w0, w1, w2, w3, w4, w5, w6, w7] 6 (show 6 ≤ 8 by decide)]
  simp only [List.take, List.drop, array64_cons, array64_nil, sep_emp, cell64_eq_bytes]
  sep_perm!

private theorem dsOutMem_errSlot_168 (p : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (p + 168#64) o =
      (bytes (p + 328#64) (Int.toBytes 8 o.errCode.toInt) ⋆
       bytes (p + 312#64) (Int.toBytes 8 o.certified.toInt) ⋆
       bytes (p + 320#64) (Int.toBytes 8 o.screenedCount.toInt) ⋆
       array64 (p + 168#64) [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (p + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (p + 256#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase]) := by
  rw [dsOutMem_split4_168, array64_3_bytes (p + 312#64)]
  sep_perm!

private theorem dsOutMem_split_init_bytes (p : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (p + 168#64) o =
      (bytes (p + 168#64) (Int.toBytes 8 o.D_lo.toInt) ⋆
       bytes (p + 176#64) (Int.toBytes 8 o.P_hi.toInt) ⋆
       bytes (p + 184#64) (Int.toBytes 8 o.gap_hi.toInt) ⋆
       bytes (p + 192#64) (Int.toBytes 8 o.rad_hi.toInt) ⋆
       bytes (p + 256#64) (Int.toBytes 8 o.pS4.toInt) ⋆
       bytes (p + 264#64) (Int.toBytes 8 o.pA2_4.toInt) ⋆
       bytes (p + 272#64) (Int.toBytes 8 o.pCacheVlo.toInt) ⋆
       bytes (p + 280#64) (Int.toBytes 8 o.pCacheVhi.toInt) ⋆
       bytes (p + 288#64) (Int.toBytes 8 o.pCacheCn.toInt) ⋆
       bytes (p + 296#64) (Int.toBytes 8 o.pScreenOut.toInt) ⋆
       bytes (p + 304#64) (Int.toBytes 8 o.screenBase.toInt) ⋆
       bytes (p + 312#64) (Int.toBytes 8 o.certified.toInt) ⋆
       bytes (p + 320#64) (Int.toBytes 8 o.screenedCount.toInt) ⋆
       bytes (p + 328#64) (Int.toBytes 8 o.errCode.toInt) ⋆
       array64 (p + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi]) := by
  rw [dsOutMem_split4_168, array64_4_bytes (p + 168#64), array64_7_bytes (p + 256#64),
    array64_3_bytes (p + 312#64)]
  sep_perm!

private theorem eq_mul8_div8 {n : Nat} (h : n % 8 = 0) : n = 8 * (n / 8) := by
  have h1 := Nat.div_add_mod n 8
  rw [h, Nat.add_zero] at h1
  exact h1.symm

private theorem le_2pow64_of_lt60 {n : Nat} (h : n < 2 ^ 60) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem le_of_mul8_ge {a b k : Nat} (h : 8 * a = b) (hb : ¬ b < 8 * k) : k ≤ a :=
  Nat.le_of_mul_le_mul_left (h.symm ▸ Nat.not_lt.mp hb) (by decide)

private theorem len_cons8_drop8 {α : Type} (v0 v1 v2 v3 v4 v5 v6 v7 : α) {xs : List α}
    (h : 8 ≤ xs.length) :
    ([v0, v1, v2, v3, v4, v5, v6, v7] ++ xs.drop 8).length = xs.length := by
  rw [List.length_append, List.length_drop]
  exact Nat.add_sub_of_le h

private theorem psEffNg_le_p {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) : psEffNg ps ≤ ps.p.toNat := by
  unfold psEffNg
  split
  · exact hMeta.2.2.1
  · exact hMeta.2.2.2.2.1

private theorem targetN_le_p {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) (modeFlag : BitVec 64) :
    (if modeFlag = 1#64 then ps.p.toNat else psEffNg ps) ≤ ps.p.toNat := by
  split
  · exact Nat.le_refl _
  · exact psEffNg_le_p hMeta

private theorem split3_lens {a b c d : Nat} (h : a + b + c = d) :
    a ≤ d ∧ b ≤ d - a ∧ d - (a + b) = c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h, Nat.add_assoc]; exact Nat.le_add_right a (b + c)
  · rw [← h, Nat.add_assoc, Nat.add_sub_cancel_left]; exact Nat.le_add_right b c
  · rw [← h, Nat.add_sub_cancel_left]

private theorem ofNat_mul8_shardOff (x : BitVec 64) :
    BitVec.ofNat 64 (8 * (3 + 8 * x.toNat)) = 24#64 + x * 64#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
    show (24#64 : BitVec 64).toNat = 24 from rfl,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    Nat.add_mod_mod, Nat.mul_add, Nat.mul_comm x.toNat 64, ← Nat.mul_assoc]

private theorem shard_off_fit {k nShards p n rwsLen : Nat}
    (hk : k < nShards) (hbeta : 3 + 8 * nShards + p + n = rwsLen) :
    3 + 8 * k + 8 ≤ rwsLen := by
  have h1 : 8 * k + 8 ≤ 8 * nShards := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hk
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left h1 3)
    (Nat.le_trans (Nat.le_add_right _ p)
      (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_of_eq hbeta)))

private theorem mul8_betaOff_eq (ns p n : Nat) :
    8 * (3 + 8 * ns + p + n) = 24 + ns * 64 + (p + n) * 8 := by
  rw [Nat.add_assoc (3 + 8 * ns), Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 (p + n),
    ← Nat.mul_assoc, Nat.mul_comm (8 * 8) ns]

private theorem betaOff_eq_of_rlen {rlen ns p n : BitVec 64} {rbLen rwsLen : Nat}
    (hnM : n.toNat ≤ bwenMaxDim) (hpM : p.toNat ≤ bwenMaxDim) (hnsLeP : ns.toNat ≤ p.toNat)
    (hrlen : rlen.toNat = rbLen) (hrwsL : 8 * rwsLen = rbLen)
    (hEq : rlen = 24#64 + ns * 64#64 + (p + n) * 8#64) :
    3 + 8 * ns.toNat + p.toNat + n.toNat = rwsLen := by
  have hnsM : ns.toNat ≤ bwenMaxDim := Nat.le_trans hnsLeP hpM
  have hpnB : p.toNat + n.toNat ≤ bwenMaxDim + bwenMaxDim := Nat.add_le_add hpM hnM
  have hpn : (p + n).toNat = p.toNat + n.toNat :=
    bv64_add_toNat p n (Nat.lt_of_le_of_lt hpnB (by decide))
  have hmul64 : (ns * 64#64).toNat = ns.toNat * 64 := by
    rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hnsM) (by decide))]
  have hadd1 : (24#64 + ns * 64#64).toNat = 24 + ns.toNat * 64 := by
    rw [BitVec.toNat_add, hmul64, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right 64 hnsM) 24) (by decide))]
  have hmul8 : ((p + n) * 8#64).toNat = (p.toNat + n.toNat) * 8 := by
    rw [BitVec.toNat_mul, hpn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpnB) (by decide))]
  have h1 := congrArg BitVec.toNat hEq
  rw [BitVec.toNat_add, hadd1, hmul8,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 64 hnsM) 24)
        (Nat.mul_le_mul_right 8 hpnB)) (by decide)),
    hrlen, ← hrwsL, ← mul8_betaOff_eq] at h1
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h1.symm

private theorem w2nFit_of_wlen_le {n wlen : BitVec 64} {wbLen wwsLen tailLen : Nat}
    (hnM : n.toNat ≤ bwenMaxDim) (hwlen : wlen.toNat = wbLen)
    (hwwsL : 8 * wwsLen = wbLen) (htailL : tailLen = wwsLen - 50)
    (hle : (400#64 + 2#64 * n * 8#64).toNat ≤ wlen.toNat) :
    2 * n.toNat ≤ tailLen := by
  have h2n : (2#64 * n).toNat = 2 * n.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnM) (by decide))]
  have h16n : (2#64 * n * 8#64).toNat = 8 * (2 * n.toNat) := by
    rw [BitVec.toNat_mul, h2n, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm _ 8,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 2 hnM)) (by decide))]
  rw [BitVec.toNat_add, h16n, show (400#64 : BitVec 64).toNat = 400 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 2 hnM)) 400)
      (by decide)),
    hwlen, ← hwwsL, show (400 : Nat) = 8 * 50 from rfl, ← Nat.mul_add] at hle
  rw [htailL]
  exact Nat.le_sub_of_add_le' (Nat.le_of_mul_le_mul_left hle (by decide))

private theorem take3_eq_of_le (xs : List (BitVec 64)) (h : 3 ≤ xs.length) :
    xs.take 3 = [xs.getD 0 0#64, xs.getD 1 0#64, xs.getD 2 0#64] := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · exact absurd h (show ¬ 3 ≤ 0 by decide)
  · exact absurd h (show ¬ 3 ≤ 1 by decide)
  · exact absurd h (show ¬ 3 ≤ 2 by decide)
  · rfl

private theorem split4_ge {xs : List (BitVec 64)} {k : Nat} (h : k + 4 ≤ xs.length) :
    ∃ a b c d tl, xs = a :: b :: c :: d :: tl ∧ k ≤ tl.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
  · exact absurd h (Nat.not_le.mpr (Nat.lt_add_left k (by decide : 0 < 4)))
  · exact absurd h (Nat.not_le.mpr (Nat.lt_add_left k (by decide : 1 < 4)))
  · exact absurd h (Nat.not_le.mpr (Nat.lt_add_left k (by decide : 2 < 4)))
  · exact absurd h (Nat.not_le.mpr (Nat.lt_add_left k (by decide : 3 < 4)))
  · exact ⟨a, b, c, d, tl, rfl, Nat.le_of_add_le_add_right h⟩

private theorem take8_eq_of_le (xs : List (BitVec 64)) (h : 8 ≤ xs.length) :
    xs.take 8 = [xs.getD 0 0#64, xs.getD 1 0#64, xs.getD 2 0#64, xs.getD 3 0#64,
                 xs.getD 4 0#64, xs.getD 5 0#64, xs.getD 6 0#64, xs.getD 7 0#64] := by
  obtain ⟨_, _, _, _, t1, rfl, h1⟩ := split4_ge (k := 4) h
  obtain ⟨_, _, _, _, _, rfl, _⟩ := split4_ge (k := 0) h1
  rfl

private theorem getD_drop_take8 (rws : List (BitVec 64)) (off : Nat) (h : off + 8 ≤ rws.length) :
    (rws.drop off).take 8 =
      [rws.getD off 0#64, rws.getD (off + 1) 0#64, rws.getD (off + 2) 0#64, rws.getD (off + 3) 0#64,
       rws.getD (off + 4) 0#64, rws.getD (off + 5) 0#64, rws.getD (off + 6) 0#64,
         rws.getD (off + 7) 0#64] := by
  rw [take8_eq_of_le (rws.drop off) (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h)]
  have hg : ∀ k, (rws.drop off).getD k 0#64 = rws.getD (off + k) 0#64 := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [hg, Nat.add_zero]

private c0_subexpr_slice! dsReduceOutInitSlice1 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_store 7, storeSkip]]

private c0_subexpr_slice! dsReduceOutInitSlice2 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_store 7, storeSkip] cut [k at [to_group 1]]

private c0_subexpr_slice! dsReduceEntrySlice from bwen_dual_shard_reduce_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF]]

private c0_subexpr! dsReducePostParseSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group]

private c0_subexpr! dsReducePostMetaSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT]

private c0_subexpr! dsReduceModeSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF]

private c0_subexpr! dsReduceLoopSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! dsReduceTailSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! dsReduceEpilogueSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
   after_call "bwen_ds_finalize_gap"]

private theorem ds_reduce_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr totScr nBv pBv : BitVec 64} {okF : Bool} {out3 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m7 : Mem 64}
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv,
      pBv] ⋆
        BwenDsOutMem (workPtr + 168#64) out3 ⋆ R) m7)
    (hK : ∀ m' : Mem 64,
        (array64 workPtr [if okF then 1#64 else 0#64, out3.D_lo, out3.P_hi, out3.gap_hi,
          out3.errCode, totScr, nBv, pBv] ⋆
          BwenDsOutMem (workPtr + 168#64) { out3 with screenedCount := totScr } ⋆ R) m' →
        Q (if okF then 1#64 else 0#64, ()) m') :
    wp Γ Q X (dsReduceEpilogueSub workPtr (workPtr + 168#64) totScr okF) m7 := by
  unfold dsReduceEpilogueSub
  let b64 := fun a (v : BitVec 64) => bytes a (Int.toBytes 8 v.toInt)
  obtain ⟨Rw, hRw, hmW⟩ :
      ∃ Rw : Mem 64 → Prop,
        Rw = (b64 (workPtr + 48#64) nBv ⋆ b64 (workPtr + 56#64) pBv ⋆
          b64 (workPtr + 192#64) out3.rad_hi ⋆ b64 (workPtr + 312#64) out3.certified ⋆
          array64 (workPtr + 200#64) [out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi,
            out3.eta_n, out3.partial_conj_hi, out3.partial_reg_hi] ⋆
          array64 (workPtr + 256#64) [out3.pS4, out3.pA2_4, out3.pCacheVlo, out3.pCacheVhi,
            out3.pCacheCn, out3.pScreenOut, out3.screenBase] ⋆ R) ∧
        (b64 workPtr 0#64 ⋆ b64 (workPtr + 8#64) ivNInfBits ⋆ b64 (workPtr + 16#64) ivPInfBits ⋆
         b64 (workPtr + 24#64) ivPInfBits ⋆ b64 (workPtr + 32#64) bwenErrBadBuf ⋆
         b64 (workPtr + 40#64) 0#64 ⋆ b64 (workPtr + 168#64) out3.D_lo ⋆
         b64 (workPtr + 176#64) out3.P_hi ⋆ b64 (workPtr + 184#64) out3.gap_hi ⋆
         b64 (workPtr + 320#64) out3.screenedCount ⋆ b64 (workPtr + 328#64) out3.errCode ⋆
         Rw) m7 := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split4_168, array64_8_bytes, array64_4_bytes, array64_3_bytes] at hm
    simp only [BitVec.add_assoc] at hm; exact fperm% [b64] hm
  clear hm
  dsimp only [b64] at hmW
  have hLift : ∀ m' : Mem 64,
      (b64 workPtr (if okF then 1#64 else 0#64) ⋆ b64 (workPtr + 8#64) out3.D_lo ⋆
       b64 (workPtr + 16#64) out3.P_hi ⋆ b64 (workPtr + 24#64) out3.gap_hi ⋆
       b64 (workPtr + 32#64) out3.errCode ⋆ b64 (workPtr + 40#64) totScr ⋆
       b64 (workPtr + 168#64) out3.D_lo ⋆ b64 (workPtr + 176#64) out3.P_hi ⋆
       b64 (workPtr + 184#64) out3.gap_hi ⋆ b64 (workPtr + 320#64) totScr ⋆
       b64 (workPtr + 328#64) out3.errCode ⋆ Rw) m' →
      Q (if okF then 1#64 else 0#64, ()) m' := fun m' hm' => by
    refine hK m' ?_
    rw [hRw] at hm'
    rw [dsOutMem_split4_168, array64_8_bytes, array64_4_bytes, array64_3_bytes]
    simp only [BitVec.add_assoc]; exact fperm% [b64] hm'
  cases okF <;> (sym => fsteps; tactic => refine hLift _ ?_; dsimp only [b64]; fperm!)

private theorem dsReduceSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_reduce_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsReduceEntrySlice p0 p2 p3 p4 p5 (fun fixedSz =>
        dsReduceOutInitSlice1 p4 (fun probOut outOut =>
          dsReduceOutInitSlice2 outOut
            (dsReducePostParseSub p0 p1 p2 p3 p4 p5 fixedSz probOut outOut))) := rfl

private theorem ds_reduce_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m8 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m8)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
        certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsReduceOutInitSlice1 workPtr (fun probOut outOut =>
      dsReduceOutInitSlice2 outOut (k probOut outOut))) m8 := by
  unfold dsReduceOutInitSlice1
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  let b64 := fun a (v : BitVec 64) => bytes a (Int.toBytes 8 v.toInt)
  obtain ⟨Rf1, hRf1, hmSp1⟩ :
      ∃ Rf1 : Mem 64 → Prop,
        Rf1 = (b64 (workPtr + 168#64) out0.D_lo ⋆ b64 (workPtr + 176#64) out0.P_hi ⋆
          b64 (workPtr + 184#64) out0.gap_hi ⋆ b64 (workPtr + 192#64) out0.rad_hi ⋆
          array64 (workPtr + 200#64) [out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi,
            out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi] ⋆
          b64 (workPtr + 312#64) out0.certified ⋆ b64 (workPtr + 320#64) out0.screenedCount ⋆
          b64 (workPtr + 328#64) out0.errCode ⋆ Rpre) ∧
        (b64 (workPtr + 256#64) out0.pS4 ⋆ b64 (workPtr + 264#64) out0.pA2_4 ⋆
         b64 (workPtr + 272#64) out0.pCacheVlo ⋆ b64 (workPtr + 280#64) out0.pCacheVhi ⋆
         b64 (workPtr + 288#64) out0.pCacheCn ⋆ b64 (workPtr + 296#64) out0.pScreenOut ⋆
         b64 (workPtr + 304#64) out0.screenBase ⋆ Rf1) m8 := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split_init_bytes] at hm; exact fperm% [b64] hm
  clear hm; dsimp only [b64] at hmSp1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bind_mem
        (b64 (workPtr + 256#64) (workPtr + 336#64) ⋆ b64 (workPtr + 264#64) (workPtr + 368#64) ⋆
         b64 (workPtr + 272#64) 0#64 ⋆ b64 (workPtr + 280#64) 0#64 ⋆ b64 (workPtr + 288#64) 0#64 ⋆
         b64 (workPtr + 296#64) 0#64 ⋆ b64 (workPtr + 304#64) 0#64 ⋆ Rf1)
        (by
          rw [show (64#64 + (111#64 &&& ~~~7#64) + (175#64 &&& ~~~7#64) : BitVec 64) = 336#64
              by decide] at *
          rw [BitVec.add_assoc workPtr 336#64 32#64,
              show (336#64 + 32#64 : BitVec 64) = 368#64 by decide] at *
          dsimp only [b64]; fperm!)
        fun m1 hm1 => ?_
      clear hmSp1
      obtain ⟨Rf2, hRf2, hmSp2⟩ :
          ∃ Rf2 : Mem 64 → Prop,
            Rf2 = (array64 (workPtr + 200#64) [out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi,
                out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi] ⋆
              b64 (workPtr + 256#64) (workPtr + 336#64) ⋆
              b64 (workPtr + 264#64) (workPtr + 368#64) ⋆
              b64 (workPtr + 272#64) 0#64 ⋆ b64 (workPtr + 280#64) 0#64 ⋆
              b64 (workPtr + 288#64) 0#64 ⋆ b64 (workPtr + 296#64) 0#64 ⋆
              b64 (workPtr + 304#64) 0#64 ⋆ Rpre) ∧
            (b64 (workPtr + 168#64) out0.D_lo ⋆ b64 (workPtr + 176#64) out0.P_hi ⋆
             b64 (workPtr + 184#64) out0.gap_hi ⋆ b64 (workPtr + 192#64) out0.rad_hi ⋆
             b64 (workPtr + 312#64) out0.certified ⋆ b64 (workPtr + 320#64) out0.screenedCount ⋆
             b64 (workPtr + 328#64) out0.errCode ⋆ Rf2) m1 := by
        rw [hRf1] at hm1; exact ⟨_, rfl, fperm% hm1⟩
      clear hm1; dsimp only [b64] at hmSp2
      have hLift : ∀ m2 : Mem 64,
          (b64 (workPtr + 168#64) ivNInfBits ⋆ b64 (workPtr + 176#64) ivPInfBits ⋆
           b64 (workPtr + 184#64) ivPInfBits ⋆ b64 (workPtr + 192#64) ivPInfBits ⋆
           b64 (workPtr + 312#64) 0#64 ⋆ b64 (workPtr + 320#64) 0#64 ⋆
           b64 (workPtr + 328#64) bwenErrOk ⋆ Rf2) m2 →
          (BwenDsOutMem (workPtr + 168#64) outInit ⋆ Rpre) m2 := fun m2 hmPost => by
        rw [hRf2] at hmPost; rw [dsOutMem_split_init_bytes]; dsimp only [outInit]
        exact fperm% [b64] hmPost
      sym =>
        fsteps_nogrp
        tactic =>
          refine hK _ (hLift _ ?_)
          dsimp only [b64, ivNInfBits, ivPInfBits, bwenErrOk]; fperm!

private theorem ds_reduce_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb ⋆ R) mem)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hrb60 : rb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hK : ∀ (rws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * rws.length = rb.length → bytes64 rws = rb → 8 * rws.length ≤ 2 ^ 64 → 3 ≤ rws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
             0#64] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsReduceEntrySlice probPtr redPtr rlen workPtr wlen k) mem := by
  unfold dsReduceEntrySlice
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hw64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hwal : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  have hwal : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Decidable.byContradiction hwal
  have hwMod8 : wb.length % 8 = 0 := by rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen hwal
  obtain ⟨wws, hwwsL, hwwsB⟩ :=
    GrindCheckers.Common.exists_words64 (wb.length / 8) wb (eq_mul8_div8 hwMod8)
  have hwwsEq : 8 * wws.length = wb.length := hwwsL ▸ (eq_mul8_div8 hwMod8).symm
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := hwwsEq ▸ le_2pow64_of_lt60 hwb60
  have hwwsGe8 : 8 ≤ wws.length := le_of_mul8_ge hwwsEq (hwlen ▸ hw64)
  have hFailInit : ∀ (m' : Mem 64),
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' => by
    let wws' :=
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
    have hL' : wws'.length = wws.length := len_cons8_drop8 _ _ _ _ _ _ _ _ hwwsGe8
    refine hRet0 (bytes64 wws') m' (by rw [bytes64_length_ds, hL']; exact hwwsEq) ?_
    rw [← array64_eq_bytes workPtr wws' (hL'.symm ▸ h8wws), array64_append workPtr _ (wws.drop 8)]
    exact fperm% hm'
  let b64 := fun a (v : BitVec 64) => bytes a (Int.toBytes 8 v.toInt)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, Rw8, hRw8, hmW8⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (Rw8 : Mem 64 → Prop),
        Rw8 = (bytes probPtr pb ⋆ bytes redPtr rb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
        (b64 workPtr w0 ⋆ b64 (workPtr + 8#64) w1 ⋆ b64 (workPtr + 16#64) w2 ⋆
         b64 (workPtr + 24#64) w3 ⋆ b64 (workPtr + 32#64) w4 ⋆ b64 (workPtr + 40#64) w5 ⋆
         b64 (workPtr + 48#64) w6 ⋆ b64 (workPtr + 56#64) w7 ⋆ Rw8) mem := by
    have htk8 := take8_eq_of_le wws hwwsGe8
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, _, rfl, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
      htk8, array64_8_bytes] at hm
    exact fperm% [b64] hm
  clear hm; dsimp only [b64] at hmW8
  have hFailBytes : ∀ (m' : Mem 64),
      (b64 workPtr 0#64 ⋆ b64 (workPtr + 8#64) ivNInfBits ⋆ b64 (workPtr + 16#64) ivPInfBits ⋆
       b64 (workPtr + 24#64) ivPInfBits ⋆ b64 (workPtr + 32#64) bwenErrBadBuf ⋆
       b64 (workPtr + 40#64) 0#64 ⋆ b64 (workPtr + 48#64) 0#64 ⋆ b64 (workPtr + 56#64) 0#64 ⋆
       Rw8) m' →
      Q (0#64, ()) m' := fun m' hm' => by
    rw [hRw8] at hm'; refine hFailInit m' ?_; rw [array64_8_bytes]; exact fperm% [b64] hm'
  sym =>
    fsteps
    all_goals ftactic =>
      try (refine hFailBytes _ ?_; dsimp only [b64, ivNInfBits, ivPInfBits, bwenErrBadBuf]; fperm!)
    ftactic =>
      have hbMin : ¬ rlen.toNat < 24 := by assumption
      have hbal : ((redPtr ||| rlen) &&& 7#64) = 0#64 := by assumption
      have hw400 : ¬ wlen.toNat < 400 := by
        have h400 : (BitVec.toNat 64#64 + (104#64 + 7#64 &&& ~~~7#64).toNat +
            (168#64 + 7#64 &&& ~~~7#64).toNat + BitVec.toNat 64#64) % 2 ^ 64 = 400 := by decide
        rw [← h400]; assumption
      refine wp_bind_mem (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
          0#64, 0#64, 0#64] ⋆ Rw8)
        (by rw [array64_8_bytes]; dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; fperm!)
        fun m8 hm8 => ?_
      have hbMod8 : rb.length % 8 = 0 := by rw [← hrlen]; exact mod8_of_or_and7_ds redPtr rlen hbal
      obtain ⟨rws, hrwsL, hrwsB⟩ :=
        GrindCheckers.Common.exists_words64 (rb.length / 8) rb (eq_mul8_div8 hbMod8)
      have hrwsEq : 8 * rws.length = rb.length := hrwsL ▸ (eq_mul8_div8 hbMod8).symm
      have h8rws : 8 * rws.length ≤ 2 ^ 64 := hrwsEq ▸ le_2pow64_of_lt60 hrb60
      have hrwsGe3 : 3 ≤ rws.length := le_of_mul8_ge hrwsEq (hrlen ▸ hbMin)
      have hwwsGe50 : 50 ≤ wws.length := le_of_mul8_ge hwwsEq (hwlen ▸ hw400)
      obtain ⟨ps0, out0, s4_0, a2_0, tailW, hs4L0, ha2L0, htailL, hmFixed⟩ :
          ∃ (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct) (s4_0 a2_0 tailW : List (BitVec 64)),
            s4_0.length = 4 ∧ a2_0.length = 4 ∧ tailW.length = wws.length - 50 ∧
            (bytes probPtr pb ⋆ bytes redPtr rb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
                0#64] ⋆
              BwenProbMem (workPtr + 64#64) ps0 ⋆ BwenDsOutMem (workPtr + 168#64) out0 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) m8 := by
        let wws1 : List (BitVec 64) :=
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
        have hwws1L : wws1.length = wws.length := len_cons8_drop8 _ _ _ _ _ _ _ _ hwwsGe8
        have hmArr : (bytes probPtr pb ⋆ bytes redPtr rb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
          rw [hRw8] at hm8; rw [array64_append workPtr _ (wws.drop 8)]
          exact fperm% hm8
        rw [work_ds_fixed_split workPtr wws1 (hwws1L.symm ▸ hwwsGe50)] at hmArr
        refine ⟨bwenProbOfListDs ((wws1.drop 8).take 13), bwenDsOutOfList ((wws1.drop 21).take 21),
          (wws1.drop 42).take 4, (wws1.drop 46).take 4, wws1.drop 50,
          List.length_take_of_le (by
            rw [List.length_drop, hwws1L]
            exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 42 + 4 ≤ 50) hwwsGe50)),
          List.length_take_of_le (by
            rw [List.length_drop, hwws1L]
            exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 46 + 4 ≤ 50) hwwsGe50)),
          by rw [List.length_drop, hwws1L], ?_⟩
        have htk8 : wws1.take 8 =
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] := rfl
        rw [htk8] at hmArr; exact fperm% hmArr
      have hk400 : (64 + (104 + 7 &&& ~~~7) + (168 + 7 &&& ~~~7) + 64 : BitVec 64) = 400#64 := by
        decide
      dsimp only; rw [hk400]
      exact hK rws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsEq hwwsGe50
        hrwsEq hrwsB h8rws hrwsGe3 hs4L0 ha2L0 htailL (fperm% hmFixed)

private theorem ds_reduce_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr workPtr tolBits nShardsBv modeFlag omegaHi regHi totScr : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (_hwwsGe50 : 50 ≤ wws.length) (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hmodeCases : modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64))
    (hns1 : 1 ≤ nShardsBv.toNat)
    (hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (homF : f64IsFinite omegaHi = true) (hrgF : f64IsFinite regHi = true)
    (sp : ShardPartition (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) nShardsBv.toNat)
    (hShAll : ∀ k : Fin nShardsBv.toNat,
      ∃ sh : ShardHdr,
        decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
        sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
        sh.sStart.toNat = sp.start k ∧ sh.sEnd.toNat = sp.stop k ∧
        f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true)
    (hSumOm : finSum (fun k : Fin nShardsBv.toNat =>
      f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64)) ≤ f64ValRat omegaHi)
    (hSumRg : finSum (fun k : Fin nShardsBv.toNat =>
      f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64)) ≤ f64ValRat regHi)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hm3bFull : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b) :
    wp Γ Q X (dsReduceTailSub redPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      (workPtr + 400#64) tolBits (nShardsBv * 64#64) omegaHi regHi totScr) m3b := by
  unfold dsReduceTailSub
  subst htolEq; subst hnsEq; subst hmdEq
  have hnM := hMeta.2.1; have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let nShardsBv := rws.getD 1 0#64
  let modeFlag := rws.getD 2 0#64
  let tolBits := rws.getD 0 0#64
  let nShards := nShardsBv.toNat
  let betaOff := 3 + 8 * nShards
  let betaWs := (rws.drop betaOff).take ps1.p.toNat
  let thetaWs := (rws.drop (betaOff + ps1.p.toNat)).take ps1.n.toNat
  have hbetaOff' : 3 + 8 * nShards + ps1.p.toNat + ps1.n.toNat = rws.length := hbetaOff
  obtain ⟨hboLe, hpLeSub, hsubEq⟩ := split3_lens hbetaOff'
  have hbetaL : betaWs.length = ps1.p.toNat :=
    List.length_take_of_le (by rw [List.length_drop]; exact hpLeSub)
  have hthetaL : thetaWs.length = ps1.n.toNat :=
    List.length_take_of_le (by rw [List.length_drop, hsubEq]; exact Nat.le_refl _)
  have hRedSplit : array64 redPtr rws =
      (array64 redPtr (rws.take betaOff) ⋆
       array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
       array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs) := by
    rw [array64_split_at redPtr rws betaOff hboLe,
        array64_split_at _ (rws.drop betaOff) ps1.p.toNat (by rw [List.length_drop]; exact hpLeSub)]
    have haddr1 : redPtr + BitVec.ofNat 64 (8 * betaOff) = redPtr + 24#64 + nShardsBv * 64#64 := by
      rw [BitVec.add_assoc, ofNat_mul8_shardOff nShardsBv]
    have haddr2 : redPtr + 24#64 + nShardsBv * 64#64 + BitVec.ofNat 64 (8 * ps1.p.toNat) =
        redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64 :=
      (addr_mul8 _ ps1.p ps1.p.toNat rfl).symm
    have hthEq : (rws.drop betaOff).drop ps1.p.toNat = thetaWs := by
      rw [List.drop_drop]
      exact (List.take_of_length_le (by rw [List.length_drop, hsubEq]; exact Nat.le_refl _)).symm
    rw [haddr1, haddr2, hthEq]
    sep_perm!
  let w2nWs := tailW.take (2 * ps1.n.toNat)
  let tailRest := tailW.drop (2 * ps1.n.toNat)
  have hw2nL : w2nWs.length = 2 * ps1.n.toNat := List.length_take_of_le hw2nFit
  let Rbase : Mem 64 → Prop :=
    array64 redPtr (rws.take betaOff) ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail
  let Rred : Mem 64 → Prop :=
    ProbMem (workPtr + 64#64) ps1 pbuf ⋆
    array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
    array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆ Rbase
  have hm4Split : (Rred ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] ⋆
      BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 400#64) w2nWs) m3b := by
    have h1 := hm3bFull
    rw [hRedSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit] at h1
    exact fperm% [Rred, Rbase, w2nWs, tailRest, betaWs, thetaWs] h1
  have hRejoinRed : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (w2n' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → w2n'.length = 2 * ps1.n.toNat →
      (Rred ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 400#64) w2n') m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' w2n' m' hh hw2' hm'
    have ht' : (w2n' ++ tailRest).length = wws.length - 50 := by
      rw [List.length_append, hw2', List.length_drop, htailL]
      exact Nat.add_sub_of_le (htailL ▸ hw2nFit)
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) (w2n' ++ tailRest) ⋆ Rtail) m' := by
      rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws, hRedSplit,
          array64_append (workPtr + 400#64) w2n' tailRest, hw2']
      exact fperm% [Rred, Rbase] hm'
    exact hBackAll hdr out' s4_0 a2_0 (w2n' ++ tailRest) m' hh hs4L0 ha2L0 ht' h1
  clear hm3bFull
  let Rdf : Mem 64 → Prop :=
    array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
    array64 (workPtr + 400#64) w2nWs ⋆ Rbase
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64, workPtr +
          168#64, ())) rfl
        (hDualFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64, workPtr +
          168#64, ()) m3b _ X
          ⟨ps1, pbuf, thetaWs, outInit, Rdf, fperm% [Rred, Rdf] hm4Split,
           hMeta, hthetaL, fun dualFitLo out1 m5 hme1 hm5 hDualFitOk => ?_⟩)
      clear hm4Split
      sym =>
        fsteps_nogrp
        · fcall hSubLo; rename_i dLo hdLo
          fsteps_nogrp
          · ftactic =>
              have hdfF : f64IsFinite dualFitLo = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨hthFin, hDualBd⟩ := hDualFitOk hdfF
              obtain ⟨_, _, hdLoSub⟩ := hdLo hdLoF
              let Rpf : Mem 64 → Prop :=
                array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆ Rbase
              refine head_wp_call
                (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64,
                  workPtr + 400#64, workPtr + 168#64, ())) rfl
                (hPrimalFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64, workPtr + 400#64,
                  workPtr + 168#64, ()) m5 _ X
                  ⟨ps1, pbuf, betaWs, w2nWs, out1, Rpf, fperm% [Rdf, Rpf] hm5, hMeta, hbetaL, hw2nL,
                   fun fitHi w2n' out2 m6 hw2n' hme2 hm6 hPFitOk => ?_⟩)
              clear hm5
              sym =>
                fsteps_nogrp
                · fcall hAddHi; rename_i pHi hpHi
                  fsteps_nogrp
                  · ftactic =>
                      have hfitF : f64IsFinite fitHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hpHiF : f64IsFinite pHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      obtain ⟨hAllCols, hPrimalBd⟩ := hPFitOk hfitF
                      obtain ⟨_, _, hpHiAdd⟩ := hpHi hpHiF
                      let RfinNoHdr : Mem 64 → Prop := Rred ⋆ array64 (workPtr + 400#64) w2n'
                      let Rfin : Mem 64 → Prop :=
                        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                          0#64, ps1.n, ps1.p] ⋆ RfinNoHdr
                      refine head_wp_call
                        (vs := (pHi, dLo, tolBits, workPtr + 168#64, ())) rfl
                        (hFinalize (pHi, dLo, tolBits, workPtr + 168#64, ()) m6 _ X
                          ⟨out2, Rfin, fperm% [Rpf, Rfin, RfinNoHdr, Rred] hm6,
                           fun okF out3 m7 hme3 hm7 hFinOk => ?_⟩)
                      have hm7E : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                        bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
                          BwenDsOutMem (workPtr + 168#64) out3 ⋆ RfinNoHdr) m7 :=
                        fperm% [Rfin] hm7
                      clear hm7 hm6
                      fsplit_wp (ds_reduce_epilogue_wp hm7E ?_)
                      intro m7f hm7f
                      cases okF
                      · dsimp only [Bool.false_eq_true, ↓reduceIte] at hm7f
                        obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                          [0#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                            ps1.p]
                          { out3 with screenedCount := totScr } w2n' m7f rfl hw2n'
                          (fperm% [RfinNoHdr] hm7f)
                        exact hRet0 wb' m7f hl' hm''
                      · dsimp only [↓reduceIte] at hm7f
                        obtain ⟨hPeq, hDeq, _, hErrOk, hgapF, hgapNN, _, _, hsubGap, hleTol⟩ :=
                          hFinOk rfl
                        let hdrOk : List (BitVec 64) :=
                          [1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                            ps1.p]
                        obtain ⟨wb', hl', htk64, hm''⟩ := hRejoinRed hdrOk
                          { out3 with screenedCount := totScr } w2n' m7f rfl hw2n'
                          (fperm% [RfinNoHdr, hdrOk] hm7f)
                        exact hQ 1#64 wb' m7f hl' (Or.inr rfl) hm'' fun _ =>
                          ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                           ⟨1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                             ps1.p⟩,
                           hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, rfl, hErrOk, rfl, rfl,
                           htolF, htolNN, hmodeCases, hns1, hnsLe, hbetaOff.symm,
                           hDeq.symm ▸ hdLoF, hPeq.symm ▸ hpHiF, hgapF, hgapNN,
                           hleTol htolF, hPeq.symm ▸ hDeq.symm ▸ hsubGap,
                           hthFin, hAllCols, sp, omegaHi, regHi, fitHi, dualFitLo,
                           homF, hrgF, hfitF, hdfF, hShAll, hSumOm, hSumRg,
                           hDeq.symm ▸ hdLoSub, hPeq.symm ▸ hpHiAdd,
                           fun P hVal => ⟨hDualBd P hVal, hPrimalBd P hVal⟩⟩
                  · ftactic =>
                      obtain ⟨Rw6, hRw6, hmW6⟩ :
                          ∃ Rw6 : Mem 64 → Prop,
                            Rw6 = (Rred ⋆ BwenDsOutMem (workPtr + 168#64) out2 ⋆
                              array64 (workPtr + 400#64) w2n' ⋆
                              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
                              array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p]) ∧
                            (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆
                              Rw6) m6 := by
                        refine ⟨_, rfl, ?_⟩
                        dsimp only [Rpf] at hm6; rw [array64_8_slot4_bytes] at hm6
                        exact fperm% [Rred] hm6
                      clear hm6
                      have hLift : ∀ m' : Mem 64,
                          (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrPrimalNonfin.toInt) ⋆
                            Rw6) m' →
                          Q (0#64, ()) m' := fun m' hm' => by
                        rw [hRw6] at hm'
                        obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrPrimalNonfin, 0#64,
                            ps1.n, ps1.p] out2 w2n' m' rfl hw2n'
                          (by rw [array64_8_slot4_bytes]; exact fperm% hm')
                        exact hRet0 wb' m' hl' hm''
                      sym => fsteps; tactic =>
                        refine hLift _ ?_; dsimp only [bwenErrPrimalNonfin]; fperm!
                · ftactic =>
                    obtain ⟨Rw6, hRw6, hmW6⟩ :
                        ∃ Rw6 : Mem 64 → Prop,
                          Rw6 = (Rred ⋆
                            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
                            array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p] ⋆
                            array64 (workPtr + 168#64)
                              [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi] ⋆
                            array64 (workPtr + 200#64) [out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi,
                              out2.ct_hi, out2.eta_n, out2.partial_conj_hi, out2.partial_reg_hi] ⋆
                            array64 (workPtr + 256#64) [out2.pS4, out2.pA2_4, out2.pCacheVlo,
                              out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut, out2.screenBase] ⋆
                            bytes (workPtr + 312#64) (Int.toBytes 8 out2.certified.toInt) ⋆
                            bytes (workPtr + 320#64) (Int.toBytes 8 out2.screenedCount.toInt) ⋆
                            array64 (workPtr + 400#64) w2n') ∧
                          (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆
                           bytes (workPtr + 328#64) (Int.toBytes 8 out2.errCode.toInt) ⋆
                           Rw6) m6 := by
                      refine ⟨_, rfl, ?_⟩
                      dsimp only [Rpf] at hm6
                      rw [dsOutMem_errSlot_168, array64_8_slot4_bytes] at hm6
                      exact fperm% [Rred] hm6
                    clear hm6
                    have hLift : ∀ m' : Mem 64,
                        (bytes (workPtr + 32#64) (Int.toBytes 8 out2.errCode.toInt) ⋆
                         bytes (workPtr + 328#64) (Int.toBytes 8 out2.errCode.toInt) ⋆ Rw6) m' →
                        Q (0#64, ()) m' := fun m' hm' => by
                      rw [hRw6] at hm'
                      obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                        [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out2.errCode, 0#64, ps1.n, ps1.p]
                        out2 w2n' m' rfl hw2n' (by
                          rw [dsOutMem_errSlot_168, array64_8_slot4_bytes]; exact fperm% hm')
                      exact hRet0 wb' m' hl' hm''
                    sym => fsteps; tactic => refine hLift _ ?_; fperm!
          · ftactic =>
              obtain ⟨Rw5, hRw5, hmW5⟩ :
                  ∃ Rw5 : Mem 64 → Prop,
                    Rw5 = (Rred ⋆ BwenDsOutMem (workPtr + 168#64) out1 ⋆
                      array64 (workPtr + 400#64) w2nWs ⋆
                      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
                      array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p]) ∧
                    (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆ Rw5) m5 := by
                refine ⟨_, rfl, ?_⟩
                dsimp only [Rdf] at hm5; rw [array64_8_slot4_bytes] at hm5
                exact fperm% [Rred] hm5
              clear hm5
              have hLift : ∀ m' : Mem 64,
                  (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrDualNonfin.toInt) ⋆ Rw5) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                rw [hRw5] at hm'
                obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin, 0#64, ps1.n, ps1.p]
                  out1 w2nWs m' rfl hw2nL (by rw [array64_8_slot4_bytes]; exact fperm% hm')
                exact hRet0 wb' m' hl' hm''
              sym => fsteps; tactic => refine hLift _ ?_; dsimp only [bwenErrDualNonfin]; fperm!
        · ftactic =>
            obtain ⟨Rw5, hRw5, hmW5⟩ :
                ∃ Rw5 : Mem 64 → Prop,
                  Rw5 = (Rred ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
                    array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p] ⋆
                    array64 (workPtr + 168#64) [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
                    array64 (workPtr + 200#64) [out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi,
                      out1.ct_hi, out1.eta_n, out1.partial_conj_hi, out1.partial_reg_hi] ⋆
                    array64 (workPtr + 256#64) [out1.pS4, out1.pA2_4, out1.pCacheVlo,
                      out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut, out1.screenBase] ⋆
                    bytes (workPtr + 312#64) (Int.toBytes 8 out1.certified.toInt) ⋆
                    bytes (workPtr + 320#64) (Int.toBytes 8 out1.screenedCount.toInt) ⋆
                    array64 (workPtr + 400#64) w2nWs) ∧
                  (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆
                   bytes (workPtr + 328#64) (Int.toBytes 8 out1.errCode.toInt) ⋆ Rw5) m5 := by
              refine ⟨_, rfl, ?_⟩
              dsimp only [Rdf] at hm5
              rw [dsOutMem_errSlot_168, array64_8_slot4_bytes] at hm5
              exact fperm% [Rred] hm5
            clear hm5
            have hLift : ∀ m' : Mem 64,
                (bytes (workPtr + 32#64) (Int.toBytes 8 out1.errCode.toInt) ⋆
                 bytes (workPtr + 328#64) (Int.toBytes 8 out1.errCode.toInt) ⋆ Rw5) m' →
                Q (0#64, ()) m' := fun m' hm' => by
              rw [hRw5] at hm'
              obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out1.errCode, 0#64, ps1.n, ps1.p]
                out1 w2nWs m' rfl hw2nL (by
                  rw [dsOutMem_errSlot_168, array64_8_slot4_bytes]; exact fperm% hm')
              exact hRet0 wb' m' hl' hm''
            sym => fsteps; tactic => refine hLift _ ?_; fperm!

private theorem ds_reduce_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr workPtr tolBits nShardsBv modeFlag tBv : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hwwsGe50 : 50 ≤ wws.length) (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hmodeCases : modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64))
    (htBv : tBv.toNat = (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hns1 : 1 ≤ nShardsBv.toNat)
    (hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b) :
    wp Γ Q X (dsReduceLoopSub redPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      (workPtr + 400#64) tolBits nShardsBv modeFlag tBv (nShardsBv * 64#64)) m3b := by
  unfold dsReduceLoopSub
  have hpM := hMeta.2.2.2.1
  let nShards := nShardsBv.toNat
  let targetN := if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1
  have hnsLeP : nShards ≤ ps1.p.toNat := Nat.le_trans hnsLe (targetN_le_p hMeta modeFlag)
  obtain ⟨ReLoop, hReLoop, hmReLoop⟩ :
      ∃ ReLoop : Mem 64 → Prop,
        ReLoop = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
          array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
        (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆ ReLoop) m3b := by
    refine ⟨_, rfl, ?_⟩
    have h0 := h3bFull ()
    rw [array64_8_slot4_bytes] at h0; exact fperm% h0
  have hReM : Unit → (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆
      ReLoop) m3b := fun () => hmReLoop
  clear hmReLoop
  have hWrErr : ∀ (ec : BitVec 64) (mE : Mem 64),
      (bytes (workPtr + 32#64) (Int.toBytes 8 ec.toInt) ⋆ ReLoop) mE →
      Q (0#64, ()) mE := fun ec mE hmE => by
    rw [hReLoop] at hmE
    exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, ec, 0#64, ps1.n, ps1.p]
      outInit s4_0 a2_0 tailW mE rfl hs4L0 ha2L0 htailL
      (by rw [array64_8_slot4_bytes]; exact fperm% hmE)
  refine wp_loop_inv_same (ts := [f64, f64, i64, i64, i64])
    (fun (omegaHi, regHi, _totScr, prevEnd, t, ()) =>
      t.toNat ≤ nShards ∧ prevEnd.toNat ≤ targetN ∧
      (t.toNat = 0 → prevEnd.toNat = 0) ∧
      f64IsFinite omegaHi = true ∧ f64IsFinite regHi = true ∧
      (∀ k : Fin nShards, k.val < t.toNat →
        ∃ sh : ShardHdr,
          decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
          sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
          sh.sStart.toNat < sh.sEnd.toNat ∧ sh.sEnd.toNat ≤ targetN ∧
          f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true ∧
          (k.val = 0 → sh.sStart.toNat = 0) ∧
          (k.val + 1 = t.toNat → sh.sEnd.toNat = prevEnd.toNat) ∧
          ∀ (hk1 : k.val + 1 < t.toNat),
            sh.sEnd.toNat = (rws.getD (3 + 8 * (k.val + 1) + 1) 0#64).toNat) ∧
      finSum (fun k : Fin nShards =>
        if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64) else 0) ≤
        f64ValRat omegaHi ∧
      finSum (fun k : Fin nShards =>
        if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64) else 0) ≤
        f64ValRat regHi)
    (fun (_, _, _, _, t, ()) => nShards - t.toNat)
    (fun Jt hJt => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨by rw [h0]; exact Nat.zero_le _, by rw [h0]; exact Nat.zero_le _,
          fun _ => rfl, f64IsFinite_zero, f64IsFinite_zero,
          fun _ h => absurd (h0 ▸ h) (Nat.not_lt_zero _),
          by rw [finSum_congr (g := fun _ => (0 : Rat))
              (fun _ => by rw [h0]; exact ite_eq_right (Nat.not_lt_zero _)),
            finSum_zero, hz0]; exact Rat.le_refl,
          by rw [finSum_congr (g := fun _ => (0 : Rat))
              (fun _ => by rw [h0]; exact ite_eq_right (Nat.not_lt_zero _)),
            finSum_zero, hz0]; exact Rat.le_refl⟩)
    (fun Jt st hinvT ihT => ?_)
  rcases st with ⟨omegaHi, regHi, totScr, prevEnd, t, ⟨⟩⟩
  rcases hinvT with ⟨htLe, hpeLe, hpe0, homF, hrgF, hShDone, hSumOm, hSumRg⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htLt : t.toNat < nShards := by assumption
        have ht1 := bv64_add1_toNat t
          (Nat.lt_of_le_of_lt (Nat.le_trans htLt (Nat.le_trans hnsLeP hpM)) (by decide))
        let offT := 3 + 8 * t.toNat
        have hoffFit : offT + 8 ≤ rws.length := shard_off_fit htLt hbetaOff
        have hshAddr : redPtr + BitVec.ofNat 64 (8 * offT) = redPtr + (24#64 + t * 64#64) := by
          rw [ofNat_mul8_shardOff t]
        let b64 := fun a (v : BitVec 64) => bytes a (Int.toBytes 8 v.toInt)
        let shP := redPtr + (24#64 + t * 64#64)
        obtain ⟨Rsh, hRsh, hmSh⟩ :
            ∃ Rsh : Mem 64 → Prop,
              Rsh = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                array64 redPtr (rws.take offT) ⋆
                array64 (shP + 64#64) (rws.drop (offT + 8)) ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆
                BwenDsOutMem (workPtr + 168#64) outInit ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
              (b64 shP (rws.getD offT 0#64) ⋆ b64 (shP + 8#64) (rws.getD (offT + 1) 0#64) ⋆
               b64 (shP + 16#64) (rws.getD (offT + 2) 0#64) ⋆
               b64 (shP + 24#64) (rws.getD (offT + 3) 0#64) ⋆
               b64 (shP + 32#64) (rws.getD (offT + 4) 0#64) ⋆
               b64 (shP + 40#64) (rws.getD (offT + 5) 0#64) ⋆
               b64 (shP + 48#64) (rws.getD (offT + 6) 0#64) ⋆
               b64 (shP + 56#64) (rws.getD (offT + 7) 0#64) ⋆ Rsh) m3b := by
          refine ⟨_, rfl, ?_⟩
          have h1 := h3bFull ()
          rw [array64_split_at redPtr rws offT (Nat.le_trans (Nat.le_add_right offT 8) hoffFit),
              array64_split_at _ (rws.drop offT) 8
                (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoffFit),
              getD_drop_take8 rws offT hoffFit, List.drop_drop, hshAddr,
              show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, array64_8_bytes] at h1
          exact fperm% [b64, shP] h1
        dsimp only [b64, shP] at hmSh
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_step_grp0 (fun mF => mF = m3b) (fun J1 hJ1 => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF; clear hmSh; have hmE := hReM ()
              sym => fsteps; tactic =>
                refine hWrErr bwenErrBadBuf _ ?_; dsimp only [bwenErrBadBuf]; fperm!
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              ftactic =>
                  refine wp_step_grp0 (fun mF => mF = m3b) (fun J2 hJ2 => ?_) (fun _ mF hmF => ?_)
                  rotate_left
                  · subst mF; clear hmSh; have hmE := hReM ()
                    sym => fsteps; tactic =>
                      refine hWrErr bwenErrDualInfeas _ ?_; dsimp only [bwenErrDualInfeas]; fperm!
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact rfl
                    fcall hAddHi; rename_i omN hOmN
                    fsteps_nogrp
                    fcall hAddHi; rename_i rgN hRgN
                    ftactic =>
                      refine wp_step_grp0 (fun mF => mF = m3b) (fun J3 hJ3 => ?_) (fun _ mF hmF =>
                        ?_)
                      rotate_left
                      · subst mF; clear hmSh; have hmE := hReM ()
                        sym => fsteps; tactic =>
                          refine hWrErr bwenErrDualNonfin _ ?_
                          dsimp only [bwenErrDualNonfin]; fperm!
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => try exact rfl
                        · tactic => rw [ht1]; exact Nat.sub_succ_lt_self nShards t.toNat htLt
                        · tactic =>
                            have homNF : f64IsFinite omN = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hrgNF : f64IsFinite rgN = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            obtain ⟨_, hcjF, haddOm⟩ := hOmN homNF
                            obtain ⟨_, hrgStepF, haddRg⟩ := hRgN hrgNF
                            have hsEndLe : (rws.getD (offT + 2) 0#64).toNat ≤ targetN := by
                              dsimp only [targetN]; rw [← htBv]; exact Nat.not_lt.mp (by assumption)
                            refine ⟨ht1.symm ▸ htLt, hsEndLe,
                              fun h => absurd (ht1 ▸ h) (Nat.succ_ne_zero _),
                              homNF, hrgNF, fun k hk => ?_, ?_, ?_⟩
                            · rw [ht1] at hk
                              by_cases hkt : k.val < t.toNat
                              · obtain ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz, hlast,
                                  hadj⟩ := hShDone k hkt
                                refine ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz,
                                  fun h => by
                                    rw [ht1] at h
                                    exact absurd (Nat.succ.inj h) (Nat.ne_of_lt hkt),
                                  fun hk1 => ?_⟩
                                rw [ht1] at hk1
                                by_cases heq : k.val + 1 = t.toNat
                                · rw [hlast heq, heq]
                                  have hs0Eq : rws.getD (offT + 1) 0#64 = prevEnd := by assumption
                                  dsimp only [offT] at hs0Eq; rw [hs0Eq]
                                · exact hadj (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) heq)
                              · have hkeq : k.val = t.toNat :=
                                  Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hkt)
                                rw [hkeq]
                                let sh : ShardHdr :=
                                  ⟨rws.getD offT 0#64, rws.getD (offT + 1) 0#64,
                                   rws.getD (offT + 2) 0#64, rws.getD (offT + 3) 0#64,
                                   rws.getD (offT + 4) 0#64, rws.getD (offT + 5) 0#64,
                                   rws.getD (offT + 6) 0#64, rws.getD (offT + 7) 0#64⟩
                                refine ⟨sh, by rw [getD_drop_take8 rws offT hoffFit]; rfl,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; exact hsEndLe,
                                  by dsimp only [sh]; exact hcjF,
                                  by dsimp only [sh]; exact hrgStepF,
                                  fun ht0 => by
                                    dsimp only [sh]
                                    have : rws.getD (offT + 1) 0#64 = prevEnd := by assumption
                                    rw [this]; exact hpe0 ht0,
                                  fun _ => rfl,
                                  fun h => absurd (ht1 ▸ h) (Nat.lt_irrefl _)⟩
                            · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddOm
                              exact Rat.le_trans (Rat.add_le_add_right.mpr hSumOm) haddOm
                            · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddRg
                              exact Rat.le_trans (Rat.add_le_add_right.mpr hSumRg) haddRg
    · ftactic =>
        have hmE := hReM ()
        sym => fsteps; tactic =>
          refine hWrErr bwenErrBadBuf _ ?_; dsimp only [bwenErrBadBuf]; fperm!
    · ftactic =>
        have htEq : t.toNat = nShards := Nat.le_antisymm htLe (Nat.not_lt.mp (by assumption))
        have hpeEq : prevEnd = tBv := by assumption
        have hpeEnd : prevEnd.toNat = targetN := by rw [hpeEq]; exact htBv
        have hnsPos : 0 < nShards := hns1
        let sp : ShardPartition targetN nShards :=
          { sPtr := fun k =>
            if k.val < nShards then (rws.getD (3 + 8 * k.val + 1) 0#64).toNat else targetN
            hsPtr0 := by
              simp only [hnsPos, ↓reduceIte]
              obtain ⟨sh, hdec, _, _, _, _, _, _, hz, _, _⟩ :=
                hShDone ⟨0, hnsPos⟩ (htEq.symm ▸ hnsPos)
              rw [getD_drop_take8 rws (3 + 8 * 0) (shard_off_fit hnsPos hbetaOff),
                  decodeShardHdr_of_list, Option.some.injEq] at hdec
              subst hdec; exact hz rfl
            hsPtrLast := ite_eq_right (Nat.lt_irrefl nShards)
            hsPtrMono := fun k => by
              obtain ⟨sh, hdec, _, _, hlt, _, _, _, _, hlast, hadj⟩ :=
                hShDone k (htEq.symm ▸ k.isLt)
              rw [getD_drop_take8 rws (3 + 8 * k.val) (shard_off_fit k.isLt hbetaOff),
                  decodeShardHdr_of_list, Option.some.injEq] at hdec
              subst hdec
              simp only [Fin.val_castSucc, Fin.val_succ, k.isLt, ↓reduceIte]
              split
              · rename_i hk1
                rw [← hadj (htEq.symm ▸ hk1)]; exact hlt
              · rename_i hk1
                rw [← hpeEnd, ← hlast (htEq.symm ▸ Nat.le_antisymm k.isLt (Nat.not_lt.mp hk1))]
                exact hlt }
        have hShAll : ∀ k : Fin nShards,
            ∃ sh : ShardHdr,
              decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
              sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
              sh.sStart.toNat = sp.start k ∧ sh.sEnd.toNat = sp.stop k ∧
              f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true := fun k => by
          obtain ⟨sh, hdec, hst, hfl, _, _, hcf, hrf, _, hlast, hadj⟩ :=
            hShDone k (htEq.symm ▸ k.isLt)
          have hd2 := hdec
          rw [getD_drop_take8 rws (3 + 8 * k.val) (shard_off_fit k.isLt hbetaOff),
              decodeShardHdr_of_list, Option.some.injEq] at hd2
          refine ⟨sh, hdec, hst, hfl, ?_, ?_, hcf, hrf⟩
          · simp only [ShardPartition.start, sp, Fin.val_castSucc, k.isLt, ↓reduceIte]; rw [← hd2]
          · simp only [ShardPartition.stop, sp, Fin.val_succ]
            split
            · rename_i hk1
              exact hadj (htEq.symm ▸ hk1)
            · rename_i hk1
              exact (hlast (htEq.symm ▸ Nat.le_antisymm k.isLt (Nat.not_lt.mp hk1))).trans hpeEnd
        have hOmFinal : finSum (fun k : Fin nShards =>
          f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64)) ≤ f64ValRat omegaHi := by
          rw [← finSum_congr (f := fun k : Fin nShards =>
                if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64) else 0)
                (fun k => ite_eq_left (htEq.symm ▸ k.isLt))]
          exact hSumOm
        have hRgFinal : finSum (fun k : Fin nShards =>
          f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64)) ≤ f64ValRat regHi := by
          rw [← finSum_congr (f := fun k : Fin nShards =>
                if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64) else 0)
                (fun k => ite_eq_left (htEq.symm ▸ k.isLt))]
          exact hSumRg
        fsplit_wp (ds_reduce_tail_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
          hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
          htolEq hnsEq hmdEq htolF htolNN hmodeCases hns1 hnsLe hbetaOff hw2nFit
          homF hrgF sp hShAll hOmFinal hRgFinal hRet0 hBackAll hQ (h3bFull ()))

private theorem ds_reduce_mode_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr tolBits nShardsBv modeFlag : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail Rhdr : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hrlen : rlen.toNat = rb.length)
    (hwwsGe50 : 50 ≤ wws.length) (hrwsL : 8 * rws.length = rb.length)
    (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hmode01 : modeFlag = 0#64 ∨ modeFlag = 1#64)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b)
    (hmHdr : (bytes (workPtr + 64#64) (Int.toBytes 8 ps1.n.toInt) ⋆
      bytes (workPtr + 72#64) (Int.toBytes 8 ps1.p.toInt) ⋆
      bytes (workPtr + 80#64) (Int.toBytes 8 ps1.nGroups.toInt) ⋆
      bytes redPtr (Int.toBytes 8 tolBits.toInt) ⋆
      bytes (redPtr + 8#64) (Int.toBytes 8 nShardsBv.toInt) ⋆
      bytes (redPtr + 16#64) (Int.toBytes 8 modeFlag.toInt) ⋆ Rhdr) m3b) :
    wp Γ Q X (dsReduceModeSub redPtr rlen workPtr (workPtr + 64#64) (workPtr + 168#64)
      ps1.n ps1.p (workPtr + 400#64) tolBits nShardsBv modeFlag) m3b := by
  unfold dsReduceModeSub
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1
  rcases hmode01 with hm0 | hm1
  · let ngVal : BitVec 64 := if ps1.nGroups = 0#64 then 1#64 else ps1.nGroups
    have hngValN : ngVal.toNat = psEffNg ps1 := by
      dsimp only [ngVal]; unfold psEffNg
      by_cases h0 : ps1.nGroups = 0#64
      · rw [h0]; rfl
      · have hne : (ps1.nGroups.toNat == 0) = false :=
          beq_false_of_ne (fun h => h0 (BitVec.eq_of_toNat_eq h))
        rw [ite_eq_right h0, hne]; rfl
    rw [hm0]
    refine wp_step_grp0 (fun m => m = m3b)
      (fun _ _ => by sym => fsteps_nogrp; tactic => exact rfl) (fun _ mF hmF => ?_)
    subst mF
    refine wp_step_val ngVal (fun _ _ => ?_) (fun _ => ?_)
    · sym => fsteps_nogrp; ftactic =>
        refine wp_step_val ngVal (fun _ _ => ?_) (fun _ => by
          sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
        sym =>
          fsteps_nogrp
          · tactic =>
              have h0 : ps1.nGroups = 0#64 := by assumption
              exact ⟨rfl, (ite_eq_left h0).symm⟩
          · tactic =>
              have hne : ps1.nGroups ≠ 0#64 := by assumption
              exact ⟨rfl, (ite_eq_right hne).symm⟩
    · clear hmHdr
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          try exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
        ftactic =>
          have hne : nShardsBv ≠ 0#64 := by assumption
          have hnsLeV : nShardsBv.toNat ≤ ngVal.toNat := Nat.not_lt.mp (by assumption)
          have hEq : rlen = 24#64 + nShardsBv * 64#64 + (ps1.p + ps1.n) * 8#64 := by assumption
          have hnsLeEff : nShardsBv.toNat ≤ psEffNg ps1 := hngValN ▸ hnsLeV
          have hnsLeP : nShardsBv.toNat ≤ ps1.p.toNat := Nat.le_trans hnsLeEff (psEffNg_le_p hMeta)
          have hns1 : 1 ≤ nShardsBv.toNat :=
            Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
          have hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length :=
            betaOff_eq_of_rlen hnM hpM hnsLeP hrlen hrwsL hEq
          have h1 :=
            ds_reduce_loop_wp (X := X) (tBv := ngVal) hAddHi hSubLo hDualFit hPrimalFit hFinalize
            hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
            htolEq hnsEq hmdEq htolF htolNN (Or.inl hm0)
            (by rw [hm0, ite_eq_right (by decide)]; exact hngValN)
            hns1 (by rw [hm0, ite_eq_right (by decide)]; exact hnsLeEff)
            hbetaOff hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull
          rw [hm0] at h1; fsplit_wp h1
  · rw [hm1]
    refine wp_step_grp0 (fun m => m = m3b ∧ ps1.nGroups = 0#64)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
          · tactic => exact ⟨rfl, by assumption⟩)
      (fun _ mF ⟨hmF, hng0⟩ => ?_)
    subst mF
    refine wp_step_val ps1.p
      (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩) (fun _ => ?_)
    clear hmHdr
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        try exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
      ftactic =>
        have hne : nShardsBv ≠ 0#64 := by assumption
        have hnsLeP : nShardsBv.toNat ≤ ps1.p.toNat := Nat.not_lt.mp (by assumption)
        have hEq : rlen = 24#64 + nShardsBv * 64#64 + (ps1.p + ps1.n) * 8#64 := by assumption
        have hns1 : 1 ≤ nShardsBv.toNat :=
          Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
        have hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length :=
          betaOff_eq_of_rlen hnM hpM hnsLeP hrlen hrwsL hEq
        have h1 :=
          ds_reduce_loop_wp (X := X) (tBv := ps1.p) hAddHi hSubLo hDualFit hPrimalFit hFinalize
          hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
          htolEq hnsEq hmdEq htolF htolNN (Or.inr ⟨hm1, hng0⟩)
          (by rw [hm1, ite_eq_left rfl])
          hns1 (by rw [hm1, ite_eq_left rfl]; exact hnsLeP)
          hbetaOff hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull
        rw [hm1] at h1; fsplit_wp h1

private theorem ds_reduce_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hwwsL : 8 * wws.length = wb.length) (hwwsGe50 : 50 ≤ wws.length)
    (hrwsL : 8 * rws.length = rb.length) (hrwsB : bytes64 rws = rb)
    (h8rws : 8 * rws.length ≤ 2 ^ 64) (hrwsGe3 : 3 ≤ rws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes redPtr rb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3) :
    wp Γ Q X (dsReducePostMetaSub redPtr rlen workPtr wlen 400#64 (workPtr + 64#64) (workPtr +
      168#64)) m3 := by
  unfold dsReducePostMetaSub
  have hnM := hMeta.2.1
  have hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
      rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws]; exact hm'
    obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4' a2' tail' m' hh hs ha ht h1
    exact hRet0 wb' m' hl' hm''
  let RprobRest : Mem 64 → Prop :=
    array64 (workPtr + 88#64) [ps1.pX, ps1.pY, ps1.pLamPos, ps1.pLamNeg, ps1.pRho,
      ps1.pLo, ps1.pHi, ps1.pGroupPtr, ps1.pGroupKind, ps1.pGroupW] ⋆
    array64 ps1.pX pbuf.xWs ⋆ array64 ps1.pY pbuf.yWs ⋆
    array64 ps1.pLamPos pbuf.lpWs ⋆ array64 ps1.pLamNeg pbuf.lnWs ⋆
    array64 ps1.pRho pbuf.rhoWs ⋆ array64 ps1.pLo pbuf.loWs ⋆ array64 ps1.pHi pbuf.hiWs ⋆
    (if ps1.nGroups = 0#64 then emp
     else array (t := i32) ps1.pGroupPtr pbuf.gPtrWs ⋆
          array (t := i32) ps1.pGroupKind pbuf.gKindWs ⋆
          array64 ps1.pGroupW pbuf.gWws) ⋆
    BwenDsOutMem (workPtr + 168#64) outInit ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) tailW ⋆ Rtail
  let b64 := fun a (v : BitVec 64) => bytes a (Int.toBytes 8 v.toInt)
  obtain ⟨Rnp, hRnp, hmNp⟩ :
      ∃ Rnp : Mem 64 → Prop,
        Rnp = (RprobRest ⋆ array64 redPtr rws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64]) ∧
        (b64 (workPtr + 64#64) ps1.n ⋆ b64 (workPtr + 72#64) ps1.p ⋆
         b64 (workPtr + 80#64) ps1.nGroups ⋆ b64 (workPtr + 48#64) 0#64 ⋆
         b64 (workPtr + 56#64) 0#64 ⋆ Rnp) m3 := by
    refine ⟨_, rfl, ?_⟩
    rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws] at hm3Prob
    unfold ProbMem at hm3Prob
    rw [bwenProbMem_split3, array64_3_bytes, array64_8_slots67_bytes] at hm3Prob
    simp only [BitVec.add_assoc] at hm3Prob
    exact fperm% [RprobRest, b64] hm3Prob
  clear hm3Prob; dsimp only [b64] at hmNp
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_step_grp0
        (b64 (workPtr + 64#64) ps1.n ⋆ b64 (workPtr + 72#64) ps1.p ⋆
         b64 (workPtr + 80#64) ps1.nGroups ⋆ b64 (workPtr + 48#64) ps1.n ⋆
         b64 (workPtr + 56#64) 0#64 ⋆ Rnp)
        (fun _ _ => by sym => fsteps_nogrp; tactic => dsimp only [b64]; fperm!)
        fun _ m3a hm3a => ?_
      clear hmNp; dsimp only [b64] at hm3a
      sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (b64 (workPtr + 64#64) ps1.n ⋆ b64 (workPtr + 72#64) ps1.p ⋆
         b64 (workPtr + 80#64) ps1.nGroups ⋆ b64 (workPtr + 48#64) ps1.n ⋆
         b64 (workPtr + 56#64) ps1.p ⋆ Rnp)
        (fun _ _ => by sym => fsteps_nogrp; tactic => dsimp only [b64]; fperm!)
        fun _ m3b hm3b => ?_
      clear hm3a
      have h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b := fun () => by
        rw [hRnp] at hm3b; unfold ProbMem
        rw [bwenProbMem_split3, array64_3_bytes, array64_8_slots67_bytes]
        simp only [BitVec.add_assoc]; exact fperm% [RprobRest, b64] hm3b
      let tolBits := rws.getD 0 0#64
      let nShardsBv := rws.getD 1 0#64
      let modeFlag := rws.getD 2 0#64
      have hRedHdrSplit : array64 redPtr rws =
          (array64 redPtr [tolBits, nShardsBv, modeFlag] ⋆
            array64 (redPtr + 24#64) (rws.drop 3)) := by
        rw [array64_split_at redPtr rws 3 hrwsGe3, take3_eq_of_le rws hrwsGe3]
      obtain ⟨Rhdr, hRhdr, hmHdr⟩ :
          ∃ Rhdr : Mem 64 → Prop,
            Rhdr = (RprobRest ⋆ array64 (redPtr + 24#64) (rws.drop 3) ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p]) ∧
            (b64 (workPtr + 64#64) ps1.n ⋆ b64 (workPtr + 72#64) ps1.p ⋆
             b64 (workPtr + 80#64) ps1.nGroups ⋆ b64 redPtr tolBits ⋆
             b64 (redPtr + 8#64) nShardsBv ⋆ b64 (redPtr + 16#64) modeFlag ⋆ Rhdr) m3b := by
        refine ⟨_, rfl, ?_⟩
        have hf := h3bFull ()
        rw [hRedHdrSplit] at hf; unfold ProbMem at hf
        rw [bwenProbMem_split3, array64_3_bytes (workPtr + 64#64), array64_3_bytes redPtr] at hf
        simp only [BitVec.add_assoc] at hf; exact fperm% [RprobRest, b64] hf
      clear hm3b; dsimp only [b64] at hmHdr
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p]
              outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
        · ftactic =>
            have hle : (400#64 + 2#64 * ps1.n * 8#64).toNat ≤ wlen.toNat := by
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                Nat.add_mod_mod, Nat.mod_add_mod]
              exact Nat.not_lt.mp (by assumption)
            have hw2nFit : 2 * ps1.n.toNat ≤ tailW.length :=
              w2nFit_of_wlen_le hnM hwlen hwwsL htailL hle
            refine wp_step_grp0 (fun mF => mF = m3b) (fun Jbp hJbp => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF
              obtain ⟨Rbp, hRbp, hmBp⟩ :
                  ∃ Rbp : Mem 64 → Prop,
                    Rbp = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
                      array64 (workPtr + 40#64) [0#64, ps1.n, ps1.p] ⋆
                      BwenDsOutMem (workPtr + 168#64) outInit ⋆
                      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                    (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆ Rbp) m3b := by
                refine ⟨_, rfl, ?_⟩
                have h0 := h3bFull (); rw [array64_8_slot4_bytes] at h0; exact fperm% h0
              clear hmHdr
              have hLift : ∀ m' : Mem 64,
                  (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadProb.toInt) ⋆ Rbp) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                rw [hRbp] at hm'
                exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64,
                  ps1.n, ps1.p] outInit s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL
                  (by rw [array64_8_slot4_bytes]; exact fperm% hm')
              sym => fsteps; tactic => refine hLift _ ?_; dsimp only [bwenErrBadProb]; fperm!
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              ftactic =>
                  have htolF : f64IsFinite tolBits = true :=
                    (f64IsFinite_iff_expMask tolBits).mpr (by assumption)
                  have htolNN : 0 ≤ f64ValRat tolBits :=
                    (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                  have hmodeLe1 : modeFlag.toNat ≤ 1 := Nat.not_lt.mp (by assumption)
                  have hmode01 : modeFlag = 0#64 ∨ modeFlag = 1#64 := by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmodeLe1 with h0 | h1
                    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
                    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
                  fsplit_wp (ds_reduce_mode_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
                    hrlen hwwsGe50 hrwsL hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
                    rfl rfl rfl htolF htolNN hmode01 hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull
                    hmHdr)

public theorem bwen_dual_shard_reduce_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec) :
    ∀ xs m Q X, bwenDualShardReduceBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_reduce_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, redPtr, rlen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, rb, wb, R, hm, hplen, hrlen, hwlen, hpb60, hrb60, hwb60, hQ⟩
  refine func_wp_eq (dsReduceSplit_eq probPtr plen redPtr rlen workPtr wlen) ?_
  refine ds_reduce_entry_slice_wp hm hrlen hwlen hrb60 hwb60 hQ ?_
  intro rws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe3
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_reduce_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  unfold dsReducePostParseSub
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
      (bytes redPtr rb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2 := fperm% [outInit] hm2Out
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    let wws' := hdr ++ ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail'
    have hlen' : wws'.length = wws.length := by
      simp only [wws', List.length_append, hh, hs, ha, ht,
        show ps'.toWords.length = 13 from rfl, show out'.toWords.length = 21 from rfl]
      exact Nat.add_sub_of_le hwwsGe50
    refine ⟨bytes64 wws', by rw [bytes64_length_ds, hlen']; exact hwwsL, ?_, ?_⟩
    · have htk : wws'.take 8 = hdr := by
        simp only [wws', List.append_assoc,
          List.take_append_of_le_length (Nat.le_of_eq hh.symm),
          List.take_of_length_le (Nat.le_of_eq hh)]
      have h8le : 8 ≤ wws'.length := hlen'.symm ▸ Nat.le_trans (by decide : 8 ≤ 50) hwwsGe50
      rw [← List.take_append_drop 8 wws',
        show bytes64 (wws'.take 8 ++ wws'.drop 8) = bytes64 (wws'.take 8) ++ bytes64 (wws'.drop 8)
          from List.flatMap_append,
        List.take_append_of_le_length (by
          rw [bytes64_length_ds, List.length_take_of_le h8le]; exact Nat.le_refl 64),
        htk, List.take_of_length_le (by rw [bytes64_length_ds, hh]; exact Nat.le_refl 64)]
    · rw [← array64_eq_bytes workPtr wws' (by rw [hlen', hwwsL]; exact le_2pow64_of_lt60 hwb60)]
      have hj := work_ds_fixed_join workPtr hdr s4' a2' tail' ps' out' hh hs ha
      rw [← hj]; exact fperm% hm'
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        BwenProbMem (workPtr + 64#64) psF ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ R) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      obtain ⟨Rbad, hRbad, hmBad⟩ :
          ∃ Rbad : Mem 64 → Prop,
            Rbad = (bytes probPtr pb ⋆ bytes redPtr rb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits] ⋆
              array64 (workPtr + 40#64) [0#64, 0#64, 0#64] ⋆
              BwenProbMem (workPtr + 64#64) psF ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) ∧
            (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadBuf.toInt) ⋆ Rbad) mF := by
        refine ⟨_, rfl, ?_⟩
        rw [array64_8_slot4_bytes] at hmF; exact fperm% hmF
      clear hmF
      have hLift : ∀ m' : Mem 64,
          (bytes (workPtr + 32#64) (Int.toBytes 8 bwenErrBadProb.toInt) ⋆ Rbad) m' →
          Q (0#64, ()) m' := fun m' hm' => by
        rw [hRbad] at hm'
        obtain ⟨wb', hlen', _, hm''⟩ := hJoinFixed
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64]
          psF outInit s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL
          (by rw [array64_8_slot4_bytes]; exact fperm% hm')
        exact hRet0 wb' m' hlen' hm''
      sym => fsteps; tactic => refine hLift _ ?_; dsimp only [bwenErrBadProb]; fperm!)
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m2 _ X ⟨pb, ps0, _, hmParse, hplen, hpb60,
      fun okP ps1 m3 hm3 _ hokP => ?_⟩)
  cases okP
  · sym => fsteps_nogrp; tactic => exact ⟨ps1, fperm% hm3⟩
  obtain ⟨_, hProbOutNe, pws, pbuf, _, hpwsB, hLay, _, _⟩ := hokP rfl
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLay
  have hBufLens := ds_parsedProbLayout_buf_lens hLay
  let Rtail : Mem 64 → Prop := Rtail0 ⋆ R
  have hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      (bytes redPtr rb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        (bytes redPtr rb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) m3 := by
      rw [hpwsB, sep_emp]; exact fperm% hm3
    exact fperm% [Rtail] (sep_mono hToProb0 h1)
  have hFromProb : ∀ (F : Mem 64 → Prop) (m' : Mem 64),
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0 ⋆ F) m' →
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ F) m' := fun F m' hm' => by
    have h0 : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆ F) m' := fperm% hm'
    have h1 := sep_mono hFromProb0 h0
    rw [hpwsB, sep_emp] at h1; exact fperm% h1
  have hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 :=
      hFromProb (bytes redPtr rb ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' (fperm% [Rtail] hm')
    exact hJoinFixed hdr ps1 out' s4' a2' tail' m' hh hs ha ht (fperm% h1)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h hProbOutNe, fun _ =>
          ⟨ps1, pbuf, _, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
      cases okM
      · sym => fsteps_nogrp; tactic =>
          have h1 := hFromProb (bytes redPtr rb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
                0#64] ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆
                R) m3 (fperm% [Rtail] hm3Prob)
          exact ⟨ps1, fperm% h1⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          fsplit_wp (ds_reduce_post_meta_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
            hrlen hwlen hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe3 hs4L0 ha2L0 htailL
            hpwsB hLay (hokM rfl) hRet0 hBackAll hQ hm3Prob)

#assert_std3 bwen_dual_shard_reduce_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce
