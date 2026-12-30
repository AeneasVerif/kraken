/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntryReduce`: Partition Reducer Entrypoint WP Proof (`<= std3`)

Verifies `bwen_dual_shard_reduce_bytes` (`bwen_dual_shard.h`) completely within the default
heartbeat budget using disjoint `c0_subexpr_slice!` blocks and direct `HeadCore` stepping,
establishing `BwenDsReduceWitness` for composition with `Helpers.compose_workers_and_reduce`.
-/

set_option autoImplicit false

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
open scoped LeanQbe.T.FC

/-! ## 1. O(1) Separation-Logic & Memory Combinators -/

private theorem sep_swap12 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by fperm

private theorem sep_pull3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m := by fperm

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem loadVal_prob {p : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {A R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < 13)
    (h : (A ⋆ (ProbMem p ps pb ⋆ R)) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ps.toWords[i]'hi) := by
  have h0 := sep_swap12 h
  unfold ProbMem at h0
  simp only [sep_assoc] at h0
  exact loadVal_array64 hi h0

private theorem loadVal_array64_getD {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i)) = some (xs.getD i 0#64) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact loadVal_array64 hi h

private theorem wp_st_u64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {v ap : Arg Val i64} {val : BitVec 64}
    (i : Nat) (hv : v.val = val) (ha : ap.val = a + BitVec.ofNat 64 (8 * i))
    (hm : (array64 a xs ⋆ R) m) (hi : i < xs.length)
    (hk : ∀ m', (array64 a (xs.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v ap k) m :=
  head_wp_store hv ha (store_array64 val hi hm) hk

private theorem wp_st_f64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {v : Arg Val f64} {ap : Arg Val i64} {val : BitVec 64}
    (i : Nat) (hv : v.val = val) (ha : ap.val = a + BitVec.ofNat 64 (8 * i))
    (hm : (array64 a xs ⋆ R) m) (hi : i < xs.length)
    (hk : ∀ m', (array64 a (xs.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := f64) v ap k) m :=
  head_wp_store hv ha (store_f64_array64 val hi hm) hk

private theorem wp_ds_wr_u64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val)
    (hm : (array64 wPtr ws ⋆ R) m) (hi : i < ws.length)
    (hk : ∀ m', (array64 wPtr (ws.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var p.1, .var p1.1, ())⟩ fun p2 =>
      .store (t := i64) v (.var p2.1) (.jump Js.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i val) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      fsteps_straight
      have ha : wPtr + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64 =
          wPtr + BitVec.ofNat 64 (8 * i) := by
        rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      exact head_wp_store (v := v) (a := .var _) (val := val)
        (addr := wPtr + BitVec.ofNat 64 (8 * i)) hv ha (store_array64 val hi hm)
        fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

private theorem wp_ds_wr_f64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Val f64} {hbc : f64.size = i64.size}
    (hm : (array64 wPtr ws ⋆ R) m) (hi : i < ws.length)
    (hk : ∀ m', (array64 wPtr (ws.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.bitcast f64 i64 hbc, (.var v, ())⟩ fun p =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 ()) .nil) fun Js2 =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .store (t := i64) (.var p.1) (.var p3.1) (.jump Js2.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i v) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      fsteps_straight
      exact wp_ds_wr_u64 i rfl hm hi fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

private theorem wp_ds_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val)
    (hm : (array64 wPtr ws ⋆ R) m) (h4 : 4 < ws.length)
    (hQ : ∀ m', (array64 wPtr (ws.set 4 val) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var p.1, .var p1.1, ())⟩ fun p2 =>
      .store (t := i64) v (.var p2.1) (.jump Js.1 ())) m :=
  wp_ds_wr_u64 4 hv hm h4 fun m' hm' => head_wp_ret rfl (hQ m' hm')

private theorem wp_ds_out_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr outPtr : BitVec 64} {ws : List (BitVec 64)} {out : BwenDsOutStruct}
    {R : Mem 64 → Prop}
    (hm : (array64 wPtr ws ⋆ (BwenDsOutMem outPtr out ⋆ R)) m) (h4 : 4 < ws.length)
    (hQ : ∀ m', (array64 wPtr (ws.set 4 out.errCode) ⋆ (BwenDsOutMem outPtr out ⋆ R)) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var outPtr, .imm 160, ())⟩ fun p =>
      .load i64 (.var p.1) fun ld =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .store (t := i64) (.var ld) (.var p3.1) (.jump Js.1 ())) m := by
  fsteps_straight
  have hld : loadVal m i64 (outPtr + 160#64) = some out.errCode :=
    loadVal_array64 (xs := out.toWords) (i := 20) (by decide : 20 < 21) (sep_swap12 hm)
  exact head_wp_load rfl hld (wp_ds_err_ret0 rfl hm h4 hQ)

/-! ## 2. Pure Arithmetic & List Helpers -/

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

private theorem ofNat_mul8_shardOff_j (x : BitVec 64) (j : Nat) :
    BitVec.ofNat 64 (8 * (3 + 8 * x.toNat + j)) =
      24#64 + x * 64#64 + BitVec.ofNat 64 (8 * j) := by
  rw [Nat.mul_add, BitVec.ofNat_add, ofNat_mul8_shardOff]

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

private theorem bv_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

private theorem bv_ult_false {a b : BitVec 64} (h : a.ult b = false) : ¬ a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

private theorem bv_beq_true {a b : BitVec 64} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem bv_beq_false {a b : BitVec 64} (h : (a == b) = false) : a ≠ b :=
  fun heq => by rw [heq, beq_self_eq_true] at h; cases h

private theorem bv_bne_true {a b : BitVec 64} (h : (a != b) = true) : a ≠ b :=
  bne_iff_ne.mp h

private theorem bv_bne_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Decidable.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at h; cases h

private theorem f64IsFinite_of_bne_expMask {x : BitVec 64}
    (h : ((x &&& 9218868437227405312#64) != 9218868437227405312#64) = true) :
    f64IsFinite x = true :=
  (f64IsFinite_iff_expMask x).mpr (bv_bne_true h)

private theorem wp_ds_jnz_fin {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x : Val f64} {hbc : f64.size = i64.size} {eT eF : Expr Val Cont [i64]}
    (hT : f64IsFinite x = true → wp Γ Q X eT m)
    (hF : wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.bitcast f64 i64 hbc, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.and i64, (.var p1.1, .imm 9218868437227405312, ())⟩ fun p2 =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var p2.1, .imm 9218868437227405312, ())⟩ fun p3 =>
      .jnz (.var p3.1) eT eF) m := by
  fsteps_straight
  exact head_wp_jnz rfl (fun hb => hT (f64IsFinite_of_bne_expMask hb)) (fun _ => hF)

private theorem wp_ds_rd_sh {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {redPtr shOff : BitVec 64} {offImm : BitVec 64} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hld : loadVal m i64 (redPtr + (shOff + offImm)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var shOff, .imm offImm, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var redPtr, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .load i64 (.var p4.1) k) m := by
  fsteps_straight
  have ha : redPtr + (shOff + offImm) + 0#64 * 8#64 = redPtr + (shOff + offImm) := by
    rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  exact head_wp_load ha hld hk

private theorem wp_ds_rd_sh_f64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {redPtr shOff : BitVec 64} {offImm : BitVec 64} {v : BitVec 64} {hbc : i64.size = f64.size}
    {k : Tup Val [f64] → Expr Val Cont [i64]}
    (hld : loadVal m i64 (redPtr + (shOff + offImm)) = some v)
    (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var shOff, .imm offImm, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var redPtr, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .load i64 (.var p4.1) fun ld =>
      .let_ ⟨.bitcast i64 f64 hbc, (.var ld, ())⟩ k) m :=
  wp_ds_rd_sh hld (head_wp_bitcast_i64_f64 rfl hk)

/-! ## 3. Disjoint Sub-AST Slices (`_eq` suppressed; single `rfl` composition) -/

private theorem dsRedS0_eq : True := trivial
private c0_subexpr_slice! dsRedS0 from bwen_dual_shard_reduce_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private theorem dsRedS1_eq : True := trivial
private c0_subexpr_slice! dsRedS1 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_jnz 5, jnzF]]

private theorem dsRedS2_eq : True := trivial
private c0_subexpr_slice! dsRedS2 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF]
  cut [k at [to_group 1]]

private theorem dsRedS3_eq : True := trivial
private c0_subexpr_slice! dsRedS3 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1]
  cut [k at [entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT]]

private theorem dsRedS4_eq : True := trivial
private c0_subexpr_slice! dsRedS4 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT]
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
             to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF]]

private theorem dsRedS5_eq : True := trivial
private c0_subexpr_slice! dsRedS5 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF]
  cut [k at [to_group 1, body 0, to_group 1, body 0,
             to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private theorem dsRedS6_eq : True := trivial
private c0_subexpr_slice! dsRedS6 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]
  cut [k at [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private theorem dsRedS7_eq : True := trivial
private c0_subexpr_slice! dsRedS7 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]
  cut [k at [after_call "bwen_ds_finalize_gap"]]

private theorem dsRedS8_eq : True := trivial
private c0_subexpr! dsRedS8 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF,
   after_call "bwen_ds_finalize_gap"]

private theorem dsRedSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_reduce_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsRedS0 p4 p5
        (dsRedS1 p0 p2 p3 p5 fun fixedSz =>
          dsRedS2 p4 fun probOut outOut =>
            dsRedS3 p0 p1 p4 probOut
              (dsRedS4 p2 p4 p5 fixedSz probOut fun n p work2n tol nShards modeFlag =>
                dsRedS5 p3 probOut n p nShards modeFlag fun tBv shardBytes =>
                  dsRedS6 p2 p4 nShards modeFlag tBv fun omegaHi regHi totScr =>
                    dsRedS7 p2 p4 probOut outOut p work2n tol shardBytes omegaHi regHi fun okF =>
                      dsRedS8 p4 outOut totScr okF)) := rfl

/-! ## 4. Per-Slice Direct `HeadCore` WP Lemmas -/

private theorem ds_red_s0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr workPtr wlen : BitVec 64} {pb rb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64} {k : Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb ⋆ R) mem)
    (hwlen : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (m1 : Mem 64),
      8 * wws.length = wb.length → 8 ≤ wws.length → 8 * wws.length ≤ 2 ^ 64 →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆
         array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (dsRedS0 workPtr wlen k) mem := by
  unfold dsRedS0
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl (hRet0 wb mem rfl hm)) (fun _ => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl (hRet0 wb mem rfl hm)) (fun hw64 => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl (hRet0 wb mem rfl hm)) (fun hwal => ?_)
  have hwMod8 : wb.length % 8 = 0 := by
    rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen (bv_bne_false hwal)
  obtain ⟨wws, hwwsL, hwwsB⟩ :=
    GrindCheckers.Common.exists_words64 (wb.length / 8) wb (eq_mul8_div8 hwMod8)
  have hwwsEq : 8 * wws.length = wb.length := hwwsL ▸ (eq_mul8_div8 hwMod8).symm
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := hwwsEq ▸ le_2pow64_of_lt60 hwb60
  have hwwsGe8 : 8 ≤ wws.length := le_of_mul8_ge hwwsEq (hwlen ▸ bv_ult_false hw64)
  have hm0 : (array64 workPtr [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] ⋆
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
      take8_eq_of_le wws hwwsGe8, show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl] at hm
    fperm
  refine wp_ds_wr_u64 0 (val := 0#64) rfl hm0 (by decide : 0 < 8) fun m1 hm1 => ?_
  fsteps_straight
  refine wp_ds_wr_f64 1 (v := ivNInfBits) hm1 (by decide : 1 < 8) fun m2 hm2 => ?_
  fsteps_straight
  refine wp_ds_wr_f64 2 (v := ivPInfBits) hm2 (by decide : 2 < 8) fun m3 hm3 => ?_
  fsteps_straight
  refine wp_ds_wr_f64 3 (v := ivPInfBits) hm3 (by decide : 3 < 8) fun m4 hm4 => ?_
  refine wp_ds_wr_u64 4 (val := bwenErrBadBuf) rfl hm4 (by decide : 4 < 8) fun m5 hm5 => ?_
  refine wp_ds_wr_u64 5 (val := 0#64) rfl hm5 (by decide : 5 < 8) fun m6 hm6 => ?_
  refine wp_ds_wr_u64 6 (val := 0#64) rfl hm6 (by decide : 6 < 8) fun m7 hm7 => ?_
  refine wp_ds_wr_u64 7 (val := 0#64) rfl hm7 (by decide : 7 < 8) fun m8 hm8 => ?_
  exact hK wws m8 hwwsEq hwwsGe8 h8wws hm8

private theorem ds_red_s1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hrb60 : rb.length < 2 ^ 60)
    (hwwsL : 8 * wws.length = wb.length) (hwwsGe8 : 8 ≤ wws.length)
    (h8wws : 8 * wws.length ≤ 2 ^ 64)
    (hm1 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
        0#64] ⋆
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
       array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m1)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (rws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
      (s4_0 a2_0 tailW : List (BitVec 64)),
      50 ≤ wws.length → 8 * rws.length = rb.length → bytes64 rws = rb →
      8 * rws.length ≤ 2 ^ 64 → 3 ≤ rws.length →
      s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
      (BwenDsOutMem (workPtr + 168#64) out0 ⋆
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
         bytes probPtr pb ⋆ bytes redPtr rb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) m1 →
      wp Γ Q X (k 400#64) m1) :
    wp Γ Q X (dsRedS1 probPtr redPtr rlen wlen k) m1 := by
  unfold dsRedS1
  have hFail : Q (0#64, ()) m1 := by
    let wws' :=
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
    have hL' : wws'.length = wws.length := len_cons8_drop8 _ _ _ _ _ _ _ _ hwwsGe8
    refine hRet0 (bytes64 wws') m1 (by rw [bytes64_length_ds, hL']; exact hwwsL) ?_
    rw [← array64_eq_bytes workPtr wws' (hL'.symm ▸ h8wws), array64_append workPtr _ (wws.drop 8),
      show BitVec.ofNat 64 (8 * [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        0#64, 0#64].length) = 64#64 from rfl]
    fperm
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail) (fun _ => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail) (fun _ => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail) (fun hbMin => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail) (fun hbal => ?_)
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail) (fun hw400 => ?_)
  have h400 : (64 + (104 + 7 &&& ~~~7) + (168 + 7 &&& ~~~7) + 64 : BitVec 64) = 400#64 := by
    decide
  dsimp only [Arg.val] at hw400 ⊢
  rw [h400] at hw400 ⊢
  have hbMod8 : rb.length % 8 = 0 := by
    rw [← hrlen]; exact mod8_of_or_and7_ds redPtr rlen (bv_bne_false hbal)
  obtain ⟨rws, hrwsL, hrwsB⟩ :=
    GrindCheckers.Common.exists_words64 (rb.length / 8) rb (eq_mul8_div8 hbMod8)
  have hrwsEq : 8 * rws.length = rb.length := hrwsL ▸ (eq_mul8_div8 hbMod8).symm
  have h8rws : 8 * rws.length ≤ 2 ^ 64 := hrwsEq ▸ le_2pow64_of_lt60 hrb60
  have hrwsGe3 : 3 ≤ rws.length := le_of_mul8_ge hrwsEq (hrlen ▸ bv_ult_false hbMin)
  have hwwsGe50 : 50 ≤ wws.length := le_of_mul8_ge hwwsL (hwlen ▸ bv_ult_false hw400)
  let wws1 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
  have hwws1L : wws1.length = wws.length := len_cons8_drop8 _ _ _ _ _ _ _ _ hwwsGe8
  have hmArr : (array64 workPtr wws1 ⋆ (bytes probPtr pb ⋆ bytes redPtr rb ⋆ R)) m1 := by
    rw [array64_append workPtr _ (wws.drop 8),
      show BitVec.ofNat 64 (8 * [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        0#64, 0#64].length) = 64#64 from rfl]
    fperm
  rw [work_ds_fixed_split workPtr wws1 (hwws1L.symm ▸ hwwsGe50)] at hmArr
  have htk8 : wws1.take 8 =
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] := rfl
  rw [htk8] at hmArr
  exact hK rws (bwenProbOfListDs ((wws1.drop 8).take 13))
    (bwenDsOutOfList ((wws1.drop 21).take 21))
    ((wws1.drop 42).take 4) ((wws1.drop 46).take 4) (wws1.drop 50)
    hwwsGe50 hrwsEq hrwsB h8rws hrwsGe3
    (List.length_take_of_le (by
      rw [List.length_drop, hwws1L]
      exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 42 + 4 ≤ 50) hwwsGe50)))
    (List.length_take_of_le (by
      rw [List.length_drop, hwws1L]
      exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 46 + 4 ≤ 50) hwwsGe50)))
    (by rw [List.length_drop, hwws1L]) (by fperm)

private theorem ds_red_s2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m1 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m1)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
        certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsRedS2 workPtr k) m1 := by
  unfold dsRedS2
  unfold BwenDsOutMem at hm hK
  fsteps_straight
  have h168 : (64 + (104 + 7 &&& ~~~7) : BitVec 64) = 168#64 := by decide
  have h336 : (64 + (104 + 7 &&& ~~~7) + (168 + 7 &&& ~~~7) : BitVec 64) = 336#64 := by decide
  rw [h336, h168]
  refine wp_st_u64 11 (val := workPtr + 336#64) rfl rfl hm (by decide : 11 < 21) fun m2 hm2 => ?_
  fsteps_straight
  have h368 : (workPtr + 336#64 + 32 : BitVec 64) = workPtr + 368#64 := by
    rw [BitVec.add_assoc]; rfl
  refine wp_st_u64 12 (val := workPtr + 368#64) h368 rfl hm2 (by decide : 12 < 21) fun m3 hm3 => ?_
  fsteps_straight
  refine wp_st_u64 13 (val := 0#64) rfl rfl hm3 (by decide : 13 < 21) fun m4 hm4 => ?_
  fsteps_straight
  refine wp_st_u64 14 (val := 0#64) rfl rfl hm4 (by decide : 14 < 21) fun m5 hm5 => ?_
  fsteps_straight
  refine wp_st_u64 15 (val := 0#64) rfl rfl hm5 (by decide : 15 < 21) fun m6 hm6 => ?_
  fsteps_straight
  refine wp_st_u64 16 (val := 0#64) rfl rfl hm6 (by decide : 16 < 21) fun m7 hm7 => ?_
  fsteps_straight
  refine wp_st_u64 17 (val := 0#64) rfl rfl hm7 (by decide : 17 < 21) fun m8 hm8 => ?_
  fsteps_straight
  refine wp_st_f64 0 (val := ivNInfBits) rfl (BitVec.add_zero _).symm hm8
    (by decide : 0 < 21) fun m9 hm9 => ?_
  fsteps_straight
  refine wp_st_f64 1 (val := ivPInfBits) rfl rfl hm9 (by decide : 1 < 21) fun m10 hm10 => ?_
  fsteps_straight
  refine wp_st_f64 2 (val := ivPInfBits) rfl rfl hm10 (by decide : 2 < 21) fun m11 hm11 => ?_
  fsteps_straight
  refine wp_st_f64 3 (val := ivPInfBits) rfl rfl hm11 (by decide : 3 < 21) fun m12 hm12 => ?_
  fsteps_straight
  refine wp_st_u64 18 (val := 0#64) rfl rfl hm12 (by decide : 18 < 21) fun m13 hm13 => ?_
  fsteps_straight
  refine wp_st_u64 19 (val := 0#64) rfl rfl hm13 (by decide : 19 < 21) fun m14 hm14 => ?_
  fsteps_straight
  refine wp_st_u64 20 (val := bwenErrOk) rfl rfl hm14 (by decide : 20 < 21) fun m15 hm15 => ?_
  exact hK m15 hm15

private theorem ds_red_s3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen redPtr workPtr : BitVec 64}
    {pb rb wb : List UInt8} {rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps0 : BwenProbStruct} {outInit : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m2 : Mem 64} {k : Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hplen : plen.toNat = pb.length) (hpb60 : pb.length < 2 ^ 60)
    (hwwsL : 8 * wws.length = wb.length) (hwwsGe50 : 50 ≤ wws.length)
    (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hwb60 : wb.length < 2 ^ 60)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hm2 : (BwenDsOutMem (workPtr + 168#64) outInit ⋆
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       bytes probPtr pb ⋆ bytes redPtr rb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (pws : List (BitVec 64)) (ps1 : BwenProbStruct) (pbuf : ProbBufs)
      (Rtail : Mem 64 → Prop) (m3 : Mem 64),
      bytes64 pws = pb → ParsedProbLayout probPtr pws ps1 pbuf → ValidatedMeta ps1 pbuf →
      (∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
          (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
          hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
          (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
            (BwenDsOutMem (workPtr + 168#64) out' ⋆
             (array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
              array64 (workPtr + 400#64) tail' ⋆ Rtail))))) m' →
          ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
            (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m') →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
          (BwenDsOutMem (workPtr + 168#64) outInit ⋆
           (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) tailW ⋆ Rtail))))) m3 →
      wp Γ Q X k m3) :
    wp Γ Q X (dsRedS3 probPtr plen workPtr (workPtr + 64#64) k) m2 := by
  unfold dsRedS3
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (array64 workPtr hdr ⋆
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆
         BwenProbMem (workPtr + 64#64) ps' ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
         array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
         array64 (workPtr + 400#64) tail' ⋆ R)) m' →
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
      rw [← hj]; fperm
  refine wp_join_group
    (fun _ mF => ∃ psF : BwenProbStruct,
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ BwenProbMem (workPtr + 64#64) psF ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) mF)
    (fun _ _ mF ⟨psF, hmF⟩ =>
      wp_ds_err_ret0 (val := bwenErrBadProb) rfl hmF (by decide : 4 < 8) fun m' hm' => by
        obtain ⟨wb', hlen', _, hm''⟩ := hJoinFixed
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64]
          psF outInit s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL hm'
        exact hRet0 wb' m' hlen' hm'')
    (fun Jbad hJbad => ?_)
  let RtailP : Mem 64 → Prop :=
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
    bytes redPtr rb ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) tailW ⋆ R
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆ RtailP) m2 := by
    fperm [RtailP]
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m2 _ X
      ⟨pb, ps0, RtailP, hmParse, hplen, hpb60, fun okP ps1 m3 hm3 _ hokP => ?_⟩)
  have hToFail : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆ RtailP) m' →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) m' :=
    fun _ _ hm' => by fperm [RtailP]
  refine head_wp_jnz rfl (fun hokT => ?_)
    (fun _ => head_wp_jump rfl rfl (hJbad () m3 ⟨ps1, hToFail ps1 m3 hm3⟩))
  obtain ⟨_, hProbOutNe, pws, pbuf, _, hpwsB, hLay, _, _⟩ := hokP hokT
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLay
  have hBufLens := ds_parsedProbLayout_buf_lens hLay
  let Rtail : Mem 64 → Prop := Rtail0 ⋆ R
  have hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (Rtail0 ⋆ RtailP)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        RtailP) m3 := by
      rw [hpwsB, sep_emp]; exact hm3
    have h2 := sep_mono hToProb0 h1; fperm
  refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
    (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h hProbOutNe, fun _ =>
      ⟨ps1, pbuf, Rtail0 ⋆ RtailP, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
  refine head_wp_jnz rfl (fun hokMT => ?_) (fun _ => by
    have h0 : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆ RtailP) m3 := by fperm
    have h1 := sep_mono hFromProb0 h0
    rw [hpwsB, sep_emp] at h1
    exact head_wp_jump rfl rfl (hJbad () m3 ⟨ps1, hToFail ps1 m3 h1⟩))
  have hm3Canon : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        0#64, 0#64] ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
        (BwenDsOutMem (workPtr + 168#64) outInit ⋆
         (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail))))) m3 := by
    rw [array64_eq_bytes redPtr rws h8rws, hrwsB]; fperm [RtailP, Rtail]
  have hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
        (BwenDsOutMem (workPtr + 168#64) out' ⋆
         (array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail))))) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    rw [array64_eq_bytes redPtr rws h8rws, hrwsB] at hm'
    have h0 : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆
        (array64 workPtr hdr ⋆ bytes redPtr rb ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
         array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
         array64 (workPtr + 400#64) tail' ⋆ R)) m' := by fperm [Rtail]
    have h1 := sep_mono hFromProb0 h0
    rw [hpwsB, sep_emp] at h1
    exact hJoinFixed hdr ps1 out' s4' a2' tail' m' hh hs ha ht (by fperm)
  exact hK pws ps1 pbuf Rtail m3 hpwsB hLay (hokM hokMT) hBackAll hm3Canon

private theorem ds_red_s4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {redPtr workPtr wlen : BitVec 64}
    {wb : List UInt8} {rws wws : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {Rrest : Mem 64 → Prop} {m3 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hwlen : wlen.toNat = wb.length) (hwwsL : 8 * wws.length = wb.length)
    (hrwsGe3 : 3 ≤ rws.length) (hnM : ps1.n.toNat ≤ bwenMaxDim)
    (hRet0 : ∀ (hdr : List (BitVec 64)) (m' : Mem 64), hdr.length = 8 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (array64 redPtr rws ⋆ Rrest))) m' → Q (0#64, ()) m')
    (hm3 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
        0#64] ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆ Rrest))) m3)
    (hK : ∀ m3b : Mem 64,
      2 * ps1.n.toNat ≤ wws.length - 50 →
      f64IsFinite (rws.getD 0 0#64) = true → 0 ≤ f64ValRat (rws.getD 0 0#64) →
      (rws.getD 2 0#64 = 0#64 ∨ rws.getD 2 0#64 = 1#64) →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆ Rrest))) m3b →
      wp Γ Q X (k ps1.n ps1.p (workPtr + 400#64) (rws.getD 0 0#64)
        (rws.getD 1 0#64) (rws.getD 2 0#64)) m3b) :
    wp Γ Q X (dsRedS4 redPtr workPtr wlen 400#64 (workPtr + 64#64) k) m3 := by
  unfold dsRedS4
  have hLdN : loadVal m3 i64 (workPtr + 64#64) = some ps1.n := by
    have h := loadVal_prob 0 (show 0 < 13 by decide) hm3
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  refine head_wp_load rfl hLdN ?_
  fsteps_straight
  have hLdP : loadVal m3 i64 (workPtr + 64#64 + 8#64) = some ps1.p :=
    loadVal_prob 1 (show 1 < 13 by decide) hm3
  refine head_wp_load rfl hLdP ?_
  refine wp_ds_wr_u64 6 (val := ps1.n) rfl hm3 (by decide : 6 < 8) fun m3a hm3a => ?_
  refine wp_ds_wr_u64 7 (val := ps1.p) rfl hm3a (by decide : 7 < 8) fun m3b hm3b => ?_
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl (hRet0 _ m3b rfl hm3b)) (fun hw2n => ?_)
  have hw2nFit : 2 * ps1.n.toNat ≤ wws.length - 50 :=
    w2nFit_of_wlen_le hnM hwlen hwwsL rfl (Nat.not_lt.mp (bv_ult_false hw2n))
  fsteps_straight
  have hRed := sep_pull3 hm3b
  have hLd0 : loadVal m3b i64 (redPtr + 0#64 + 0#64 * 8#64) = some (rws.getD 0 0#64) := by
    rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    exact loadVal_array64_getD (i := 0) (Nat.lt_of_lt_of_le (by decide) hrwsGe3) hRed
  refine head_wp_load rfl hLd0 ?_
  fsteps_straight
  have hLd1 : loadVal m3b i64 (redPtr + 8#64 + 0#64 * 8#64) = some (rws.getD 1 0#64) := by
    rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    exact loadVal_array64_getD (i := 1) (Nat.lt_of_lt_of_le (by decide) hrwsGe3) hRed
  refine head_wp_load rfl hLd1 ?_
  fsteps_straight
  have hLd2 : loadVal m3b i64 (redPtr + 16#64 + 0#64 * 8#64) = some (rws.getD 2 0#64) := by
    rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    exact loadVal_array64_getD (i := 2) (Nat.lt_of_lt_of_le (by decide) hrwsGe3) hRed
  refine head_wp_load rfl hLd2 ?_
  refine wp_join_group (fun _ mF => m3b = mF)
    (fun _ _ mF hmF => hmF ▸ wp_ds_err_ret0 (val := bwenErrBadProb) rfl hm3b (by decide : 4 < 8)
      fun m' hm' => hRet0 _ m' rfl hm')
    (fun Jbp hJbp => ?_)
  refine wp_ds_jnz_fin (fun htolF => ?_) (head_wp_jump rfl rfl (hJbp () m3b rfl))
  fsteps_straight
  refine head_wp_jnz rfl (fun htnn => ?_) (fun _ => head_wp_jump rfl rfl (hJbp () m3b rfl))
  have htolNN : 0 ≤ f64ValRat (rws.getD 0 0#64) := (fcmpLeaf_ge_zero_iff htolF).mp htnn
  fsteps_straight
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJbp () m3b rfl)) (fun hmd => ?_)
  have hmode01 : rws.getD 2 0#64 = 0#64 ∨ rws.getD 2 0#64 = 1#64 := by
    have hle1 : (rws.getD 2 0#64).toNat ≤ 1 := Nat.not_lt.mp (bv_ult_false hmd)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  exact hK m3b hw2nFit htolF htolNN hmode01 hm3b

private theorem ds_red_s5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rlen workPtr nShardsBv modeFlag : BitVec 64}
    {rb : List UInt8} {rws : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {A Rrest : Mem 64 → Prop} {m3b : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hrlen : rlen.toNat = rb.length) (hrwsL : 8 * rws.length = rb.length)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hmode01 : modeFlag = 0#64 ∨ modeFlag = 1#64)
    (hm3b : (A ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rrest)) m3b)
    (hRet0 : Q (0#64, ()) m3b)
    (hK : ∀ tBv : BitVec 64,
      (modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64)) →
      tBv.toNat = (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) →
      1 ≤ nShardsBv.toNat →
      nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) →
      3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length →
      wp Γ Q X (k tBv (nShardsBv * 64#64)) m3b) :
    wp Γ Q X (dsRedS5 rlen (workPtr + 64#64) ps1.n ps1.p nShardsBv modeFlag k) m3b := by
  unfold dsRedS5
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1
  have hLdNg : loadVal m3b i64 (workPtr + 64#64 + 16#64) = some ps1.nGroups :=
    loadVal_prob 2 (show 2 < 13 by decide) hm3b
  refine wp_join_group
    (fun _ mF => m3b = mF ∧ (modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64)))
    (fun _ _ mF ⟨hmF, hmodeCases⟩ => ?_)
    (fun J1 hJ1 => ?_)
  · rcases hmF with rfl
    let tVal : BitVec 64 :=
      if modeFlag = 1#64 then ps1.p else if ps1.nGroups = 0#64 then 1#64 else ps1.nGroups
    have htVal : tVal.toNat = (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) := by
      dsimp only [tVal]
      rcases hmode01 with h0 | h1
      · rw [h0, ite_eq_right (by decide : 0#64 ≠ 1#64), ite_eq_right (by decide : 0#64 ≠ 1#64)]
        unfold psEffNg
        by_cases hng : ps1.nGroups = 0#64
        · rw [hng]; rfl
        · have hne : (ps1.nGroups.toNat == 0) = false :=
            beq_false_of_ne (fun h => hng (BitVec.eq_of_toNat_eq h))
          rw [ite_eq_right hng, hne]; rfl
      · rw [h1, ite_eq_left rfl, ite_eq_left rfl]
    refine wp_join_group (fun v mF => m3b = mF ∧ v.1 = tVal)
      (fun _ ⟨tBv, ⟨⟩⟩ mF ⟨hmF, htEq⟩ => ?_)
      (fun J2 hJ2 => ?_)
    · rcases hmF with rfl; subst htEq
      fsteps_straight
      refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hRet0) (fun hnsNe => ?_)
      fsteps_straight
      refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hRet0) (fun hnsLeB => ?_)
      fsteps_straight
      refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hRet0) (fun hrEq => ?_)
      have hns1 : 1 ≤ nShardsBv.toNat :=
        Nat.pos_of_ne_zero fun h => bv_beq_false hnsNe (BitVec.eq_of_toNat_eq h)
      have hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) :=
        htVal ▸ Nat.not_lt.mp (bv_ult_false hnsLeB)
      have hnsLeP : nShardsBv.toNat ≤ ps1.p.toNat :=
        Nat.le_trans hnsLe (targetN_le_p hMeta modeFlag)
      have hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length :=
        betaOff_eq_of_rlen hnM hpM hnsLeP hrlen hrwsL (bv_bne_false hrEq)
      exact hK tVal hmodeCases htVal hns1 hnsLe hbetaOff
    · fsteps_straight
      refine head_wp_jnz rfl
        (fun hm1 => head_wp_jump rfl rfl
          (hJ2 (ps1.p, ()) m3b
            ⟨rfl, by
              have hm1' : modeFlag = 1#64 := bv_beq_true hm1
              dsimp only [tVal]; rw [ite_eq_left hm1']⟩))
        (fun hmNe1 => ?_)
      have hmNe1' : modeFlag ≠ 1#64 := bv_beq_false hmNe1
      refine wp_join_group (fun v mF => m3b = mF ∧ v.1 = tVal)
        (fun _ ⟨v, ⟨⟩⟩ mF ⟨hmF, hv⟩ => by
          rcases hmF with rfl; exact head_wp_jump rfl rfl (hJ2 (v, ()) m3b ⟨rfl, hv⟩))
        (fun J3 hJ3 => ?_)
      fsteps_straight
      refine head_wp_load rfl hLdNg ?_
      fsteps_straight
      refine head_wp_jnz rfl
        (fun hng0 => head_wp_jump rfl rfl (hJ3 (1#64, ()) m3b
          ⟨rfl, by
            have hng0' : ps1.nGroups = 0#64 := bv_beq_true hng0
            dsimp only [tVal]; rw [ite_eq_right hmNe1', ite_eq_left hng0']⟩))
        (fun hngNe => by
          have hngNe' : ps1.nGroups ≠ 0#64 := bv_beq_false hngNe
          fsteps_straight
          refine head_wp_load rfl hLdNg ?_
          exact head_wp_jump rfl rfl (hJ3 (ps1.nGroups, ()) m3b
            ⟨rfl, by dsimp only [tVal]; rw [ite_eq_right hmNe1', ite_eq_right hngNe']⟩))
  · fsteps_straight
    refine head_wp_jnz rfl (fun hm1 => ?_) (fun hmNe1 => ?_)
    · fsteps_straight
      refine head_wp_load rfl hLdNg ?_
      fsteps_straight
      refine head_wp_jnz rfl (fun _ => head_wp_ret rfl hRet0) (fun hng0 =>
        head_wp_jump rfl rfl (hJ1 () m3b ⟨rfl, Or.inr ⟨bv_beq_true hm1, bv_bne_false hng0⟩⟩))
    · have hm0 : modeFlag = 0#64 :=
        hmode01.resolve_right (bv_beq_false hmNe1)
      exact head_wp_jump rfl rfl (hJ1 () m3b ⟨rfl, Or.inl hm0⟩)

private theorem ds_red_s6_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {redPtr workPtr nShardsBv modeFlag tBv : BitVec 64}
    {rws : List (BitVec 64)} {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {Rrest : Mem 64 → Prop} {m3b : Mem 64}
    {k : Val f64 → Val f64 → Val i64 → Expr Val Cont [i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htBv : tBv.toNat = (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hns1 : 1 ≤ nShardsBv.toNat)
    (hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hRet0 : ∀ (hdr : List (BitVec 64)) (m' : Mem 64), hdr.length = 8 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (array64 redPtr rws ⋆ Rrest))) m' → Q (0#64, ()) m')
    (hm3b : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆ Rrest))) m3b)
    (hK : ∀ (omegaHi regHi totScr : BitVec 64)
      (sp : ShardPartition (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) nShardsBv.toNat),
      f64IsFinite omegaHi = true → f64IsFinite regHi = true →
      (∀ k : Fin nShardsBv.toNat,
        ∃ sh : ShardHdr,
          decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
          sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
          sh.sStart.toNat = sp.start k ∧ sh.sEnd.toNat = sp.stop k ∧
          f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true) →
      finSum (fun k : Fin nShardsBv.toNat =>
        f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64)) ≤ f64ValRat omegaHi →
      finSum (fun k : Fin nShardsBv.toNat =>
        f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64)) ≤ f64ValRat regHi →
      wp Γ Q X (k omegaHi regHi totScr) m3b) :
    wp Γ Q X (dsRedS6 redPtr workPtr nShardsBv modeFlag tBv k) m3b := by
  unfold dsRedS6
  have hpM := hMeta.2.2.2.1
  let nShards := nShardsBv.toNat
  let targetN := if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1
  have hnsLeP : nShards ≤ ps1.p.toNat := Nat.le_trans hnsLe (targetN_le_p hMeta modeFlag)
  have hRed := sep_pull3 hm3b
  have hWrErr : ∀ ec : BitVec 64,
      wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
        .let_ ⟨.add i64, (.var workPtr, .imm 32, ())⟩ fun p =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p1 =>
        .let_ ⟨.add i64, (.var p.1, .var p1.1, ())⟩ fun p2 =>
        .store (t := i64) (.imm ec) (.var p2.1) (.jump Js.1 ())) m3b :=
    fun ec => wp_ds_err_ret0 (val := ec) rfl hm3b (by decide : 4 < 8) fun m' hm' =>
      hRet0 _ m' rfl hm'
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
    (fun Jt hJt => head_wp_jump rfl rfl (hJt (0#64, 0#64, 0#64, 0#64, 0#64, ()) (by
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hz0 : f64ValRat (0#64 : BitVec 64) = 0 := f64ValRat_zero
      refine ⟨by rw [h0]; exact Nat.zero_le _, by rw [h0]; exact Nat.zero_le _,
        fun _ => rfl, f64IsFinite_zero, f64IsFinite_zero,
        fun _ h => absurd (h0 ▸ h) (Nat.not_lt_zero _),
        by rw [finSum_congr (g := fun _ => (0 : Rat))
            (fun _ => by rw [h0]; exact ite_eq_right (Nat.not_lt_zero _)),
          finSum_zero, hz0]; exact Rat.le_refl,
        by rw [finSum_congr (g := fun _ => (0 : Rat))
            (fun _ => by rw [h0]; exact ite_eq_right (Nat.not_lt_zero _)),
          finSum_zero, hz0]; exact Rat.le_refl⟩)))
    (fun Jt st hinvT ihT => ?_)
  rcases st with ⟨omegaHi, regHi, totScr, prevEnd, t, ⟨⟩⟩
  rcases hinvT with ⟨htLe, hpeLe, hpe0, homF, hrgF, hShDone, hSumOm, hSumRg⟩
  fsteps_straight
  refine head_wp_jnz rfl (fun htLtB => ?_) (fun htDoneB => ?_)
  · have htLt : t.toNat < nShards := bv_ult_true htLtB
    have ht1 : (t + 1#64).toNat = t.toNat + 1 := bv64_add1_toNat t
      (Nat.lt_of_le_of_lt (Nat.le_trans htLt (Nat.le_trans hnsLeP hpM)) (by decide))
    let offT := 3 + 8 * t.toNat
    have hoffFit : offT + 8 ≤ rws.length := shard_off_fit htLt hbetaOff
    have hLdSh : ∀ j (hj : j < 8),
        loadVal m3b i64 (redPtr + (24#64 + t * 64#64 + BitVec.ofNat 64 (8 * j))) =
          some (rws.getD (offT + j) 0#64) := fun j hj => by
      rw [← ofNat_mul8_shardOff_j t j]
      exact loadVal_array64_getD (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj offT) hoffFit) hRed
    fsteps_straight
    have hLd0 : loadVal m3b i64 (redPtr + (24#64 + t * 64#64) + 0#64 * 8#64) =
        some (rws.getD offT 0#64) := by
      have h := hLdSh 0 (by decide)
      rw [show (0#64 * 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h
    refine head_wp_load rfl hLd0 ?_
    refine wp_ds_rd_sh (hLdSh 1 (by decide)) ?_
    refine wp_ds_rd_sh (hLdSh 2 (by decide)) ?_
    refine wp_ds_rd_sh (hLdSh 3 (by decide)) ?_
    refine wp_ds_rd_sh_f64 (hLdSh 4 (by decide)) ?_
    refine wp_ds_rd_sh_f64 (hLdSh 5 (by decide)) ?_
    refine wp_ds_rd_sh (hLdSh 6 (by decide)) ?_
    refine wp_join_group (fun _ mF => m3b = mF)
      (fun _ _ mF hmF => hmF ▸ hWrErr bwenErrBadBuf) (fun J1 hJ1 => ?_)
    fsteps_straight
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ1 () m3b rfl)) (fun hstB => ?_)
    fsteps_straight
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ1 () m3b rfl)) (fun hflB => ?_)
    fsteps_straight
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ1 () m3b rfl)) (fun hs0B => ?_)
    fsteps_straight
    refine head_wp_jnz rfl (fun hs01B => ?_) (fun _ => head_wp_jump rfl rfl (hJ1 () m3b rfl))
    fsteps_straight
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ1 () m3b rfl)) (fun hs1tB => ?_)
    refine wp_join_group (fun _ mF => m3b = mF)
      (fun _ _ mF hmF => hmF ▸ hWrErr bwenErrDualInfeas) (fun J2 hJ2 => ?_)
    refine wp_ds_jnz_fin (fun _ => ?_) (head_wp_jump rfl rfl (hJ2 () m3b rfl))
    refine wp_ds_jnz_fin (fun _ => ?_) (head_wp_jump rfl rfl (hJ2 () m3b rfl))
    refine head_wp_call (vs := (omegaHi, rws.getD (offT + 4) 0#64, ())) rfl
      (hAddHi (omegaHi, rws.getD (offT + 4) 0#64, ()) m3b _ X fun omN hOmN => ?_)
    refine head_wp_call (vs := (regHi, rws.getD (offT + 5) 0#64, ())) rfl
      (hAddHi (regHi, rws.getD (offT + 5) 0#64, ()) m3b _ X fun rgN hRgN => ?_)
    refine wp_join_group (fun _ mF => m3b = mF)
      (fun _ _ mF hmF => hmF ▸ hWrErr bwenErrDualNonfin) (fun J3 hJ3 => ?_)
    refine wp_ds_jnz_fin (fun homNF => ?_) (head_wp_jump rfl rfl (hJ3 () m3b rfl))
    refine wp_ds_jnz_fin (fun hrgNF => ?_) (head_wp_jump rfl rfl (hJ3 () m3b rfl))
    fsteps_straight
    obtain ⟨_, hcjF, haddOm⟩ := hOmN homNF
    obtain ⟨_, hrgStepF, haddRg⟩ := hRgN hrgNF
    have hsEndLe : (rws.getD (offT + 2) 0#64).toNat ≤ targetN := by
      dsimp only [targetN]; rw [← htBv]; exact Nat.not_lt.mp (bv_ult_false hs1tB)
    have hstEq : rws.getD offT 0#64 = 1#64 := bv_bne_false hstB
    have hflEq : rws.getD (offT + 3) 0#64 = modeFlag := bv_bne_false hflB
    have hs0Eq : rws.getD (offT + 1) 0#64 = prevEnd := bv_bne_false hs0B
    have hs01Lt : (rws.getD (offT + 1) 0#64).toNat < (rws.getD (offT + 2) 0#64).toNat :=
      bv_ult_true hs01B
    refine ihT (omN, rgN, totScr + rws.getD (offT + 6) 0#64,
        rws.getD (offT + 2) 0#64, t + 1#64, ())
      (by dsimp only; rw [ht1]; exact Nat.sub_succ_lt_self nShards t.toNat htLt)
      ⟨ht1.symm ▸ htLt, hsEndLe, fun h => absurd (ht1 ▸ h) (Nat.succ_ne_zero _),
       homNF, hrgNF, fun k hk => ?_, ?_, ?_⟩
    · rw [ht1] at hk
      by_cases hkt : k.val < t.toNat
      · obtain ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz, hlast, hadj⟩ := hShDone k hkt
        refine ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz,
          fun h => by rw [ht1] at h; exact absurd (Nat.succ.inj h) (Nat.ne_of_lt hkt),
          fun hk1 => ?_⟩
        rw [ht1] at hk1
        by_cases heq : k.val + 1 = t.toNat
        · rw [hlast heq, heq]; dsimp only [offT] at hs0Eq; rw [hs0Eq]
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
          hstEq, hflEq, hs01Lt, hsEndLe, hcjF, hrgStepF,
          fun ht0 => by dsimp only [sh]; rw [hs0Eq]; exact hpe0 ht0,
          fun _ => rfl, fun h => absurd (ht1 ▸ h) (Nat.lt_irrefl _)⟩
    · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddOm
      exact Rat.le_trans (Rat.add_le_add_right.mpr hSumOm) haddOm
    · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddRg
      exact Rat.le_trans (Rat.add_le_add_right.mpr hSumRg) haddRg
  · fsteps_straight
    refine head_wp_jnz rfl (fun _ => hWrErr bwenErrBadBuf) (fun hpeB => ?_)
    have htEq : t.toNat = nShards := Nat.le_antisymm htLe (Nat.not_lt.mp (bv_ult_false htDoneB))
    have hpeEnd : prevEnd.toNat = targetN := by rw [bv_bne_false hpeB]; exact htBv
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
          · rename_i hk1; rw [← hadj (htEq.symm ▸ hk1)]; exact hlt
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
        · rename_i hk1; exact hadj (htEq.symm ▸ hk1)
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
    exact hK omegaHi regHi totScr sp homF hrgF hShAll hOmFinal hRgFinal

private theorem ds_red_s7_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {redPtr workPtr tolBits nShardsBv omegaHi regHi : BitVec 64}
    {rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {Rtail : Mem 64 → Prop} {m3b : Mem 64}
    {k : Val Ty.bool → Expr Val Cont [i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (htailL : tailW.length = wws.length - 50) (hMeta : ValidatedMeta ps1 pbuf)
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → tail'.length = wws.length - 50 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
        (BwenDsOutMem (workPtr + 168#64) out' ⋆
         (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail))))) m' → Q (0#64, ()) m')
    (hm3b : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
        (BwenDsOutMem (workPtr + 168#64) outInit ⋆
         (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail))))) m3b)
    (hK : ∀ (okF : Bool) (out3 : BwenDsOutStruct) (tail' : List (BitVec 64))
      (dualFitLo dLo fitHi pHi : BitVec 64) (m7 : Mem 64),
      tail'.length = wws.length - 50 →
      f64IsFinite dualFitLo = true → f64IsFinite dLo = true →
      f64IsFinite fitHi = true → f64IsFinite pHi = true →
      (∀ i : Fin ps1.n.toNat,
        f64IsFinite (((rws.drop (3 + 8 * nShardsBv.toNat + ps1.p.toNat)).take ps1.n.toNat).getD
          i.val 0#64) = true) →
      (∀ j : Nat, j < ps1.p.toNat →
        ValidatedColMeta pbuf j ∧
        ColBoxFeas pbuf j
          (((rws.drop (3 + 8 * nShardsBv.toNat)).take ps1.p.toNat).getD j 0#64)) →
      f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omegaHi →
      f64ValRat fitHi + f64ValRat regHi ≤ f64ValRat pHi →
      (∀ P : UnifiedProb, ValidatedProb ps1 pbuf P →
        let θ : RVec P.n := fun i =>
          f64ValRat (((rws.drop (3 + 8 * nShardsBv.toNat + ps1.p.toNat)).take ps1.n.toNat).getD
            i.val 0#64)
        let β : RVec P.p := fun j =>
          f64ValRat (((rws.drop (3 + 8 * nShardsBv.toNat)).take ps1.p.toNat).getD j.val 0#64)
        f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ ∧
        (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi) →
      (okF = true →
        out3.P_hi = pHi ∧ out3.D_lo = dLo ∧ out3.certified = 1#64 ∧ out3.errCode = bwenErrOk ∧
        f64IsFinite out3.gap_hi = true ∧ 0 ≤ f64ValRat out3.gap_hi ∧
        f64IsFinite pHi = true ∧ f64IsFinite dLo = true ∧
        f64ValRat pHi - f64ValRat dLo ≤ f64ValRat out3.gap_hi ∧
        (f64IsFinite tolBits = true → f64ValRat out3.gap_hi ≤ f64ValRat tolBits)) →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        (BwenDsOutMem (workPtr + 168#64) out3 ⋆
         (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail))) m7 →
      wp Γ Q X (k okF) m7) :
    wp Γ Q X (dsRedS7 redPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      (workPtr + 400#64) tolBits (nShardsBv * 64#64) omegaHi regHi k) m3b := by
  unfold dsRedS7
  let betaOff := 3 + 8 * nShardsBv.toNat
  let betaWs := (rws.drop betaOff).take ps1.p.toNat
  let thetaWs := (rws.drop (betaOff + ps1.p.toNat)).take ps1.n.toNat
  obtain ⟨hboLe, hpLeSub, hsubEq⟩ := split3_lens hbetaOff
  have hbetaL : betaWs.length = ps1.p.toNat :=
    List.length_take_of_le (by rw [List.length_drop]; exact hpLeSub)
  have hthetaL : thetaWs.length = ps1.n.toNat :=
    List.length_take_of_le (by rw [List.length_drop, hsubEq]; exact Nat.le_refl _)
  have hRedSplit : array64 redPtr rws =
      (array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
       array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
       array64 redPtr (rws.take betaOff)) := by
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
    ac_rfl
  let w2nWs := tailW.take (2 * ps1.n.toNat)
  let tailRest := tailW.drop (2 * ps1.n.toNat)
  have hw2nL : w2nWs.length = 2 * ps1.n.toNat := List.length_take_of_le hw2nFit
  let Rbase : Mem 64 → Prop :=
    array64 redPtr (rws.take betaOff) ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail
  let Rhdr0 : Mem 64 → Prop :=
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  have hPack : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (w2n' : List (BitVec 64)) (m' : Mem 64),
      w2n'.length = 2 * ps1.n.toNat →
      (array64 workPtr hdr ⋆ (BwenDsOutMem (workPtr + 168#64) out' ⋆
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
         array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
         array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
         array64 (workPtr + 400#64) w2n' ⋆ Rbase))) m' →
      (w2n' ++ tailRest).length = wws.length - 50 ∧
      (array64 workPtr hdr ⋆ (BwenDsOutMem (workPtr + 168#64) out' ⋆
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) (w2n' ++ tailRest) ⋆ Rtail))) m' := by
    intro hdr out' w2n' m' hw2' hm'
    refine ⟨by rw [List.length_append, hw2', List.length_drop, htailL]
               exact Nat.add_sub_of_le (htailL ▸ hw2nFit), ?_⟩
    rw [hRedSplit, array64_append (workPtr + 400#64) w2n' tailRest, hw2']; fperm [Rbase]
  have hRet0Pack : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (w2n' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → w2n'.length = 2 * ps1.n.toNat →
      (array64 workPtr hdr ⋆ (BwenDsOutMem (workPtr + 168#64) out' ⋆
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
         array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
         array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
         array64 (workPtr + 400#64) w2n' ⋆ Rbase))) m' → Q (0#64, ()) m' := by
    intro hdr out' w2n' m' hh hw2' hm'
    obtain ⟨ht', hp'⟩ := hPack hdr out' w2n' m' hw2' hm'
    exact hRet0 hdr out' (w2n' ++ tailRest) m' hh ht' (by fperm)
  let Rdf : Mem 64 → Prop :=
    array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
    array64 (workPtr + 400#64) w2nWs ⋆ Rhdr0 ⋆ Rbase
  have hmDf : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
      BwenDsOutMem (workPtr + 168#64) outInit ⋆ Rdf) m3b := by
    rw [hRedSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit] at hm3b
    fperm [Rdf, Rhdr0, Rbase, w2nWs, tailRest]
  fsteps_straight
  refine head_wp_call
    (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64,
      workPtr + 168#64, ())) rfl
    (hDualFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64,
      workPtr + 168#64, ()) m3b _ X
      ⟨ps1, pbuf, thetaWs, outInit, Rdf, hmDf, hMeta, hthetaL,
       fun dualFitLo out1 m5 _ hm5 hDualFitOk => ?_⟩)
  have hErrM5 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        ps1.n, ps1.p] ⋆
      (BwenDsOutMem (workPtr + 168#64) out1 ⋆
       (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
        array64 (workPtr + 400#64) w2nWs ⋆ Rbase))) m5 := by fperm [Rdf, Rhdr0]
  refine wp_ds_jnz_fin (fun hdfF => ?_)
    (wp_ds_out_err_ret0 hErrM5 (by decide : 4 < 8) fun m' hm' =>
      hRet0Pack _ out1 w2nWs m' rfl hw2nL hm')
  obtain ⟨hthFin, hDualBd⟩ := hDualFitOk hdfF
  refine head_wp_call (vs := (dualFitLo, omegaHi, ())) rfl
    (hSubLo (dualFitLo, omegaHi, ()) m5 _ X fun dLo hdLo => ?_)
  refine wp_ds_jnz_fin (fun hdLoF => ?_)
    (wp_ds_err_ret0 (val := bwenErrDualNonfin) rfl hErrM5 (by decide : 4 < 8) fun m' hm' =>
      hRet0Pack _ out1 w2nWs m' rfl hw2nL hm')
  obtain ⟨_, _, hdLoSub⟩ := hdLo hdLoF
  let Rpf : Mem 64 → Prop :=
    array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆ Rhdr0 ⋆ Rbase
  have hmPf : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
      array64 (workPtr + 400#64) w2nWs ⋆ BwenDsOutMem (workPtr + 168#64) out1 ⋆ Rpf) m5 := by
    fperm [Rdf, Rpf]
  refine head_wp_call
    (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64,
      workPtr + 400#64, workPtr + 168#64, ())) rfl
    (hPrimalFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64,
      workPtr + 400#64, workPtr + 168#64, ()) m5 _ X
      ⟨ps1, pbuf, betaWs, w2nWs, out1, Rpf, hmPf, hMeta, hbetaL, hw2nL,
       fun fitHi w2n' out2 m6 hw2n' _ hm6 hPFitOk => ?_⟩)
  have hErrM6 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        ps1.n, ps1.p] ⋆
      (BwenDsOutMem (workPtr + 168#64) out2 ⋆
       (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
        array64 (workPtr + 400#64) w2n' ⋆ Rbase))) m6 := by fperm [Rpf, Rhdr0]
  refine wp_ds_jnz_fin (fun hfitF => ?_)
    (wp_ds_out_err_ret0 hErrM6 (by decide : 4 < 8) fun m' hm' =>
      hRet0Pack _ out2 w2n' m' rfl hw2n' hm')
  obtain ⟨hAllCols, hPrimalBd⟩ := hPFitOk hfitF
  refine head_wp_call (vs := (fitHi, regHi, ())) rfl
    (hAddHi (fitHi, regHi, ()) m6 _ X fun pHi hpHi => ?_)
  refine wp_ds_jnz_fin (fun hpHiF => ?_)
    (wp_ds_err_ret0 (val := bwenErrPrimalNonfin) rfl hErrM6 (by decide : 4 < 8) fun m' hm' =>
      hRet0Pack _ out2 w2n' m' rfl hw2n' hm')
  obtain ⟨_, _, hpHiAdd⟩ := hpHi hpHiF
  let RfinRest : Mem 64 → Prop :=
    Rhdr0 ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
    array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
    array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
    array64 (workPtr + 400#64) w2n' ⋆ Rbase)
  refine head_wp_call (vs := (pHi, dLo, tolBits, workPtr + 168#64, ())) rfl
    (hFinalize (pHi, dLo, tolBits, workPtr + 168#64, ()) m6 _ X
      ⟨out2, RfinRest, sep_swap12 hErrM6, fun okF out3 m7 _ hm7 hFinOk => ?_⟩)
  obtain ⟨ht', hm7P⟩ := hPack _ out3 w2n' m7 hw2n' (sep_swap12 hm7)
  exact hK okF out3 (w2n' ++ tailRest) dualFitLo dLo fitHi pHi m7 ht'
    hdfF hdLoF hfitF hpHiF hthFin hAllCols hdLoSub hpHiAdd
    (fun P hVal => ⟨hDualBd P hVal, hPrimalBd P hVal⟩) hFinOk hm7P

private theorem ds_red_s8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr totScr nBv pBv : BitVec 64} {okF : Bool} {out3 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m7 : Mem 64}
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv,
        pBv] ⋆
      (BwenDsOutMem (workPtr + 168#64) out3 ⋆ R)) m7)
    (hK : ∀ m' : Mem 64,
      (array64 workPtr [if okF then 1#64 else 0#64, out3.D_lo, out3.P_hi, out3.gap_hi,
          out3.errCode, totScr, nBv, pBv] ⋆
        (BwenDsOutMem (workPtr + 168#64) { out3 with screenedCount := totScr } ⋆ R)) m' →
      Q (if okF then 1#64 else 0#64, ()) m') :
    wp Γ Q X (dsRedS8 workPtr (workPtr + 168#64) totScr okF) m7 := by
  unfold dsRedS8
  fsteps_straight
  refine wp_st_u64 19 (val := totScr) rfl rfl (sep_swap12 hm) (by decide : 19 < 21) fun m8 hm8 => ?_
  let out4 : BwenDsOutStruct := { out3 with screenedCount := totScr }
  have hm8' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
      nBv, pBv] ⋆ (BwenDsOutMem (workPtr + 168#64) out4 ⋆ R)) m8 := sep_swap12 hm8
  let rcVal : BitVec 64 := if okF then 1#64 else 0#64
  refine wp_join_group (fun v mF => m8 = mF ∧ v.1 = rcVal)
    (fun _ ⟨rc, ⟨⟩⟩ mF ⟨hmF, hrc⟩ => ?_)
    (fun Jc hJc =>
      head_wp_jnz rfl
        (fun hT => head_wp_jump rfl rfl (hJc (1#64, ()) m8
          ⟨rfl, by have h : okF = true := hT; dsimp only [rcVal]; rw [h]; rfl⟩))
        (fun hF => head_wp_jump rfl rfl (hJc (0#64, ()) m8
          ⟨rfl, by have h : okF = false := hF; dsimp only [rcVal]; rw [h]; rfl⟩)))
  rcases hmF with rfl; subst hrc
  refine wp_ds_wr_u64 0 (val := rcVal) rfl hm8' (by decide : 0 < 8) fun m9 hm9 => ?_
  have hLdD : loadVal m9 f64 (workPtr + 168#64) = some out4.D_lo := by
    have h :=
      loadVal_f64_array64 (xs := out4.toWords) (i := 0) (by decide : 0 < 21) (sep_swap12 hm9)
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  refine head_wp_load rfl hLdD ?_
  refine wp_ds_wr_f64 1 (v := out4.D_lo) hm9 (by decide : 1 < 8) fun m10 hm10 => ?_
  fsteps_straight
  refine head_wp_load rfl
    (loadVal_f64_array64 (xs := out4.toWords) (i := 1) (by decide : 1 < 21) (sep_swap12 hm10)) ?_
  refine wp_ds_wr_f64 2 (v := out4.P_hi) hm10 (by decide : 2 < 8) fun m11 hm11 => ?_
  fsteps_straight
  refine head_wp_load rfl
    (loadVal_f64_array64 (xs := out4.toWords) (i := 2) (by decide : 2 < 21) (sep_swap12 hm11)) ?_
  refine wp_ds_wr_f64 3 (v := out4.gap_hi) hm11 (by decide : 3 < 8) fun m12 hm12 => ?_
  fsteps_straight
  refine head_wp_load rfl
    (loadVal_array64 (xs := out4.toWords) (i := 20) (by decide : 20 < 21) (sep_swap12 hm12)) ?_
  refine wp_ds_wr_u64 4 (val := out4.errCode) rfl hm12 (by decide : 4 < 8) fun m13 hm13 => ?_
  fsteps_straight
  refine head_wp_load rfl
    (loadVal_array64 (xs := out4.toWords) (i := 19) (by decide : 19 < 21) (sep_swap12 hm13)) ?_
  refine wp_ds_wr_u64 5 (val := totScr) rfl hm13 (by decide : 5 < 8) fun m14 hm14 => ?_
  refine wp_join_group (fun v mF => m14 = mF ∧ v.1 = rcVal)
    (fun _ ⟨rv, ⟨⟩⟩ mF ⟨hmF, hrv⟩ => by
      rcases hmF with rfl; subst hrv; exact head_wp_ret rfl (hK m14 hm14))
    (fun Jr hJr =>
      head_wp_jnz rfl
        (fun hT => head_wp_jump rfl rfl (hJr (1#64, ()) m14
          ⟨rfl, by have h : okF = true := hT; dsimp only [rcVal]; rw [h]; rfl⟩))
        (fun hF => head_wp_jump rfl rfl (hJr (0#64, ()) m14
          ⟨rfl, by have h : okF = false := hF; dsimp only [rcVal]; rw [h]; rfl⟩)))

/-! ## 5. Top-Level Entrypoint Composition -/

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
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  refine func_wp_eq (dsRedSplit_eq probPtr plen redPtr rlen workPtr wlen) ?_
  refine ds_red_s0_wp hm hwlen hwb60 hRet0 ?_
  intro wws m1 hwwsL hwwsGe8 h8wws hm1
  refine ds_red_s1_wp hrlen hwlen hrb60 hwwsL hwwsGe8 h8wws hm1 hRet0 ?_
  intro rws ps0 out0 s4_0 a2_0 tailW hwwsGe50 hrwsL hrwsB h8rws hrwsGe3 hs4L0 ha2L0 htailL hmOut
  refine ds_red_s2_wp hmOut ?_
  intro m2 hm2
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  refine ds_red_s3_wp hParse hValMeta hplen hpb60 hwwsL hwwsGe50 hrwsB h8rws hwb60
    hs4L0 ha2L0 htailL hm2 hRet0 ?_
  intro pws ps1 pbuf Rtail m3 hpwsB hLay hMeta hBackAll hm3
  let Rrest : Mem 64 → Prop :=
    BwenDsOutMem (workPtr + 168#64) outInit ⋆
    (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
     array64 (workPtr + 400#64) tailW ⋆ Rtail)
  have hRet0Rest : ∀ (hdr : List (BitVec 64)) (m' : Mem 64), hdr.length = 8 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (array64 redPtr rws ⋆ Rrest))) m' → Q (0#64, ()) m' := fun hdr m' hh hm' => by
    obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr outInit s4_0 a2_0 tailW m' hh hs4L0 ha2L0 htailL hm'
    exact hRet0 wb' m' hl' hm''
  refine ds_red_s4_wp hwlen hwwsL hrwsGe3 hMeta.2.1 hRet0Rest hm3 ?_
  intro m3b hw2nFit htolF htolNN hmode01 hm3b
  refine ds_red_s5_wp hrlen hrwsL hMeta hmode01 hm3b (hRet0Rest _ m3b rfl hm3b) ?_
  intro tBv hmodeCases htBv hns1 hnsLe hbetaOff
  refine ds_red_s6_wp hAddHi hMeta htBv hns1 hnsLe hbetaOff hRet0Rest hm3b ?_
  intro omegaHi regHi totScr sp homF hrgF hShAll hSumOm hSumRg
  have hRet0S7 : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → tail'.length = wws.length - 50 →
      (array64 workPtr hdr ⋆ (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ (array64 redPtr rws ⋆
        (BwenDsOutMem (workPtr + 168#64) out' ⋆
         (array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail))))) m' → Q (0#64, ()) m' :=
    fun hdr out' tail' m' hh ht' hm' => by
      obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4_0 a2_0 tail' m' hh hs4L0 ha2L0 ht' hm'
      exact hRet0 wb' m' hl' hm''
  refine ds_red_s7_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize htailL hMeta hbetaOff
    (htailL.symm ▸ hw2nFit) hRet0S7 hm3b ?_
  intro okF out3 tail' dualFitLo dLo fitHi pHi m7 htail' hdfF hdLoF hfitF hpHiF
    hthFin hAllCols hdLoSub hpHiAdd hFits hFinOk hm7
  refine ds_red_s8_wp hm7 fun m7f hm7f => ?_
  cases okF
  · obtain ⟨wb', hl', _, hm''⟩ := hBackAll
      [0#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n, ps1.p]
      { out3 with screenedCount := totScr } s4_0 a2_0 tail' m7f rfl hs4L0 ha2L0 htail' (by fperm)
    exact hRet0 wb' m7f hl' hm''
  · obtain ⟨hPeq, hDeq, _, hErrOk, hgapF, hgapNN, _, _, hsubGap, hleTol⟩ := hFinOk rfl
    let hdrOk : List (BitVec 64) :=
      [1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n, ps1.p]
    obtain ⟨wb', hl', htk64, hm''⟩ := hBackAll hdrOk
      { out3 with screenedCount := totScr } s4_0 a2_0 tail' m7f rfl hs4L0 ha2L0 htail' (by fperm)
    exact hQ 1#64 wb' m7f hl' (Or.inr rfl) hm'' fun _ =>
      ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
       ⟨1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n, ps1.p⟩,
       hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, rfl, hErrOk, rfl, rfl,
       htolF, htolNN, hmodeCases, hns1, hnsLe, hbetaOff.symm,
       hDeq.symm ▸ hdLoF, hPeq.symm ▸ hpHiF, hgapF, hgapNN,
       hleTol htolF, hPeq.symm ▸ hDeq.symm ▸ hsubGap,
       hthFin, hAllCols, sp, omegaHi, regHi, fitHi, dualFitLo,
       homF, hrgF, hfitF, hdfF, hShAll, hSumOm, hSumRg,
       hDeq.symm ▸ hdLoSub, hPeq.symm ▸ hpHiAdd, hFits⟩

#assert_std3 bwen_dual_shard_reduce_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce
