/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntryWorkerReduce`: Worker & Reducer Entrypoint WP Proofs (`<= std3`)

Verifies `bwen_dual_shard_worker_bytes` (`bwen_dual_shard.h`) with complete machine-checked
proofs within the default heartbeat budget.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Pure Byte / Word / Header Helpers -/

public theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hm : P m) (h : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  h m hm

public theorem wp_step_grp0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : Tup Cont [[]] → Blocks Val Cont rs [[]]} {e : Tup Cont [[]] → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (he : ∀ J : Cont [], (∀ m', P m' → J () m') → wp Γ Q X (e (J, ())) m)
    (hb : ∀ J : Cont [], ∀ m', P m' → wp Γ Q X ((bs (J, ())).get .here ()) m') :
    wp Γ Q X (.group bs e) m :=
  wp_join_group (ts := []) (fun _ m' => P m') (fun J _ m' hm' => hb J m' hm')
    (fun J hJ => he J fun m' hm' => hJ () m' hm')

public theorem wp_step_val {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : Tup Cont [[t]] → Blocks Val Cont rs [[t]]} {e : Tup Cont [[t]] → Expr Val Cont rs}
    (v0 : Val t)
    (he : ∀ J : Cont [t], (∀ v m', m' = m ∧ v = v0 → J (v, ()) m') → wp Γ Q X (e (J, ())) m)
    (hb : ∀ J : Cont [t], wp Γ Q X ((bs (J, ())).get .here (v0, ())) m) :
    wp Γ Q X (.group bs e) m :=
  wp_join_group (ts := [t]) (fun (v, ()) m' => m' = m ∧ v = v0)
    (fun J (_v, ()) _m' ⟨hm', hv⟩ => hm' ▸ hv ▸ hb J)
    (fun J hJ => he J fun v m' h => hJ (v, ()) m' h)

private theorem bytes64_append_ds (a b : List (BitVec 64)) :
    bytes64 (a ++ b) = bytes64 a ++ bytes64 b := List.flatMap_append
private theorem bv64_add_const (p a b c : BitVec 64) (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]
private theorem mul8_div8_of_mod8 {x : Nat} (h : x % 8 = 0) : 8 * (x / 8) = x := by
  have h1 := Nat.div_add_mod x 8; rw [h, Nat.add_zero] at h1; exact h1
private theorem bwenAlign8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8; have h := Nat.div_add_mod (x + 7) 8
  have hm : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide))
  rw [Nat.mul_comm]; exact Nat.le_of_add_le_add_right (h ▸ Nat.add_le_add_left hm _)
private theorem bwenAlign8_le_add7 (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  unfold bwenAlign8; rw [Nat.mul_comm]; exact Nat.mul_div_le (x + 7) 8
private theorem bwenAlign8_mod8 (x : Nat) : bwenAlign8 x % 8 = 0 := Nat.mul_mod_left _ 8
private theorem bwenAlign8_mul_div8 (x : Nat) : 8 * (bwenAlign8 x / 8) = bwenAlign8 x := by
  rw [Nat.mul_comm]; exact bwenAlign8_div8_mul8 x
private theorem le_two_mul_bwenAlign8_div8 (k : Nat) : k ≤ 2 * (bwenAlign8 (k * 4) / 8) := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by decide)
  calc 4 * k = k * 4 := Nat.mul_comm 4 k
    _ ≤ bwenAlign8 (k * 4) := bwenAlign8_ge (k * 4)
    _ = (bwenAlign8 (k * 4) / 8) * 8 := (bwenAlign8_div8_mul8 (k * 4)).symm
    _ = 4 * (2 * (bwenAlign8 (k * 4) / 8)) := by
      rw [Nat.mul_comm, show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc]
private theorem len_drop_take {α : Type} {xs : List α} {off len : Nat}
    (h : off + len ≤ xs.length) : ((xs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' h)
private theorem le_of_mul8_le {a b : Nat} (h : 8 * a ≤ 8 * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h (show 0 < 8 by decide)
private theorem le_pow64_of_lt60 {n : Nat} (h : n < 2 ^ 60) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))
private theorem prob_base_mul8 (n p : Nat) :
    64 + n * p * 8 + n * 8 + p * 40 = (8 + n * p + n + 5 * p) * 8 := by
  rw [show (64 : Nat) = 8 * 8 from rfl, show p * 40 = (5 * p) * 8 by
    rw [Nat.mul_comm 5 p, Nat.mul_assoc]]
  simp only [Nat.add_mul]
private theorem apply_at_mem {G P : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m', P m' → G m') (hm : P m) : G m := h m hm
private theorem dsOutMetaEq_refl' (o : BwenDsOutStruct) : DsOutMetaEq o o :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dsOutMetaEq_trans' {a b c : BwenDsOutStruct}
    (h1 : DsOutMetaEq a b) (h2 : DsOutMetaEq b c) : DsOutMetaEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2⟩
private theorem list_take4_getD {α : Type} (d : α) : ∀ (xs : List α), 4 ≤ xs.length →
    xs.take 4 = [xs.getD 0 d, xs.getD 1 d, xs.getD 2 d, xs.getD 3 d]
  | _ :: _ :: _ :: _ :: _, _ => rfl
  | [], h | [_], h | [_, _], h | [_, _, _], h => absurd h (by simp)
private theorem list_take8_getD {α : Type} (d : α) (xs : List α) (h : 8 ≤ xs.length) :
    xs.take 8 = [xs.getD 0 d, xs.getD 1 d, xs.getD 2 d, xs.getD 3 d,
      xs.getD 4 d, xs.getD 5 d, xs.getD 6 d, xs.getD 7 d] := by
  have h1 := list_take4_getD d xs (Nat.le_trans (by decide) h)
  have h2 := list_take4_getD d (xs.drop 4) (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h)
  rw [show (8 : Nat) = 4 + 4 from rfl, List.take_add, h1, h2]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.cons_append, List.nil_append]
private theorem bytes64_take8_prefix {ws hdr : List (BitVec 64)}
    (h8 : 8 ≤ ws.length) (htk : ws.take 8 = hdr) (hh : hdr.length = 8) :
    (bytes64 ws).take 64 = bytes64 hdr := by
  rw [← List.take_append_drop 8 ws, bytes64_append_ds,
    List.take_append_of_le_length (by
      rw [bytes64_length, List.length_take, Nat.min_eq_left h8]; exact Nat.le_refl _),
    htk, List.take_of_length_le (by rw [bytes64_length, hh]; exact Nat.le_refl _)]

public theorem array64_to_bytes_take8 {ws : List (BitVec 64)} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    (h8 : 8 ≤ ws.length)
    (hws : ws.take 8 = [w0, w1, w2, w3, w4, w5, w6, w7]) :
    (bytes64 ws).take 64 = bytes64 [w0, w1, w2, w3, w4, w5, w6, w7] :=
  bytes64_take8_prefix h8 hws rfl

public theorem mod8_of_or_and7_ds (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat] at h1
  rw [show (7 : Nat) % 2 ^ 64 = 7 by decide] at h1
  rw [show b.toNat % 8 = b.toNat &&& 7 from
    (Nat.and_two_pow_sub_one_eq_mod b.toNat 3).symm]
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun x => x.testBit k) h1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases h7k : (7 : Nat).testBit k <;> simp [h7k] at hk ⊢
  exact hk.2

public theorem bytes64_length_ds (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length :=
  bytes64_length ws

public theorem array64_split_two {p : BitVec 64} {ws : List (BitVec 64)} {k : Nat}
    (hk : k ≤ ws.length) :
    array64 p ws = (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) :=
  array64_split_at p ws k hk

public theorem array64_rejoin_three {p : BitVec 64} {a b c : List (BitVec 64)} :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * a.length)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (a.length + b.length))) c) =
    array64 p (a ++ b ++ c) := by
  rw [array64_append p (a ++ b) c, array64_append p a b, List.length_append]

public theorem bwenDsAlign8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 x.toNat :=
  bwenAlign8_bv_eq x hx

public theorem decodeShardHdr_of_list (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 64) :
    decodeShardHdr [s0, s1, s2, s3, s4, s5, s6, s7] =
      some ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := rfl

public theorem decodeOutHdr_of_list (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    decodeOutHdr [w0, w1, w2, w3, w4, w5, w6, w7] =
      some ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := rfl

public theorem finSum_step_ds {m : Nat} (t : Nat) (ht : t < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < t + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < t then f k else 0) + f ⟨t, ht⟩ := by
  have h1 : finSum (fun k : Fin m => if k.val < t + 1 then f k else 0) =
      rangeSum 0 (t + 1) f := by
    unfold rangeSum; exact finSum_congr fun k => by simp
  have h2 : finSum (fun k : Fin m => if k.val < t then f k else 0) =
      rangeSum 0 t f := by
    unfold rangeSum; exact finSum_congr fun k => by simp
  rw [h1, h2, rangeSum_step (p := m) (Nat.zero_le t) ht]

public theorem rangeSum_update {p : Nat} {g0 g : Nat} (hle : g0 ≤ g) (hlt : g < p)
    (f : Fin p → Rat) (v : Rat) :
    rangeSum g0 (g + 1) (fun k : Fin p => if k.val = g then v else f k) =
      rangeSum g0 g f + v := by
  rw [rangeSum_step (p := p) hle hlt]
  have hcongr : rangeSum g0 g (fun k : Fin p => if k.val = g then v else f k) = rangeSum g0 g f :=
    rangeSum_congr fun k _ hk2 => by simp [Nat.ne_of_lt hk2]
  rw [hcongr]; simp

private theorem uint8_roundtrip_i8 (b : UInt8) :
    Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := by
  cases b with | ofBitVec b => revert b; decide

public theorem bytesOf_i8_length (xs : List (BitVec 8)) :
    (bytesOf (t := i8) xs).length = xs.length := by
  simpa [i8, Ty.bytes, Ty.size] using bytesOf_length (t := i8) xs

public theorem bytesOf_i8_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt ++
      bytesOf (t := i8) (bs.map UInt8.toBitVec) = b :: bs
    rw [uint8_roundtrip_i8 b, ih]; rfl

public theorem dsOutMem_split4 (p : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem p o =
      (array64 p [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (p + 32#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (p + 88#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase] ⋆
       array64 (p + 144#64) [o.certified, o.screenedCount, o.errCode]) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp)]; simp only [List.take, List.drop]
  rw [array64_split_at (p + BitVec.ofNat 64 (8 * 4)) _ 7 (by simp)]
  simp only [List.take, List.drop]
  rw [array64_split_at (p + BitVec.ofNat 64 (8 * 4) + BitVec.ofNat 64 (8 * 7)) _ 7 (by simp)]
  simp only [List.take, List.drop]
  rw [show p + BitVec.ofNat 64 (8 * 4) = p + 32#64 from rfl,
    bv64_add_const p 32#64 (BitVec.ofNat 64 (8 * 7)) 88#64 rfl,
    bv64_add_const p 88#64 (BitVec.ofNat 64 (8 * 7)) 144#64 rfl]
  fperm

private theorem array64_3_cells (p a0 a1 a2 : BitVec 64) :
    array64 p [a0, a1, a2] = (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2) := by
  simp only [array64, sep_emp, BitVec.add_assoc]; rw [show (8 : BitVec 64) + 8 = 16#64 from rfl]
  fperm
private theorem array64_4_cells (p a0 a1 a2 a3 : BitVec 64) :
    array64 p [a0, a1, a2, a3] =
      (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2 ⋆ cell64 (p + 24#64) a3) := by
  rw [array64_split_at p _ 3 (by simp)]; simp only [List.take, List.drop]
  rw [array64_3_cells, show array64 (p + BitVec.ofNat 64 (8 * 3)) [a3] = cell64 (p + 24#64) a3 by
    simp only [array64, sep_emp]]
private theorem array64_7_cells (p a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    array64 p [a0, a1, a2, a3, a4, a5, a6] =
      (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2 ⋆ cell64 (p + 24#64) a3 ⋆
       cell64 (p + 32#64) a4 ⋆ cell64 (p + 40#64) a5 ⋆ cell64 (p + 48#64) a6) := by
  rw [array64_split_at p _ 4 (by simp)]; simp only [List.take, List.drop]
  rw [array64_4_cells, array64_3_cells, show p + BitVec.ofNat 64 (8 * 4) = p + 32#64 from rfl,
    bv64_add_const p 32#64 8#64 40#64 rfl, bv64_add_const p 32#64 16#64 48#64 rfl]; fperm
private theorem array64_8_split7 (p a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    array64 p [a0, a1, a2, a3, a4, a5, a6, a7] =
      (array64 p [a0, a1, a2, a3, a4, a5, a6] ⋆ cell64 (p + 56#64) a7) := by
  rw [array64_split_at p _ 7 (by simp)]; simp only [List.take, List.drop]
  rw [show array64 (p + BitVec.ofNat 64 (8 * 7)) [a7] = cell64 (p + 56#64) a7 by
    simp only [array64, sep_emp]]
private theorem array64_8_cells (p a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    array64 p [a0, a1, a2, a3, a4, a5, a6, a7] =
      (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2 ⋆ cell64 (p + 24#64) a3 ⋆
       cell64 (p + 32#64) a4 ⋆ cell64 (p + 40#64) a5 ⋆ cell64 (p + 48#64) a6 ⋆
       cell64 (p + 56#64) a7) := by rw [array64_8_split7, array64_7_cells]
private theorem dsOutMem_split_cells (w : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (w + 168#64) o =
      (array64 (w + 168#64) [o.D_lo, o.P_hi, o.gap_hi] ⋆ cell64 (w + 192#64) o.rad_hi ⋆
       array64 (w + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n] ⋆
       cell64 (w + 240#64) o.partial_conj_hi ⋆ cell64 (w + 248#64) o.partial_reg_hi ⋆
       cell64 (w + 256#64) o.pS4 ⋆ cell64 (w + 264#64) o.pA2_4 ⋆ cell64 (w + 272#64) o.pCacheVlo ⋆
       cell64 (w + 280#64) o.pCacheVhi ⋆ cell64 (w + 288#64) o.pCacheCn ⋆
       cell64 (w + 296#64) o.pScreenOut ⋆ cell64 (w + 304#64) o.screenBase ⋆
       cell64 (w + 312#64) o.certified ⋆ cell64 (w + 320#64) o.screenedCount ⋆
       cell64 (w + 328#64) o.errCode) := by
  rw [dsOutMem_split4, bv64_add_const w 168#64 32#64 200#64 rfl,
    bv64_add_const w 168#64 88#64 256#64 rfl, bv64_add_const w 168#64 144#64 312#64 rfl]
  rw [array64_split_at (w + 168#64) _ 3 (by simp)]; simp only [List.take, List.drop]
  rw [array64_split_at (w + 200#64) _ 5 (by simp)]; simp only [List.take, List.drop]
  rw [array64_7_cells (w + 256#64), array64_3_cells (w + 312#64)]
  rw [show array64 (w + 168#64 + BitVec.ofNat 64 (8 * 3)) [o.rad_hi] =
      cell64 (w + 192#64) o.rad_hi by
    simp only [array64, sep_emp, bv64_add_const w 168#64 (BitVec.ofNat 64 (8 * 3)) 192#64 rfl]]
  rw [show array64 (w + 200#64 + BitVec.ofNat 64 (8 * 5)) [o.partial_conj_hi, o.partial_reg_hi] =
      (cell64 (w + 240#64) o.partial_conj_hi ⋆ cell64 (w + 248#64) o.partial_reg_hi) by
    simp only [array64, sep_emp]
    rw [bv64_add_const w 200#64 (BitVec.ofNat 64 (8 * 5)) 240#64 rfl,
      bv64_add_const w 240#64 8 248#64 rfl]]
  rw [bv64_add_const w 256#64 8#64 264#64 rfl, bv64_add_const w 256#64 16#64 272#64 rfl,
    bv64_add_const w 256#64 24#64 280#64 rfl, bv64_add_const w 256#64 32#64 288#64 rfl,
    bv64_add_const w 256#64 40#64 296#64 rfl, bv64_add_const w 256#64 48#64 304#64 rfl,
    bv64_add_const w 312#64 8#64 320#64 rfl, bv64_add_const w 312#64 16#64 328#64 rfl]; fperm
private theorem probMem_head3_cells (w : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs) :
    ∃ R : Mem 64 → Prop, ProbMem (w + 64#64) ps pb =
      (cell64 (w + 64#64) ps.n ⋆ cell64 (w + 72#64) ps.p ⋆ cell64 (w + 80#64) ps.nGroups ⋆ R) := by
  have hB : BwenProbMem (w + 64#64) ps =
      (cell64 (w + 64#64) ps.n ⋆ cell64 (w + 72#64) ps.p ⋆ cell64 (w + 80#64) ps.nGroups ⋆
       array64 (w + 88#64) [ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
         ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]) := by
    unfold BwenProbMem BwenProbStruct.toWords
    rw [array64_split_at (w + 64#64) _ 3 (by simp)]; simp only [List.take, List.drop]
    rw [array64_3_cells (w + 64#64), bv64_add_const w 64#64 8#64 72#64 rfl,
      bv64_add_const w 64#64 16#64 80#64 rfl,
      bv64_add_const w 64#64 (BitVec.ofNat 64 (8 * 3)) 88#64 rfl]
  unfold ProbMem; rw [hB]; exact ⟨_, by simp only [sep_assoc]; rfl⟩

public theorem ds_parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  let a1 := bwenAlign8 ((ng + 1) * 4) / 8
  let a2 := bwenAlign8 (ng * 4) / 8
  let base := 8 + n * p + n + 5 * p
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hlenEq : pws.length = if ng = 0 then base else base + a1 + a2 + ng := by
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := fun hgt => Nat.ne_of_gt hgt h0
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      exact (Nat.eq_of_mul_eq_mul_right (show 0 < 8 by decide)
        (prob_base_mul8 n p ▸ hsz')).symm
    · have hgt : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero h0
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 : bwenAlign8 ((ng + 1) * 4) = a1 * 8 := (bwenAlign8_div8_mul8 _).symm
      have h2 : bwenAlign8 (ng * 4) = a2 * 8 := (bwenAlign8_div8_mul8 _).symm
      change 64 + n * p * 8 + n * 8 + p * 40 + bwenAlign8 ((ng + 1) * 4) +
        bwenAlign8 (ng * 4) + ng * 8 = pws.length * 8 at hsz'
      rw [prob_base_mul8 n p, h1, h2, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsz'
      exact (Nat.eq_of_mul_eq_mul_right (show 0 < 8 by decide) hsz').symm
  have hCoreGe : base ≤ pws.length := by
    by_cases h0 : ng = 0
    · simp only [h0, ↓reduceIte] at hlenEq; exact hlenEq ▸ Nat.le_refl _
    · simp only [h0, ↓reduceIte] at hlenEq
      rw [hlenEq]
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h5p : 8 + n * p + n + p + p + p + p + p = base := by
    dsimp only [base]
    rw [show 5 * p = p + p + p + p + p by
      rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]]
    simp only [Nat.add_assoc]
  have hC5 : 8 + n * p + n + p + p + p + p + p ≤ pws.length := h5p ▸ hCoreGe
  have hC4 := Nat.le_trans (Nat.le_add_right _ p) hC5
  have hC3 := Nat.le_trans (Nat.le_add_right _ p) hC4
  have hC2 := Nat.le_trans (Nat.le_add_right _ p) hC3
  have hC1 := Nat.le_trans (Nat.le_add_right _ p) hC2
  have hC0 := Nat.le_trans (Nat.le_add_right _ p) hC1
  refine ⟨hxW ▸ len_drop_take (Nat.le_trans (Nat.le_add_right _ n) hC0),
    hyW ▸ len_drop_take hC0, hlpW ▸ len_drop_take hC1, hlnW ▸ len_drop_take hC2,
    hrhoW ▸ len_drop_take hC3, hloW ▸ len_drop_take hC4, hhiW ▸ len_drop_take hC5,
    fun hpos _ => ?_⟩
  have hne0 : ng ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne0, ↓reduceIte] at hlenEq
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  have hGwFit : 8 + n * p + n + p + p + p + p + p + a1 + a2 + ng ≤ pws.length := by
    rw [h5p, hlenEq]; exact Nat.le_refl _
  have hGkFit := Nat.le_trans (Nat.le_add_right _ ng) hGwFit
  refine ⟨?_, ?_, hgwW ▸ len_drop_take hGwFit⟩
  · rw [hgpW, List.length_take, unpackU64ToU32_length,
      len_drop_take (Nat.le_trans (Nat.le_add_right _ a2) hGkFit)]
    exact Nat.min_eq_left (le_two_mul_bwenAlign8_div8 (ng + 1))
  · rw [hgkW, List.length_take, unpackU64ToU32_length, len_drop_take hGkFit]
    exact Nat.min_eq_left (le_two_mul_bwenAlign8_div8 ng)

public theorem array_i8_eq_bytes (a : BitVec 64) (xs : List (BitVec 8)) (h : xs.length ≤ 2 ^ 64) :
    array (t := i8) a xs = bytes a (bytesOf (t := i8) xs) := by
  have h1 : i8.bytes * xs.length ≤ 2 ^ 64 := by simpa [i8, Ty.bytes, Ty.size] using h
  funext m; exact propext ⟨fun hm => (array_eq_bytesOf (t := i8) a xs h1 hm).symm,
    fun hm => by rw [bytes] at hm; rw [← hm]; exact array_bytes (t := i8) a xs h1⟩

public theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    bytes a bs = array (t := i8) a (bs.map UInt8.toBitVec) := by
  rw [array_i8_eq_bytes a (bs.map UInt8.toBitVec) (by simpa using h), bytesOf_i8_map_toBitVec]

/-! ## 2. Worker Mode Sub-Slices (`col_mode` & `group_mode`) -/

private c0_subexpr! dsWorkerColSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_call, to_jnz, jnzT,
   to_jnz, jnzT]

private c0_subexpr! dsWorkerGrpSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_call, to_jnz, jnzT,
   to_jnz, jnzF]

private theorem ds_worker_col_mode_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr workPtr wlen sStart sEnd radHi modeFlag : BitVec 64} {doScr : Bool}
    {pb rb wb : List UInt8} {pws rws wws reqHdr betaWs thetaWs s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hwlen : wlen.toNat = wb.length) (hwwsL : 8 * wws.length = wb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hpwsB : bytes64 pws = pb) (hrwsB : bytes64 rws = rb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (rws.drop 4).take ps1.p.toNat)
    (hthetaEq : thetaWs = (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hs0 : sStart = rws.getD 0 0#64) (hs1 : sEnd = rws.getD 1 0#64)
    (hfl : modeFlag = (rws.getD 2 0#64 &&& 1#64)) (hMode1 : modeFlag = 1#64)
    (hsLt : sStart.toNat < sEnd.toNat)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpCV1 : out1.pCacheVlo = 0#64) (hpCV2 : out1.pCacheVhi = 0#64)
    (hpCN : out1.pCacheCn = 0#64) (hpScr : out1.pScreenOut = 0#64)
    (hReqSplit : bytes reqPtr rb =
      (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
       array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs))
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
          array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') →
        Q (rc, ()) m')
    (hm4 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
        array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenDsOutMem (workPtr + 168#64) out1 ⋆ array64 (workPtr + 336#64) s4_0 ⋆
        array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail) m4) :
    wp Γ Q X (dsWorkerColSub workPtr wlen 400#64 (workPtr + 64#64) (workPtr + 168#64) ps1.p
      sStart sEnd radHi modeFlag doScr (reqPtr + 32#64) (reqPtr + 32#64 + ps1.p * 8#64)) m4 := by
  unfold dsWorkerColSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  refine wp_step_grp0 (fun mF => mF = m4) (fun Jbad hJbad => ?_) (fun _ mF hmF => by
    subst hmF; rw [array64_8_split7] at hm4
    ffocus [cell64 (workPtr + 56#64) _] at hm4 as (Rj, hRj)
    sym => fsteps; tactic =>
      refine apply_at_mem (P := cell64 (workPtr + 56#64) bwenErrBadBuf ⋆ Rj) (fun m' hm' => by
        rw [hRj] at hm'
        refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
          out1 s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL ?_
        rw [array64_8_split7]; exact fperm% hm') ?_
      dsimp only [bwenErrBadBuf]; fperm!)
  obtain ⟨Rpm0, hRpm0⟩ := probMem_head3_cells workPtr ps1 pbuf
  obtain ⟨Rpm, hm4U⟩ : ∃ Rpm, (cell64 (workPtr + 80#64) ps1.nGroups ⋆ Rpm) m4 := by
    rw [hRpm0] at hm4; fperm hm4
  sym =>
    fsteps_nogrp
    · tactic => exact rfl
    · tactic => exact rfl
    · ftactic =>
        have hng0 : ps1.nGroups = 0#64 := by assumption
        have hsEndLeP : sEnd.toNat ≤ ps1.p.toNat := Nat.le_of_not_lt (by assumption)
        clear hm4U Rpm hRpm0 Rpm0
        sym =>
          fstep
          ftactic =>
            have hJslice : ∀ (outS : BwenDsOutStruct) (scrBs : List (BitVec 8))
                (tailRest : List (BitVec 64)) (mS : Mem 64),
                outS.inv_1mc_hi = out1.inv_1mc_hi → outS.ct_hi = out1.ct_hi →
                outS.eta_n = out1.eta_n → outS.pS4 = workPtr + 336#64 →
                outS.pA2_4 = workPtr + 368#64 → outS.pCacheVlo = 0#64 →
                outS.pCacheVhi = 0#64 → outS.pCacheCn = 0#64 →
                (outS.pScreenOut ≠ 0#64 →
                  outS.screenBase = sStart ∧ sEnd.toNat - sStart.toNat ≤ scrBs.length ∧
                  outS.pScreenOut = workPtr + 400#64 ∧ scrBs.length % 8 = 0 ∧
                  scrBs.length / 8 + tailRest.length = wws.length - 50) →
                (outS.pScreenOut = 0#64 → tailRest = tailW) →
                (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                  array64 (reqPtr + 32#64) betaWs ⋆
                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                    bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outS ⋆
                  DsAuxMem outS ⟨s4_0, a2_0, [], [], [], scrBs⟩ ⋆
                  array64 (workPtr + 400#64 +
                    BitVec.ofNat 64 (if outS.pScreenOut = 0#64 then 0 else scrBs.length)) tailRest ⋆
                  Rtail) mS → J () mS := by
              intro outS scrBs tailRest mS h1 h2 h3 hs4p ha2p hc1 hc2 hc3 hscrNe hscrEq hmS
              apply hJ () mS
              have hCtxS : DualCtxSound ps1.n.toNat thetaWs outS := by
                have := hCtx; unfold DualCtxSound at this ⊢; rwa [← h1, ← h2, ← h3] at this
              sym =>
                fsteps_nogrp
                ftactic =>
                  let Rsl : Mem 64 → Prop := array64 reqPtr reqHdr ⋆
                    array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf] ⋆ array64 (workPtr + 400#64 +
                        BitVec.ofNat 64 (if outS.pScreenOut = 0#64 then 0 else scrBs.length))
                      tailRest ⋆ Rtail
                  refine head_wp_call
                    (vs := (workPtr + 64#64, sStart, sEnd, reqPtr + 32#64,
                      reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                    (hBwenSlice (workPtr + 64#64, sStart, sEnd, reqPtr + 32#64,
                      reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ()) mS _ X
                      ⟨ps1, pbuf, betaWs, thetaWs, outS, ⟨s4_0, a2_0, [], [], [], scrBs⟩, Rsl,
                       fperm% [Rsl] hmS, hMeta, hCtxS, hbetaL, Nat.le_of_lt hsLt, hsEndLeP,
                       hs4L0, ha2L0, fun hne => absurd hc1 hne,
                       fun hne => let ⟨hb, hl, _⟩ := hscrNe hne
                         ⟨by rw [hb]; exact Nat.le_refl _, by rw [hb]; exact hl⟩,
                       fun okB out2 ab2 m5 hme2 hs42 ha22 _ _ _ hscrL2 hm5 hokB => ?_⟩)
                  obtain ⟨tail', htail'L, hm5J⟩ : ∃ tail' : List (BitVec 64),
                      tail'.length = wws.length - 50 ∧
                      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                          bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) out2 ⋆
                        array64 (workPtr + 336#64) ab2.s4Ws ⋆ array64 (workPtr + 368#64) ab2.a2Ws ⋆
                        array64 (workPtr + 400#64) tail' ⋆ Rtail) m5 := by
                    dsimp only [Rsl] at hm5
                    have hc0' : out2.pCacheVlo = 0#64 := hme2.2.2.2.2.2.1.trans hc1
                    by_cases hs0' : outS.pScreenOut = 0#64
                    · have hs0'' : out2.pScreenOut = 0#64 := hme2.2.2.2.2.2.2.2.2.1.trans hs0'
                      unfold DsAuxMem at hm5
                      simp only [hs0', hs0'', hc0', ↓reduceIte, sep_emp, BitVec.add_zero] at hm5
                      rw [hme2.2.2.2.1, hs4p, hme2.2.2.2.2.1, ha2p, hscrEq hs0'] at hm5
                      exact ⟨tailW, htailL, fperm% hm5⟩
                    · obtain ⟨_, _, hpEq, hmod8, hsumL⟩ := hscrNe hs0'
                      have hsNe' : out2.pScreenOut ≠ 0#64 := fun h =>
                        hs0' (hme2.2.2.2.2.2.2.2.2.1.symm.trans h)
                      have hscrEq8 : 8 * (scrBs.length / 8) = scrBs.length :=
                        mul8_div8_of_mod8 hmod8
                      have hscrLeWb : scrBs.length ≤ wb.length := by
                        rw [← hscrEq8, ← hwwsL]
                        exact Nat.mul_le_mul_left 8
                          (Nat.le_trans (Nat.le_add_right _ tailRest.length)
                            (hsumL ▸ Nat.sub_le _ _))
                      have hsc64 : ab2.scrBs.length ≤ 2 ^ 64 :=
                        hscrL2 ▸ Nat.le_trans hscrLeWb (le_pow64_of_lt60 hwb60)
                      obtain ⟨scrWs, hscrWsL, hscrWsB⟩ :=
                        GrindCheckers.Common.exists_words64 (scrBs.length / 8)
                          (bytesOf (t := i8) ab2.scrBs) (by rw [bytesOf_i8_length, hscrL2, hscrEq8])
                      unfold DsAuxMem at hm5
                      simp only [hs0', hsNe', hc0', ↓reduceIte, sep_emp] at hm5
                      rw [hme2.2.2.2.1, hs4p, hme2.2.2.2.2.1, ha2p,
                        hme2.2.2.2.2.2.2.2.2.1, hpEq, array_i8_eq_bytes _ ab2.scrBs hsc64,
                        ← hscrWsB, ← array64_eq_bytes _ scrWs
                          (by rw [hscrWsL, hscrEq8]; exact hscrL2 ▸ hsc64)] at hm5
                      refine ⟨scrWs ++ tailRest, by rw [List.length_append, hscrWsL]; exact hsumL,
                        ?_⟩
                      rw [array64_append (workPtr + 400#64) scrWs tailRest,
                        show 8 * scrWs.length = scrBs.length by rw [hscrWsL, hscrEq8]]
                      exact fperm% hm5
                  clear hm5; rw [dsOutMem_split_cells] at hm5J
                  cases okB
                  · rw [array64_8_split7] at hm5J
                    ffocus [cell64 (workPtr + 56#64) _, cell64 (workPtr + 328#64) _] at hm5J
                      as (Rwr, hRwr)
                    sym =>
                      fsteps; tactic =>
                        refine apply_at_mem (P := cell64 (workPtr + 56#64) out2.errCode ⋆
                            cell64 (workPtr + 328#64) out2.errCode ⋆ Rwr) (fun m' hmOut => by
                          rw [hRwr] at hmOut
                          refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                            out2.errCode] out2 ab2.s4Ws ab2.a2Ws tail' m' rfl hs42 ha22 htail'L ?_
                          rw [array64_8_split7, dsOutMem_split_cells]; exact fperm% hmOut) ?_
                        fperm!
                  obtain ⟨hConj2F, hReg2F, hColsB, hSliceB⟩ := hokB rfl
                  rw [array64_8_cells] at hm5J
                  ffocus [cell64 workPtr _, cell64 (workPtr + 8#64) _, cell64 (workPtr + 16#64) _,
                    cell64 (workPtr + 24#64) _, cell64 (workPtr + 32#64) _,
                    cell64 (workPtr + 40#64) _, cell64 (workPtr + 48#64) _,
                    cell64 (workPtr + 56#64) _, cell64 (workPtr + 240#64) _,
                    cell64 (workPtr + 248#64) _, cell64 (workPtr + 320#64) _] at hm5J
                    as (Rwr, hRwr)
                  let hdrOk : List (BitVec 64) :=
                    [1#64, sStart, sEnd, modeFlag, out2.partial_conj_hi,
                     out2.partial_reg_hi, out2.screenedCount, bwenErrOk]
                  sym =>
                    fsteps; tactic =>
                      refine apply_at_mem (P := cell64 workPtr 1#64 ⋆
                          cell64 (workPtr + 8#64) sStart ⋆ cell64 (workPtr + 16#64) sEnd ⋆
                          cell64 (workPtr + 24#64) modeFlag ⋆
                          cell64 (workPtr + 32#64) out2.partial_conj_hi ⋆
                          cell64 (workPtr + 40#64) out2.partial_reg_hi ⋆
                          cell64 (workPtr + 48#64) out2.screenedCount ⋆
                          cell64 (workPtr + 56#64) bwenErrOk ⋆
                          cell64 (workPtr + 240#64) out2.partial_conj_hi ⋆
                          cell64 (workPtr + 248#64) out2.partial_reg_hi ⋆
                          cell64 (workPtr + 320#64) out2.screenedCount ⋆ Rwr) (fun mW hmW => by
                        rw [hRwr] at hmW
                        have hm5W : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
                            array64 workPtr hdrOk ⋆ BwenDsOutMem (workPtr + 168#64) out2 ⋆
                            array64 (workPtr + 336#64) ab2.s4Ws ⋆
                            array64 (workPtr + 368#64) ab2.a2Ws ⋆
                            array64 (workPtr + 400#64) tail' ⋆ Rtail) mW := by
                          dsimp only [hdrOk]
                          rw [hReqSplit, array64_8_cells, dsOutMem_split_cells]; exact fperm% hmW
                        obtain ⟨wb', hl', htk64, hm'⟩ :=
                          hBackAll hdrOk out2 ab2.s4Ws ab2.a2Ws tail' mW rfl hs42 ha22 htail'L hm5W
                        exact hQ 1#64 wb' mW hl' (Or.inr rfl) hm' fun _ =>
                          ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                           ⟨1#64, sStart, sEnd, modeFlag, out2.partial_conj_hi,
                            out2.partial_reg_hi, out2.screenedCount, bwenErrOk⟩,
                           hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, hrwsEq,
                           rfl, rfl, hs0, hs1, hfl, hsLt, hConj2F, hReg2F, hthetaEq ▸ hCtx.2.1,
                           Or.inl ⟨hMode1, hng0, hsEndLeP, hbetaEq ▸ hColsB,
                             hbetaEq ▸ hthetaEq ▸ hSliceB⟩⟩) ?_
                      dsimp only [bwenErrOk]; fperm!
            clear hJ
            by_cases hds : doScr = true
            · subst hds; rw [dsOutMem_split_cells] at hm4
              ffocus [cell64 (workPtr + 192#64) _, cell64 (workPtr + 296#64) _,
                cell64 (workPtr + 304#64) _] at hm4 as (Rscr, hRscr)
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [hRscr] at hm4
                    refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf] out1 s4_0 a2_0 tailW m4 rfl hs4L0 ha2L0 htailL ?_
                    rw [dsOutMem_split_cells]; exact fperm% hm4
                · tactic =>
                    let outS : BwenDsOutStruct := { out1 with
                      pScreenOut := workPtr + 400#64, screenBase := sStart, rad_hi := radHi }
                    let scrBytes : Nat := bwenAlign8 (sEnd.toNat - sStart.toNat)
                    let scrW : Nat := scrBytes / 8
                    have hsubLeM : sEnd.toNat - sStart.toNat ≤ bwenMaxDim :=
                      Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hsEndLeP hpM)
                    have hscrFit : scrW ≤ tailW.length := by
                      have hle : ¬(wlen.toNat <
                        (400#64 + ((sEnd - sStart + 7#64) &&& ~~~(7 : BitVec 64))).toNat) := by
                          assumption
                      have hsub : (sEnd - sStart).toNat = sEnd.toNat - sStart.toNat :=
                        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hsLt))
                      have hal := bwenDsAlign8_bv_eq (sEnd - sStart)
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hsub ▸ hsubLeM) 7) (by decide))
                      rw [hsub] at hal
                      have hadd400 : (400#64 +
                          ((sEnd - sStart + 7#64) &&& ~~~(7 : BitVec 64))).toNat =
                          400 + scrBytes := by
                        have hlt64 : 400 + scrBytes < 2 ^ 64 := Nat.lt_of_le_of_lt
                          (Nat.add_le_add_left (Nat.le_trans (bwenAlign8_le_add7 _)
                            (Nat.add_le_add_right hsubLeM 7)) 400) (by decide)
                        rw [bv64_add_toNat 400#64 _ (by rw [hal]; exact hlt64), hal]; rfl
                      rw [hadd400] at hle
                      have hge : 8 * (50 + scrW) ≤ 8 * wws.length := by
                        rw [Nat.mul_add, bwenAlign8_mul_div8, hwwsL, ← hwlen]
                        exact Nat.le_of_not_lt hle
                      rw [htailL]; exact Nat.le_sub_of_add_le' (le_of_mul8_le hge)
                    let scrBs : List (BitVec 8) := (bytes64 (tailW.take scrW)).map UInt8.toBitVec
                    have hscrBsL : scrBs.length = scrBytes := by
                      simp only [scrBs, List.length_map, bytes64_length_ds, List.length_take,
                        Nat.min_eq_left hscrFit]
                      exact bwenAlign8_mul_div8 _
                    refine apply_at_mem (P := cell64 (workPtr + 192#64) radHi ⋆
                        cell64 (workPtr + 296#64) (workPtr + 400#64) ⋆
                        cell64 (workPtr + 304#64) sStart ⋆ Rscr) (fun m' hmOutS2 => by
                      rw [hRscr] at hmOutS2
                      have hmOutS : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                          array64 (reqPtr + 32#64) betaWs ⋆
                          array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                          array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                            bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outS ⋆
                          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                          array64 (workPtr + 400#64) tailW ⋆ Rtail) m' := by
                        rw [dsOutMem_split_cells]; exact fperm% [outS] hmOutS2
                      by_cases hp0 : workPtr + 400#64 = 0#64
                      · refine hJslice outS [] tailW m' rfl rfl rfl hpS4 hpA2 hpCV1 hpCV2 hpCN
                          (fun hne => absurd hp0 hne) (fun _ => rfl) ?_
                        have hps0 : outS.pScreenOut = 0#64 := hp0
                        have hcv0 : outS.pCacheVlo = 0#64 := hpCV1
                        unfold DsAuxMem
                        simp only [hcv0, hps0, ↓reduceIte, sep_emp, BitVec.add_zero]
                        rw [hpS4, hpA2]; exact fperm% hmOutS
                      · have hpNe : outS.pScreenOut ≠ 0#64 := hp0
                        have h8take : 8 * (tailW.take scrW).length ≤ 2 ^ 64 := by
                          rw [List.length_take, Nat.min_eq_left hscrFit, bwenAlign8_mul_div8]
                          exact Nat.le_trans (bwenAlign8_le_add7 _)
                            (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsubLeM 7)
                              (by decide)))
                        refine hJslice outS scrBs (tailW.drop scrW) m' rfl rfl rfl
                          hpS4 hpA2 hpCV1 hpCV2 hpCN
                          (fun _ => ⟨rfl, hscrBsL ▸ bwenAlign8_ge _, rfl,
                            hscrBsL ▸ bwenAlign8_mod8 _,
                            by rw [hscrBsL, List.length_drop, htailL]
                               exact Nat.add_sub_of_le (htailL ▸ hscrFit)⟩)
                          (fun h0 => absurd h0 hp0) ?_
                        have hcv0 : outS.pCacheVlo = 0#64 := hpCV1
                        unfold DsAuxMem; simp only [hcv0, hpNe, ↓reduceIte, sep_emp]
                        rw [hpS4, hpA2]
                        rw [array64_split_at (workPtr + 400#64) tailW scrW hscrFit,
                          array64_eq_bytes _ (tailW.take scrW) h8take,
                          bytes_eq_array_i8 _ _ (by rw [bytes64_length_ds]; exact h8take),
                          bwenAlign8_mul_div8] at hmOutS
                        rw [hscrBsL]; exact fperm% [outS, scrBs] hmOutS) ?_
                    fperm!
            · have hdsF : doScr = false := Bool.eq_false_iff.mpr hds
              subst hdsF
              sym =>
                fsteps_nogrp
                tactic =>
                  refine hJslice out1 [] tailW m4 rfl rfl rfl hpS4 hpA2 hpCV1 hpCV2 hpCN
                    (fun hne => absurd hpScr hne) (fun _ => rfl) ?_
                  unfold DsAuxMem; simp only [hpCV1, hpScr, ↓reduceIte, sep_emp, BitVec.add_zero]
                  rw [hpS4, hpA2]; exact fperm% hm4

private theorem ds_worker_grp_mode_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr workPtr sStart sEnd modeFlag : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws reqHdr betaWs thetaWs s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hpwsB : bytes64 pws = pb) (hrwsB : bytes64 rws = rb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (rws.drop 4).take ps1.p.toNat)
    (hthetaEq : thetaWs = (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hs0 : sStart = rws.getD 0 0#64) (hs1 : sEnd = rws.getD 1 0#64)
    (hfl : modeFlag = (rws.getD 2 0#64 &&& 1#64)) (hMode0 : modeFlag = 0#64)
    (hsLt : sStart.toNat < sEnd.toNat)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpCV1 : out1.pCacheVlo = 0#64) (hpScr : out1.pScreenOut = 0#64)
    (hReqSplit : bytes reqPtr rb =
      (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
       array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs))
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
          array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') →
        Q (rc, ()) m')
    (hm4 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
        array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenDsOutMem (workPtr + 168#64) out1 ⋆ array64 (workPtr + 336#64) s4_0 ⋆
        array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail) m4) :
    wp Γ Q X (dsWorkerGrpSub workPtr (workPtr + 64#64) (workPtr + 168#64)
      sStart sEnd modeFlag (reqPtr + 32#64) (reqPtr + 32#64 + ps1.p * 8#64)) m4 := by
  unfold dsWorkerGrpSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  obtain ⟨Rpm0, hRpm0⟩ := probMem_head3_cells workPtr ps1 pbuf
  obtain ⟨Rpm, hm4U⟩ : ∃ Rpm, (cell64 (workPtr + 80#64) ps1.nGroups ⋆ Rpm) m4 := by
    rw [hRpm0] at hm4; fperm hm4
  sym =>
    fstep
    ftactic =>
      have hJng : ∀ ngBv : BitVec 64, ngBv.toNat = psEffNg ps1 → J (ngBv, ()) m4 := by
        intro ngBv hngN
        apply hJ (ngBv, ()) m4; clear hm4U Rpm hRpm0 Rpm0
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [array64_8_split7] at hm4
              ffocus [cell64 (workPtr + 56#64) _] at hm4 as (Rj, hRj)
              sym => fsteps; tactic =>
                refine apply_at_mem (P := cell64 (workPtr + 56#64) bwenErrBadBuf ⋆ Rj)
                  (fun m' hm' => by
                    rw [hRj] at hm'
                    refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf] out1 s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL ?_
                    rw [array64_8_split7]; exact fperm% hm') ?_
                dsimp only [bwenErrBadBuf]; fperm!
          · ftactic =>
              have hsEndNg : sEnd.toNat ≤ psEffNg ps1 := hngN ▸ Nat.le_of_not_lt (by assumption)
              refine wp_loop_inv (ts := [f64, f64, i64])
                (fun (totConj, totReg, g, ()) mG =>
                  sStart.toNat ≤ g.toNat ∧ g.toNat ≤ sEnd.toNat ∧
                  f64IsFinite totConj = true ∧ f64IsFinite totReg = true ∧
                  (∀ gc : Nat, sStart.toNat ≤ gc → gc < g.toNat →
                    ∀ j : Nat, psGrpStart ps1 pbuf gc ≤ j → j < psGrpEnd ps1 pbuf gc →
                      ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
                      ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
                  (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
                    GroupSliceCertified P betaWs thetaWs sStart.toNat g.toNat totConj totReg) ∧
                  ∃ (outG : BwenDsOutStruct) (s4G a2G : List (BitVec 64)),
                    DsOutMetaEq outG out1 ∧ s4G.length = 4 ∧ a2G.length = 4 ∧
                    (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                      array64 (reqPtr + 32#64) betaWs ⋆
                      array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outG ⋆
                      array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) mG)
                (fun (_, _, g, ()) _ => sEnd.toNat - g.toNat)
                (fun Jg hJg => by
                  sym => fsteps_nogrp; tactic =>
                    have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                    refine ⟨Nat.le_refl _, Nat.le_of_lt hsLt, f64IsFinite_zero, f64IsFinite_zero,
                      fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), fun P _ =>
                        ⟨f64IsFinite_zero, f64IsFinite_zero,
                         ⟨fun _ => 0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
                           by rw [rangeSum_empty, hz0]; decide⟩,
                         ⟨fun _ => 0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
                           by rw [rangeSum_empty, hz0]; decide⟩⟩,
                      out1, s4_0, a2_0, dsOutMetaEq_refl' out1, hs4L0, ha2L0, hm4⟩)
                (fun Jg (totConj, totReg, g, ()) mG hinvG ihG => ?_)
              rcases hinvG with ⟨hgLo, hgHi, htcF, htrF, hColsG, hGrpCert,
                outG, s4G, a2G, hmeG, hs4G, ha2G, hmG⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hgLt : g.toNat < sEnd.toNat := by assumption
                    have hCtxG : DualCtxSound ps1.n.toNat thetaWs outG := by
                      have := hCtx; unfold DualCtxSound at this ⊢
                      rwa [← hmeG.1, ← hmeG.2.1, ← hmeG.2.2.1] at this
                    have hmAuxG : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        BwenDsOutMem (workPtr + 168#64) outG ⋆
                        DsAuxMem outG ⟨s4G, a2G, [], [], [], []⟩ ⋆
                        (array64 reqPtr reqHdr ⋆ array64 workPtr [0#64, 0#64, 0#64, 0#64,
                           ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
                         array64 (workPtr + 400#64) tailW ⋆ Rtail)) mG := by
                      unfold DsAuxMem
                      rw [hmeG.2.2.2.1, hmeG.2.2.2.2.1, hmeG.2.2.2.2.2.1,
                        hmeG.2.2.2.2.2.2.2.2.1, hpS4, hpA2, hpCV1, hpScr]
                      simp only [↓reduceIte, sep_emp]; exact fperm% hmG
                    refine head_wp_call
                      (vs := (workPtr + 64#64, g, reqPtr + 32#64,
                        reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                      (hGrpEval (workPtr + 64#64, g, reqPtr + 32#64,
                        reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ()) mG _ X
                        ⟨ps1, pbuf, betaWs, thetaWs, outG, ⟨s4G, a2G, [], [], [], []⟩, _, hmAuxG,
                         hMeta, hCtxG, hbetaL, Nat.lt_of_lt_of_le hgLt hsEndNg,
                         hmeG.2.2.2.2.2.2.2.2.1.trans hpScr, hs4G, ha2G,
                         fun hne => absurd (hmeG.2.2.2.2.2.1.trans hpCV1) hne,
                         fun okG outG2 abG2 mG2 hmeG2 hs4G2 ha2G2 _ _ _ _ hmG2 hokG => ?_⟩)
                    have hmeG21 : DsOutMetaEq outG2 out1 := dsOutMetaEq_trans' hmeG2 hmeG
                    have hmG2Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                          bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outG2 ⋆
                        array64 (workPtr + 336#64) abG2.s4Ws ⋆
                        array64 (workPtr + 368#64) abG2.a2Ws ⋆
                        array64 (workPtr + 400#64) tailW ⋆ Rtail) mG2 := by
                      unfold DsAuxMem at hmG2
                      rw [hmeG21.2.2.2.1, hmeG21.2.2.2.2.1, hmeG21.2.2.2.2.2.1,
                        hmeG21.2.2.2.2.2.2.2.2.1, hpS4, hpA2, hpCV1, hpScr] at hmG2
                      simp only [↓reduceIte, sep_emp] at hmG2; exact fperm% hmG2
                    clear hmG2
                    cases okG
                    · rw [array64_8_split7, dsOutMem_split_cells] at hmG2Flat
                      ffocus [cell64 (workPtr + 56#64) _, cell64 (workPtr + 328#64) _] at hmG2Flat
                        as (Rg2, hRg2)
                      sym =>
                        fsteps; tactic =>
                          refine apply_at_mem (P := cell64 (workPtr + 56#64) outG2.errCode ⋆
                              cell64 (workPtr + 328#64) outG2.errCode ⋆ Rg2) (fun m' hmOut => by
                            rw [hRg2] at hmOut
                            refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                              outG2.errCode] outG2 abG2.s4Ws abG2.a2Ws tailW m' rfl hs4G2 ha2G2
                              htailL ?_
                            rw [array64_8_split7, dsOutMem_split_cells]; exact fperm% hmOut) ?_
                          fperm!
                    obtain ⟨hColsStep, hGrpStep⟩ := hokG rfl
                    have hg1 := bv64_add1_toNat g (Nat.lt_of_le_of_lt hgLt sEnd.isLt)
                    obtain ⟨Rg2r, hmG2Rd⟩ : ∃ Rg2r,
                        (cell64 (workPtr + 240#64) outG2.partial_conj_hi ⋆
                         cell64 (workPtr + 248#64) outG2.partial_reg_hi ⋆ Rg2r) mG2 := by
                      rw [dsOutMem_split_cells] at hmG2Flat; fperm hmG2Flat
                    sym =>
                      fsteps_nogrp
                      fcall hAddHi; rename_i conjN hConjN
                      fsteps_nogrp
                      fcall hAddHi; rename_i regN hRegN
                      ftactic =>
                        clear hmG2Rd Rg2r
                        refine wp_step_grp0 (fun mF => mF = mG2) (fun Jnf hJnf => ?_)
                          (fun _ mF hmF => by
                            subst hmF; rw [array64_8_split7] at hmG2Flat
                            ffocus [cell64 (workPtr + 56#64) _] at hmG2Flat as (Rnf, hRnf)
                            sym => fsteps; tactic =>
                              refine apply_at_mem
                                (P := cell64 (workPtr + 56#64) bwenErrDualNonfin ⋆ Rnf)
                                (fun m' hmOut => by
                                  rw [hRnf] at hmOut
                                  refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits,
                                    0#64, bwenErrDualNonfin] outG2 abG2.s4Ws abG2.a2Ws tailW m' rfl
                                    hs4G2 ha2G2 htailL ?_
                                  rw [array64_8_split7]; exact fperm% hmOut) ?_
                              dsimp only [bwenErrDualNonfin]; fperm!)
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hg1]; exact Nat.sub_succ_lt_self sEnd.toNat g.toNat hgLt
                          · tactic =>
                              have hcnF : f64IsFinite conjN = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hrnF : f64IsFinite regN = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              refine ⟨by rw [hg1]; exact Nat.le_trans hgLo (Nat.le_succ _),
                                by rw [hg1]; exact hgLt, hcnF, hrnF,
                                fun gc hgc1 hgc2 j hj1 hj2 => ?_, fun P hVal => ?_,
                                outG2, abG2.s4Ws, abG2.a2Ws, hmeG21, hs4G2, ha2G2, hmG2Flat⟩
                              · rw [hg1] at hgc2
                                by_cases hlt : gc < g.toNat
                                · exact hColsG gc hgc1 hlt j hj1 hj2
                                · have heq : gc = g.toNat :=
                                    Nat.le_antisymm (Nat.le_of_lt_succ hgc2) (Nat.le_of_not_lt hlt)
                                  subst heq; exact hColsStep j hj1 hj2
                              · obtain ⟨_, _, haddC⟩ := hConjN hcnF
                                obtain ⟨_, _, haddR⟩ := hRegN hrnF
                                obtain ⟨_, _, ⟨cP, hcbP, hscP⟩, ⟨sP, hsNB, hsR⟩⟩ := hGrpCert P hVal
                                have hgP : g.toNat < P.effNg :=
                                  psEffNg_eq_of_val hVal ▸ Nat.lt_of_lt_of_le hgLt hsEndNg
                                obtain ⟨_, _, hcbG, sG, hsGnn, hsGsq, hbpG⟩ := hGrpStep P hVal hgP
                                let cN : Fin P.effNg → Rat := fun k =>
                                  if k.val = g.toNat then f64ValRat outG2.partial_conj_hi else cP k
                                let sN : Fin P.effNg → Rat := fun k =>
                                  if k.val = g.toNat then sG else sP k
                                refine ⟨hcnF, hrnF, ⟨cN, fun k hk1 hk2 => ?_, ?_⟩,
                                  ⟨sN, fun k hk1 hk2 => ?_, ?_⟩⟩
                                · rw [hg1] at hk2; dsimp only [cN]
                                  by_cases heq : k.val = g.toNat
                                  · simp only [heq, ↓reduceIte]
                                    rw [← (Fin.ext heq.symm : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k)]
                                    exact hcbG
                                  · simp only [heq, ↓reduceIte]
                                    exact hcbP k hk1
                                      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) heq)
                                · rw [hg1]; dsimp only [cN]
                                  rw [rangeSum_update (p := P.effNg) hgLo hgP cP _]
                                  exact Rat.le_trans (Rat.add_le_add_right.mpr hscP) haddC
                                · rw [hg1] at hk2; dsimp only [sN]
                                  by_cases heq : k.val = g.toNat
                                  · simp only [heq, ↓reduceIte]
                                    rw [← (Fin.ext heq.symm : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k)]
                                    exact ⟨hsGnn, hsGsq⟩
                                  · simp only [heq, ↓reduceIte]
                                    exact hsNB k hk1
                                      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) heq)
                                · rw [hg1, rangeSum_step (p := P.effNg) hgLo hgP]
                                  have hcongr : rangeSum sStart.toNat g.toNat (fun k =>
                                      P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64))
                                        (sN k)) = rangeSum sStart.toNat g.toNat (fun k =>
                                      P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64))
                                        (sP k)) :=
                                    rangeSum_congr fun k _ hk2 => by
                                      dsimp only [sN]; simp [Nat.ne_of_lt hk2]
                                  rw [hcongr]; dsimp only [sN]; simp only [↓reduceIte]
                                  exact Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr hsR)
                                    (Rat.add_le_add_left.mpr hbpG)) haddR
                          · tactic => exact rfl
                          · tactic => exact rfl
                · ftactic =>
                    have hgEq : g.toNat = sEnd.toNat :=
                      Nat.le_antisymm hgHi (Nat.le_of_not_lt (by assumption))
                    rw [array64_8_cells] at hmG
                    ffocus [cell64 workPtr _, cell64 (workPtr + 8#64) _, cell64 (workPtr + 16#64) _,
                      cell64 (workPtr + 24#64) _, cell64 (workPtr + 32#64) _,
                      cell64 (workPtr + 40#64) _, cell64 (workPtr + 48#64) _,
                      cell64 (workPtr + 56#64) _] at hmG as (Rexit, hRexit)
                    let hdrOk : List (BitVec 64) :=
                      [1#64, sStart, sEnd, modeFlag, totConj, totReg, 0#64, bwenErrOk]
                    sym => fsteps; tactic =>
                      refine apply_at_mem (P := cell64 workPtr 1#64 ⋆
                          cell64 (workPtr + 8#64) sStart ⋆ cell64 (workPtr + 16#64) sEnd ⋆
                          cell64 (workPtr + 24#64) modeFlag ⋆ cell64 (workPtr + 32#64) totConj ⋆
                          cell64 (workPtr + 40#64) totReg ⋆ cell64 (workPtr + 48#64) 0#64 ⋆
                          cell64 (workPtr + 56#64) bwenErrOk ⋆ Rexit) (fun mW hmW => by
                        rw [hRexit] at hmW
                        have hmGW : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
                            array64 workPtr hdrOk ⋆ BwenDsOutMem (workPtr + 168#64) outG ⋆
                            array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
                            array64 (workPtr + 400#64) tailW ⋆ Rtail) mW := by
                          dsimp only [hdrOk]; rw [hReqSplit, array64_8_cells]; exact fperm% hmW
                        obtain ⟨wb', hl', htk64, hm'⟩ :=
                          hBackAll hdrOk outG s4G a2G tailW mW rfl hs4G ha2G htailL hmGW
                        exact hQ 1#64 wb' mW hl' (Or.inr rfl) hm' fun _ =>
                          ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                           ⟨1#64, sStart, sEnd, modeFlag, totConj, totReg, 0#64, bwenErrOk⟩,
                           hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, hrwsEq,
                           rfl, rfl, hs0, hs1, hfl, hsLt, htcF, htrF, hthetaEq ▸ hCtx.2.1,
                           Or.inr ⟨hMode0, hsEndNg,
                             fun gc h1 h2 => hbetaEq ▸ hColsG gc h1 (hgEq.symm ▸ h2),
                             fun P hVal => hbetaEq ▸ hthetaEq ▸ (hgEq ▸ hGrpCert P hVal)⟩⟩) ?_
                      dsimp only [bwenErrOk]; fperm!
      clear hJ
      sym =>
        fsteps_nogrp
        · tactic =>
            have h0 : ps1.nGroups = 0#64 := by assumption
            unfold psEffNg; simp [h0]
        · tactic =>
            have hne : ps1.nGroups ≠ 0#64 := by assumption
            have hneN : ps1.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
            have hF : (ps1.nGroups.toNat == 0) = false := beq_false_of_ne hneN
            unfold psEffNg; simp [hF]

/-! ## 3. Entry Slices (`dsWorkerOutInitSlice`, `dsWorkerEntrySlice`) &
`bwen_dual_shard_worker_bytes_wp` -/

private c0_subexpr_slice! dsWorkerOutInitSlice from bwen_dual_shard_worker_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_group 1]]

private c0_subexpr_slice! dsWorkerEntrySlice from bwen_dual_shard_worker_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF]]

private c0_subexpr! dsWorkerPostParseSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group]

private theorem dsWorkerSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_worker_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsWorkerEntrySlice p0 p2 p3 p4 p5 (fun fixedSz =>
        dsWorkerOutInitSlice p4 (fun probOut outOut =>
          dsWorkerPostParseSub p0 p1 p2 p3 p4 p5 fixedSz probOut outOut)) := rfl

private theorem ds_worker_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m8 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m8)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsWorkerOutInitSlice workPtr k) m8 := by
  unfold dsWorkerOutInitSlice
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk }
  rw [dsOutMem_split_cells] at hm
  ffocus [cell64 (workPtr + 192#64) _, cell64 (workPtr + 256#64) _, cell64 (workPtr + 264#64) _,
    cell64 (workPtr + 272#64) _, cell64 (workPtr + 280#64) _, cell64 (workPtr + 288#64) _,
    cell64 (workPtr + 296#64) _, cell64 (workPtr + 304#64) _, cell64 (workPtr + 320#64) _,
    cell64 (workPtr + 328#64) _] at hm as (Rf, hRf)
  sym =>
    fsteps_nogrp
    tactic =>
      refine hK _ (apply_at_mem (P := cell64 (workPtr + 192#64) ivPInfBits ⋆
          cell64 (workPtr + 256#64) (workPtr + 336#64) ⋆
          cell64 (workPtr + 264#64) (workPtr + 368#64) ⋆
          cell64 (workPtr + 272#64) 0#64 ⋆ cell64 (workPtr + 280#64) 0#64 ⋆
          cell64 (workPtr + 288#64) 0#64 ⋆ cell64 (workPtr + 296#64) 0#64 ⋆
          cell64 (workPtr + 304#64) 0#64 ⋆ cell64 (workPtr + 320#64) 0#64 ⋆
          cell64 (workPtr + 328#64) bwenErrOk ⋆ Rf)
        (fun m2 hmPost => by
          rw [hRf] at hmPost; rw [dsOutMem_split_cells]; exact fperm% [outInit] hmPost) ?_)
      rw [← bv64_add_const workPtr (64#64 + (111#64 &&& ~~~7#64) + (175#64 &&& ~~~7#64))
        32#64 368#64 rfl]
      dsimp only [ivPInfBits, bwenErrOk]; fperm!

private theorem ds_worker_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb ⋆ R) mem)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hrb60 : rb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsWorkerWitness pb rb wb') → Q (rc, ()) m')
    (hK : ∀ (rws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * rws.length = rb.length → bytes64 rws = rb → 8 * rws.length ≤ 2 ^ 64 → 4 ≤ rws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
           array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆ array64 (workPtr + 336#64) s4_0 ⋆
           array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsWorkerEntrySlice probPtr reqPtr rlen workPtr wlen k) mem := by
  unfold dsWorkerEntrySlice
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0 wb mem rfl hm
    · tactic => exact hRet0 wb mem rfl hm
    · tactic => exact hRet0 wb mem rfl hm
    · ftactic =>
        have hw64 : ¬(wlen.toNat < 64) := by assumption
        have hwal : ((workPtr ||| wlen) &&& 7#64) = 0#64 := by assumption
        have hwMod8 : wb.length % 8 = 0 := by
          rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen hwal
        obtain ⟨wws, hwwsL, hwwsB⟩ :=
          GrindCheckers.Common.exists_words64 (wb.length / 8) wb (mul8_div8_of_mod8 hwMod8).symm
        have hwwsLen : 8 * wws.length = wb.length := hwwsL ▸ mul8_div8_of_mod8 hwMod8
        have h8wws : 8 * wws.length ≤ 2 ^ 64 := hwwsLen ▸ le_pow64_of_lt60 hwb60
        have hwwsGe8 : 8 ≤ wws.length := le_of_mul8_le
          (show 8 * 8 ≤ 8 * wws.length from hwwsLen.symm ▸ hwlen ▸ Nat.le_of_not_lt hw64)
        let badHdr : List (BitVec 64) :=
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
        let w0 := wws.getD 0 0#64; let w1 := wws.getD 1 0#64; let w2 := wws.getD 2 0#64
        let w3 := wws.getD 3 0#64; let w4 := wws.getD 4 0#64; let w5 := wws.getD 5 0#64
        let w6 := wws.getD 6 0#64; let w7 := wws.getD 7 0#64
        let hdrC := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
          cell64 workPtr a0 ⋆ cell64 (workPtr + 8#64) a1 ⋆ cell64 (workPtr + 16#64) a2 ⋆
          cell64 (workPtr + 24#64) a3 ⋆ cell64 (workPtr + 32#64) a4 ⋆ cell64 (workPtr + 40#64) a5 ⋆
          cell64 (workPtr + 48#64) a6 ⋆ cell64 (workPtr + 56#64) a7
        obtain ⟨Rw8, hRw8, hmW8⟩ : ∃ Rw8 : Mem 64 → Prop,
            Rw8 = (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
              array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
            (hdrC w0 w1 w2 w3 w4 w5 w6 w7 ⋆ Rw8) mem := by
          refine ⟨_, rfl, ?_⟩
          rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
            list_take8_getD 0#64 wws hwwsGe8, array64_8_cells] at hm
          exact fperm% [hdrC, w0, w1, w2, w3, w4, w5, w6, w7] hm
        clear hm; dsimp only [hdrC] at hmW8
        refine wp_step_grp0 (hdrC 0#64 w1 w2 w3 w4 w5 w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC]; fperm!) fun _ m1 hm1 => ?_
        clear hmW8; dsimp only [hdrC] at hm1; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 w2 w3 w4 w5 w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC]; fperm!) fun _ m2 hm2 => ?_
        clear hm1; dsimp only [hdrC] at hm2; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 0#64 w3 w4 w5 w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC]; fperm!) fun _ m3 hm3 => ?_
        clear hm2; dsimp only [hdrC] at hm3; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 0#64 0#64 w4 w5 w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC]; fperm!) fun _ m4 hm4 => ?_
        clear hm3; dsimp only [hdrC] at hm4; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 0#64 0#64 ivPInfBits w5 w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC, ivPInfBits]; fperm!)
          fun _ m5 hm5 => ?_
        clear hm4; dsimp only [hdrC] at hm5; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 0#64 0#64 ivPInfBits ivPInfBits w6 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC, ivPInfBits]; fperm!)
          fun _ m6 hm6 => ?_
        clear hm5; dsimp only [hdrC] at hm6; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0 (hdrC 0#64 0#64 0#64 0#64 ivPInfBits ivPInfBits 0#64 w7 ⋆ Rw8)
          (fun _ _ => by sym => fsteps; tactic => dsimp only [hdrC, ivPInfBits]; fperm!)
          fun _ m7 hm7 => ?_
        clear hm6; dsimp only [hdrC] at hm7; sym => fsteps_nogrp; ftactic =>
        refine wp_step_grp0
          (hdrC 0#64 0#64 0#64 0#64 ivPInfBits ivPInfBits 0#64 bwenErrBadBuf ⋆ Rw8)
          (fun _ _ => by
            sym => fsteps; tactic => dsimp only [hdrC, ivPInfBits, bwenErrBadBuf]; fperm!)
          fun _ m8 hm8 => ?_
        clear hm7; dsimp only [hdrC] at hm8; rw [← array64_8_cells] at hm8
        let wws1 : List (BitVec 64) := badHdr ++ wws.drop 8
        have hwws1L : wws1.length = wws.length := by
          rw [List.length_append, List.length_drop]; exact Nat.add_sub_of_le hwwsGe8
        have hmArr : (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
          rw [hRw8] at hm8; rw [array64_append workPtr _ (wws.drop 8)]; exact fperm% [badHdr] hm8
        have hFailPre : Q (0#64, ()) m8 :=
          hRet0 (bytes64 wws1) m8 (by rw [bytes64_length_ds, hwws1L]; exact hwwsLen)
            (by rw [← array64_eq_bytes workPtr wws1 (hwws1L ▸ h8wws)]; exact hmArr)
        clear hm8 hRw8 Rw8
        sym =>
          fsteps_nogrp
          · tactic => exact hFailPre
          · tactic => exact hFailPre
          · tactic => exact hFailPre
          · tactic => exact hFailPre
          · tactic => exact hFailPre
          · ftactic =>
              have hr32 : ¬(rlen.toNat < 32) := by assumption
              have hral : ((reqPtr ||| rlen) &&& 7#64) = 0#64 := by assumption
              have hw400 : ¬(wlen.toNat < 400) := by assumption
              have hrMod8 : rb.length % 8 = 0 := by
                rw [← hrlen]; exact mod8_of_or_and7_ds reqPtr rlen hral
              obtain ⟨rws, hrwsL, hrwsB⟩ := GrindCheckers.Common.exists_words64 (rb.length / 8) rb
                (mul8_div8_of_mod8 hrMod8).symm
              have hrwsLen : 8 * rws.length = rb.length := hrwsL ▸ mul8_div8_of_mod8 hrMod8
              have h8rws : 8 * rws.length ≤ 2 ^ 64 := hrwsLen ▸ le_pow64_of_lt60 hrb60
              have hrwsGe4 : 4 ≤ rws.length := le_of_mul8_le
                (show 8 * 4 ≤ 8 * rws.length from hrwsLen.symm ▸ hrlen ▸ Nat.le_of_not_lt hr32)
              have hwwsGe50 : 50 ≤ wws.length := le_of_mul8_le
                (show 8 * 50 ≤ 8 * wws.length from hwwsLen.symm ▸ hwlen ▸ Nat.le_of_not_lt hw400)
              rw [work_ds_fixed_split workPtr wws1 (hwws1L ▸ hwwsGe50)] at hmArr
              have htk8 : wws1.take 8 = badHdr := rfl
              rw [htk8] at hmArr
              exact hK rws wws (bwenProbOfListDs ((wws1.drop 8).take 13))
                (bwenDsOutOfList ((wws1.drop 21).take 21))
                ((wws1.drop 42).take 4) ((wws1.drop 46).take 4) (wws1.drop 50) m8 hwwsLen hwwsGe50
                hrwsLen hrwsB h8rws hrwsGe4
                (len_drop_take (Nat.le_trans (by decide) (hwws1L ▸ hwwsGe50)))
                (len_drop_take (hwws1L ▸ hwwsGe50)) (by rw [List.length_drop, hwws1L])
                (fperm% [badHdr] hmArr)

private c0_subexpr! dsWorkerPostMetaSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT]

private theorem ds_worker_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hwb60 : wb.length < 2 ^ 60) (hwwsL : 8 * wws.length = wb.length)
    (hrwsL : 8 * rws.length = rb.length) (hrwsB : bytes64 rws = rb)
    (h8rws : 8 * rws.length ≤ 2 ^ 64) (hrwsGe4 : 4 ≤ rws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpS4_0 : outInit.pS4 = workPtr + 336#64) (hpA2_0 : outInit.pA2_4 = workPtr + 368#64)
    (hpCV1_0 : outInit.pCacheVlo = 0#64) (hpCV2_0 : outInit.pCacheVhi = 0#64)
    (hpCN_0 : outInit.pCacheCn = 0#64) (hpScr_0 : outInit.pScreenOut = 0#64)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') → Q (rc, ()) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes reqPtr rb ⋆
         array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
         array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3) :
    wp Γ Q X (dsWorkerPostMetaSub reqPtr rlen workPtr wlen 400#64 (workPtr + 64#64) (workPtr +
      168#64)) m3 := by
  unfold dsWorkerPostMetaSub
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  obtain ⟨Rpm0, hRpm0⟩ := probMem_head3_cells workPtr ps1 pbuf
  have hm3P0 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
      array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
      BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
      array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail) m3 :=
    fperm% hm3Prob
  have hRet0Init : Q (0#64, ()) m3 := by
    obtain ⟨wb', hlen', _, hm'⟩ := hBackAll
      [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
      outInit s4_0 a2_0 tailW m3 rfl hs4L0 ha2L0 htailL hm3P0
    exact hRet0 wb' m3 hlen' hm'
  rw [hRpm0] at hm3Prob; clear hm3P0
  ffocus [cell64 (workPtr + 64#64) _, cell64 (workPtr + 72#64) _] at hm3Prob as (Rpm, hRpm)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Init
    · ftactic =>
        rw [hRpm] at hm3Prob
        have hm3P : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
            array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
            BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
            array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail) m3 := by
          rw [hRpm0]; exact fperm% hm3Prob
        clear hm3Prob hRpm Rpm hRpm0 Rpm0 hRet0Init
        have hrlenEq : rlen = 32#64 + (ps1.p + ps1.n) * 8#64 := by assumption
        have hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat := by
          have h1 := congrArg BitVec.toNat hrlenEq
          have hpnLe : ps1.p.toNat + ps1.n.toNat ≤ bwenMaxDim + bwenMaxDim := Nat.add_le_add hpM hnM
          have hpn : (ps1.p + ps1.n).toNat = ps1.p.toNat + ps1.n.toNat :=
            bv64_add_toNat ps1.p ps1.n (Nat.lt_of_le_of_lt hpnLe (by decide))
          have hmul : ((ps1.p + ps1.n) * 8#64).toNat = (ps1.p.toNat + ps1.n.toNat) * 8 := by
            rw [BitVec.toNat_mul, hpn, show (8#64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpnLe) (by decide))]
          have hadd : (32#64 + (ps1.p + ps1.n) * 8#64).toNat =
              32 + (ps1.p.toNat + ps1.n.toNat) * 8 := by
            rw [BitVec.toNat_add, hmul, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpnLe) 32)
                (by decide))]
          rw [hadd, hrlen, ← hrwsL] at h1
          exact Nat.eq_of_mul_eq_mul_right (show 0 < 8 by decide) (by
            rw [Nat.mul_comm, h1, show (32 : Nat) = 4 * 8 from rfl, ← Nat.add_mul, Nat.add_assoc])
        let reqHdr := [rws.getD 0 0#64, rws.getD 1 0#64, rws.getD 2 0#64, rws.getD 3 0#64]
        let betaWs := (rws.drop 4).take ps1.p.toNat
        let thetaWs := (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat
        have hbetaL : betaWs.length = ps1.p.toNat := len_drop_take (hrwsEq ▸ Nat.le_add_right _ _)
        have hthetaL : thetaWs.length = ps1.n.toNat := len_drop_take (hrwsEq ▸ Nat.le_refl _)
        have hReqSplit : bytes reqPtr rb =
            (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
             array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs) := by
          have hpDrop : ps1.p.toNat ≤ (rws.drop 4).length := by
            rw [List.length_drop, hrwsEq, Nat.add_assoc, Nat.add_sub_cancel_left]
            exact Nat.le_add_right _ _
          rw [← hrwsB, ← array64_eq_bytes reqPtr rws h8rws, array64_split_at reqPtr rws 4 hrwsGe4,
            array64_split_at _ (rws.drop 4) ps1.p.toNat hpDrop, list_take4_getD 0#64 rws hrwsGe4]
          have hdr : (rws.drop 4).drop ps1.p.toNat = thetaWs := by
            rw [List.drop_drop]; dsimp only [thetaWs]
            rw [List.take_of_length_le (by
              rw [List.length_drop, hrwsEq, Nat.add_sub_cancel_left]; exact Nat.le_refl _)]
          rw [hdr, (addr_mul8 (reqPtr + 32#64) ps1.p ps1.p.toNat rfl).symm,
            show reqPtr + BitVec.ofNat 64 (8 * 4) = reqPtr + 32#64 from rfl]
          fperm
        have hmReq : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
            array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
            BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
            array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail) m3 := by
          rw [hReqSplit] at hm3P; exact fperm% hm3P
        have hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
            (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
            hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
            (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
              array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
              array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
              array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
              array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
            Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
          have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆ array64 workPtr hdr ⋆
              BwenDsOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 336#64) s4' ⋆
              array64 (workPtr + 368#64) a2' ⋆ array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
            rw [hReqSplit]; exact fperm% hm'
          obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4' a2' tail' m' hh hs ha ht h1
          exact hRet0 wb' m' hl' hm''
        clear hm3P
        have hmReqC := hmReq
        dsimp only [reqHdr] at hmReqC; rw [array64_4_cells] at hmReqC
        ffocus [cell64 reqPtr _, cell64 (reqPtr + 8#64) _, cell64 (reqPtr + 16#64) _,
          cell64 (reqPtr + 24#64) _] at hmReqC as (Rrd, hRrd)
        have hRet0Rrd : Q (0#64, ()) m3 := hRet0Req
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
          outInit s4_0 a2_0 tailW m3 rfl hs4L0 ha2L0 htailL hmReq
        clear hmReq
        sym =>
          fsteps_nogrp
          · tactic => exact hRet0Rrd
          · tactic => exact hRet0Rrd
          · ftactic =>
              rw [hRrd] at hmReqC
              have hmReq : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                  array64 (reqPtr + 32#64) betaWs ⋆
                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                    bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
                  array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                  array64 (workPtr + 400#64) tailW ⋆ Rtail) m3 := by
                dsimp only [reqHdr]; rw [array64_4_cells]; exact fperm% hmReqC
              clear hmReqC hRrd Rrd hRet0Rrd
              let sStart := rws.getD 0 0#64; let sEnd := rws.getD 1 0#64
              let flags := rws.getD 2 0#64; let radHi := rws.getD 3 0#64
              let modeFlag := flags &&& 1#64
              have hsLt : sStart.toNat < sEnd.toNat := Nat.lt_of_not_ge (by assumption)
              let Rset : Mem 64 → Prop := array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
                array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                  bwenErrBadBuf] ⋆ array64 (workPtr + 336#64) s4_0 ⋆
                array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail
              refine head_wp_call
                (vs := (workPtr + 64#64, reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                (hSetup (workPtr + 64#64, reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ()) m3
                  _ X ⟨ps1, pbuf, thetaWs, outInit, Rset, fperm% [Rset] hmReq, hMeta, hthetaL,
                    fun okS out1 m4 hpS4 hpA2 hpCV1 hpCV2 hpCN hpScr hsb hm4 hokS => ?_⟩)
              have hm4Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                  array64 (reqPtr + 32#64) betaWs ⋆
                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                    bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) out1 ⋆
                  array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                  array64 (workPtr + 400#64) tailW ⋆ Rtail) m4 := fperm% [Rset] hm4
              clear hm4
              cases okS
              · rw [array64_8_split7, dsOutMem_split_cells] at hm4Flat
                ffocus [cell64 (workPtr + 56#64) _, cell64 (workPtr + 328#64) _] at hm4Flat
                  as (Rsf, hRsf)
                sym =>
                  fsteps; tactic =>
                    refine apply_at_mem (P := cell64 (workPtr + 56#64) out1.errCode ⋆
                        cell64 (workPtr + 328#64) out1.errCode ⋆ Rsf) (fun m' hmOut => by
                      rw [hRsf] at hmOut
                      refine hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        out1.errCode] out1 s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL ?_
                      rw [array64_8_split7, dsOutMem_split_cells]; exact fperm% hmOut) ?_
                    fperm!
              have hCtx := hokS rfl
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hMode1 : modeFlag = 1#64 := by assumption
                    fsplit_wp (ds_worker_col_mode_wp hBwenSlice hwlen hwwsL hwb60
                      hpwsB hrwsB hLay hMeta hrwsEq rfl rfl hbetaL hs4L0 ha2L0 htailL
                      rfl rfl rfl hMode1 hsLt hCtx (hpS4.trans hpS4_0) (hpA2.trans hpA2_0)
                      (hpCV1.trans hpCV1_0) (hpCV2.trans hpCV2_0) (hpCN.trans hpCN_0)
                      (hpScr.trans hpScr_0) hReqSplit hBackAll hRet0Req hQ hm4Flat)
                · ftactic =>
                    have hMode0 : modeFlag = 0#64 := by
                      have hne : modeFlag ≠ 1#64 := by assumption
                      have hlt : modeFlag.toNat < 2 := by
                        dsimp only [modeFlag]
                        rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
                          show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
                        exact Nat.mod_lt _ (by decide)
                      apply BitVec.eq_of_toNat_eq
                      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
                        (Nat.le_of_lt_succ hlt) (fun h => hne (BitVec.eq_of_toNat_eq h))))
                    fsplit_wp (ds_worker_grp_mode_wp hAddHi hGrpEval
                      hpwsB hrwsB hLay hMeta hrwsEq rfl rfl hbetaL hs4L0 ha2L0 htailL
                      rfl rfl rfl hMode0 hsLt hCtx (hpS4.trans hpS4_0) (hpA2.trans hpA2_0)
                      (hpCV1.trans hpCV1_0) (hpScr.trans hpScr_0)
                      hReqSplit hBackAll hRet0Req hQ hm4Flat)

public theorem bwen_dual_shard_worker_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec) :
    ∀ xs m Q X, bwenDualShardWorkerBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_worker_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, reqPtr, rlen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, rb, wb, R, hm, hplen, hrlen, hwlen, hpb60, hrb60, hwb60, hQ⟩
  refine func_wp_eq (dsWorkerSplit_eq probPtr plen reqPtr rlen workPtr wlen) ?_
  refine ds_worker_entry_slice_wp hm hrlen hwlen hrb60 hwb60 hQ ?_
  intro rws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe4
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_worker_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  unfold dsWorkerPostParseSub
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk }
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
      (bytes reqPtr rb ⋆
       array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
       array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ R)) m2 := fperm% hm2Out
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ array64 workPtr hdr ⋆
        BwenProbMem (workPtr + 64#64) ps' ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    let wws' := hdr ++ ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail'
    have hlen' : wws'.length = wws.length := by
      simp only [wws', List.length_append, hh, hs, ha, ht,
        BwenProbStruct.toWords, BwenDsOutStruct.toWords, List.length_cons, List.length_nil]
      exact Nat.add_sub_of_le hwwsGe50
    refine ⟨bytes64 wws', by rw [bytes64_length_ds, hlen']; exact hwwsL, ?_, ?_⟩
    · have htk : wws'.take 8 = hdr := by
        simp only [wws', List.append_assoc,
          List.take_append_of_le_length (Nat.le_of_eq hh.symm),
          List.take_of_length_le (Nat.le_of_eq hh)]
      exact bytes64_take8_prefix (hlen' ▸ Nat.le_trans (by decide) hwwsGe50) htk hh
    · rw [← array64_eq_bytes workPtr wws' (by rw [hlen', hwwsL]; exact le_pow64_of_lt60 hwb60),
        ← work_ds_fixed_join workPtr hdr s4' a2' tail' ps' out' hh hs ha]
      exact fperm% hm'
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenProbMem (workPtr + 64#64) psF ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ R) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      rw [array64_8_split7] at hmF
      ffocus [cell64 (workPtr + 56#64) _] at hmF as (Rbad, hRbad)
      sym => fsteps; tactic =>
        refine apply_at_mem (P := cell64 (workPtr + 56#64) bwenErrBadProb ⋆ Rbad)
          (fun m' hmOut => by
          rw [hRbad] at hmOut
          obtain ⟨wb', hl', _, hm''⟩ := hJoinFixed
            [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadProb]
            psF outInit s4_0 a2_0 tailW m' rfl hs4L0 ha2L0 htailL
            (by rw [array64_8_split7]; exact fperm% hmOut)
          exact hRet0 wb' m' hl' hm'') ?_
        dsimp only [bwenErrBadProb]; fperm!)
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
      (bytes reqPtr rb ⋆
       array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
       array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        (bytes reqPtr rb ⋆
         array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆ array64 (workPtr + 336#64) s4_0 ⋆
         array64 (workPtr + 368#64) a2_0 ⋆ array64 (workPtr + 400#64) tailW ⋆ R)) m3 := by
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
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆ array64 workPtr hdr ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 336#64) s4' ⋆
        array64 (workPtr + 368#64) a2' ⋆ array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 := hFromProb (bytes reqPtr rb ⋆ array64 workPtr hdr ⋆
      BwenDsOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 336#64) s4' ⋆
      array64 (workPtr + 368#64) a2' ⋆ array64 (workPtr + 400#64) tail' ⋆ R) m' (fperm% [Rtail] hm')
    exact hJoinFixed hdr ps1 out' s4' a2' tail' m' hh hs ha ht (fperm% h1)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h hProbOutNe, fun _ =>
          ⟨ps1, pbuf, _, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
      cases okM
      · sym => fsteps_nogrp; tactic =>
          have h1 := hFromProb (bytes reqPtr rb ⋆ array64 workPtr [0#64, 0#64, 0#64, 0#64,
            ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) tailW ⋆ R) m3 (fperm% [Rtail] hm3Prob)
          exact ⟨ps1, fperm% h1⟩
      have hMeta := hokM rfl
      have hOut0 : outInit.pS4 = workPtr + 336#64 ∧ outInit.pA2_4 = workPtr + 368#64 ∧
          outInit.pCacheVlo = 0#64 ∧ outInit.pCacheVhi = 0#64 ∧ outInit.pCacheCn = 0#64 ∧
          outInit.pScreenOut = 0#64 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          fsplit_wp (ds_worker_post_meta_wp hAddHi hSetup hBwenSlice hGrpEval
            hrlen hwlen hwb60 hwwsL hrwsL hrwsB h8rws hrwsGe4
            hs4L0 ha2L0 htailL hOut0.1 hOut0.2.1 hOut0.2.2.1 hOut0.2.2.2.1 hOut0.2.2.2.2.1
            hOut0.2.2.2.2.2 hpwsB hLay hMeta hRet0 hBackAll hQ hm3Prob)
#assert_std3 bwen_dual_shard_worker_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
