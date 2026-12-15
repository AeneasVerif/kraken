/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.CheckBytesHelpers`: WP Proof for `bwen_l0_card_check_bytes` (`<=
std3`)

Verifies Function 19 (`bwen_l0_card_check_bytes`, `bwen_l0_card_checker.h:1225-1338`),
carving the caller-supplied byte buffer `work` into `pool_pHi`, `pool_beta`, `BwenL0C1Prob`,
`BwenL0C1State`, and all 14 scratch arrays, chaining `l0c1_work_bytes`, `l0c1_parse_prob_bytes`,
`l0c1_validate_prob`, and `l0c1_replay_stream`, and producing `BwenL0CardCheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Work-Buffer Carving/Rejoining & Cert Slicing -/

private theorem nat_lt_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem nat_le_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (nat_lt_pow64_of_pow60 h)

private theorem nat_le_of_add_eq {a b c d : Nat} (h : a + b = c) (hc : c ≤ d) : a ≤ d :=
  Nat.le_trans (h ▸ Nat.le_add_right a b) hc

private theorem nat_le_sub_of_add_eq {a b c d : Nat} (h : a + b = c) (hc : c ≤ d) : b ≤ d - a :=
  Nat.le_sub_of_add_le' (h ▸ hc)

private theorem nat_add_lt_of_eq_le {a b c d : Nat} (h : a + b = c) (hc : c ≤ d)
    (hd : d < 2 ^ 60) : a + b < 2 ^ 60 := h ▸ Nat.lt_of_le_of_lt hc hd

private theorem nat_b_add_sub {a b c d : Nat} (h : a + b = c) (hc : c ≤ d) :
    b + (d - c) = d - a := by
  have ha : a ≤ c := h ▸ Nat.le_add_right a b
  apply Nat.add_left_cancel (n := a)
  rw [← Nat.add_assoc, h, Nat.add_sub_of_le hc, Nat.add_sub_of_le (Nat.le_trans ha hc)]

private theorem nat_b_add_sub_lt {a b c d : Nat} (h : a + b = c) (hc : c ≤ d)
    (hd : d < 2 ^ 60) : b + (d - c) < 2 ^ 60 := by
  rw [nat_b_add_sub h hc]; exact Nat.lt_of_le_of_lt (Nat.sub_le d a) hd

private theorem nat_len_drop_lt {α : Type} (xs : List α) (k : Nat) {B : Nat} (h : xs.length < B) :
    (xs.drop k).length < B := by
  rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h

private theorem nat_take_append_exact {α : Type} {xs ys : List α} {k : Nat} (h : xs.length = k) :
    (xs ++ ys).take k = xs := by
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

private theorem nat_drop_append_exact {α : Type} {xs ys : List α} {k : Nat} (h : xs.length = k) :
    (xs ++ ys).drop k = ys := by
  rw [List.drop_append_of_le_length (Nat.le_of_eq h.symm), List.drop_of_length_le (Nat.le_of_eq h),
    List.nil_append]

private theorem nat_mul8_comm_add {o k m : Nat} (h : o + k * 8 = m) : o + 8 * k = m := by
  rw [Nat.mul_comm 8 k]; exact h

private theorem nat_bwenAlign8_le (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : (p + 7) / 8 * 8 + (p + 7) % 8 = p + 7 := Nat.div_add_mod' (p + 7) 8
  have h2 : (p + 7) % 8 ≤ 7 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0 < 8))
  exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq h1.symm) (Nat.add_le_add_left h2 _))

private theorem nat_bwenAlign8_ub {p B : Nat} (hp : p ≤ B) : bwenAlign8 p ≤ B + 7 :=
  Nat.le_trans (Nat.div_mul_le_self (p + 7) 8) (Nat.add_le_add_right hp 7)

public theorem carve_u64_region {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ bs.length) (h64 : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs.take (8 * k) ∧
      bytes a bs = (array64 a ws ⋆ bytes (a + BitVec.ofNat 64 (8 * k)) (bs.drop (8 * k))) := by
  have hlen : (bs.take (8 * k)).length = 8 * k := List.length_take_of_le hk
  have hmod : (bs.take (8 * k)).length % 8 = 0 := by rw [hlen, Nat.mul_mod_right]
  have hle64 : (bs.take (8 * k)).length ≤ 2 ^ 64 :=
    nat_le_pow64_of_pow60 (by rw [hlen]; exact Nat.lt_of_le_of_lt hk h64)
  obtain ⟨ws, hwL, hwB, hwA⟩ := bytes_to_array64_of_mod8 (a := a) (bs := bs.take (8 * k))
    hmod hle64
  refine ⟨ws, by rw [hwL, hlen, Nat.mul_div_right _ (by decide)], hwB, ?_⟩
  rw [GrindCheckers.Common.bytes_split_at a bs (8 * k) hk (nat_le_pow64_of_pow60 h64), hwA]

public theorem carve_i8_region {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length < 2 ^ 60) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      bytes a bs = (array (t := i8) a xs ⋆ bytes (a + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hle64 : (bs.take k).length ≤ 2 ^ 64 :=
    nat_le_pow64_of_pow60 (by rw [hlen]; exact Nat.lt_of_le_of_lt hk h64)
  refine ⟨(bs.take k).map fun b => BitVec.ofNat 8 b.toNat, by rw [List.length_map, hlen], ?_⟩
  rw [GrindCheckers.Common.bytes_split_at a bs k hk (nat_le_pow64_of_pow60 h64),
    bytes_eq_array_i8 a (bs.take k) hle64]

public theorem join_u64_region {a : BitVec 64} {ws : List (BitVec 64)} {rest : List UInt8}
    {k : Nat} (hwL : ws.length = k) (h64 : 8 * k + rest.length < 2 ^ 60) :
    (array64 a ws ⋆ bytes (a + BitVec.ofNat 64 (8 * k)) rest) = bytes a (bytes64 ws ++ rest) := by
  have hbL : (bytes64 ws).length = 8 * k := by rw [bytes64_length, hwL]
  have h8w : 8 * ws.length ≤ 2 ^ 64 := by
    rw [hwL]; exact nat_le_pow64_of_pow60 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64)
  rw [← bytes_bytes64_eq_array64 a ws h8w]
  have happL : (bytes64 ws ++ rest).length = 8 * k + rest.length := by
    rw [List.length_append, hbL]
  have h := GrindCheckers.Common.bytes_split_at a (bytes64 ws ++ rest) (8 * k)
    (happL ▸ Nat.le_add_right _ _) (happL ▸ nat_le_pow64_of_pow60 h64)
  rw [nat_take_append_exact hbL, nat_drop_append_exact hbL] at h
  exact h.symm

public theorem join_i8_region {a : BitVec 64} {xs : List (BitVec 8)} {rest : List UInt8}
    {k : Nat} (hxL : xs.length = k) (h64 : k + rest.length < 2 ^ 60) :
    (array (t := i8) a xs ⋆ bytes (a + BitVec.ofNat 64 k) rest) =
      bytes a ((xs.map fun b => UInt8.ofNat b.toNat) ++ rest) := by
  have hbL : (xs.map fun b => UInt8.ofNat b.toNat).length = k := by rw [List.length_map, hxL]
  have hx64 : xs.length ≤ 2 ^ 64 := by
    rw [hxL]; exact nat_le_pow64_of_pow60 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64)
  rw [bytes_of_array_i8 a xs hx64]
  have happL : ((xs.map fun b => UInt8.ofNat b.toNat) ++ rest).length = k + rest.length := by
    rw [List.length_append, hbL]
  have h := GrindCheckers.Common.bytes_split_at a ((xs.map fun b =>
    UInt8.ofNat b.toNat) ++ rest) k
    (happL ▸ Nat.le_add_right _ _) (happL ▸ nat_le_pow64_of_pow60 h64)
  rw [nat_take_append_exact hbL, nat_drop_append_exact hbL] at h
  exact h.symm

public theorem bv64_add_ofNat_assoc (a : BitVec 64) (x y : Nat) (h : x + y < 2 ^ 60) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  have hxy : x + y < 2 ^ 64 := nat_lt_pow64_of_pow60 h
  have hx : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right x y) hxy
  have hy : y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left y x) hxy
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

/-- Carves the 19 disjoint regions inside `work[64..wlen)` matching `bwen_l0_card_check_bytes`
lines 1270-1299, returning exact pointer addresses and a total rejoin theorem preserving `pool_pHi`
and `pool_beta` byte slices at offsets `64` and `64 + 8 * M`! -/
public theorem join_u64_step {a : BitVec 64} {o oNext k len : Nat}
    {ws : List (BitVec 64)} {rest : List UInt8}
    (ho : o + 8 * k = oNext) (hLe : oNext ≤ len) (h60 : len < 2 ^ 60)
    (hwL : ws.length = k) (hrL : rest.length = len - oNext) :
    ∃ b : List UInt8, b.length = len - o ∧ b = bytes64 ws ++ rest ∧
      (array64 (a + BitVec.ofNat 64 o) ws ⋆ bytes (a + BitVec.ofNat 64 oNext) rest) =
        bytes (a + BitVec.ofNat 64 o) b := by
  have h := join_u64_region (a := a + BitVec.ofNat 64 o) (ws := ws) (rest := rest) hwL
    (hrL ▸ nat_b_add_sub_lt ho hLe h60)
  rw [bv64_add_ofNat_assoc a o (8 * k) (nat_add_lt_of_eq_le ho hLe h60), ho] at h
  exact ⟨bytes64 ws ++ rest,
    by rw [List.length_append, bytes64_length, hwL, hrL, nat_b_add_sub ho hLe], rfl, h⟩

public theorem join_i8_step {a : BitVec 64} {o oNext k len : Nat}
    {xs : List (BitVec 8)} {rest : List UInt8}
    (ho : o + k = oNext) (hLe : oNext ≤ len) (h60 : len < 2 ^ 60)
    (hxL : xs.length = k) (hrL : rest.length = len - oNext) :
    ∃ b : List UInt8, b.length = len - o ∧
      (array (t := i8) (a + BitVec.ofNat 64 o) xs ⋆ bytes (a + BitVec.ofNat 64 oNext) rest) =
        bytes (a + BitVec.ofNat 64 o) b := by
  have h := join_i8_region (a := a + BitVec.ofNat 64 o) (xs := xs) (rest := rest) hxL
    (hrL ▸ nat_b_add_sub_lt ho hLe h60)
  rw [bv64_add_ofNat_assoc a o k (nat_add_lt_of_eq_le ho hLe h60), ho] at h
  exact ⟨(xs.map fun b => UInt8.ofNat b.toNat) ++ rest,
    by rw [List.length_append, List.length_map, hxL, hrL, nat_b_add_sub ho hLe], h⟩

private theorem carve_u64_step {workPtr : BitVec 64} {wb : List UInt8} {o oNext k : Nat}
    (ho : o + 8 * k = oNext) (hLe : oNext ≤ wb.length) (h60 : wb.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64), ws.length = k ∧
      bytes (workPtr + BitVec.ofNat 64 o) (wb.drop o) =
        (array64 (workPtr + BitVec.ofNat 64 o) ws ⋆
         bytes (workPtr + BitVec.ofNat 64 oNext) (wb.drop oNext)) := by
  have hkd : 8 * k ≤ (wb.drop o).length := by
    rw [List.length_drop]; exact nat_le_sub_of_add_eq ho hLe
  obtain ⟨ws, hwL, _, hS⟩ := carve_u64_region (a := workPtr + BitVec.ofNat 64 o)
    (bs := wb.drop o) k hkd (nat_len_drop_lt wb o h60)
  rw [List.drop_drop, bv64_add_ofNat_assoc workPtr o (8 * k) (nat_add_lt_of_eq_le ho hLe h60),
    ho] at hS
  exact ⟨ws, hwL, hS⟩

private theorem carve_i8_step {workPtr : BitVec 64} {wb : List UInt8} {o oNext k : Nat}
    (ho : o + k = oNext) (hLe : oNext ≤ wb.length) (h60 : wb.length < 2 ^ 60) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      bytes (workPtr + BitVec.ofNat 64 o) (wb.drop o) =
        (array (t := i8) (workPtr + BitVec.ofNat 64 o) xs ⋆
         bytes (workPtr + BitVec.ofNat 64 oNext) (wb.drop oNext)) := by
  have hkd : k ≤ (wb.drop o).length := by
    rw [List.length_drop]; exact nat_le_sub_of_add_eq ho hLe
  obtain ⟨xs, hxL, hS⟩ := carve_i8_region (a := workPtr + BitVec.ofNat 64 o)
    (bs := wb.drop o) k hkd (nat_len_drop_lt wb o h60)
  rw [List.drop_drop, bv64_add_ofNat_assoc workPtr o k (nat_add_lt_of_eq_le ho hLe h60),
    ho] at hS
  exact ⟨xs, hxL, hS⟩

public theorem l0c1_work_rejoin {workPtr : BitVec 64} {tailBs : List UInt8}
    {n p M maxD wLen o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat}
    (ho0 : o0 = 64)
    (ho1 : o0 + 8 * M = o1) (ho2 : o1 + 8 * (M * p) = o2) (ho3 : o2 + 8 * 10 = o3)
    (ho4 : o3 + 8 * 39 = o4) (ho5 : o4 + 8 * (2 * n) = o5) (ho6 : o5 + 8 * p = o6)
    (ho7 : o6 + bwenAlign8 p = o7) (ho8 : o7 + maxD * bwenAlign8 p = o8)
    (ho9 : o8 + 8 * maxD = o9) (ho10 : o9 + l0c1TileB * bwenAlign8 p = o10)
    (ho11 : o10 + 8 * (l0c1TileB * n) = o11) (ho12 : o11 + 8 * 128 = o12)
    (ho13 : o12 + 8 * 32 = o13) (ho14 : o13 + 8 * (l0c1TileB * p) = o14)
    (ho15 : o14 + 8 * (l0c1TileB * 64) = o15) (ho16 : o15 + 8 * (l0c1TileB * 64) = o16)
    (ho17 : o16 + 8 * p = o17) (ho18 : o17 + 8 * p = o18)
    (ho18Le : o18 ≤ wLen) (htailL : tailBs.length = wLen - o18) (hw60 : wLen < 2 ^ 60)
    (ows' probW' stW' : List (BitVec 64)) (sb' : L0C1Bufs)
    (howL : ows'.length = 8) (hprL : probW'.length = 10) (hstL : stW'.length = 39)
    (hwf' : L0C1BufsWf n p M maxD sb') :
    ∃ wb' : List UInt8,
      wb'.length = wLen ∧
      bytes64 ows' = wb'.take 64 ∧
      bytes64 sb'.poolPHiWs = (wb'.drop 64).take (8 * M) ∧
      bytes64 sb'.poolBetaWs = (wb'.drop (64 + 8 * M)).take (8 * (M * p)) ∧
      (array64 workPtr ows' ⋆
       array64 (workPtr + BitVec.ofNat 64 o0) sb'.poolPHiWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o1) sb'.poolBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o2) probW' ⋆
       array64 (workPtr + BitVec.ofNat 64 o3) stW' ⋆
       array64 (workPtr + BitVec.ofNat 64 o4) sb'.w2nWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o5) sb'.colNormHiWs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb'.colNormOkBs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb'.stackAssignBs ⋆
       array64 (workPtr + BitVec.ofNat 64 o8) sb'.stackMmWs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb'.tileAssignBs ⋆
       array64 (workPtr + BitVec.ofNat 64 o10) sb'.tileThetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o11) sb'.tileF64Ws ⋆
       array64 (workPtr + BitVec.ofNat 64 o12) sb'.tileU64Ws ⋆
       array64 (workPtr + BitVec.ofNat 64 o13) sb'.tileClGWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o14) sb'.tileMpMaxWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o15) sb'.tileMpCntWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o16) sb'.cjWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o17) sb'.tmpBetaWs ⋆
       bytes (workPtr + BitVec.ofNat 64 o18) tailBs) = bytes workPtr wb' := by
  have hle17 := nat_le_of_add_eq ho18 ho18Le; have hle16 := nat_le_of_add_eq ho17 hle17
  have hle15 := nat_le_of_add_eq ho16 hle16; have hle14 := nat_le_of_add_eq ho15 hle15
  have hle13 := nat_le_of_add_eq ho14 hle14; have hle12 := nat_le_of_add_eq ho13 hle13
  have hle11 := nat_le_of_add_eq ho12 hle12; have hle10 := nat_le_of_add_eq ho11 hle11
  have hle9 := nat_le_of_add_eq ho10 hle10; have hle8 := nat_le_of_add_eq ho9 hle9
  have hle7 := nat_le_of_add_eq ho8 hle8; have hle6 := nat_le_of_add_eq ho7 hle7
  have hle5 := nat_le_of_add_eq ho6 hle6; have hle4 := nat_le_of_add_eq ho5 hle5
  have hle3 := nat_le_of_add_eq ho4 hle4; have hle2 := nat_le_of_add_eq ho3 hle3
  have hle1 := nat_le_of_add_eq ho2 hle2; have hle0 := nat_le_of_add_eq ho1 hle1
  obtain ⟨b17, hb17L, _, h17⟩ := join_u64_step ho18 ho18Le hw60 hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    htailL
  obtain ⟨b16, hb16L, _, h16⟩ := join_u64_step ho17 hle17 hw60 hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hb17L
  obtain ⟨b15, hb15L, _, h15⟩ := join_u64_step ho16 hle16 hw60 hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hb16L
  obtain ⟨b14, hb14L, _, h14⟩ := join_u64_step ho15 hle15 hw60 hwf'.2.2.2.2.2.2.2.2.2.2.2.2.1 hb15L
  obtain ⟨b13, hb13L, _, h13⟩ := join_u64_step ho14 hle14 hw60 hwf'.2.2.2.2.2.2.2.2.2.2.2.1 hb14L
  obtain ⟨b12, hb12L, _, h12⟩ := join_u64_step ho13 hle13 hw60 hwf'.2.2.2.2.2.2.2.2.2.2.1 hb13L
  obtain ⟨b11, hb11L, _, h11⟩ := join_u64_step ho12 hle12 hw60 hwf'.2.2.2.2.2.2.2.2.2.1 hb12L
  obtain ⟨b10, hb10L, _, h10⟩ := join_u64_step ho11 hle11 hw60 hwf'.2.2.2.2.2.2.2.2.1 hb11L
  obtain ⟨b9, hb9L, h9⟩ := join_i8_step ho10 hle10 hw60 hwf'.2.2.2.2.2.2.2.1 hb10L
  obtain ⟨b8, hb8L, _, h8⟩ := join_u64_step ho9 hle9 hw60 hwf'.2.2.2.2.2.2.1 hb9L
  obtain ⟨b7, hb7L, h7⟩ := join_i8_step ho8 hle8 hw60 hwf'.2.2.2.2.2.1 hb8L
  obtain ⟨b6, hb6L, h6⟩ := join_i8_step ho7 hle7 hw60 hwf'.2.2.2.2.1 hb7L
  obtain ⟨b5, hb5L, _, h5⟩ := join_u64_step ho6 hle6 hw60 hwf'.2.2.2.1 hb6L
  obtain ⟨b4, hb4L, _, h4⟩ := join_u64_step ho5 hle5 hw60 hwf'.2.2.1 hb5L
  obtain ⟨b3, hb3L, _, h3⟩ := join_u64_step ho4 hle4 hw60 hstL hb4L
  obtain ⟨b2, hb2L, _, h2⟩ := join_u64_step ho3 hle3 hw60 hprL hb3L
  obtain ⟨b1, hb1L, hb1Def, h1⟩ := join_u64_step ho2 hle2 hw60 hwf'.2.1 hb2L
  obtain ⟨b0, hb0L, hb0Def, h0⟩ := join_u64_step ho1 hle1 hw60 hwf'.1 hb1L
  have h64b0 : 64 + b0.length = wLen := by rw [hb0L, ho0, Nat.add_sub_of_le (ho0 ▸ hle0)]
  have hHdr := join_u64_region (a := workPtr) (ws := ows') (rest := b0) howL
    (show 8 * 8 + b0.length < 2 ^ 60 from h64b0.symm ▸ hw60)
  have h64 : BitVec.ofNat 64 (8 * 8) = BitVec.ofNat 64 o0 := by rw [ho0]
  rw [h64] at hHdr
  let wb' := bytes64 ows' ++ b0
  have howB : (bytes64 ows').length = 64 := by rw [bytes64_length, howL]
  have hpHiB : (bytes64 sb'.poolPHiWs).length = 8 * M := by rw [bytes64_length, hwf'.1]
  have hpBetaB : (bytes64 sb'.poolBetaWs).length = 8 * (M * p) := by rw [bytes64_length, hwf'.2.1]
  refine ⟨wb', by dsimp only [wb']; rw [List.length_append, howB, h64b0], ?_, ?_, ?_, ?_⟩
  · dsimp only [wb']; exact (nat_take_append_exact howB).symm
  · dsimp only [wb']; rw [hb0Def, nat_drop_append_exact howB, nat_take_append_exact hpHiB]
  · dsimp only [wb']; rw [hb0Def, hb1Def, ← List.append_assoc]
    have h12L : (bytes64 ows' ++ bytes64 sb'.poolPHiWs).length = 64 + 8 * M := by
      rw [List.length_append, howB, hpHiB]
    rw [nat_drop_append_exact h12L, nat_take_append_exact hpBetaB]
  · simp only [sep_assoc]
    rw [h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hHdr]

public structure CbWorkOffs where
  o0 : Nat
  o1 : Nat
  o2 : Nat
  o3 : Nat
  o4 : Nat
  o5 : Nat
  o6 : Nat
  o7 : Nat
  o8 : Nat
  o9 : Nat
  o10 : Nat
  o11 : Nat
  o12 : Nat
  o13 : Nat
  o14 : Nat
  o15 : Nat
  o16 : Nat
  o17 : Nat
  o18 : Nat

@[expose] public def mkCbOffs (n p M maxD : Nat) : CbWorkOffs :=
  let stride := bwenAlign8 p
  let o0 := 64; let o1 := o0 + M * 8; let o2 := o1 + M * p * 8; let o3 := o2 + 80
  let o4 := o3 + 312; let o5 := o4 + 2 * n * 8; let o6 := o5 + p * 8; let o7 := o6 + stride
  let o8 := o7 + maxD * stride; let o9 := o8 + maxD * 8; let o10 := o9 + l0c1TileB * stride
  let o11 := o10 + l0c1TileB * n * 8; let o12 := o11 + 128 * 8; let o13 := o12 + 32 * 8
  let o14 := o13 + l0c1TileB * p * 8; let o15 := o14 + l0c1TileB * 64 * 8
  let o16 := o15 + l0c1TileB * 64 * 8; let o17 := o16 + p * 8; let o18 := o17 + p * 8
  ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18⟩

public structure CbWorkCarveRes (L : CbWorkOffs) (workPtr : BitVec 64) (wb : List UInt8)
    (n p M maxD : Nat) : Prop where
  carved : ∃ (probW0 stW0 : List (BitVec 64)) (sb0 : L0C1Bufs) (tailBs : List UInt8),
    probW0.length = 10 ∧ stW0.length = 39 ∧ L0C1BufsWf n p M maxD sb0 ∧
    L.o18 + tailBs.length = wb.length ∧
    bytes (workPtr + 64#64) (wb.drop 64) =
      (array64 (workPtr + BitVec.ofNat 64 L.o0) sb0.poolPHiWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o1) sb0.poolBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o2) probW0 ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o3) stW0 ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o4) sb0.w2nWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o5) sb0.colNormHiWs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb0.stackAssignBs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o8) sb0.stackMmWs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb0.tileAssignBs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.tileThetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.tileF64Ws ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.tileU64Ws ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.tileClGWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tileMpMaxWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o15) sb0.tileMpCntWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o16) sb0.cjWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o17) sb0.tmpBetaWs ⋆
       bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs) ∧
    (∀ (ows' probW' stW' : List (BitVec 64)) (sb' : L0C1Bufs) (tailBs' : List UInt8),
      ows'.length = 8 → probW'.length = 10 → stW'.length = 39 → L0C1BufsWf n p M maxD sb' →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8,
        wb'.length = wb.length ∧
        bytes64 ows' = wb'.take 64 ∧
        bytes64 sb'.poolPHiWs = (wb'.drop 64).take (8 * M) ∧
        bytes64 sb'.poolBetaWs = (wb'.drop (64 + 8 * M)).take (8 * (M * p)) ∧
        (array64 workPtr ows' ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o0) sb'.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb'.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o2) probW' ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb'.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb'.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb'.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb'.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb'.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb'.tileAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb'.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb'.tileF64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb'.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb'.tileClGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb'.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb'.tileMpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o16) sb'.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb'.tmpBetaWs ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') = bytes workPtr wb')

public theorem l0c1_work_carve {workPtr : BitVec 64} {wb : List UInt8}
    {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0c1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ l0c1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2)
    (hwGe : l0c1WorkBytes n p M maxD ≤ wb.length) (hw60 : wb.length < 2 ^ 60) :
    CbWorkCarveRes (mkCbOffs n p M maxD) workPtr wb n p M maxD := by
  constructor
  let L := mkCbOffs n p M maxD
  have hNeedEq : l0c1WorkBytes n p M maxD = L.o18 := by
    unfold l0c1WorkBytes
    have hcond : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
        n > bwenMaxDim || p > l0c1MaxP || M > l0c1MaxM || maxD > p + 2) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
      exact ⟨⟨⟨⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.ne_of_gt hM1⟩, Nat.ne_of_gt hd1⟩,
        hnM⟩, hpM⟩, hMM⟩, hdM⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, bwenOutHdrBytes]
    have h80 : bwenAlign8 80 = 80 := by decide
    have h312 : bwenAlign8 312 = 312 := by decide
    have h16 : l0c1TileB * 64 * 16 = l0c1TileB * 64 * 8 + l0c1TileB * 64 * 8 := rfl
    rw [h80, h312, h16]
    dsimp only [L, mkCbOffs]
    simp only [Nat.add_assoc]
  have ho18Le : L.o18 ≤ wb.length := hNeedEq ▸ hwGe
  have h0d := (show L.o0 = 64 from rfl)
  have ho1 : L.o0 + 8 * M = L.o1 := nat_mul8_comm_add rfl
  have ho2 : L.o1 + 8 * (M * p) = L.o2 := nat_mul8_comm_add rfl
  have ho3 : L.o2 + 8 * 10 = L.o3 := rfl; have ho4 : L.o3 + 8 * 39 = L.o4 := rfl
  have ho5 : L.o4 + 8 * (2 * n) = L.o5 := nat_mul8_comm_add rfl
  have ho6 : L.o5 + 8 * p = L.o6 := nat_mul8_comm_add rfl
  have ho7 : L.o6 + bwenAlign8 p = L.o7 := rfl; have ho8 : L.o7 + maxD * bwenAlign8 p = L.o8 := rfl
  have ho9 : L.o8 + 8 * maxD = L.o9 := nat_mul8_comm_add rfl
  have ho10 : L.o9 + l0c1TileB * bwenAlign8 p = L.o10 := rfl
  have ho11 : L.o10 + 8 * (l0c1TileB * n) = L.o11 := nat_mul8_comm_add rfl
  have ho12 : L.o11 + 8 * 128 = L.o12 := rfl; have ho13 : L.o12 + 8 * 32 = L.o13 := rfl
  have ho14 : L.o13 + 8 * (l0c1TileB * p) = L.o14 := nat_mul8_comm_add rfl
  have ho15 : L.o14 + 8 * (l0c1TileB * 64) = L.o15 := rfl
  have ho16 : L.o15 + 8 * (l0c1TileB * 64) = L.o16 := rfl
  have ho17 : L.o16 + 8 * p = L.o17 := nat_mul8_comm_add rfl
  have ho18 : L.o17 + 8 * p = L.o18 := nat_mul8_comm_add rfl
  have hle17 := nat_le_of_add_eq ho18 ho18Le; have hle16 := nat_le_of_add_eq ho17 hle17
  have hle15 := nat_le_of_add_eq ho16 hle16; have hle14 := nat_le_of_add_eq ho15 hle15
  have hle13 := nat_le_of_add_eq ho14 hle14; have hle12 := nat_le_of_add_eq ho13 hle13
  have hle11 := nat_le_of_add_eq ho12 hle12; have hle10 := nat_le_of_add_eq ho11 hle11
  have hle9 := nat_le_of_add_eq ho10 hle10; have hle8 := nat_le_of_add_eq ho9 hle9
  have hle7 := nat_le_of_add_eq ho8 hle8; have hle6 := nat_le_of_add_eq ho7 hle7
  have hle5 := nat_le_of_add_eq ho6 hle6; have hle4 := nat_le_of_add_eq ho5 hle5
  have hle3 := nat_le_of_add_eq ho4 hle4; have hle2 := nat_le_of_add_eq ho3 hle3
  have hle1 := nat_le_of_add_eq ho2 hle2
  obtain ⟨w_pHi, hL_pHi, hS0⟩ := carve_u64_step (workPtr := workPtr) ho1 hle1 hw60
  obtain ⟨w_pBeta, hL_pBeta, hS1⟩ := carve_u64_step (workPtr := workPtr) ho2 hle2 hw60
  obtain ⟨w_prob, hL_prob, hS2⟩ := carve_u64_step (workPtr := workPtr) ho3 hle3 hw60
  obtain ⟨w_st, hL_st, hS3⟩ := carve_u64_step (workPtr := workPtr) ho4 hle4 hw60
  obtain ⟨w_w2n, hL_w2n, hS4⟩ := carve_u64_step (workPtr := workPtr) ho5 hle5 hw60
  obtain ⟨w_cnHi, hL_cnHi, hS5⟩ := carve_u64_step (workPtr := workPtr) ho6 hle6 hw60
  obtain ⟨b_cnOk, hL_cnOk, hS6⟩ := carve_i8_step (workPtr := workPtr) ho7 hle7 hw60
  obtain ⟨b_sa, hL_sa, hS7⟩ := carve_i8_step (workPtr := workPtr) ho8 hle8 hw60
  obtain ⟨w_sm, hL_sm, hS8⟩ := carve_u64_step (workPtr := workPtr) ho9 hle9 hw60
  obtain ⟨b_ta, hL_ta, hS9⟩ := carve_i8_step (workPtr := workPtr) ho10 hle10 hw60
  obtain ⟨w_th, hL_th, hS10⟩ := carve_u64_step (workPtr := workPtr) ho11 hle11 hw60
  obtain ⟨w_tf, hL_tf, hS11⟩ := carve_u64_step (workPtr := workPtr) ho12 hle12 hw60
  obtain ⟨w_tu, hL_tu, hS12⟩ := carve_u64_step (workPtr := workPtr) ho13 hle13 hw60
  obtain ⟨w_clg, hL_clg, hS13⟩ := carve_u64_step (workPtr := workPtr) ho14 hle14 hw60
  obtain ⟨w_mmax, hL_mmax, hS14⟩ := carve_u64_step (workPtr := workPtr) ho15 hle15 hw60
  obtain ⟨w_mcnt, hL_mcnt, hS15⟩ := carve_u64_step (workPtr := workPtr) ho16 hle16 hw60
  obtain ⟨w_cj, hL_cj, hS16⟩ := carve_u64_step (workPtr := workPtr) ho17 hle17 hw60
  obtain ⟨w_tmpB, hL_tmpB, hS17⟩ := carve_u64_step (workPtr := workPtr) ho18 ho18Le hw60
  let sb0 : L0C1Bufs :=
    ⟨w_pHi, w_pBeta, w_w2n, w_cnHi, b_cnOk, b_sa, w_sm, b_ta, w_th, w_tf, w_tu, w_clg, w_mmax,
      w_mcnt, w_cj, w_tmpB⟩
  refine ⟨w_prob, w_st, sb0, wb.drop L.o18, hL_prob, hL_st,
    ⟨hL_pHi, hL_pBeta, hL_w2n, hL_cnHi, hL_cnOk, hL_sa, hL_sm, hL_ta, hL_th, hL_tf, hL_tu,
     hL_clg, hL_mmax, hL_mcnt, hL_cj, hL_tmpB⟩,
    by rw [List.length_drop, Nat.add_sub_of_le ho18Le], ?_, ?_⟩
  · have h64 : workPtr + 64#64 = workPtr + BitVec.ofNat 64 L.o0 := rfl
    have hd64 : wb.drop 64 = wb.drop L.o0 := rfl
    change bytes (workPtr + 64#64) (wb.drop 64) = _
    rw [h64, hd64, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13, hS14,
      hS15, hS16, hS17]
    dsimp only [sb0]; simp only [sep_assoc]; rfl
  · intro ows' probW' stW' sb' tailBs' howL hprL hstL hwf' htail'L
    exact l0c1_work_rejoin (o0 := L.o0) (o1 := L.o1) (o2 := L.o2) (o3 := L.o3) (o4 := L.o4)
      (o5 := L.o5) (o6 := L.o6) (o7 := L.o7) (o8 := L.o8) (o9 := L.o9) (o10 := L.o10)
      (o11 := L.o11) (o12 := L.o12) (o13 := L.o13) (o14 := L.o14) (o15 := L.o15)
      (o16 := L.o16) (o17 := L.o17) (o18 := L.o18)
      h0d ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho15 ho16 ho17 ho18
      ho18Le (by rw [htail'L, List.length_drop]) hw60 ows' probW' stW' sb' howL hprL hstL hwf'

/-- Splits `array64 certPtr cws` into `[0..8)`, `lam0` (`[8..8+p)`), optional `comp_id`
(`[8+p..8+2*p)`), and tail `[hdr_tail..)` for `l0c1_validate_prob` and `L0C1CertRo`! -/
public theorem l0c1_cert_split_lam0_comp {certPtr : BitVec 64} {cws : List (BitVec 64)}
    {p : Nat} {flags : BitVec 64} (hpM : p ≤ l0c1MaxP)
    (hlen : 8 + p + (if l0c1HasCompDist flags then p else 0) ≤ cws.length) :
    let lam0Ws := (cws.drop 8).take p
    let compWs := (cws.drop (8 + p)).take p
    let tailOff := 8 + p + (if l0c1HasCompDist flags then p else 0)
    lam0Ws.length = p ∧ (l0c1HasCompDist flags = true → compWs.length = p) ∧
    (∀ j < p, lam0Ws.getD j 0#64 = cws.getD (8 + j) 0#64) ∧
    (l0c1HasCompDist flags = true → ∀ j < p, compWs.getD j 0#64 = cws.getD (8 + p + j) 0#64) ∧
    array64 certPtr cws =
      (array64 certPtr (cws.take 8) ⋆
       array64 (certPtr + 64#64) lam0Ws ⋆
       (if l0c1HasCompDist flags then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
         p))) compWs else emp) ⋆
       array64 (certPtr + BitVec.ofNat 64 (8 * tailOff)) (cws.drop tailOff)) := by
  have h8p : 8 + p ≤ cws.length := Nat.le_trans (Nat.le_add_right _ _) hlen
  have h8 : 8 ≤ cws.length := Nat.le_trans (Nat.le_add_right 8 p) h8p
  have hpD8 : p ≤ (cws.drop 8).length := by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h8p
  have hp16k : p ≤ 16384 := hpM
  have h64_8p : 8 * 8 + 8 * p < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hp16k) _) (by decide)
  have h88p_8p : 8 * (8 + p) + 8 * p < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 8))
      (Nat.mul_le_mul_left 8 hp16k)) (by decide)
  refine ⟨List.length_take_of_le hpD8, fun hcd => ?_,
    fun j hj => by simp [List.getD_eq_getElem?_getD, hj],
    fun _ j hj => by simp [List.getD_eq_getElem?_getD, hj], ?_⟩
  · rw [ite_eq_left hcd] at hlen
    exact List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  · by_cases hcd : l0c1HasCompDist flags = true
    · simp only [hcd, ↓reduceIte] at hlen ⊢
      have hpD8p : p ≤ (cws.drop (8 + p)).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen
      rw [array64_split_at certPtr cws 8 h8,
        array64_split_at (certPtr + BitVec.ofNat 64 (8 * 8)) (cws.drop 8) p hpD8,
        List.drop_drop, bv64_add_ofNat_assoc certPtr (8 * 8) (8 * p) h64_8p,
        ← Nat.mul_add 8 8 p,
        array64_split_at (certPtr + BitVec.ofNat 64 (8 * (8 + p))) (cws.drop (8 + p)) p hpD8p,
        List.drop_drop, bv64_add_ofNat_assoc certPtr (8 * (8 + p)) (8 * p) h88p_8p,
        ← Nat.mul_add 8 (8 + p) p]
      change (array64 certPtr (cws.take 8) ⋆ (array64 (certPtr + 64#64) _ ⋆ _)) = _
      ac_rfl
    · have hcdF : l0c1HasCompDist flags = false := Bool.eq_false_iff.mpr hcd
      simp only [hcdF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen ⊢
      rw [array64_split_at certPtr cws 8 h8,
        array64_split_at (certPtr + BitVec.ofNat 64 (8 * 8)) (cws.drop 8) p hpD8,
        List.drop_drop, bv64_add_ofNat_assoc certPtr (8 * 8) (8 * p) h64_8p,
        ← Nat.mul_add 8 8 p]
      change (array64 certPtr (cws.take 8) ⋆ (array64 (certPtr + 64#64) _ ⋆ _)) = _
      rw [sep_emp]; ac_rfl

public theorem array64_cert_to_certRo {certPtr : BitVec 64} {cws : List (BitVec 64)}
    {p : Nat} {flags : BitVec 64} {R : Mem 64 → Prop} (hpM : p ≤ l0c1MaxP)
    (hlen : 8 + p + (if l0c1HasCompDist flags then p else 0) ≤ cws.length) :
    L0C1CertRo flags (certPtr + 64#64)
      (if l0c1HasCompDist flags then certPtr + BitVec.ofNat 64 (8 * (8 + p)) else 0#64)
      certPtr ((cws.drop 8).take p) ((cws.drop (8 + p)).take p) cws (array64 certPtr cws ⋆ R) := by
  have hsp := l0c1_cert_split_lam0_comp (certPtr := certPtr) hpM hlen
  intro mR hmR
  refine ⟨?_, ?_, ⟨R, hmR⟩⟩
  · rw [hsp.2.2.2.2] at hmR
    exact ⟨array64 certPtr (cws.take 8) ⋆
      (if l0c1HasCompDist flags then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
        p))) ((cws.drop (8 + p)).take p) else emp) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (8 + p + if l0c1HasCompDist flags then p else 0)))
        (cws.drop (8 + p + if l0c1HasCompDist flags then p else 0)) ⋆ R, sep_cast hmR (by ac_rfl)⟩
  · intro hcd; simp only [hcd, ↓reduceIte]; rw [hsp.2.2.2.2] at hmR;
    simp only [hcd, ↓reduceIte] at hmR
    exact ⟨array64 certPtr (cws.take 8) ⋆ array64 (certPtr + 64#64) ((cws.drop 8).take p) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (8 + p + p))) (cws.drop (8 + p + p)) ⋆ R,
      sep_cast hmR (by ac_rfl)⟩

/-- 4-chunk split of 39-word `BwenL0C1StateMem` (`10 + 10 + 10 + 9`) for fast `FrameCalc` init! -/
public theorem l0c1StMem_split4 (stPtr : BitVec 64) (ws : List (BitVec 64)) (hlen : ws.length =
  39) :
    array64 stPtr ws =
      (array64 stPtr (ws.take 10) ⋆
       array64 (stPtr + 80#64) ((ws.drop 10).take 10) ⋆
       array64 (stPtr + 160#64) ((ws.drop 20).take 10) ⋆
       array64 (stPtr + 240#64) (ws.drop 30)) := by
  rw [array64_split_at stPtr ws 10 (hlen ▸ (by decide : 10 ≤ 39)),
    show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl,
    array64_split_at (stPtr + 80#64) (ws.drop 10) 10
      (by rw [List.length_drop, hlen]; decide),
    show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl,
    List.drop_drop,
    bv64_add_ofNat_assoc stPtr 80 80 (by decide),
    show BitVec.ofNat 64 (80 + 80) = 160#64 from rfl,
    array64_split_at (stPtr + 160#64) (ws.drop 20) 10
      (by rw [List.length_drop, hlen]; decide),
    show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl,
    List.drop_drop,
    bv64_add_ofNat_assoc stPtr 160 80 (by decide),
    show BitVec.ofNat 64 (160 + 80) = 240#64 from rfl]
  ac_rfl

public theorem l0c1StMem_join4 (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.err_code,
        st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
     array64 (stPtr + 80#64) [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
        st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax] ⋆
     array64 (stPtr + 160#64) [st.pTileMpCnt, st.pCjBuf, st.pTmpBeta, st.flags, st.cardK,
        st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
     array64 (stPtr + 240#64) [st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked,
        st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]) =
    BwenL0C1StateMem stPtr st := by
  unfold BwenL0C1StateMem; rw [l0c1StList_eq]
  have h := l0c1StMem_split4 stPtr (l0c1StList st) rfl
  rw [h]; rfl

private theorem list_cons_of_len {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ x tl, xs = x :: tl ∧ tl.length = n := by
  cases xs with
  | nil => cases h
  | cons x tl => exact ⟨x, tl, rfl, Nat.succ.inj h⟩

public theorem bwenL0C1Prob_of_words (a : BitVec 64) (ws : List (BitVec 64)) (hlen : ws.length =
  10) :
    ∃ ps : BwenL0C1ProbStruct, array64 a ws = BwenL0C1ProbMem a ps := by
  obtain ⟨w0, t1, rfl, h1⟩ := list_cons_of_len hlen; obtain ⟨w1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨w2, t3, rfl, h3⟩ := list_cons_of_len h2; obtain ⟨w3, t4, rfl, h4⟩ := list_cons_of_len h3
  obtain ⟨w4, t5, rfl, h5⟩ := list_cons_of_len h4; obtain ⟨w5, t6, rfl, h6⟩ := list_cons_of_len h5
  obtain ⟨w6, t7, rfl, h7⟩ := list_cons_of_len h6; obtain ⟨w7, t8, rfl, h8⟩ := list_cons_of_len h7
  obtain ⟨w8, t9, rfl, h9⟩ := list_cons_of_len h8; obtain ⟨w9, t10, rfl, h10⟩ := list_cons_of_len h9
  rw [List.eq_nil_of_length_eq_zero h10]
  exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩, rfl⟩

public theorem list_len8_elim {α : Type} (xs : List α) (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h; obtain ⟨x1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨x2, t3, rfl, h3⟩ := list_cons_of_len h2; obtain ⟨x3, t4, rfl, h4⟩ := list_cons_of_len h3
  obtain ⟨x4, t5, rfl, h5⟩ := list_cons_of_len h4; obtain ⟨x5, t6, rfl, h6⟩ := list_cons_of_len h5
  obtain ⟨x6, t7, rfl, h7⟩ := list_cons_of_len h6; obtain ⟨x7, t8, rfl, h8⟩ := list_cons_of_len h7
  rw [List.eq_nil_of_length_eq_zero h8]
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

public theorem list_len9_elim {α : Type} (xs : List α) (h : xs.length = 9) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8, xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list_len8_elim t1 h1
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩

public theorem list_len10_elim {α : Type} (xs : List α) (h : xs.length = 10) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9, xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, rfl⟩ := list_len9_elim t1 h1
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, rfl⟩

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

public theorem parsedL0C1Prob_bytes_eq {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    (hLay : ParsedL0C1ProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat ∧
    bytes bufPtr (bytes64 pws) =
      (array64 bufPtr (pws.take 8) ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
       array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) := by
  rcases hLay with ⟨_, _, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hsz, _,
    hpX, hpY, hpLp, hpLn, hpRho, hpLo, hpHi, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  have hlen : pws.length = 8 + n * p + n + 5 * p := by
    unfold l0c1ProbBytesSize at hsz
    have hok : (ps.n.toNat == 0 || ps.p.toNat == 0 || ps.n.toNat > bwenMaxDim ||
        ps.p.toNat > l0c1MaxP || (0 : Nat) != 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
      exact ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, hnM⟩, hpM⟩, by decide⟩
    simp only [hok, Bool.false_eq_true, ↓reduceIte, bwenWireHdrBytes] at hsz
    have hmul : 8 * (8 + n * p + n + 5 * p) = 64 + n * p * 8 + n * 8 + p * 40 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 (n * p), Nat.mul_comm 8 n,
        ← Nat.mul_assoc 8 5 p, Nat.mul_comm (8 * 5) p]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (hsz.trans hmul.symm)
  have h5p : 5 * p = p + p + p + p + p := by
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h4p : 4 * p = p + p + p + p := by
    rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h3p : 3 * p = p + p + p := by
    rw [show (3 : Nat) = 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h2p : 2 * p = p + p := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hlen5 : pws.length = 8 + n * p + n + 4 * p + p := by
    rw [hlen, h5p, h4p, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  have hlen4 : 8 + n * p + n + 3 * p + p = 8 + n * p + n + 4 * p := by
    rw [h4p, h3p, Nat.add_assoc]
  have hlen3 : 8 + n * p + n + 2 * p + p = 8 + n * p + n + 3 * p := by
    rw [h3p, h2p, Nat.add_assoc]
  have hlen2 : 8 + n * p + n + p + p = 8 + n * p + n + 2 * p := by
    rw [h2p, Nat.add_assoc]
  have hle_hi : 8 + n * p + n + 4 * p + p ≤ pws.length := Nat.le_of_eq hlen5.symm
  have hle_lo : 8 + n * p + n + 3 * p + p ≤ pws.length :=
    hlen4 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_hi
  have hle_rho : 8 + n * p + n + 2 * p + p ≤ pws.length :=
    hlen3 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_lo
  have hle_ln : 8 + n * p + n + p + p ≤ pws.length :=
    hlen2 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_rho
  have hle_lp : 8 + n * p + n + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ p) hle_ln
  have hle_y : 8 + n * p + n ≤ pws.length := Nat.le_trans (Nat.le_add_right _ p) hle_lp
  have hle_x : 8 + n * p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ n) hle_y
  have hle_8 : 8 ≤ pws.length := Nat.le_trans (Nat.le_add_right _ (n * p)) hle_x
  have hDropLe : ∀ {k d : Nat}, k + d ≤ pws.length → d ≤ (pws.drop k).length := fun hk => by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk
  have hprod : n * p ≤ 1048576 * 16384 := Nat.mul_le_mul hnM hpM
  have h8len : 8 * pws.length ≤ 2 ^ 64 := by
    rw [hlen]
    have h1 : 8 + n * p + n + 5 * p ≤ 8 + 1048576 * 16384 + 1048576 + 5 * 16384 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hprod 8) hnM) (Nat.mul_le_mul_left 5 hpM)
    exact Nat.le_trans (Nat.mul_le_mul_left 8 h1) (by decide)
  refine ⟨by rw [hxW]; exact List.length_take_of_le (hDropLe hle_x),
    by rw [hyW]; exact List.length_take_of_le (hDropLe hle_y),
    by rw [hlpW]; exact List.length_take_of_le (hDropLe hle_lp),
    by rw [hlnW]; exact List.length_take_of_le (hDropLe hle_ln),
    by rw [hrhoW]; exact List.length_take_of_le (hDropLe hle_rho),
    by rw [hloW]; exact List.length_take_of_le (hDropLe hle_lo),
    by rw [hhiW]; exact List.length_take_of_le (hDropLe hle_hi), ?_⟩
  rw [bytes_bytes64_eq_array64 bufPtr pws h8len]
  rw [array64_split_at bufPtr pws 8 hle_8,
    show bufPtr + BitVec.ofNat 64 (8 * 8) = ps.pX from hpX.symm,
    array64_split_at ps.pX (pws.drop 8) (n * p) (hDropLe hle_x),
    List.drop_drop, ← hxW, ← hpY,
    array64_split_at ps.pY (pws.drop (8 + n * p)) n (hDropLe hle_y),
    List.drop_drop, ← hyW, ← hpLp,
    array64_split_at ps.pLamPos (pws.drop (8 + n * p + n)) p (hDropLe hle_lp),
    List.drop_drop, ← hlpW, ← hpLn,
    array64_split_at ps.pLamNeg (pws.drop (8 + n * p + n + p)) p (hDropLe hle_ln),
    List.drop_drop, hlen2, ← hlnW, ← hpRho,
    array64_split_at ps.pRho (pws.drop (8 + n * p + n + 2 * p)) p (hDropLe hle_rho),
    List.drop_drop, hlen3, ← hrhoW, ← hpLo,
    array64_split_at ps.pLo (pws.drop (8 + n * p + n + 3 * p)) p (hDropLe hle_lo),
    List.drop_drop, hlen4, ← hloW, ← hpHi,
    array64_split_at ps.pHi (pws.drop (8 + n * p + n + 4 * p)) p (hDropLe hle_hi),
    List.drop_drop, ← hhiW]
  have hDropNil : pws.drop (8 + n * p + n + 4 * p + p) = [] :=
    List.drop_eq_nil_of_le (Nat.le_of_eq hlen5)
  rw [hDropNil]; change (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ emp)))))))) = _
  rw [sep_emp]; ac_rfl

public theorem parsedL0C1Prob_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    (hLay : ParsedL0C1ProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat ∧
    (bytes bufPtr (bytes64 pws) ⋆ BwenL0C1ProbMem probOutPtr ps) =
      (L0C1ProbMem probOutPtr ps pb ⋆ array64 bufPtr (pws.take 8)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hbEq⟩ := parsedL0C1Prob_bytes_eq hLay
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [hbEq]; unfold L0C1ProbMem; ac_rfl

/-! ## 2. `bwen_l0_card_check_bytes_wp` Sub-AST Slices & Modular Proof (Function 19) -/

private c0_subexpr_slice! cbUpperHalf from bwen_l0_card_check_bytes_body at []
  cut [k_av at [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "l0c1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "l0c1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "l0c1_validate_prob", to_jnz 1, jnzT]]

private c0_subexpr! cbLowerHalf from bwen_l0_card_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "l0c1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "l0c1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "l0c1_validate_prob", to_jnz 1, jnzT]

-- Shallow upper subexprs from cbUpperHalf (depth < 250, private!)
private c0_subexpr! cbMidInitHdrU from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! cbAfterInitHdrU from cbMidInitHdrU at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! cbAfterGuardsU from cbAfterInitHdrU at [to_jnz 6, jnzF]

private c0_subexpr! cbAfterMinEffU from cbAfterGuardsU at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0]

private c0_subexpr! cbAfterParseU from cbAfterMinEffU at
  [after_call "l0c1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "l0c1_parse_prob_bytes", to_jnz 1, jnzT]

-- Shallow lower subexprs from cbLowerHalf (depth < 300, private!)
private c0_subexpr! cbAfterObbtP from cbLowerHalf at [to_group 1, body 0]

private c0_subexpr! cbCsInitP from cbAfterObbtP at
  [after_call "f64_mul_hi", after_call "f64_sub_lo", to_group 1, entry, to_jnz 1, jnzT, to_jnz 1,
    jnzT]

private c0_subexpr! cbScalarsP from cbCsInitP at
  [after_call "f64_div_hi", after_call "f64_mul_hi", after_call "f64_div_hi",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT]

-- Public non-exposed definitions (exact API signatures, 0 AST body bloat in pub .olean!)
public noncomputable def cbAfterValSub
    (a0 a1 a2 a3 a4 : Val i64) (a5 : Val f64) (a6 a7 a8 a9 : Val i64) (a10 : Val Ty.bool)
    (a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Val i64) : Expr Val Cont [i64] :=
  cbLowerHalf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20

public noncomputable def cbAfterObbtSub
    (a0 a1 a2 a3 a4 : Val i64) (a5 : Val f64)
    (a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Val i64) : Expr Val Cont [i64] :=
  cbAfterObbtP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17

public noncomputable def cbCsInitSub
    (a0 a1 a2 a3 a4 : Val i64) (a5 : Val f64)
    (a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Val i64) (a17 a18 a19 : Val f64) :
    Expr Val Cont [i64] :=
  cbCsInitP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19

public noncomputable def cbScalarsSub
    (a0 a1 a2 a3 a4 : Val i64) (a5 : Val f64)
    (a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Val i64) : Expr Val Cont [i64] :=
  cbScalarsP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16

public noncomputable def cbAfterParseSub
    (a0 a1 a2 a3 a4 : Val i64) (a5 : Val f64) (a6 a7 a8 a9 : Val i64)
    (a10 a11 : Val Ty.bool) (a12 a13 a14 a15 a16 a17 a18 a19 : Val i64) : Expr Val Cont [i64] :=
  cbAfterParseU a0 a1
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
      cbAfterValSub a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)
    a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19

public noncomputable def cbAfterMinEffSub
    (a0 a1 a2 a3 a4 a5 a6 a7 : Val i64) (a8 : Val f64) (a9 a10 a11 a12 : Val i64)
    (a13 a14 : Val Ty.bool) : Expr Val Cont [i64] :=
  cbAfterMinEffU a0 a1 a2 a3 a4
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
      cbAfterValSub a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14

public noncomputable def cbAfterGuardsSub (a0 a1 a2 a3 a4 a5 : Val i64) : Expr Val Cont [i64] :=
  cbAfterGuardsU a0 a1 a2 a3 a4 a5
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
      cbAfterValSub a2 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)

public noncomputable def cbAfterInitHdrSub (a0 a1 a2 a3 a4 a5 : Val i64) : Expr Val Cont [i64] :=
  cbAfterInitHdrU a0 a1 a2 a3 a4 a5
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
      cbAfterValSub a2 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)

public noncomputable def cbMidInitHdrSub (a0 a1 a2 a3 a4 a5 : Val i64) : Expr Val Cont [i64] :=
  cbMidInitHdrU a0 a1 a2 a3 a4 a5
    (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
      cbAfterValSub a2 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)

-- Exposed final two subexprs (small: ~26 KB total, lets CheckBytes bridge via c0_ast_rfl!)
c0_subexpr! cbAfterCsSub from cbScalarsSub at [to_loop 1]

c0_subexpr! cbAfterReplaySub from cbAfterCsSub at
  [body 0, to_jnz 1, jnzF,
   after_call "l0c1_replay_stream", to_jnz 1, jnzT,
   after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]

private theorem cb_body_eq_upper (a0 a1 a2 a3 a4 a5 : Val i64) :
    bwen_l0_card_check_bytes_body Val Cont (a0, a1, a2, a3, a4, a5, ()) =
      cbUpperHalf a0 a1 a2 a3 a4 a5
        (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
          cbAfterValSub a2 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
            b17 b18) := by
  c0_ast_rfl

public theorem cbMidInitHdrSub_eq :
    ∀ (arg_0 arg_1 arg_2 arg_3 arg_4 arg_5 : Val i64) (p p_1 : Tup Val [Ty.bool]) (p_2 p_3 : Tup
    Val [i64]) (p_4 : Tup Val [Ty.bool]) (Js : Tup Cont [[]]) (p_5 : Tup Val []) (p_6 : Tup Val
    [f64]) (Js_1 : Tup Cont [[]]) (p_7 : Tup Val []) (p_8 : Tup Val [f64]) (Js_2 : Tup Cont [[]])
    (p_9 : Tup Val []) (p_10 : Tup Val [f64]) (Js_3 : Tup Cont [[]]) (p_11 : Tup Val []),
    @exprGroupBody Val Cont [i64] [[]] Js_3 [] Member.here p_11 (@exprLetK Val Cont [i64] [f64]
    p_10 (@exprGroupBody Val Cont [i64] [[]] Js_2 [] Member.here p_9 (@exprLetK Val Cont [i64]
    [f64] p_8 (@exprGroupBody Val Cont [i64] [[]] Js_1 [] Member.here p_7 (@exprLetK Val Cont
    [i64] [f64] p_6 (@exprGroupBody Val Cont [i64] [[]] Js [] Member.here p_5 (@exprJnzF Val Cont
    [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_4 (@exprLetK Val Cont [i64] [i64] p_3 (@exprLetK
    Val Cont [i64] [i64] p_2 (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_1
    (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p (bwen_l0_card_check_bytes_body
    Val Cont (arg_0, arg_1, arg_2, arg_3, arg_4, arg_5, ())))))))))))))))) = cbMidInitHdrSub arg_0
    arg_1 arg_2 arg_3 arg_4 arg_5 := by
  intro a0 a1 a2 a3 a4 a5; intros; rw [cb_body_eq_upper]; exact cbMidInitHdrU_eq ..

public theorem cbAfterInitHdrSub_eq :
    ∀ (arg_0 arg_1 arg_2 arg_3 arg_4 arg_5 : Val i64) (Js : Tup Cont [[]]) (p : Tup Val []) (Js_1
    : Tup Cont [[]]) (p_1 : Tup Val []) (Js_2 : Tup Cont [[]]) (p_2 : Tup Val []) (Js_3 : Tup Cont
    [[]]) (p_3 : Tup Val []), @exprGroupBody Val Cont [i64] [[]] Js_3 [] Member.here p_3
    (@exprGroupBody Val Cont [i64] [[]] Js_2 [] Member.here p_2 (@exprGroupBody Val Cont [i64]
    [[]] Js_1 [] Member.here p_1 (@exprGroupBody Val Cont [i64] [[]] Js [] Member.here p
    (cbMidInitHdrSub arg_0 arg_1 arg_2 arg_3 arg_4 arg_5)))) = cbAfterInitHdrSub arg_0 arg_1 arg_2
    arg_3 arg_4 arg_5 := by
  intros; exact cbAfterInitHdrU_eq ..

public theorem cbAfterGuardsSub_eq :
    ∀ (arg_0 arg_1 arg_2 arg_3 arg_4 arg_5 : Val i64) (p p_1 p_2 : Tup Val [Ty.bool]) (p_3 : Tup
    Val [i64]) (p_4 : Tup Val [Ty.bool]) (p_5 p_6 : Tup Val [i64]) (p_7 : Tup Val [Ty.bool]) (p_8
    p_9 : Tup Val [i64]) (p_10 : Tup Val [Ty.bool]), @exprJnzF Val Cont [i64] (@exprLetK Val Cont
    [i64] [Ty.bool] p_10 (@exprLetK Val Cont [i64] [i64] p_9 (@exprLetK Val Cont [i64] [i64] p_8
    (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_7 (@exprLetK Val Cont [i64]
    [i64] p_6 (@exprLetK Val Cont [i64] [i64] p_5 (@exprJnzF Val Cont [i64] (@exprLetK Val Cont
    [i64] [Ty.bool] p_4 (@exprLetK Val Cont [i64] [i64] p_3 (@exprJnzF Val Cont [i64] (@exprLetK
    Val Cont [i64] [Ty.bool] p_2 (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_1
    (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p (cbAfterInitHdrSub arg_0 arg_1
    arg_2 arg_3 arg_4 arg_5))))))))))))))))) = cbAfterGuardsSub arg_0 arg_1 arg_2 arg_3 arg_4
    arg_5 := by
  intros; exact cbAfterGuardsU_eq ..

public theorem cbAfterMinEffSub_eq :
    ∀ (arg_0 arg_1 arg_2 arg_3 arg_4 arg_5 arg_0_1 : Val i64) (p p_1 : Tup Val [i64]) (ld : Val
    i64) (p_2 p_3 : Tup Val [i64]) (ld_1 : Val i64) (p_4 p_5 : Tup Val [i64]) (ld_2 : Val i64)
    (p_6 : Tup Val [f64]) (p_7 p_8 : Tup Val [i64]) (ld_3 : Val i64) (p_9 p_10 : Tup Val [i64])
    (ld_4 : Val i64) (p_11 p_12 : Tup Val [i64]) (ld_5 : Val i64) (arg_0_2 : Val f64) (p_13 p_14 :
    Tup Val [i64]) (ld_6 : Val i64) (p_15 p_16 : Tup Val [i64]) (ld_7 : Val i64) (Js : Tup Cont
    [[]]) (p_17 p_18 : Tup Val [Ty.bool]) (p_19 p_20 : Tup Val [i64]) (p_21 p_22 : Tup Val
    [Ty.bool]) (p_23 : Tup Val [i64]) (p_24 : Tup Val [Ty.bool]) (p_25 : Tup Val [i64]) (arg_0_3 :
    Val i64) (p_26 : Tup Val [i64]) (arg_0_4 : Val i64) (p_27 : Tup Val [i64]) (arg_0_5 : Val
    Ty.bool) (p_28 : Tup Val [i64]) (p_29 : Tup Val [Ty.bool]) (p_30 : Tup Val [i64]) (arg_0_6 :
    Val Ty.bool) (Js_1 : Tup Cont [[]]) (p_31 : Tup Val []), @exprGroupBody Val Cont [i64] [[]]
    Js_1 [] Member.here p_31 (@exprLetK Val Cont [i64] [Ty.bool] (arg_0_6, ()) (@exprLetK Val Cont
    [i64] [i64] p_30 (@exprLetK Val Cont [i64] [Ty.bool] p_29 (@exprLetK Val Cont [i64] [i64] p_28
    (@exprLetK Val Cont [i64] [Ty.bool] (arg_0_5, ()) (@exprLetK Val Cont [i64] [i64] p_27
    (@exprLetK Val Cont [i64] [i64] (arg_0_4, ()) (@exprLetK Val Cont [i64] [i64] p_26 (@exprLetK
    Val Cont [i64] [i64] (arg_0_3, ()) (@exprLetK Val Cont [i64] [i64] p_25 (@exprJnzF Val Cont
    [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_24 (@exprLetK Val Cont [i64] [i64] p_23 (@exprJnzT
    Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_22 (@exprJnzT Val Cont [i64] (@exprLetK
    Val Cont [i64] [Ty.bool] p_21 (@exprLetK Val Cont [i64] [i64] p_20 (@exprLetK Val Cont [i64]
    [i64] p_19 (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_18 (@exprJnzF Val
    Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_17 (@exprGroupEntry Val Cont [i64] [[]] Js
    (@exprLoadK Val Cont [i64] i64 ld_7 (@exprLetK Val Cont [i64] [i64] p_16 (@exprLetK Val Cont
    [i64] [i64] p_15 (@exprLoadK Val Cont [i64] i64 ld_6 (@exprLetK Val Cont [i64] [i64] p_14
    (@exprLetK Val Cont [i64] [i64] p_13 (@exprLetK Val Cont [i64] [f64] (arg_0_2, ()) (@exprLoadK
    Val Cont [i64] i64 ld_5 (@exprLetK Val Cont [i64] [i64] p_12 (@exprLetK Val Cont [i64] [i64]
    p_11 (@exprLoadK Val Cont [i64] i64 ld_4 (@exprLetK Val Cont [i64] [i64] p_10 (@exprLetK Val
    Cont [i64] [i64] p_9 (@exprLoadK Val Cont [i64] i64 ld_3 (@exprLetK Val Cont [i64] [i64] p_8
    (@exprLetK Val Cont [i64] [i64] p_7 (@exprLetK Val Cont [i64] [f64] p_6 (@exprLoadK Val Cont
    [i64] i64 ld_2 (@exprLetK Val Cont [i64] [i64] p_5 (@exprLetK Val Cont [i64] [i64] p_4
    (@exprLoadK Val Cont [i64] i64 ld_1 (@exprLetK Val Cont [i64] [i64] p_3 (@exprLetK Val Cont
    [i64] [i64] p_2 (@exprLoadK Val Cont [i64] i64 ld (@exprLetK Val Cont [i64] [i64] p_1
    (@exprLetK Val Cont [i64] [i64] p (@exprLetK Val Cont [i64] [i64] (arg_0_1, ())
    (cbAfterGuardsSub arg_0 arg_1 arg_2 arg_3 arg_4
    arg_5)))))))))))))))))))))))))))))))))))))))))))))))))))) = cbAfterMinEffSub arg_0 arg_1 arg_2
    arg_4 arg_5 arg_0_1 ld_3 ld_4 arg_0_2 ld_6 ld_7 arg_0_3 arg_0_4 arg_0_5 arg_0_6 := by
  intros; exact cbAfterMinEffU_eq ..

public theorem cbAfterParseSub_eq :
    ∀ (arg_0 arg_1 arg_2 arg_4 arg_5 arg_0_1 ld ld_1 : Val i64) (arg_0_2 : Val f64) (ld_2 ld_3
    arg_0_3 arg_0_4 : Val i64) (arg_0_5 arg_0_6 : Val Ty.bool) (p : Tup Val [i64]) (ld_4 : Val
    i64) (p_1 : Tup Val [i64]) (ld_5 : Val i64) (p_2 : Tup Val [i64]) (Js : Tup Cont [[]]) (p_3
    p_4 : Tup Val [Ty.bool]) (Js_1 : Tup Cont [[i64]]) (p_5 : Tup Val [i64]) (p_6 : Tup Val
    [Ty.bool]) (p_7 : Tup Val [i64]) (Js_2 : Tup Cont [[i64]]) (p_8 : Tup Val [i64]) (arg_0_7 :
    Val i64) (p_9 : Tup Val [Ty.bool]) (p_10 p_11 : Tup Val [i64]) (arg_0_8 arg_0_9 : Val i64)
    (p_12 p_13 : Tup Val [i64]) (arg_0_10 : Val i64) (p_14 p_15 p_16 : Tup Val [i64]) (arg_0_11 :
    Val i64) (p_17 p_18 p_19 : Tup Val [i64]) (arg_0_12 : Val i64) (p_20 : Tup Val [Ty.bool]),
    @exprJnzT Val Cont [i64] (@exprCallK Val Cont [i64] [Ty.bool] p_20 (@exprLetK Val Cont [i64]
    [i64] (arg_0_12, ()) (@exprLetK Val Cont [i64] [i64] p_19 (@exprLetK Val Cont [i64] [i64] p_18
    (@exprLetK Val Cont [i64] [i64] p_17 (@exprLetK Val Cont [i64] [i64] (arg_0_11, ()) (@exprLetK
    Val Cont [i64] [i64] p_16 (@exprLetK Val Cont [i64] [i64] p_15 (@exprLetK Val Cont [i64] [i64]
    p_14 (@exprLetK Val Cont [i64] [i64] (arg_0_10, ()) (@exprLetK Val Cont [i64] [i64] p_13
    (@exprLetK Val Cont [i64] [i64] p_12 (@exprLetK Val Cont [i64] [i64] (arg_0_9, ()) (@exprLetK
    Val Cont [i64] [i64] (arg_0_8, ()) (@exprLetK Val Cont [i64] [i64] p_11 (@exprLetK Val Cont
    [i64] [i64] p_10 (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_9 (@exprLetK
    Val Cont [i64] [i64] (arg_0_7, ()) (@exprGroupBody Val Cont [i64] [[i64]] Js_2 [i64]
    Member.here p_8 (@exprLetK Val Cont [i64] [i64] p_7 (@exprJnzF Val Cont [i64] (@exprLetK Val
    Cont [i64] [Ty.bool] p_6 (@exprGroupBody Val Cont [i64] [[i64]] Js_1 [i64] Member.here p_5
    (@exprJnzF Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_4 (@exprJnzF Val Cont [i64]
    (@exprLetK Val Cont [i64] [Ty.bool] p_3 (@exprGroupEntry Val Cont [i64] [[]] Js (@exprCallK
    Val Cont [i64] [i64] p_2 (@exprLoadK Val Cont [i64] i64 ld_5 (@exprLetK Val Cont [i64] [i64]
    p_1 (@exprLoadK Val Cont [i64] i64 ld_4 (@exprLetK Val Cont [i64] [i64] p (cbAfterMinEffSub
    arg_0 arg_1 arg_2 arg_4 arg_5 arg_0_1 ld ld_1 arg_0_2 ld_2 ld_3 arg_0_3 arg_0_4 arg_0_5
    arg_0_6))))))))))))))))))))))))))))))))))) = cbAfterParseSub arg_2 arg_4 arg_0_1 ld ld_1
    arg_0_2 ld_2 ld_3 arg_0_3 arg_0_4 arg_0_5 arg_0_6 ld_4 ld_5 arg_0_7 arg_0_8 arg_0_9 arg_0_10
    arg_0_11 arg_0_12 := by
  intros; exact cbAfterParseU_eq ..

public theorem cbAfterValSub_eq :
    ∀ (arg_2 arg_4 arg_0 ld ld_1 : Val i64) (arg_0_1 : Val f64) (ld_2 ld_3 arg_0_2 arg_0_3 : Val
    i64) (arg_0_4 arg_0_5 : Val Ty.bool) (ld_4 ld_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 arg_0_10
    arg_0_11 : Val i64) (p : Tup Val [i64]) (arg_0_12 : Val i64) (Js : Tup Cont [[i64]]) (arg_0_13
    : Val i64) (p_1 : Tup Val [Ty.bool]), @exprJnzT Val Cont [i64] (@exprCallK Val Cont [i64]
    [Ty.bool] p_1 (@exprGroupBody Val Cont [i64] [[i64]] Js [i64] Member.here (arg_0_13, ())
    (@exprLetK Val Cont [i64] [i64] (arg_0_12, ()) (@exprLetK Val Cont [i64] [i64] p
    (cbAfterParseSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 arg_0_4 arg_0_5
    ld_4 ld_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 arg_0_10 arg_0_11))))) = cbAfterValSub arg_2 arg_4
    arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 arg_0_5 ld_4 ld_5 arg_0_6 arg_0_7 arg_0_8
    arg_0_9 arg_0_10 arg_0_11 arg_0_12 arg_0_13 := by
  intros; rfl

public theorem cbAfterObbtSub_eq :
    ∀ (arg_2 arg_4 arg_0 ld ld_1 : Val i64) (arg_0_1 : Val f64) (ld_2 ld_3 arg_0_2 arg_0_3 : Val
    i64) (arg_0_4 : Val Ty.bool) (ld_4 ld_5 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 arg_0_10
    arg_0_11 arg_0_12 arg_0_13 : Val i64) (p p_1 p_2 p_3 p_4 p_5 p_6 p_7 p_8 p_9 p_10 p_11 p_12
    p_13 p_14 p_15 p_16 p_17 p_18 p_19 p_20 p_21 p_22 p_23 p_24 p_25 p_26 p_27 p_28 p_29 p_30 p_31
    p_32 p_33 p_34 p_35 p_36 p_37 p_38 p_39 p_40 p_41 p_42 p_43 p_44 p_45 p_46 p_47 p_48 p_49 p_50
    p_51 p_52 p_53 p_54 p_55 p_56 p_57 p_58 p_59 p_60 p_61 p_62 p_63 : Tup Val [i64]) (Js : Tup
    Cont [[]]) (p_64 : Tup Val []), @exprGroupBody Val Cont [i64] [[]] Js [] Member.here p_64
    (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_63 (@exprLetK Val Cont [i64]
    [i64] p_62 (@exprLetK Val Cont [i64] [i64] p_61 (@exprLetK Val Cont [i64] [i64] p_60
    (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_59 (@exprLetK Val Cont [i64]
    [i64] p_58 (@exprLetK Val Cont [i64] [i64] p_57 (@exprLetK Val Cont [i64] [i64] p_56
    (@exprLetK Val Cont [i64] [i64] p_55 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_54 (@exprLetK Val Cont [i64] [i64] p_53 (@exprLetK Val Cont [i64] [i64] p_52
    (@exprLetK Val Cont [i64] [i64] p_51 (@exprLetK Val Cont [i64] [i64] p_50 (@exprStoreK Val
    Cont [i64] (@exprLetK Val Cont [i64] [i64] p_49 (@exprLetK Val Cont [i64] [i64] p_48
    (@exprLetK Val Cont [i64] [i64] p_47 (@exprLetK Val Cont [i64] [i64] p_46 (@exprLetK Val Cont
    [i64] [i64] p_45 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_44 (@exprLetK
    Val Cont [i64] [i64] p_43 (@exprLetK Val Cont [i64] [i64] p_42 (@exprLetK Val Cont [i64] [i64]
    p_41 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_40 (@exprLetK Val Cont
    [i64] [i64] p_39 (@exprLetK Val Cont [i64] [i64] p_38 (@exprLetK Val Cont [i64] [i64] p_37
    (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_36 (@exprLetK Val Cont [i64]
    [i64] p_35 (@exprLetK Val Cont [i64] [i64] p_34 (@exprLetK Val Cont [i64] [i64] p_33
    (@exprLetK Val Cont [i64] [i64] p_32 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_31 (@exprLetK Val Cont [i64] [i64] p_30 (@exprLetK Val Cont [i64] [i64] p_29
    (@exprLetK Val Cont [i64] [i64] p_28 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_27 (@exprLetK Val Cont [i64] [i64] p_26 (@exprLetK Val Cont [i64] [i64] p_25
    (@exprLetK Val Cont [i64] [i64] p_24 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_23 (@exprLetK Val Cont [i64] [i64] p_22 (@exprLetK Val Cont [i64] [i64] p_21
    (@exprLetK Val Cont [i64] [i64] p_20 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_19 (@exprLetK Val Cont [i64] [i64] p_18 (@exprLetK Val Cont [i64] [i64] p_17
    (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_16 (@exprLetK Val Cont [i64]
    [i64] p_15 (@exprLetK Val Cont [i64] [i64] p_14 (@exprLetK Val Cont [i64] [i64] p_13
    (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_12 (@exprLetK Val Cont [i64]
    [i64] p_11 (@exprLetK Val Cont [i64] [i64] p_10 (@exprLetK Val Cont [i64] [i64] p_9 (@exprLetK
    Val Cont [i64] [i64] p_8 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_7
    (@exprLetK Val Cont [i64] [i64] p_6 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64]
    [i64] p_5 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_4 (@exprLetK Val Cont
    [i64] [i64] p_3 (@exprLetK Val Cont [i64] [i64] p_2 (@exprLetK Val Cont [i64] [i64] p_1
    (@exprLetK Val Cont [i64] [i64] p (@exprLetK Val Cont [i64] [i64] (arg_0_13, ())
    (cbAfterValSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 arg_0_4 ld_4 ld_5
    arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 arg_0_10 arg_0_11
    arg_0_12)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    cbAfterObbtSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 ld_4 ld_5 arg_0_5
    arg_0_6 arg_0_9 arg_0_11 arg_0_12 arg_0_13 := by
  intros; exact cbAfterObbtP_eq ..

public theorem cbCsInitSub_eq :
    ∀ (arg_2 arg_4 arg_0 ld ld_1 : Val i64) (arg_0_1 : Val f64) (ld_2 ld_3 arg_0_2 arg_0_3 ld_4
    ld_5 arg_0_4 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 : Val i64) (arg_0_10 : Val f64) (p : Tup
    Val [f64]) (arg_0_11 arg_0_12 : Val f64) (Js : Tup Cont [[]]) (p_1 p_2 : Tup Val [i64]) (p_3
    p_4 : Tup Val [Ty.bool]), @exprJnzT Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_4
    (@exprJnzT Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_3 (@exprLetK Val Cont [i64]
    [i64] p_2 (@exprLetK Val Cont [i64] [i64] p_1 (@exprGroupEntry Val Cont [i64] [[]] Js
    (@exprCallK Val Cont [i64] [f64] (arg_0_12, ()) (@exprCallK Val Cont [i64] [f64] (arg_0_11,
    ()) (@exprLetK Val Cont [i64] [f64] p (@exprLetK Val Cont [i64] [f64] (arg_0_10, ())
    (cbAfterObbtSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 ld_4 ld_5 arg_0_4
    arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9))))))))))) = cbCsInitSub arg_2 arg_4 arg_0 ld ld_1
    arg_0_1 ld_2 ld_3 arg_0_2 arg_0_3 ld_5 arg_0_4 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9
    arg_0_10 arg_0_11 arg_0_12 := by
  intros; exact cbCsInitP_eq ..

public theorem cbScalarsSub_eq :
    ∀ (arg_2 arg_4 arg_0 ld ld_1 : Val i64) (arg_0_1 : Val f64) (ld_2 ld_3 arg_0_2 arg_0_3 ld_4
    arg_0_4 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 : Val i64) (arg_0_10 arg_0_11 arg_0_12 : Val
    f64) (p : Tup Val [f64]) (p_1 : Tup Val [i64]) (p_2 p_3 p_4 : Tup Val [f64]) (p_5 : Tup Val
    [i64]) (Js : Tup Cont [[]]) (p_6 : Tup Val [i64]) (ld_5 : Val f64) (p_7 p_8 : Tup Val [i64])
    (p_9 : Tup Val [Ty.bool]) (p_10 : Tup Val [i64]) (ld_6 : Val f64) (p_11 p_12 : Tup Val [i64])
    (p_13 : Tup Val [Ty.bool]), @exprJnzT Val Cont [i64] (@exprLetK Val Cont [i64] [Ty.bool] p_13
    (@exprLetK Val Cont [i64] [i64] p_12 (@exprLetK Val Cont [i64] [i64] p_11 (@exprLoadK Val Cont
    [i64] f64 ld_6 (@exprLetK Val Cont [i64] [i64] p_10 (@exprJnzT Val Cont [i64] (@exprLetK Val
    Cont [i64] [Ty.bool] p_9 (@exprLetK Val Cont [i64] [i64] p_8 (@exprLetK Val Cont [i64] [i64]
    p_7 (@exprLoadK Val Cont [i64] f64 ld_5 (@exprLetK Val Cont [i64] [i64] p_6 (@exprGroupEntry
    Val Cont [i64] [[]] Js (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_5
    (@exprCallK Val Cont [i64] [f64] p_4 (@exprCallK Val Cont [i64] [f64] p_3 (@exprLetK Val Cont
    [i64] [f64] p_2 (@exprStoreK Val Cont [i64] (@exprLetK Val Cont [i64] [i64] p_1 (@exprCallK
    Val Cont [i64] [f64] p (cbCsInitSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3 arg_0_2
    arg_0_3 ld_4 arg_0_4 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 arg_0_10 arg_0_11
    arg_0_12))))))))))))))))))))) = cbScalarsSub arg_2 arg_4 arg_0 ld ld_1 arg_0_1 ld_2 ld_3
    arg_0_2 arg_0_3 ld_4 arg_0_4 arg_0_5 arg_0_6 arg_0_7 arg_0_8 arg_0_9 := by
  intros; exact cbScalarsP_eq ..

private c0_subexpr_slice! cbAfterCsSlice from cbAfterCsSub at []
  cut [k_rep at [body 0, to_jnz 1, jnzF,
    after_call "l0c1_replay_stream", to_jnz 1, jnzT,
    after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]]

public theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = cell64 a x; rw [sep_emp]

public theorem list_len_succ {α : Type} {l : List α} {n : Nat} (h : l.length = n + 1) :
    ∃ x xs, l = x :: xs ∧ xs.length = n := by
  cases l with
  | nil => simp at h
  | cons x xs => exact ⟨x, xs, rfl, by simpa using h⟩

private theorem list_len39_elim {α : Type} {l : List α} (hl : l.length = 39) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
           x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
           x36, x37, x38] := by
  have h10 : 10 ≤ l.length := hl ▸ (by decide : 10 ≤ 39)
  have h20 : 10 ≤ (l.drop 10).length := by rw [List.length_drop, hl]; decide
  have h30 : 10 ≤ (l.drop 20).length := by rw [List.length_drop, hl]; decide
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, ha⟩ :=
    list_len10_elim (l.take 10) (List.length_take_of_le h10)
  obtain ⟨x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, hb⟩ :=
    list_len10_elim ((l.drop 10).take 10) (List.length_take_of_le h20)
  obtain ⟨x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, hc⟩ :=
    list_len10_elim ((l.drop 20).take 10) (List.length_take_of_le h30)
  obtain ⟨x30, x31, x32, x33, x34, x35, x36, x37, x38, hd⟩ :=
    list_len9_elim (l.drop 30) (by rw [List.length_drop, hl])
  have heq : l = l.take 10 ++ (l.drop 10).take 10 ++ (l.drop 20).take 10 ++ l.drop 30 := by
    rw [List.append_assoc, List.append_assoc,
      show l.drop 30 = (l.drop 20).drop 10 by rw [List.drop_drop], List.take_append_drop,
      show l.drop 20 = (l.drop 10).drop 10 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [ha, hb, hc, hd] at heq
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
    x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
    x36, x37, x38, heq⟩

private theorem list_getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem list_getD_cons_succ {α : Type} (x : α) (xs : List α) (n : Nat) (d : α) :
    (x :: xs).getD (n + 1) d = xs.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

public theorem list39_sets_ptrs_eq {α : Type} (l : List α) (hl : l.length = 39) (d : α)
    (v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 : α) :
    ((((((((((((((((l.set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13
      v13).set 14 v14).set 15 v15).set 16 v16).set 17 v17).set 18 v18).set 19 v19).set 20 v20).set
        21 v21).set 22 v22) =
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d, l.getD 4 d, l.getD 5 d, l.getD 6 d,
     v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22,
     l.getD 23 d, l.getD 24 d, l.getD 25 d, l.getD 26 d, l.getD 27 d, l.getD 28 d, l.getD 29 d,
     l.getD 30 d, l.getD 31 d, l.getD 32 d, l.getD 33 d, l.getD 34 d, l.getD 35 d, l.getD 36 d,
     l.getD 37 d, l.getD 38 d] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, rfl⟩ := list_len39_elim hl
  simp only [List.set, list_getD_cons_succ, list_getD_cons_zero]

public theorem list39_sets_scalars_eq {α : Type} (l : List α) (hl : l.length = 39)
    (v0 v4 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v38 : α) :
    ((((((((((((((((l.set 23 v23).set 24 v24).set 25 v25).set 26 v26).set 27 v27).set 28 v28).set 29
      v29).set 30 v30).set 31 v31).set 32 v32).set 33 v33).set 34 v34).set 35 v35).set 38 v38).set 0
        v0).set 4 v4) =
    [v0, l.getD 1 v0, l.getD 2 v0, l.getD 3 v0, v4, l.getD 5 v0, l.getD 6 v0,
     l.getD 7 v0, l.getD 8 v0, l.getD 9 v0, l.getD 10 v0, l.getD 11 v0, l.getD 12 v0,
     l.getD 13 v0, l.getD 14 v0, l.getD 15 v0, l.getD 16 v0, l.getD 17 v0, l.getD 18 v0,
     l.getD 19 v0, l.getD 20 v0, l.getD 21 v0, l.getD 22 v0,
     v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
     l.getD 36 v0, l.getD 37 v0, v38] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, rfl⟩ := list_len39_elim hl
  simp only [List.set, list_getD_cons_succ, list_getD_cons_zero]

public theorem list39_sets_eq {α : Type} (l : List α) (hl : l.length = 39)
    (v0 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
     v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 : α) :
    ((((((((((((((((((((((((((((((l.set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12
      v12).set 13 v13).set 14 v14).set 15 v15).set 16 v16).set 17 v17).set 18 v18).set 19 v19).set
        20 v20).set 21 v21).set 22 v22).set 36 v36).set 37 v37).set 23 v23).set 24 v24).set 25
          v25).set 26 v26).set 27 v27).set 28 v28).set 29 v29).set 30 v30).set 31 v31).set 32
            v32).set 33 v33).set 34 v34 |>.set 35 v35 |>.set 38 v38 |>.set 0 v0 |>.set 4 v4) =
    [v0, l.getD 1 v0, l.getD 2 v0, l.getD 3 v0, v4, l.getD 5 v0, l.getD 6 v0,
     v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22,
     v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, rfl⟩ := list_len39_elim hl
  simp only [List.set, list_getD_cons_succ, list_getD_cons_zero]

@[expose] public def l0c1StOut4Rest (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 →
  Prop :=
  array64 stPtr ((l0c1StList st).take 7) ⋆
  array64 (stPtr + 64#64) (((l0c1StList st).drop 8).take 22) ⋆
  array64 (stPtr + 248#64) (((l0c1StList st).drop 31).take 3) ⋆
  array64 (stPtr + 280#64) (((l0c1StList st).drop 35).take 3)

public theorem l0c1StMem_split_out4 (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    array64 stPtr (l0c1StList st) =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆
       cell64 (stPtr + 240#64) st.poolLen ⋆
       cell64 (stPtr + 272#64) st.leavesChecked ⋆
       cell64 (stPtr + 304#64) st.minDLo ⋆
       l0c1StOut4Rest stPtr st) := by
  unfold l0c1StOut4Rest
  have h1 := array64_split_at stPtr (l0c1StList st) 7 (by simp [l0c1StList])
  have h2 := array64_split_at (stPtr + 56#64) ((l0c1StList st).drop 7) 1 (by simp [l0c1StList])
  have h3 := array64_split_at (stPtr + 64#64) ((l0c1StList st).drop 8) 22 (by simp [l0c1StList])
  have h4 := array64_split_at (stPtr + 240#64) ((l0c1StList st).drop 30) 1 (by simp [l0c1StList])
  have h5 := array64_split_at (stPtr + 248#64) ((l0c1StList st).drop 31) 3 (by simp [l0c1StList])
  have h6 := array64_split_at (stPtr + 272#64) ((l0c1StList st).drop 34) 1 (by simp [l0c1StList])
  have h7 := array64_split_at (stPtr + 280#64) ((l0c1StList st).drop 35) 3 (by simp [l0c1StList])
  have h8 := array64_split_at (stPtr + 304#64) ((l0c1StList st).drop 38) 1 (by simp [l0c1StList])
  rw [h1, show BitVec.ofNat 64 (8 * 7) = 56#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 56 (8 * 1) (by decide),
    show BitVec.ofNat 64 (56 + 8 * 1) = 64#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h3, List.drop_drop, bv64_add_ofNat_assoc stPtr 64 (8 * 22) (by decide),
    show BitVec.ofNat 64 (64 + 8 * 22) = 240#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h4, List.drop_drop, bv64_add_ofNat_assoc stPtr 240 (8 * 1) (by decide),
    show BitVec.ofNat 64 (240 + 8 * 1) = 248#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h5, List.drop_drop, bv64_add_ofNat_assoc stPtr 248 (8 * 3) (by decide),
    show BitVec.ofNat 64 (248 + 8 * 3) = 272#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h6, List.drop_drop, bv64_add_ofNat_assoc stPtr 272 (8 * 1) (by decide),
    show BitVec.ofNat 64 (272 + 8 * 1) = 280#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h7, List.drop_drop, bv64_add_ofNat_assoc stPtr 280 (8 * 3) (by decide),
    show BitVec.ofNat 64 (280 + 8 * 3) = 304#64 from rfl]
  simp only [Nat.reduceAdd]; rw [h8, List.drop_drop]; simp only [Nat.reduceAdd]
  have he7 : ((l0c1StList st).drop 7).take 1 = [st.pPoolPHi] := rfl
  have he30 : ((l0c1StList st).drop 30).take 1 = [st.poolLen] := rfl
  have he34 : ((l0c1StList st).drop 34).take 1 = [st.leavesChecked] := rfl
  have he38 : ((l0c1StList st).drop 38).take 1 = [st.minDLo] := rfl
  have he39 : (l0c1StList st).drop 39 = [] := rfl
  have heNil : array64 (stPtr + 304#64 + BitVec.ofNat 64 (8 * 1)) [] = emp :=
    array_nil (t := i64) (stPtr + 304#64 + BitVec.ofNat 64 (8 * 1))
  rw [he7, he30, he34, he38, he39, array64_one, array64_one, array64_one,
    array64_one, heNil, sep_emp]; ac_rfl

@[expose] public def l0c1StCnOkRest (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 →
  Prop :=
  array64 stPtr ((l0c1StList st).take 11) ⋆
  array64 (stPtr + 96#64) ((l0c1StList st).drop 12)

@[expose] public def l0c1StErrRest (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  array64 stPtr ((l0c1StList st).take 4) ⋆
  array64 (stPtr + 40#64) ((l0c1StList st).drop 5)

public theorem l0c1StMem_split_err (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    array64 stPtr (l0c1StList st) =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ l0c1StErrRest stPtr st) := by
  unfold l0c1StErrRest
  have h1 := array64_split_at stPtr (l0c1StList st) 4 (by simp [l0c1StList])
  have h2 := array64_split_at (stPtr + 32#64) ((l0c1StList st).drop 4) 1 (by simp [l0c1StList])
  rw [h1, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 32 8 (by decide),
      show BitVec.ofNat 64 (32 + 8) = 40#64 from rfl]
  have he4 : ((l0c1StList st).drop 4).take 1 = [st.cert.err_code] := rfl
  rw [he4, array64_one]; ac_rfl

private theorem bv64_add_ofNat_small {a b c : Nat} (hab : a + b = c)
    (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  subst hab
  have ha64 := nat_lt_pow64_of_pow60 ha; have hb64 := nat_lt_pow64_of_pow60 hb
  have hab64 : a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64]

private theorem bv64_mul_ofNat_left {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 c * x = BitVec.ofNat 64 (c * x.toNat) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : c * x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hx)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_mul_ofNat_right {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat * c) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : x.toNat * c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hc)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_c_mul_x_mul8 {x : BitVec 64} {c : Nat}
    (hc : c ≤ 16) (hx : x.toNat ≤ 1048576) :
    BitVec.ofNat 64 c * x * 8#64 = BitVec.ofNat 64 (c * x.toNat * 8) := by
  have hc30 : c < 2 ^ 30 := Nat.lt_of_le_of_lt hc (by decide)
  have hx30 : x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hx (by decide)
  have hcx30 : c * x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hc hx) (by decide)
  have hcx64 : c * x.toNat < 2 ^ 64 := Nat.lt_trans hcx30 (by decide)
  have hcx' : (BitVec.ofNat 64 (c * x.toNat)).toNat < 2 ^ 30 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]; exact hcx30
  rw [bv64_mul_ofNat_left hc30 hx30, bv64_mul_ofNat_right (by decide) hcx',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]

public theorem cb_st_offs {ph2 ph3 maxDBV : BitVec 64}
  {maxD o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat}
    (hnM : ph2.toNat ≤ bwenMaxDim) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hdM : maxD ≤ ph3.toNat + 2) (hMaxDEq : maxDBV.toNat = maxD)
    (ho3 : o3 < 2 ^ 50)
    (ho4 : o3 + 312 = o4) (ho5 : o4 + 2 * ph2.toNat * 8 = o5) (ho6 : o5 + ph3.toNat * 8 = o6)
    (ho7 : o6 + bwenAlign8 ph3.toNat = o7) (ho8 : o7 + maxD * bwenAlign8 ph3.toNat = o8)
    (ho9 : o8 + maxD * 8 = o9) (ho10 : o9 + 16 * bwenAlign8 ph3.toNat = o10)
    (ho11 : o10 + 16 * ph2.toNat * 8 = o11) (ho12 : o11 + 1024 = o12) (ho13 : o12 + 256 = o13)
    (ho14 : o13 + 16 * ph3.toNat * 8 = o14) (ho15 : o14 + 8192 = o15) (ho16 : o15 + 8192 = o16)
    (ho17 : o16 + ph3.toNat * 8 = o17) :
    BitVec.ofNat 64 o3 + (319#64 &&& ~~~7#64) = BitVec.ofNat 64 o4 ∧
    BitVec.ofNat 64 o4 + 2#64 * ph2 * 8#64 = BitVec.ofNat 64 o5 ∧
    BitVec.ofNat 64 o5 + ph3 * 8#64 = BitVec.ofNat 64 o6 ∧
    BitVec.ofNat 64 o6 + BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o7 ∧
    BitVec.ofNat 64 o7 + maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o8 ∧
    BitVec.ofNat 64 o8 + maxDBV * 8#64 = BitVec.ofNat 64 o9 ∧
    BitVec.ofNat 64 o9 + 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o10 ∧
    BitVec.ofNat 64 o10 + 16#64 * ph2 * 8#64 = BitVec.ofNat 64 o11 ∧
    BitVec.ofNat 64 o11 + 1024#64 = BitVec.ofNat 64 o12 ∧
    BitVec.ofNat 64 o12 + 256#64 = BitVec.ofNat 64 o13 ∧
    BitVec.ofNat 64 o13 + 16#64 * ph3 * 8#64 = BitVec.ofNat 64 o14 ∧
    BitVec.ofNat 64 o14 + 8192#64 = BitVec.ofNat 64 o15 ∧
    BitVec.ofNat 64 o15 + 8192#64 = BitVec.ofNat 64 o16 ∧
    BitVec.ofNat 64 o16 + ph3 * 8#64 = BitVec.ofNat 64 o17 := by
  have hn1M : ph2.toNat ≤ 1048576 := hnM; have hp16k : ph3.toNat ≤ 16384 := hpM
  have hp1M : ph3.toNat ≤ 1048576 := Nat.le_trans hp16k (by decide)
  have hd16k : maxD ≤ 16386 := Nat.le_trans hdM (Nat.add_le_add_right hp16k 2)
  have hStr : bwenAlign8 ph3.toNat ≤ 16391 := nat_bwenAlign8_ub hp16k
  have hStr30 : bwenAlign8 ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hStr (by decide)
  have hStr64 : bwenAlign8 ph3.toNat < 2 ^ 64 := Nat.lt_trans hStr30 (by decide)
  have hd30 : maxDBV.toNat < 2 ^ 30 := hMaxDEq ▸ Nat.lt_of_le_of_lt hd16k (by decide)
  have hp30 : ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hp16k (by decide)
  have hb4 : 312 < 2 ^ 40 := by decide
  have hb5 : 2 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn1M)) (by decide)
  have hb6 : ph3.toNat * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
  have hb7 : bwenAlign8 ph3.toNat < 2 ^ 40 := Nat.lt_of_le_of_lt hStr (by decide)
  have hb8 : maxD * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hd16k hStr) (by decide)
  have hb9 : maxD * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hd16k) (by decide)
  have hb10 : 16 * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hStr) (by decide)
  have hb11 : 16 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hn1M)) (by decide)
  have hb12 : 1024 < 2 ^ 40 := by decide
  have hb13 : 256 < 2 ^ 40 := by decide
  have hb14 : 16 * ph3.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hp16k)) (by decide)
  have hb15 : 8192 < 2 ^ 40 := by decide
  have hBump : ∀ {x y z k : Nat}, x + y = z → x < 2 ^ 50 + k * 2 ^ 40 → y < 2 ^ 40 →
      z < 2 ^ 50 + (k + 1) * 2 ^ 40 := fun {x y z k} hxy hx hy => by
    have h1 : x + y < 2 ^ 50 + k * 2 ^ 40 + 2 ^ 40 := Nat.add_lt_add hx hy
    rw [hxy, Nat.add_assoc, ← Nat.succ_mul] at h1; exact h1
  have hLt60 : ∀ {x k : Nat}, k ≤ 14 → x < 2 ^ 50 + k * 2 ^ 40 → x < 2 ^ 60 := fun hk hx =>
    Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
      (by decide))
  have ho3' : o3 < 2 ^ 50 + 0 * 2 ^ 40 := ho3; have ho4' := hBump ho4 ho3' hb4
  have ho5' := hBump ho5 ho4' hb5; have ho6' := hBump ho6 ho5' hb6
  have ho7' := hBump ho7 ho6' hb7; have ho8' := hBump ho8 ho7' hb8
  have ho9' := hBump ho9 ho8' hb9; have ho10' := hBump ho10 ho9' hb10
  have ho11' := hBump ho11 ho10' hb11; have ho12' := hBump ho12 ho11' hb12
  have ho13' := hBump ho13 ho12' hb13; have ho14' := hBump ho14 ho13' hb14
  have ho15' := hBump ho15 ho14' hb15; have ho16' := hBump ho16 ho15' hb15
  have h40_60 : ∀ {b : Nat}, b < 2 ^ 40 → b < 2 ^ 60 := fun h => Nat.lt_trans h (by decide)
  have h312 : (319#64 &&& ~~~7#64 : BitVec 64) = 312#64 := by decide
  have h2n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 2) (by decide) hn1M
  have hp8 := bv64_mul_ofNat_right (x := ph3) (c := 8) (by decide) hp30
  have hdsV : maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (maxD * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_right hStr30 hd30, hMaxDEq]
  have hd8V : maxDBV * 8#64 = BitVec.ofNat 64 (maxD * 8) := by
    rw [bv64_mul_ofNat_right (by decide) hd30, hMaxDEq]
  have h16s : 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (16 * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_left (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]; exact hStr30),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]
  have h16n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 16) (by decide) hn1M
  have h16p8 := bv64_c_mul_x_mul8 (x := ph3) (c := 16) (by decide) hp1M
  refine ⟨by rw [h312]; exact bv64_add_ofNat_small ho4 (hLt60 (by decide) ho3') (h40_60 hb4),
    by rw [h2n8]; exact bv64_add_ofNat_small ho5 (hLt60 (by decide) ho4') (h40_60 hb5),
    by rw [hp8]; exact bv64_add_ofNat_small ho6 (hLt60 (by decide) ho5') (h40_60 hb6),
    bv64_add_ofNat_small ho7 (hLt60 (by decide) ho6') (h40_60 hb7),
    by rw [hdsV]; exact bv64_add_ofNat_small ho8 (hLt60 (by decide) ho7') (h40_60 hb8),
    by rw [hd8V]; exact bv64_add_ofNat_small ho9 (hLt60 (by decide) ho8') (h40_60 hb9),
    by rw [h16s]; exact bv64_add_ofNat_small ho10 (hLt60 (by decide) ho9') (h40_60 hb10),
    by rw [h16n8]; exact bv64_add_ofNat_small ho11 (hLt60 (by decide) ho10') (h40_60 hb11),
    bv64_add_ofNat_small ho12 (hLt60 (by decide) ho11') (h40_60 hb12),
    bv64_add_ofNat_small ho13 (hLt60 (by decide) ho12') (h40_60 hb13),
    by rw [h16p8]; exact bv64_add_ofNat_small ho14 (hLt60 (by decide) ho13') (h40_60 hb14),
    bv64_add_ofNat_small ho15 (hLt60 (by decide) ho14') (h40_60 hb15),
    bv64_add_ofNat_small ho16 (hLt60 (by decide) ho15') (h40_60 hb15),
    by rw [hp8]; exact bv64_add_ofNat_small ho17 (hLt60 (by decide) ho16') (h40_60 hb6)⟩

public theorem l0c1StMem_split_cnOk (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 88#64) st.pColNormOk ⋆ l0c1StCnOkRest stPtr st) := by
  unfold BwenL0C1StateMem l0c1StCnOkRest; rw [l0c1StList_eq]
  have h1 := array64_split_at stPtr (l0c1StList st) 11 (by simp [l0c1StList])
  have h2 := array64_split_at (stPtr + 88#64) ((l0c1StList st).drop 11) 1 (by simp [l0c1StList])
  rw [h1, show BitVec.ofNat 64 (8 * 11) = 88#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 88 8 (by decide),
      show BitVec.ofNat 64 (88 + 8) = 96#64 from rfl]
  have he11 : ((l0c1StList st).drop 11).take 1 = [st.pColNormOk] := rfl
  rw [he11, array64_one]; ac_rfl

public theorem cb_after_replay_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr certPtr workPtr stPtr poolMBV ph3 flagsBit kBit dminBit : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stR : BwenL0C1StateStruct} {sbR : L0C1Bufs}
    {R RoutSh : Mem 64 → Prop} {mR : Mem 64}
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hDecP : decodeProbWords pws = some P)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit (cws.getD 6 0#64).toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hcwsGe8 : 8 ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit)
    (hCertSp : ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      True)
    (hWfR : L0C1BufsWf P.n P.p poolMBV.toNat (l0c1MaxDepth flagsBit) sbR)
    (hplPos : 1 ≤ stR.poolLen.toNat) (hplLeM : stR.poolLen.toNat ≤ poolMBV.toNat)
    (hlcPos : l0c1IsSharded flagsBit = false → 0 < stR.leavesChecked.toNat)
    (hmdFin : f64IsFinite stR.minDLo = true)
    (hPoolFinR : PoolWordsFinite P.p stR.poolLen.toNat sbR.poolPHiWs sbR.poolBetaWs)
    (hInvR : L0C1PoolInv P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit kBit.toNat (f64ValRat dminBit)
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0)
      poolMBV.toNat (decodePool P.p sbR.poolPHiWs sbR.poolBetaWs stR.poolLen.toNat)
      (f64ValRat (cws.getD 2 0#64)) [] [] (l0c1FrontierExtra P.n P.p cws))
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64) (hDminEq : dminBit =
      cws.getD 5 0#64)
    (hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mR)
    (hPackOut : ∀ (ows : List (BitVec 64)) (mF : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterReplaySub workPtr poolMBV stPtr) mR := by
  unfold cbAfterReplaySub
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  -- Step 9: `okR = true` & unseen `X` certified! Write 8 output header words, return `1`!
  have hpHiL : sbR.poolPHiWs.length = l0c1PoolM flagsBit := by
    have h := hWfR.1; rwa [hPoolMEq] at h
  have h0LtM : 0 < sbR.poolPHiWs.length := hpHiL ▸ hM1
  rw [l0c1StMem_split_out4] at hmRUnp hPackOut
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJeGap : J () mR := by
        apply hJ () mR; sym => fsteps; tactic =>
          refine (hPackOut [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] _ rfl
            (by framecalc)).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
            hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hBestPF : f64IsFinite (sbR.poolPHiWs.getD 0 0#64) = true := by
            rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
            exact (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
          refine wp_join_same_eb (ts := [f64])
            (fun (gapOut, ()) => f64IsFinite gapOut = true)
            (fun Jg hJg => by
              sym =>
                fsteps_nogrp
                · tactic => exact f64IsFinite_zero
                · tactic => exact hGapF)
            (fun _ (gapOut, ()) hGapOutF => ?_)
          sym =>
            fsteps
            tactic =>
              let owsFin : List (BitVec 64) :=
                [1#64, stR.minDLo, sbR.poolPHiWs.getD 0 0#64, gapOut, 0#64,
                 stR.leavesChecked, stR.poolLen, poolMBV]
              refine (hPackOut owsFin _ rfl ?_).elim
                fun wb' ⟨hwb'L, howsEq, hpHiEq, hpBetaEq, hwb'M⟩ =>
                hQ 1#64 wb' _ hwb'L (Or.inr rfl) hwb'M fun _ => ?_
              · dsimp only [owsFin]
                rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]; framecalc
              · refine ⟨pws, cws, owsFin, sbR.poolPHiWs, sbR.poolBetaWs,
                  cws.getD 2 0#64, flagsBit, kBit, dminBit, cws.getD 6 0#64, cws.getD 7 0#64,
                  stR.poolLen.toNat, l0c1PoolM flagsBit, l0c1MaxDepth flagsBit,
                  hpwsB, hcwsB, howsEq, hcwsGe8, hMagic, hVer, rfl, hFlagsEq.symm, hKEq.symm,
                  hDminEq.symm, rfl, rfl, hTolF, hTolNN,
                  ⟨hFlagsMask, P, hDecP⟩, rfl, hM1, hMM, rfl, hd1, hDminOk,
                  rfl, rfl, hmdFin, hBestPF, hGapOutF, rfl, hlcPos,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; simp,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; change poolMBV.toNat =
                    (BitVec.ofNat 64 (l0c1PoolM flagsBit)).toNat; rw [hPoolMEq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMM (by decide))],
                  hplPos, by rw [← hPoolMEq]; exact hplLeM, fun P2 hDec => ?_⟩
                have hPEq : P = P2 := validatedL0C1Prob_eq_decodeProbWords hLayout hValP hDec
                subst hPEq
                have hlamEq : (fun j : Fin P.p =>
                    f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)) =
                      (fun j : Fin P.p => f64ValRat (lam0Ws.getD j.val 0#64)) := funext fun j => by
                  dsimp only [lam0Ws]; unfold l0c1HdrWords
                  rw [hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]
                have hcompEq : (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (cws.getD
                  (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) =
                    (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (compWs.getD j.val
                      0#64).toNat else 0) := funext fun j => by
                  by_cases hcd : l0c1HasCompDist flagsBit = true
                  · rw [ite_eq_left hcd, ite_eq_left hcd]; dsimp only [compWs]; unfold l0c1HdrWords
                    rw [hCertSp.2.2.2.1 hcd j.val (by rw [← hPp]; exact j.isLt)]
                    exact congrArg (fun k => (cws.getD k 0#64).toNat)
                      (congrArg (fun x => 8 + x + j.val) hPp)
                  · rw [ite_eq_right hcd, ite_eq_right hcd]
                refine ⟨hpHiEq, by rw [hPp]; exact hpBetaEq, hpHiL,
                  by have h := hWfR.2.1; rwa [hPoolMEq] at h,
                  by rw [hPp]; exact hkLeP, by rw [hPp]; exact hdM, hPoolFinR,
                  by rw [hlamEq, hcompEq]; exact hValidP,
                  fun j => by
                    unfold l0c1HdrWords
                    rw [← hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]; exact hLam0Fin j,
                  by rw [hlamEq, hcompEq, ← hPoolMEq]; exact hInvR⟩

@[expose] public def cbBufsEffSh (certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆ Rtail)

@[expose] public def cbOutEffSh (certPtr workPtr : BitVec 64) (o2 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbR : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (cws : List (BitVec 64)) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆ Rtail)

@[expose] public def cbBufsInitSh (probPtr certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (pb : List UInt8) (psP : BwenL0C1ProbStruct) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbOutSh (probPtr certPtr workPtr : BitVec 64) (o2 o18 : Nat)
    (psP : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (pws cws : List (BitVec 64)) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆
    array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbWorkRest (workPtr : BitVec 64)
    (o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (stW0 : List (BitVec 64)) (sb0 : L0C1Bufs) (tailBs : List UInt8) : Mem 64 → Prop :=
  Shield (array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs)

public theorem cb_unpack_err {H A3 A6 P0 A2 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
  A18 R : Mem 64 → Prop} :
    (H ⋆ A3 ⋆ A6 ⋆ (P0 ⋆ A2 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem with_j_sep {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {J : Cont []} {P : List (BitVec 64) → Mem 64 → Prop} {R : Mem 64 → Prop}
    {xs : List (BitVec 64)} {m : Mem 64}
    (h : (P xs ⋆ R) m) (hlen : xs.length = 39)
    (hmk : ∀ (xs' : List (BitVec 64)) (m' : Mem 64), xs'.length = 39 → (P xs' ⋆ R) m' → J () m')
    (k : J () m → wp Γ Q X e m) : wp Γ Q X e m := k (hmk xs m hlen h)

public theorem cb_cs_rep1 {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_cs_rep2 {Pr P8 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (P8 ⋆ H ⋆ A18 ⋆ R))) := by ac_rfl

public theorem cb_cs_pack_out {P0 P1 S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
  A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem cb_cs_rep_eff {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 Rt
    : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (H ⋆ Rt))) := by ac_rfl

public theorem cb_cs_pack_eff {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    Rt : Mem 64 → Prop} :
    (H ⋆ S ⋆ A6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ Rt) := by ac_rfl

public theorem with_wp_st_mem {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {P : Mem 64 → Prop} {m : Mem 64}
    (h : P m) (k : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m := k m h

public theorem cb_after_cs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stInit : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R Rtail : Mem 64 → Prop} {mCs : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hStFields :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
      stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
      stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
      stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
      stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
      stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
      stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
      stInit.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 ∧
      stInit.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 ∧
      stInit.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stInit.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stInit.pTileClG = workPtr + BitVec.ofNat 64 L.o13 ∧
      stInit.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 ∧
      stInit.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 ∧
      stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 ∧
      stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 ∧
      stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
      stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
      stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
      stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
      stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧ stInit.tileCnt = 0#64 ∧
      stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
        if l0c1HasCompDist flagsBit then ph3.toNat else 0) ∧
      stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits)
    (hCsOk : CsConstsOk P.n stInit.nCoeffHi stInit.etaN)
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hmCs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          l0c1StCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) mCs)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV (workPtr +
        BitVec.ofNat 64 L.o3)) mCs := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) mCs
  rw [cbAfterCsSlice_eq]
  generalize hkRep : cbAfterReplaySub workPtr poolMBV (workPtr + BitVec.ofNat 64 o3) = kRep
  unfold cbAfterCsSlice
  rcases hStFields with
    ⟨hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14, hF15, hF16, hF17,
     hFfl, hFk, hFm, hFd, hFnc, hFne, hFstr, hFpl, hFsp, hFtc, hFcp, hFlc, hFdm, hFmd⟩
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hcws58 : cws.length < 2 ^ 58 := by
    have h8c : 8 * cws.length = cb.length := by rw [← hcwsB, bytes64_length]
    exact Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_trans (h8c.symm ▸ hcb60) (by decide))
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RcnLoopSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      l0c1StCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)
  have hmCs' : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RcnLoopSh) mCs := hmCs
  clear hmCs
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mC =>
      ∃ cnOk : List (BitVec 8),
        (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RcnLoopSh) mC ∧
        cnOk.length = bwenAlign8 ph3.toNat ∧ jBV.toNat ≤ ph3.toNat ∧
        ∀ k < jBV.toNat, cnOk.getD k 0#8 = 0#8)
    (fun (jBV, ()) _ => ph3.toNat - jBV.toNat)
    (fun Jc hJc => by
      sym => fsteps; tactic =>
        exact ⟨sb0.colNormOkBs, hmCs', hsb0Wf.2.2.2.2.1, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun Jc (jBV, ()) mC ⟨cnOk, hmC, hcnOkL, hjLe, hcnZero⟩ ihc => ?_)
  by_cases hjDone : ph3.toNat ≤ jBV.toNat
  · let sbInit : L0C1Bufs := { sb0 with colNormOkBs := cnOk }
    have hsbInitWf : L0C1BufsWf P.n P.p stInit.poolM.toNat stInit.maxDepth.toNat sbInit := by
      rw [hPn, hPp, hFm, hFd, hPoolMEq, hMaxDEq]
      exact ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hcnOkL,
        hsb0Wf.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hCnInit : ColNormCacheOk P pbP sbInit.colNormHiWs sbInit.colNormOkBs := fun j hnz =>
      absurd (hcnZero j.val (Nat.lt_of_lt_of_le (hPp ▸ j.isLt) hjDone)) hnz
    let Rrep : Mem 64 → Prop :=
      array64 certPtr cws ⋆
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆ Rtail)
    have hmRep : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆ Rrep) mC := by
      have hmC' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆
          BwenL0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RbufsEff) mC := by
        rw [l0c1StMem_split_cnOk]; dsimp only [RcnLoopSh] at hmC; unfold Shield at hmC
        exact sep_cast hmC (by ac_rfl)
      dsimp only [RbufsEff] at hmC'; unfold cbBufsEffSh Shield at hmC'
      unfold L0C1StateMem; rw [hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14,
        hF15, hF16, hF17]
      dsimp only [sbInit, Rrep]; exact cb_cs_rep_eff ▸ hmC'
    have hCertRoRep : L0C1CertRo stInit.flags (certPtr +
      64#64) compPtrV certPtr lam0Ws compWs cws Rrep := by
      rw [hFfl, hCompPtrEq]; dsimp only [lam0Ws, compWs, Rrep]
      exact array64_cert_to_certRo hpM hcwsTail
    have hTailLt64 :
        8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
      have h1 : (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
        by_cases h : l0c1HasCompDist flagsBit = true <;> simp [h]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hpM 8) (Nat.le_trans h1 hpM))
        (by decide)
    have hAlignLt64 : bwenAlign8 ph3.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine head_wp_call
          (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, certPtr, clenW,
            workPtr + BitVec.ofNat 64 o3, ())) rfl
          (hReplay _ mC _ X
            ⟨psEff, pbP, P, lam0Ws, compWs, cws, stInit, sbInit, Rrep, hmRep,
              hCertRoRep, hValEff, by rw [hPp]; exact hCertSp.1,
              fun hcd => by rw [hFfl] at hcd; rw [hPp]; exact hCertSp.2.1 hcd,
              hclenDiv, hcwsGe8, hcws58,
              by rw [hFfl, hFlagsEq], by rw [hFne, hNeEq],
              by rw [hFcp, hFfl, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64]; rfl,
              by rw [hFcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64, hclenDiv]
                 exact hcwsTail,
              hTolF, hTolNN, hsbInitWf,
              by rw [hFstr, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlignLt64],
              by rw [hFk, hPp]; exact hkLeP,
              by rw [hFm, hPoolMEq]; exact hM1,
              by rw [hFm, hPoolMEq]; exact hMM,
              by rw [hFd, hMaxDEq]; exact hd1,
              by rw [hFd, hMaxDEq, hPp]; exact hdM,
              hFpl, hFlc, hCsOk, hCnInit,
              fun hob => by rw [hFfl] at hob; rw [hF17]; exact hObbtHyp hob,
              fun hme => by rw [hFfl] at hme; rw [ite_eq_left hme] at hDminOk; rw [hFdm]; exact
                hDminOk,
              ⟨by rw [hFfl, hFnc]; exact hValidP, hLam0Fin⟩,
              fun okR pbR stR sbR mR hPtR hxR hyR hlpR hlnR hrhoR hloR hhiRL hnoObR hWfR hmR
                hRepPost => ?_⟩)
        have hWfR0 : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
            sbR := by
          rw [← hPn, ← hPp, ← hPoolMEq, ← hMaxDEq, ← hFm, ← hFd]; exact hWfR
        have hFailPack : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64), L0C1PtEq stF stInit →
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF →
            ∀ (ows : List (BitVec 64)) (mF' : Mem 64), ows.length = 8 →
            (array64 workPtr ows ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF' →
            ∃ wb' : List UInt8, wb'.length = wb.length ∧
              bytes64 ows = wb'.take 64 ∧
              bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
              bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
                (l0c1PoolM flagsBit * ph3.toNat)) ∧
              (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF' := by
          intro stF _ hPtF _ ows mF' howL hmF'
          refine hPackCb ows pbR stF sbR mF' howL
            (hPtF.1.trans hF0) (hPtF.2.1.trans hF1) (hPtF.2.2.1.trans hF4)
            (hPtF.2.2.2.1.trans hF5) (hPtF.2.2.2.2.1.trans hF6) (hPtF.2.2.2.2.2.1.trans hF7)
            (hPtF.2.2.2.2.2.2.1.trans hF8) (hPtF.2.2.2.2.2.2.2.1.trans hF9)
            (hPtF.2.2.2.2.2.2.2.2.1.trans hF10) (hPtF.2.2.2.2.2.2.2.2.2.1.trans hF11)
            (hPtF.2.2.2.2.2.2.2.2.2.2.1.trans hF12) (hPtF.2.2.2.2.2.2.2.2.2.2.2.1.trans hF13)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF14)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF15)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF16)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF17)
            hxR hyR hlpR hlnR hrhoR hloR (by rw [← hPp]; exact hhiRL)
            (fun hno => hnoObR (by rw [hFfl]; exact hno)) hWfR0 ?_
          unfold L0C1StateMem BwenL0C1StateMem; rw [l0c1StList_eq]
          unfold cbOutEffSh Shield at hmF'; exact sep_cast hmF' (by ac_rfl)
        cases okR
        · have hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stR) ⋆
              array64 stR.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws Rtail) mR := by
            unfold L0C1StateMem BwenL0C1StateMem at hmR; rw [l0c1StList_eq] at hmR
            dsimp only [Rrep] at hmR; unfold cbOutEffSh Shield; exact sep_cast hmR (by ac_rfl)
          have hPackErr := hFailPack stR mR hPtR hmRUnp
          have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stR.cert.err_code ⋆
              Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stR ⋆
                array64 stR.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws Rtail)) mR := by
            rw [l0c1StMem_split_err] at hmRUnp; unfold Shield; exact sep_cast hmRUnp (by ac_rfl)
          clear hmRUnp hmR
          generalize hstPtrR : workPtr + BitVec.ofNat 64 o3 = stPtrR at hmErrPre hPackErr ⊢
          sym => fsteps; tactic =>
            rename_i hmPost
            subst hstPtrR
            refine (hPackErr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stR.cert.err_code, 0#64,
              0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
              hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
            rw [l0c1StMem_split_err]; unfold Shield at hmPost; exact sep_cast hmPost (by ac_rfl)
        obtain ⟨hplPos, hplLeM, hlcPos, hmdFin, hCnR, hPoolFinR, ⟨hiR, hboxR, hValR⟩, hInvR⟩ :=
          hRepPost rfl
        rw [hFm] at hplLeM; rw [hFfl] at hlcPos; rw [hFfl, hFk, hFdm, hFm] at hInvR
        -- Step 8b: call `l0c1_certify_unseen_x(prob, st)` to self-certify all unseen `X` columns!
        sym =>
          fstep; ftactic =>
            refine head_wp_call
              (vs := (workPtr + BitVec.ofNat 64 o2, workPtr + BitVec.ofNat 64 o3, ())) rfl
              (hCertUnseenX _ mR _ X
                ⟨psEff, pbR, unifiedProbWithHi P hiR hboxR, stR, sbR, Rrep, hmR, hValR,
                  by rw [hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hWfR,
                  hCnR,
                  fun okU stU mU hPtU hplU _ _ _ hlcU hmdU hmU hPostU => ?_⟩)
            have hPtUR := l0c1PtEq_trans hPtU hPtR
            have hmUUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                0#64, 0#64] ⋆
                array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stU) ⋆
                array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws Rtail) mU := by
              unfold L0C1StateMem BwenL0C1StateMem at hmU; rw [l0c1StList_eq] at hmU
              dsimp only [Rrep] at hmU; unfold cbOutEffSh Shield; exact sep_cast hmU (by fperm)
            have hPackU := hFailPack stU mU hPtUR hmUUnp
            clear hmU
            cases okU
            · have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64,
                  0#64, 0#64, 0#64] ⋆
                  cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stU.cert.err_code ⋆
                  Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stU ⋆
                    array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                    cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws Rtail)) mU := by
                rw [l0c1StMem_split_err] at hmUUnp; unfold Shield; exact sep_cast hmUUnp (by fperm)
              clear hmUUnp
              generalize hstPtrU : workPtr + BitVec.ofNat 64 o3 = stPtrU at hmErrPre hPackU ⊢
              sym => fsteps; tactic =>
                rename_i hmPost
                subst hstPtrU
                refine (hPackU [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stU.cert.err_code, 0#64,
                  0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
                  hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
                rw [l0c1StMem_split_err]; unfold Shield at hmPost; exact sep_cast hmPost (by fperm)
            have hXFinP : ∀ (i : Fin P.n) (j : Fin P.p),
                f64IsFinite (pbP.xWs.getD (j.val * P.n + i.val) 0#64) = true := by
              have h := hPostU rfl; rw [hxR] at h; exact h
            have hDecP : decodeProbWords pws = some P :=
              exists_decodeProbWords_of_validated_allXFin hLayout hValP hXFinP
            have hPostRep := cb_after_replay_wp (X := X) hSubHi hLayout hValP hDecP
              (by rw [← hNcEq]; exact hValidP) hLam0Fin hpwsB hcwsB
              hcwsGe8 hMagic hVer hTolF hTolNN hFlagsMask hM1 hMM hd1 hdM hDminOk hkLeP
              hPp hPoolMEq ⟨hCertSp.1, hCertSp.2.1, hCertSp.2.2.1, hCertSp.2.2.2.1, trivial⟩
              (by rw [hFm, hFd, hMaxDEq] at hWfR; exact hWfR)
              (hplU ▸ hplPos) (hplU ▸ hplLeM) (hlcU ▸ hlcPos) (hmdU ▸ hmdFin)
              (hplU ▸ hPoolFinR) (hplU ▸ hInvR)
              hFlagsEq hKEq hDminEq hmUUnp hPackU hQ
            dsimp only
            sym =>
              fstep; tactic => subst hkRep; exact hPostRep
  · have hjLt : jBV.toNat < ph3.toNat := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have hStrGe : ph3.toNat ≤ bwenAlign8 ph3.toNat := nat_bwenAlign8_le ph3.toNat
    have hjLtLen : jBV.toNat < cnOk.length := hcnOkL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    rw [hF6] at hmC
    sym =>
      fsteps_nogrp
      · tactic => rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
      · tactic =>
          rename_i pk hpk _ hmPost
          refine ⟨pk, by rw [hF6]; exact sep_cast hmPost (by ac_rfl),
            by rw [hpk, List.length_set, hcnOkL], by rw [hj1]; exact hjLt, fun k hk => ?_⟩
          rw [hj1] at hk; rw [hpk, FrameHelpers.list_set_getD_eq _ _ _ _ _ hjLtLen]
          by_cases hkj : k = jBV.toNat
          · rw [ite_eq_left hkj]
          · rw [ite_eq_right hkj]
            exact hcnZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

/-! ## 9. OBBT Branch Separation-Algebra & Packing Helpers -/

public theorem cb_obbt_pack_err_yes {H S C6 P2 A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
    PX PY PLP PLN PRH PLO PHI P8 EHI TR C R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R))) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by ac_rfl

public theorem cb_obbt_pack_cb_yes {P2 PX PY PLP PLN PRH PLO EHI S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11
    A12 A13 A14 A15 A16 A17 C H PHI P8 TR R : Mem 64 → Prop} :
    ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆
      (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17) ⋆
      C ⋆ H ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by ac_rfl

public theorem cb_obbt_unp_copy {P2 PX PY PLP PLN PRH PLO PHI P8 EHI TR H S C6 C A0 A1 A4 A5 A7
    A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} :
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆
      A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)))) := by ac_rfl

public theorem cb_obbt_unpack_nonneg {S H C6 P0 P1 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (S ⋆ (H ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((P0 ⋆ P1) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_repack_nn_fail {H S C6 Pr P8 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (H ⋆ ((Pr ⋆ P8) ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_repack_no {Pr P8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R)))) := by ac_rfl

public theorem cb_obbt_pack_err_no {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 P8 A18 R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_pack_cb_no {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    P8 A18 R : Mem 64 → Prop} :
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ (P8 ⋆ A18 ⋆ R)) =
    ((Pr ⋆ P8) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_nn_pre {Pr P8 Rest : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ Rest) = (Pr ⋆ (P8 ⋆ Rest)) := by ac_rfl

public theorem cb_obbt_nn_fail_sh {PrP8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    (PrP8 ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (H ⋆ (PrP8 ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) := by ac_rfl

public theorem cb_obbt_nn_fail_out {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem cb_obbt_to_copy0 {P2 PX PY PLP PLN PRH PLO PHI P8 S H C6 C A0 A1 A4 A5 A7 A8 A9
    A10 A11 A12 A13 A14 A15 A16 A17 EHI TR R : Mem 64 → Prop} :
    (((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ P8) ⋆
      (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR) ⋆ R)) =
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by ac_rfl

public theorem cb_obbt_to_loop0 {S P2 PHI EHI H C6 P8 PX PY PLP PLN PRH PLO C A0 A1 A4 A5 A7 A8
    A9 A10 A11 A12 A13 A14 A15 A16 A17 TR R : Mem 64 → Prop} :
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by ac_rfl

public abbrev CbPackPred (probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64)
    (pb cb wb : List UInt8) (cws : List (BitVec 64)) (psEff : BwenL0C1ProbStruct)
    (pbP : L0C1ProbBufs) (R Rtail : Mem 64 → Prop) : Prop :=
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
    (sbR : L0C1Bufs) (mF : Mem 64),
    ows.length = 8 →
    stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
    stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
    stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
    stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
    stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
    stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
    stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
    stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
    stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
    stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
    stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
    stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
    stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
    stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
    stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
    stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
    pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
    pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
    (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
    L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
    (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
      L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
      array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
    ∃ wb' : List UInt8, wb'.length = wb.length ∧
      bytes64 ows = wb'.take 64 ∧
      bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
      bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
        (l0c1PoolM flagsBit * ph3.toNat)) ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF

public theorem cb_obbt_mk_pack_yes {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hwb60 : wb.length < 2 ^ 60)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailGe : 8 * ph3.toNat ≤ tailBs.length)
    (hPp : P.p = ph3.toNat)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let psEff : BwenL0C1ProbStruct := { psP with pHi := workPtr + BitVec.ofNat 64 L.o18 }
    let Rtail : Mem 64 → Prop :=
      array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 L.o18 + BitVec.ofNat 64 (8 * ph3.toNat))
        (tailBs.drop (8 * ph3.toNat)) ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail := by
  intro L psEff Rtail
  have hProbBytes := (parsedL0C1Prob_bytes_eq hLayout).2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    let tailBs' := bytes64 pbP.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have hhiLP : pbP.hiWs.length = ph3.toNat := by rw [← hPp]; exact hValP.hhiL
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiLP, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbP.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiLP
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ :=
      hWorkRejoin ows psEff.toWords stW' sb0 tailBs' how rfl hstL' hsb0Wf ht'L
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    unfold cbBufsEffSh Shield L0C1ProbMem BwenL0C1ProbMem at hm'
    dsimp only [Rtail] at hm'
    have h1 := cb_obbt_pack_err_yes ▸ hm'
    rw [hJTail, ← hProbBytes, hpwsB, hwb'Eq, ← hCertArr] at h1; exact h1
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR hhiRL _ hWfR0 hmF
    let tailBs' := bytes64 pbR.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiRL, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbR.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiRL
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    obtain ⟨wb', hwb'L, ht1, ht2, ht3, hwb'Eq⟩ :=
      hWorkRejoin ows psEff.toWords (l0c1StList stR) sbR tailBs' how rfl rfl hWfR0 ht'L
    refine ⟨wb', hwb'L, ht1, ht2, ht3, ?_⟩
    unfold L0C1ProbMem BwenL0C1ProbMem L0C1StateMem BwenL0C1StateMem at hmF
    rw [l0c1StList_eq, h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      hxR, hyR, hlpR, hlnR, hrhoR, hloR] at hmF
    dsimp only [Rtail] at hmF
    have hm1' := cb_obbt_pack_cb_yes ▸ hmF
    rw [hJTail, ← hProbBytes, hpwsB, hwb'Eq, ← hCertArr] at hm1'; exact hm1'

public theorem cb_obbt_mk_pack_no {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hobF : l0c1HasObbt flagsBit = false)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 (64 +
        l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 (64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let Rtail : Mem 64 → Prop :=
      array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psP pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psP pbP R Rtail := by
  intro L Rtail
  have ho2Def : L.o2 = 64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8 := rfl
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ :=
      hWorkRejoin ows psP.toWords stW' sb0 tailBs how rfl hstL' hsb0Wf rfl
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    unfold cbBufsEffSh Shield at hm'; dsimp only [Rtail] at hm'
    have h1 := cb_obbt_pack_err_no ▸ hm'
    rw [ho2Def, ← hProbSpEq, ← ho2Def, hpwsB] at h1
    rw [← hwb'Eq, hCertArr]; unfold BwenL0C1ProbMem at h1; exact cb_obbt_nn_fail_out ▸ h1
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR _ hhiNo hWfR0 hmF
    have hpbEq : pbR = pbP := by
      cases pbR; cases pbP
      simp only [L0C1ProbBufs.mk.injEq] at hxR hyR hlpR hlnR hrhoR hloR ⊢
      exact ⟨hxR, hyR, hlpR, hlnR, hrhoR, hloR, hhiNo hobF⟩
    rw [hpbEq] at hmF
    obtain ⟨wb', hwb'L, ht1, ht2, ht3, hwb'Eq⟩ :=
      hWorkRejoin ows psP.toWords (l0c1StList stR) sbR tailBs how rfl rfl hWfR0 rfl
    refine ⟨wb', hwb'L, ht1, ht2, ht3, ?_⟩
    unfold L0C1StateMem BwenL0C1StateMem at hmF; rw [l0c1StList_eq] at hmF
    dsimp only [Rtail] at hmF
    have hm1' := cb_obbt_pack_cb_no ▸ hmF
    rw [ho2Def, ← hProbSpEq, ← ho2Def, hpwsB] at hm1'
    rw [← hwb'Eq, hCertArr]; unfold BwenL0C1ProbMem at hm1'
    rw [h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] at hm1'
    exact cb_cs_pack_out ▸ hm1'

public theorem cb_obbt_copy_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr effPtr pBV : BitVec 64} {psP : BwenL0C1ProbStruct}
    {hiWs effHi0 : List (BitVec 64)} {Rcopy : Mem 64 → Prop} {m1 : Mem 64}
    {Jobbt : Cont []} {hCmp}
    (hpM : pBV.toNat ≤ l0c1MaxP) (hhiL : hiWs.length = pBV.toNat)
    (heffL : effHi0.length = pBV.toNat)
    (hmLoop0 : (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
        psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi] ⋆
      array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ Rcopy) m1)
    (hJobbt : ∀ m',
      (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
          psP.pRho, psP.pLo, effPtr] ⋆
        array64 psP.pHi hiWs ⋆ array64 effPtr hiWs ⋆ Rcopy) m' →
      wp Γ Q X (Expr.jump Jobbt PUnit.unit) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ {
              sig := [Ty.bits 64, Ty.bits 64],
              code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool hCmp,
              args := (Arg.var p.fst, Arg.var pBV, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                         args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_2 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var effPtr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p_4 =>
            Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                        args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_5 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var ld, Arg.var p_5.fst, PUnit.unit) } fun p_6 =>
            Expr.load (Ty.float Fmt.d) (Arg.var p_6.fst) fun ld =>
            Expr.store (Arg.var ld) (Arg.var p_3.fst)
              (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                           args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                         args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p =>
            Expr.store (t := i64) (Arg.var effPtr) (Arg.var p.fst)
              (Expr.jump Jobbt PUnit.unit)))
          Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      m1 := by
  refine wp_loop_inv (ts := [i64])
    (fun (jjBV, ()) mL =>
      ∃ effHi : List (BitVec 64),
        (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
            psP.pRho, psP.pLo, psP.pHi] ⋆
          array64 psP.pHi hiWs ⋆ array64 effPtr effHi ⋆ Rcopy) mL ∧
        effHi.length = pBV.toNat ∧ jjBV.toNat ≤ pBV.toNat ∧
        ∀ k < jjBV.toNat, effHi.getD k 0#64 = hiWs.getD k 0#64)
    (fun (jjBV, ()) _ => pBV.toNat - jjBV.toNat)
    (fun Jcp hJcp =>
      head_wp_jump (vs := (0#64, ())) rfl rfl
        (hJcp (0#64, ()) m1 ⟨effHi0, hmLoop0, heffL, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun Jcp (jjBV, ()) mL ⟨effHi, hmL, heffCurL, hjjLe, hjjEq⟩ ihcp => ?_)
  by_cases hjjDone : pBV.toNat ≤ jjBV.toNat
  · have heffEq : effHi = hiWs := by
      apply List.ext_getElem (heffCurL.trans hhiL.symm)
      intro k hk1 hk2
      rw [getElem_eq_getD effHi 0#64 hk1 rfl, getElem_eq_getD hiWs 0#64 hk2 rfl]
      exact hjjEq k (Nat.lt_of_lt_of_le (heffCurL ▸ hk1) hjjDone)
    rw [heffEq] at hmL
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i hmAfterStore
        exact hJobbt _ (sep_cast hmAfterStore (by fperm))
  · have hjjLt : jjBV.toNat < pBV.toNat := Nat.lt_of_not_ge hjjDone
    have hjj1 := bv64_add1_toNat jjBV
      (Nat.lt_of_le_of_lt hjjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    sym =>
      fsteps_nogrp
      · tactic => rw [hjj1]; exact Nat.sub_lt_sub_left hjjLt (Nat.lt_succ_self _)
      · tactic =>
          rename_i pkE hpkE _ hmPost
          refine ⟨pkE, sep_cast hmPost (by fperm),
            by rw [hpkE, List.length_set, heffCurL], by rw [hjj1]; exact hjjLt, fun k hk => ?_⟩
          rw [hjj1] at hk
          rw [hpkE, FrameHelpers.list_set_getD_eq _ _ _ _ _ (heffCurL ▸ hjjLt)]
          by_cases hkj : k = jjBV.toNat
          · rw [ite_eq_left hkj, hkj]; exact getElem_eq_getD hiWs 0#64 (hhiL ▸ hjjLt) rfl
          · rw [ite_eq_right hkj]
            exact hjjEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

public theorem validatedL0C1Prob_with_pHi {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {P : UnifiedProb} (hValP : ValidatedL0C1Prob psP pbP P) (pHi' : BitVec 64) :
    ValidatedL0C1Prob { psP with pHi := pHi' } pbP P :=
  { hn := hValP.hn, hp := hValP.hp, hng := hValP.hng, hPng := hValP.hPng,
    hPkind := hValP.hPkind, hPgWeight := hValP.hPgWeight,
    hn1 := hValP.hn1, hnM := hValP.hnM, hp1 := hValP.hp1, hpM := hValP.hpM,
    hpXNe := hValP.hpXNe, hpYNe := hValP.hpYNe, hpLpNe := hValP.hpLpNe,
    hpLnNe := hValP.hpLnNe, hpRhoNe := hValP.hpRhoNe, hpLoNe := hValP.hpLoNe,
    hxL := hValP.hxL, hyL := hValP.hyL, hlpL := hValP.hlpL,
    hlnL := hValP.hlnL, hrhoL := hValP.hrhoL, hloL := hValP.hloL,
    hhiL := hValP.hhiL, hxVal := hValP.hxVal, hyFin := hValP.hyFin,
    hlpFin := hValP.hlpFin, hlnFin := hValP.hlnFin, hrhoFin := hValP.hrhoFin,
    hloDec := hValP.hloDec, hhiDec := hValP.hhiDec, hzero := hValP.hzero }

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers
