/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers`: Pure Buffer, Layout & Wire Helpers (`<= std3`)

Zero-`grind`, zero-`omega` helper lemmas supporting `Proofs/L0/PwqChecker/CheckBytes.lean`:
1. Bidirectional `work`-buffer carving & rejoining (`pwq1_work_carve`, `pwq1_work_rejoin`)
   matching `pwq1_work_bytes` (`o0..o16`, including `eff_hi` at `o15`).
2. `PWC1` certificate splitting (`pwq_cert_split_lam0_comp`, `array64_cert_to_pwqCertRo`) and
   `PWQ1` problem splitting (`parsedPwqProb_bytes_eq`, `parsedPwqProb_split`).
3. Exact `decodePwqProbWords` reconstruction (`exists_decodePwqProbWords_of_validated_allXFin`).
4. 38-word `BwenPwqState` & 13-word `BwenPwqProb` splits, BitVec64 offset arithmetic, and
   `array64` column splitting for the unseen-`X` certification loop.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
  (list_cons_of_len nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure `Nat` / `BitVec 64` / `List` Micro-Kit -/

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

private theorem all_finRange_eq_true {n : Nat} {f : Fin n → Bool}
    (h : ∀ i : Fin n, f i = true) : (List.finRange n).all f = true :=
  List.all_eq_true.mpr fun i _ => h i

private theorem list_getD_take_lt' {α : Type} (xs : List α) (k i : Nat) (d : α) (hi : i < k) :
    (xs.take k).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem list_getD_drop_eq' {α : Type} (xs : List α) (k i : Nat) (d : α) :
    (xs.drop k).getD i d = xs.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

public section

theorem nat_bwenAlign8_ub {p B : Nat} (hp : p ≤ B) : bwenAlign8 p ≤ B + 7 :=
  Nat.le_trans (Nat.div_mul_le_self (p + 7) 8) (Nat.add_le_add_right hp 7)

theorem bv64_add_ofNat_assoc (a : BitVec 64) (x y : Nat) (h : x + y < 2 ^ 60) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  have hxy : x + y < 2 ^ 64 := nat_lt_pow64_of_pow60 h
  have hx : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right x y) hxy
  have hy : y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left y x) hxy
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

theorem bv64_add_ofNat_small {a b c : Nat} (hab : a + b = c)
    (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  subst hab
  have ha64 := nat_lt_pow64_of_pow60 ha; have hb64 := nat_lt_pow64_of_pow60 hb
  have hab64 : a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64]

theorem bv64_mul_ofNat_left {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 c * x = BitVec.ofNat 64 (c * x.toNat) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : c * x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hx)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

theorem bv64_mul_ofNat_right {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat * c) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : x.toNat * c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hc)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

theorem bv64_c_mul_x_mul8 {x : BitVec 64} {c : Nat}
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

theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = cell64 a x; rw [sep_emp]

theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

/-! ## 2. Work-Buffer Carving & Rejoining (`o0..o16`) -/

theorem carve_u64_region {a : BitVec 64} {bs : List UInt8} (k : Nat)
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

theorem carve_i8_region {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length < 2 ^ 60) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      bytes a bs = (array (t := i8) a xs ⋆ bytes (a + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hle64 : (bs.take k).length ≤ 2 ^ 64 :=
    nat_le_pow64_of_pow60 (by rw [hlen]; exact Nat.lt_of_le_of_lt hk h64)
  refine ⟨(bs.take k).map fun b => BitVec.ofNat 8 b.toNat, by rw [List.length_map, hlen], ?_⟩
  rw [GrindCheckers.Common.bytes_split_at a bs k hk (nat_le_pow64_of_pow60 h64),
    bytes_eq_array_i8 a (bs.take k) hle64]

theorem join_u64_region {a : BitVec 64} {ws : List (BitVec 64)} {rest : List UInt8}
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

theorem join_i8_region {a : BitVec 64} {xs : List (BitVec 8)} {rest : List UInt8}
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

private theorem join_u64_step {a : BitVec 64} {o oNext k len : Nat}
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

private theorem join_i8_step {a : BitVec 64} {o oNext k len : Nat}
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

structure PwqCbOffs where
  (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Nat)

@[expose] def mkPwqCbOffs (n p M maxD : Nat) : PwqCbOffs :=
  let stride := bwenAlign8 p
  let o0 := 64; let o1 := o0 + M * 8; let o2 := o1 + M * p * 8; let o3 := o2 + 104
  let o4 := o3 + 304; let o5 := o4 + 2 * n * 8; let o6 := o5 + p * 8; let o7 := o6 + stride
  let o8 := o7 + maxD * stride; let o9 := o8 + maxD * 8; let o10 := o9 + p * 8
  let o11 := o10 + 512; let o12 := o11 + 512; let o13 := o12 + p * 8
  let o14 := o13 + p * 8; let o15 := o14 + p * 8; let o16 := o15 + p * 8
  ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16⟩

theorem pwq1_work_bytes_eq_o16 {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ pwq1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2) :
    (mkPwqCbOffs n p M maxD).o16 = pwq1WorkBytes n p M maxD := by
  unfold pwq1WorkBytes
  have hcond : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
      n > pwq1MaxDim || p > pwq1MaxP || M > pwq1MaxM || maxD > p + 2) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
    exact ⟨⟨⟨⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.ne_of_gt hM1⟩, Nat.ne_of_gt hd1⟩,
      hnM⟩, hpM⟩, hMM⟩, hdM⟩
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, pwq1OutHdrBytes]
  have h104 : bwenAlign8 104 = 104 := by decide
  have h304 : bwenAlign8 304 = 304 := by decide
  have h4p : 4 * p * 8 = p * 8 + p * 8 + p * 8 + p * 8 := by
    rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]
    simp only [Nat.add_mul, Nat.one_mul]
  rw [h104, h304, h4p]
  unfold mkPwqCbOffs; simp only [Nat.add_assoc]

theorem pwq1_work_bytes_lt_pow60 {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ pwq1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2) :
    pwq1WorkBytes n p M maxD < 2 ^ 60 := by
  rw [← pwq1_work_bytes_eq_o16 hn1 hnM hp1 hpM hM1 hMM hd1 hdM]
  unfold mkPwqCbOffs
  have hn1M : n ≤ 1048576 := hnM; have hp16k : p ≤ 16384 := hpM
  have hM64 : M ≤ 64 := hMM
  have hd16k : maxD ≤ 16386 := Nat.le_trans hdM (Nat.add_le_add_right hp16k 2)
  have hStr : bwenAlign8 p ≤ 16391 := nat_bwenAlign8_ub hp16k
  have hMp : M * p ≤ 64 * 16384 := Nat.mul_le_mul hM64 hp16k
  have hds : maxD * bwenAlign8 p ≤ 16386 * 16391 := Nat.mul_le_mul hd16k hStr
  have hp8 : p * 8 ≤ 16384 * 8 := Nat.mul_le_mul_right 8 hp16k
  have h1 : 64 + M * 8 + M * p * 8 + 104 + 304 + 2 * n * 8 + p * 8 + bwenAlign8 p +
      maxD * bwenAlign8 p + maxD * 8 + p * 8 + 512 + 512 + p * 8 + p * 8 + p * 8 + p * 8 ≤
      64 + 64 * 8 + (64 * 16384) * 8 + 104 + 304 + 2 * 1048576 * 8 + 16384 * 8 + 16391 +
      16386 * 16391 + 16386 * 8 + 16384 * 8 + 512 + 512 + 16384 * 8 + 16384 * 8 + 16384 * 8 +
      16384 * 8 := by
    apply Nat.add_le_add _ hp8; apply Nat.add_le_add _ hp8
    apply Nat.add_le_add _ hp8; apply Nat.add_le_add _ hp8
    apply Nat.add_le_add_right; apply Nat.add_le_add_right
    apply Nat.add_le_add _ hp8
    apply Nat.add_le_add _ (Nat.mul_le_mul_right 8 hd16k)
    apply Nat.add_le_add _ hds; apply Nat.add_le_add _ hStr
    apply Nat.add_le_add _ hp8
    apply Nat.add_le_add _ (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn1M))
    apply Nat.add_le_add_right; apply Nat.add_le_add_right
    apply Nat.add_le_add _ (Nat.mul_le_mul_right 8 hMp)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 hM64) 64
  exact Nat.lt_of_le_of_lt h1 (by decide)

theorem pwq1_work_rejoin {workPtr : BitVec 64} {tailBs : List UInt8}
    {n p M maxD wLen o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Nat}
    (ho0 : o0 = 64)
    (ho1 : o0 + 8 * M = o1) (ho2 : o1 + 8 * (M * p) = o2) (ho3 : o2 + 8 * 13 = o3)
    (ho4 : o3 + 8 * 38 = o4) (ho5 : o4 + 8 * (2 * n) = o5) (ho6 : o5 + 8 * p = o6)
    (ho7 : o6 + bwenAlign8 p = o7) (ho8 : o7 + maxD * bwenAlign8 p = o8)
    (ho9 : o8 + 8 * maxD = o9) (ho10 : o9 + 8 * p = o10)
    (ho11 : o10 + 8 * 64 = o11) (ho12 : o11 + 8 * 64 = o12)
    (ho13 : o12 + 8 * p = o13) (ho14 : o13 + 8 * p = o14)
    (ho15 : o14 + 8 * p = o15) (ho16 : o15 + 8 * p = o16)
    (ho16Le : o16 ≤ wLen) (htailL : tailBs.length = wLen - o16) (hw60 : wLen < 2 ^ 60)
    (ows' probW' stW' effHi' : List (BitVec 64)) (sb' : PwqBufs)
    (howL : ows'.length = 8) (hprL : probW'.length = 13) (hstL : stW'.length = 38)
    (heffL : effHi'.length = p) (hwf' : PwqBufsWf n p M maxD sb') :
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
       array64 (workPtr + BitVec.ofNat 64 o9) sb'.clGWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o10) sb'.mpMaxWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o11) sb'.mpCntWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o12) sb'.cjWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o13) sb'.dhpWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o14) sb'.tmpBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o15) effHi' ⋆
       bytes (workPtr + BitVec.ofNat 64 o16) tailBs) = bytes workPtr wb' := by
  have hle15 := nat_le_of_add_eq ho16 ho16Le; have hle14 := nat_le_of_add_eq ho15 hle15
  have hle13 := nat_le_of_add_eq ho14 hle14; have hle12 := nat_le_of_add_eq ho13 hle13
  have hle11 := nat_le_of_add_eq ho12 hle12; have hle10 := nat_le_of_add_eq ho11 hle11
  have hle9 := nat_le_of_add_eq ho10 hle10; have hle8 := nat_le_of_add_eq ho9 hle9
  have hle7 := nat_le_of_add_eq ho8 hle8; have hle6 := nat_le_of_add_eq ho7 hle7
  have hle5 := nat_le_of_add_eq ho6 hle6; have hle4 := nat_le_of_add_eq ho5 hle5
  have hle3 := nat_le_of_add_eq ho4 hle4; have hle2 := nat_le_of_add_eq ho3 hle3
  have hle1 := nat_le_of_add_eq ho2 hle2; have hle0 := nat_le_of_add_eq ho1 hle1
  obtain ⟨b15, hb15L, _, h15⟩ := join_u64_step ho16 ho16Le hw60 heffL htailL
  obtain ⟨b14, hb14L, _, h14⟩ := join_u64_step ho15 hle15 hw60
    hwf'.2.2.2.2.2.2.2.2.2.2.2.2 hb15L
  obtain ⟨b13, hb13L, _, h13⟩ := join_u64_step ho14 hle14 hw60
    hwf'.2.2.2.2.2.2.2.2.2.2.2.1 hb14L
  obtain ⟨b12, hb12L, _, h12⟩ := join_u64_step ho13 hle13 hw60
    hwf'.2.2.2.2.2.2.2.2.2.2.1 hb13L
  obtain ⟨b11, hb11L, _, h11⟩ := join_u64_step ho12 hle12 hw60
    hwf'.2.2.2.2.2.2.2.2.2.1 hb12L
  obtain ⟨b10, hb10L, _, h10⟩ := join_u64_step ho11 hle11 hw60
    hwf'.2.2.2.2.2.2.2.2.1 hb11L
  obtain ⟨b9, hb9L, _, h9⟩ := join_u64_step ho10 hle10 hw60
    hwf'.2.2.2.2.2.2.2.1 hb10L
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hHdr]

structure PwqCbWorkCarveRes (L : PwqCbOffs) (workPtr : BitVec 64) (wb : List UInt8)
    (n p M maxD : Nat) : Prop where
  carved : ∃ (probW0 stW0 effHi0 : List (BitVec 64)) (sb0 : PwqBufs) (tailBs : List UInt8),
    probW0.length = 13 ∧ stW0.length = 38 ∧ effHi0.length = p ∧ PwqBufsWf n p M maxD sb0 ∧
    L.o16 + tailBs.length = wb.length ∧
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
       array64 (workPtr + BitVec.ofNat 64 L.o9) sb0.clGWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.mpMaxWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.mpCntWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.cjWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.dhpWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tmpBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 L.o15) effHi0 ⋆
       bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs) ∧
    (∀ (ows' probW' stW' effHi' : List (BitVec 64)) (sb' : PwqBufs) (tailBs' : List UInt8),
      ows'.length = 8 → probW'.length = 13 → stW'.length = 38 → effHi'.length = p →
      PwqBufsWf n p M maxD sb' → tailBs'.length = tailBs.length →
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
         array64 (workPtr + BitVec.ofNat 64 L.o9) sb'.clGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb'.mpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb'.mpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb'.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb'.dhpWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb'.tmpBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb')

theorem pwq1_work_carve {workPtr : BitVec 64} {wb : List UInt8}
    {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ pwq1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2)
    (hwGe : pwq1WorkBytes n p M maxD ≤ wb.length) (hw60 : wb.length < 2 ^ 60) :
    PwqCbWorkCarveRes (mkPwqCbOffs n p M maxD) workPtr wb n p M maxD := by
  constructor
  let L := mkPwqCbOffs n p M maxD
  have ho16Le : L.o16 ≤ wb.length :=
    (pwq1_work_bytes_eq_o16 hn1 hnM hp1 hpM hM1 hMM hd1 hdM).symm ▸ hwGe
  have h0d : L.o0 = 64 := rfl
  have ho1 : L.o0 + 8 * M = L.o1 := nat_mul8_comm_add rfl
  have ho2 : L.o1 + 8 * (M * p) = L.o2 := nat_mul8_comm_add rfl
  have ho3 : L.o2 + 8 * 13 = L.o3 := rfl; have ho4 : L.o3 + 8 * 38 = L.o4 := rfl
  have ho5 : L.o4 + 8 * (2 * n) = L.o5 := nat_mul8_comm_add rfl
  have ho6 : L.o5 + 8 * p = L.o6 := nat_mul8_comm_add rfl
  have ho7 : L.o6 + bwenAlign8 p = L.o7 := rfl; have ho8 : L.o7 + maxD * bwenAlign8 p = L.o8 := rfl
  have ho9 : L.o8 + 8 * maxD = L.o9 := nat_mul8_comm_add rfl
  have ho10 : L.o9 + 8 * p = L.o10 := nat_mul8_comm_add rfl
  have ho11 : L.o10 + 8 * 64 = L.o11 := rfl; have ho12 : L.o11 + 8 * 64 = L.o12 := rfl
  have ho13 : L.o12 + 8 * p = L.o13 := nat_mul8_comm_add rfl
  have ho14 : L.o13 + 8 * p = L.o14 := nat_mul8_comm_add rfl
  have ho15 : L.o14 + 8 * p = L.o15 := nat_mul8_comm_add rfl
  have ho16 : L.o15 + 8 * p = L.o16 := nat_mul8_comm_add rfl
  have hle15 := nat_le_of_add_eq ho16 ho16Le; have hle14 := nat_le_of_add_eq ho15 hle15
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
  obtain ⟨w_clg, hL_clg, hS9⟩ := carve_u64_step (workPtr := workPtr) ho10 hle10 hw60
  obtain ⟨w_mmax, hL_mmax, hS10⟩ := carve_u64_step (workPtr := workPtr) ho11 hle11 hw60
  obtain ⟨w_mcnt, hL_mcnt, hS11⟩ := carve_u64_step (workPtr := workPtr) ho12 hle12 hw60
  obtain ⟨w_cj, hL_cj, hS12⟩ := carve_u64_step (workPtr := workPtr) ho13 hle13 hw60
  obtain ⟨w_dhp, hL_dhp, hS13⟩ := carve_u64_step (workPtr := workPtr) ho14 hle14 hw60
  obtain ⟨w_tmpB, hL_tmpB, hS14⟩ := carve_u64_step (workPtr := workPtr) ho15 hle15 hw60
  obtain ⟨w_effHi, hL_effHi, hS15⟩ := carve_u64_step (workPtr := workPtr) ho16 ho16Le hw60
  let sb0 : PwqBufs :=
    ⟨w_pHi, w_pBeta, w_w2n, w_cnHi, b_cnOk, b_sa, w_sm, w_clg, w_mmax, w_mcnt, w_cj, w_dhp, w_tmpB⟩
  refine ⟨w_prob, w_st, w_effHi, sb0, wb.drop L.o16, hL_prob, hL_st, hL_effHi,
    ⟨hL_pHi, hL_pBeta, hL_w2n, hL_cnHi, hL_cnOk, hL_sa, hL_sm, hL_clg, hL_mmax, hL_mcnt,
     hL_cj, hL_dhp, hL_tmpB⟩,
    by rw [List.length_drop, Nat.add_sub_of_le ho16Le], ?_, ?_⟩
  · have h64 : workPtr + 64#64 = workPtr + BitVec.ofNat 64 L.o0 := rfl
    have hd64 : wb.drop 64 = wb.drop L.o0 := rfl
    change bytes (workPtr + 64#64) (wb.drop 64) = _
    rw [h64, hd64, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13,
      hS14, hS15]
    dsimp only [sb0]; simp only [sep_assoc]; rfl
  · intro ows' probW' stW' effHi' sb' tailBs' howL hprL hstL heffL hwf' htail'L
    exact pwq1_work_rejoin (o0 := L.o0) (o1 := L.o1) (o2 := L.o2) (o3 := L.o3) (o4 := L.o4)
      (o5 := L.o5) (o6 := L.o6) (o7 := L.o7) (o8 := L.o8) (o9 := L.o9) (o10 := L.o10)
      (o11 := L.o11) (o12 := L.o12) (o13 := L.o13) (o14 := L.o14) (o15 := L.o15) (o16 := L.o16)
      h0d ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho15 ho16
      ho16Le (by rw [htail'L, List.length_drop]) hw60 ows' probW' stW' effHi' sb'
      howL hprL hstL heffL hwf'

/-! ## 3. `PWC1` Cert Splitting & `PWQ1` Problem Splitting -/

theorem pwq_cert_split_lam0_comp {certPtr : BitVec 64} {cws : List (BitVec 64)}
    {p : Nat} {flags : BitVec 64} (hpM : p ≤ pwq1MaxP)
    (hlen : 8 + p + (if pwq1HasCompDist flags then p else 0) ≤ cws.length) :
    let lam0Ws := (cws.drop 8).take p
    let compWs := (cws.drop (8 + p)).take p
    let tailOff := 8 + p + (if pwq1HasCompDist flags then p else 0)
    lam0Ws.length = p ∧ (pwq1HasCompDist flags = true → compWs.length = p) ∧
    (∀ j < p, lam0Ws.getD j 0#64 = cws.getD (8 + j) 0#64) ∧
    (pwq1HasCompDist flags = true → ∀ j < p, compWs.getD j 0#64 = cws.getD (8 + p + j) 0#64) ∧
    array64 certPtr cws =
      (array64 certPtr (cws.take 8) ⋆
       array64 (certPtr + 64#64) lam0Ws ⋆
       (if pwq1HasCompDist flags then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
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
  · by_cases hcd : pwq1HasCompDist flags = true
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
    · have hcdF : pwq1HasCompDist flags = false := Bool.eq_false_iff.mpr hcd
      simp only [hcdF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen ⊢
      rw [array64_split_at certPtr cws 8 h8,
        array64_split_at (certPtr + BitVec.ofNat 64 (8 * 8)) (cws.drop 8) p hpD8,
        List.drop_drop, bv64_add_ofNat_assoc certPtr (8 * 8) (8 * p) h64_8p,
        ← Nat.mul_add 8 8 p]
      change (array64 certPtr (cws.take 8) ⋆ (array64 (certPtr + 64#64) _ ⋆ _)) = _
      rw [sep_emp]; ac_rfl

theorem array64_cert_to_pwqCertRo {certPtr : BitVec 64} {cws : List (BitVec 64)}
    {p : Nat} {flags : BitVec 64} {R : Mem 64 → Prop} (hpM : p ≤ pwq1MaxP)
    (hlen : 8 + p + (if pwq1HasCompDist flags then p else 0) ≤ cws.length) :
    PwqCertRo flags (certPtr + 64#64)
      (if pwq1HasCompDist flags then certPtr + BitVec.ofNat 64 (8 * (8 + p)) else 0#64)
      certPtr ((cws.drop 8).take p) ((cws.drop (8 + p)).take p) cws (array64 certPtr cws ⋆ R) := by
  have hsp := pwq_cert_split_lam0_comp (certPtr := certPtr) hpM hlen
  intro mR hmR
  refine ⟨?_, ?_, ⟨R, hmR⟩⟩
  · rw [hsp.2.2.2.2] at hmR
    exact ⟨array64 certPtr (cws.take 8) ⋆
      (if pwq1HasCompDist flags then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
        p))) ((cws.drop (8 + p)).take p) else emp) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (8 + p + if pwq1HasCompDist flags then p else 0)))
        (cws.drop (8 + p + if pwq1HasCompDist flags then p else 0)) ⋆ R, by fperm hmR⟩
  · intro hcd; simp only [hcd, ↓reduceIte]; rw [hsp.2.2.2.2] at hmR
    simp only [hcd, ↓reduceIte] at hmR
    exact ⟨array64 certPtr (cws.take 8) ⋆ array64 (certPtr + 64#64) ((cws.drop 8).take p) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (8 + p + p))) (cws.drop (8 + p + p)) ⋆ R,
      by fperm hmR⟩

theorem pwq1ProbBytesSize_eq_of_valid {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP) :
    pwq1ProbBytesSize n p = pwq1ProbHdrBytes + n * p * 8 + n * 40 + p * 40 := by
  unfold pwq1ProbBytesSize
  have hf : (n == 0 || p == 0 || n > pwq1MaxDim || p > pwq1MaxP) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
    exact ⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, hnM⟩, hpM⟩
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pwq1ProbBytesSize_lt_2_60 (n p : Nat) : pwq1ProbBytesSize n p < 2 ^ 60 := by
  unfold pwq1ProbBytesSize pwq1MaxDim pwq1MaxP pwq1ProbHdrBytes
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hn : n ≤ 1048576 := Nat.not_lt.mp h.1.2
    have hp : p ≤ 16384 := Nat.not_lt.mp h.2
    have hnp : n * p ≤ 1048576 * 16384 := Nat.mul_le_mul hn hp
    have hle : 64 + n * p * 8 + n * 40 + p * 40 ≤
        64 + 1048576 * 16384 * 8 + 1048576 * 40 + 16384 * 40 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hnp) 64)
        (Nat.mul_le_mul_right 40 hn)) (Nat.mul_le_mul_right 40 hp)
    exact Nat.lt_of_le_of_lt hle (by decide)

theorem parsedPwqProb_bytes_eq {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    (hLay : ParsedPwqProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.wPosWs.length = ps.n.toNat ∧ pb.wNegWs.length = ps.n.toNat ∧
    pb.dLoWs.length = ps.n.toNat ∧ pb.dHiWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat ∧
    bytes bufPtr (bytes64 pws) =
      (array64 bufPtr (pws.take 8) ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
       array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) := by
  rcases hLay with ⟨_, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hsz, _,
    hpX, hpY, hpWp, hpWn, hpDl, hpDh, hpLp, hpLn, hpRho, hpLo, hpHi,
    hxW, hyW, hwpW, hwnW, hdlW, hdhW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  have hlen : pws.length = 8 + n * p + 5 * n + 5 * p := by
    rw [pwq1ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM] at hsz
    unfold pwq1ProbHdrBytes at hsz
    have hmul : 8 * (8 + n * p + 5 * n + 5 * p) = 64 + n * p * 8 + n * 40 + p * 40 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 (n * p),
        ← Nat.mul_assoc 8 5 n, Nat.mul_comm (8 * 5) n,
        ← Nat.mul_assoc 8 5 p, Nat.mul_comm (8 * 5) p]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (hsz.trans hmul.symm)
  have h5k : ∀ k : Nat, 5 * k = k + k + k + k + k := fun k => by
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h4k : ∀ k : Nat, 4 * k = k + k + k + k := fun k => by
    rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h3k : ∀ k : Nat, 3 * k = k + k + k := fun k => by
    rw [show (3 : Nat) = 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have h2k : ∀ k : Nat, 2 * k = k + k := fun k => by
    rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hlenP5 : pws.length = 8 + n * p + 5 * n + 4 * p + p := by
    rw [hlen, h5k p, h4k p, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  have hlenP4 : 8 + n * p + 5 * n + 3 * p + p = 8 + n * p + 5 * n + 4 * p := by
    rw [h4k p, h3k p, Nat.add_assoc]
  have hlenP3 : 8 + n * p + 5 * n + 2 * p + p = 8 + n * p + 5 * n + 3 * p := by
    rw [h3k p, h2k p, Nat.add_assoc]
  have hlenP2 : 8 + n * p + 5 * n + p + p = 8 + n * p + 5 * n + 2 * p := by
    rw [h2k p, Nat.add_assoc]
  have hlenN5 : 8 + n * p + 4 * n + n = 8 + n * p + 5 * n := by
    rw [h5k n, h4k n, Nat.add_assoc]
  have hlenN4 : 8 + n * p + 3 * n + n = 8 + n * p + 4 * n := by
    rw [h4k n, h3k n, Nat.add_assoc]
  have hlenN3 : 8 + n * p + 2 * n + n = 8 + n * p + 3 * n := by
    rw [h3k n, h2k n, Nat.add_assoc]
  have hlenN2 : 8 + n * p + n + n = 8 + n * p + 2 * n := by
    rw [h2k n, Nat.add_assoc]
  have hle_hi : 8 + n * p + 5 * n + 4 * p + p ≤ pws.length := Nat.le_of_eq hlenP5.symm
  have hle_lo : 8 + n * p + 5 * n + 3 * p + p ≤ pws.length :=
    hlenP4 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_hi
  have hle_rho : 8 + n * p + 5 * n + 2 * p + p ≤ pws.length :=
    hlenP3 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_lo
  have hle_ln : 8 + n * p + 5 * n + p + p ≤ pws.length :=
    hlenP2 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_rho
  have hle_lp : 8 + n * p + 5 * n + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ p) hle_ln
  have hle_dh : 8 + n * p + 4 * n + n ≤ pws.length :=
    hlenN5 ▸ Nat.le_trans (Nat.le_add_right _ p) hle_lp
  have hle_dl : 8 + n * p + 3 * n + n ≤ pws.length :=
    hlenN4 ▸ Nat.le_trans (Nat.le_add_right _ n) hle_dh
  have hle_wn : 8 + n * p + 2 * n + n ≤ pws.length :=
    hlenN3 ▸ Nat.le_trans (Nat.le_add_right _ n) hle_dl
  have hle_wp : 8 + n * p + n + n ≤ pws.length :=
    hlenN2 ▸ Nat.le_trans (Nat.le_add_right _ n) hle_wn
  have hle_y : 8 + n * p + n ≤ pws.length := Nat.le_trans (Nat.le_add_right _ n) hle_wp
  have hle_x : 8 + n * p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ n) hle_y
  have hle_8 : 8 ≤ pws.length := Nat.le_trans (Nat.le_add_right _ (n * p)) hle_x
  have hDropLe : ∀ {k d : Nat}, k + d ≤ pws.length → d ≤ (pws.drop k).length := fun hk => by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk
  have h8len : 8 * pws.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (hsz ▸ pwq1ProbBytesSize_lt_2_60 n p) (by decide))
  refine ⟨by rw [hxW]; exact List.length_take_of_le (hDropLe hle_x),
    by rw [hyW]; exact List.length_take_of_le (hDropLe hle_y),
    by rw [hwpW]; exact List.length_take_of_le (hDropLe hle_wp),
    by rw [hwnW]; exact List.length_take_of_le (hDropLe hle_wn),
    by rw [hdlW]; exact List.length_take_of_le (hDropLe hle_dl),
    by rw [hdhW]; exact List.length_take_of_le (hDropLe hle_dh),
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
    List.drop_drop, ← hyW, ← hpWp,
    array64_split_at ps.pWPos (pws.drop (8 + n * p + n)) n (hDropLe hle_wp),
    List.drop_drop, hlenN2, ← hwpW, ← hpWn,
    array64_split_at ps.pWNeg (pws.drop (8 + n * p + 2 * n)) n (hDropLe hle_wn),
    List.drop_drop, hlenN3, ← hwnW, ← hpDl,
    array64_split_at ps.pDLo (pws.drop (8 + n * p + 3 * n)) n (hDropLe hle_dl),
    List.drop_drop, hlenN4, ← hdlW, ← hpDh,
    array64_split_at ps.pDHi (pws.drop (8 + n * p + 4 * n)) n (hDropLe hle_dh),
    List.drop_drop, hlenN5, ← hdhW, ← hpLp,
    array64_split_at ps.pLamPos (pws.drop (8 + n * p + 5 * n)) p (hDropLe hle_lp),
    List.drop_drop, ← hlpW, ← hpLn,
    array64_split_at ps.pLamNeg (pws.drop (8 + n * p + 5 * n + p)) p (hDropLe hle_ln),
    List.drop_drop, hlenP2, ← hlnW, ← hpRho,
    array64_split_at ps.pRho (pws.drop (8 + n * p + 5 * n + 2 * p)) p (hDropLe hle_rho),
    List.drop_drop, hlenP3, ← hrhoW, ← hpLo,
    array64_split_at ps.pLo (pws.drop (8 + n * p + 5 * n + 3 * p)) p (hDropLe hle_lo),
    List.drop_drop, hlenP4, ← hloW, ← hpHi,
    array64_split_at ps.pHi (pws.drop (8 + n * p + 5 * n + 4 * p)) p (hDropLe hle_hi),
    List.drop_drop, ← hhiW]
  have hDropNil : pws.drop (8 + n * p + 5 * n + 4 * p + p) = [] :=
    List.drop_eq_nil_of_le (Nat.le_of_eq hlenP5)
  rw [hDropNil]
  change (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ emp)))))))))))) = _
  rw [sep_emp]; ac_rfl

theorem parsedPwqProb_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    (hLay : ParsedPwqProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.wPosWs.length = ps.n.toNat ∧ pb.wNegWs.length = ps.n.toNat ∧
    pb.dLoWs.length = ps.n.toNat ∧ pb.dHiWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat ∧
    (bytes bufPtr (bytes64 pws) ⋆ BwenPwqProbMem probOutPtr ps) =
      (PwqProbMem probOutPtr ps pb ⋆ array64 bufPtr (pws.take 8)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hbEq⟩ := parsedPwqProb_bytes_eq hLay
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  rw [hbEq]; unfold PwqProbMem; ac_rfl

/-! ## 4. Exact `decodePwqProbWords` Reconstruction -/

private theorem pwq_unifiedProb_ext (P₁ P₂ : UnifiedProb)
    (hn : P₁.n = P₂.n) (hp : P₁.p = P₂.p) (hng : P₁.ng = P₂.ng)
    (hX : ∀ (i : Fin P₁.n) (j : Fin P₁.p) (hi : i.val < P₂.n) (hj : j.val < P₂.p),
      P₁.X i j = P₂.X ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hy : ∀ (i : Fin P₁.n) (hi : i.val < P₂.n), P₁.y i = P₂.y ⟨i.val, hi⟩)
    (hlp : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lamPos j = P₂.lamPos ⟨j.val, hj⟩)
    (hln : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lamNeg j = P₂.lamNeg ⟨j.val, hj⟩)
    (hrho : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.rho j = P₂.rho ⟨j.val, hj⟩)
    (hlo : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lo j = P₂.lo ⟨j.val, hj⟩)
    (hhi : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.hi j = P₂.hi ⟨j.val, hj⟩)
    (hgp : ∀ (k : Fin (P₁.effNg + 1)) (hk : k.val < P₂.effNg + 1),
      P₁.gPtr k = P₂.gPtr ⟨k.val, hk⟩)
    (hgk : ∀ (g : Fin P₁.effNg) (hg : g.val < P₂.effNg),
      P₁.gKind g = P₂.gKind ⟨g.val, hg⟩)
    (hgw : ∀ (g : Fin P₁.effNg) (hg : g.val < P₂.effNg),
      P₁.gWeight g = P₂.gWeight ⟨g.val, hg⟩) : P₁ = P₂ := by
  cases P₁; cases P₂; dsimp only at hn hp hng; subst hn; subst hp; subst hng
  congr 1
  · exact funext fun i => funext fun j => hX i j i.isLt j.isLt
  · exact funext fun i => hy i i.isLt
  · exact funext fun j => hlp j j.isLt
  · exact funext fun j => hln j j.isLt
  · exact funext fun j => hrho j j.isLt
  · exact funext fun j => hlo j j.isLt
  · exact funext fun j => hhi j j.isLt
  · exact funext fun k => hgp k k.isLt
  · exact funext fun g => hgk g g.isLt
  · exact funext fun g => hgw g g.isLt

private theorem pwqChannels_ext {n : Nat} {c₁ c₂ : PwqChannels n}
    (hwp : ∀ i, c₁.wPos i = c₂.wPos i) (hwn : ∀ i, c₁.wNeg i = c₂.wNeg i)
    (hdl : ∀ i, c₁.dLo i = c₂.dLo i) (hdh : ∀ i, c₁.dHi i = c₂.dHi i) : c₁ = c₂ := by
  cases c₁; cases c₂; congr 1 <;> funext i
  · exact hwp i
  · exact hwn i
  · exact hdl i
  · exact hdh i

private theorem pwqProbData_ext {D₁ D₂ : PwqProbData}
    (hP : D₁.prob = D₂.prob)
    (hwp : ∀ i : Fin D₁.prob.n, D₁.ch.wPos i = D₂.ch.wPos ⟨i.val, hP ▸ i.isLt⟩)
    (hwn : ∀ i : Fin D₁.prob.n, D₁.ch.wNeg i = D₂.ch.wNeg ⟨i.val, hP ▸ i.isLt⟩)
    (hdl : ∀ i : Fin D₁.prob.n, D₁.ch.dLo i = D₂.ch.dLo ⟨i.val, hP ▸ i.isLt⟩)
    (hdh : ∀ i : Fin D₁.prob.n, D₁.ch.dHi i = D₂.ch.dHi ⟨i.val, hP ▸ i.isLt⟩) :
    D₁ = D₂ := by
  cases D₁ with | mk P₁ ch₁ hv₁ =>
  cases D₂ with | mk P₂ ch₂ hv₂ =>
  dsimp only at hP; subst hP
  have hch : ch₁ = ch₂ := pwqChannels_ext hwp hwn hdl hdh
  subst hch; rfl

theorem exists_decodePwqProbWords_of_validated_allXFin {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {P : UnifiedProb} {ch : PwqChannels P.n}
    (hlay : ParsedPwqProbLayout bufPtr pws ps pb)
    (hval : ValidatedPwqProb ps pb P ch)
    (hxFin : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true) :
    decodePwqProbWords pws = some ⟨P, ch, hval.hChValid⟩ := by
  rcases hlay with ⟨_, hmag, hver, hnW, hpW, hngW, hflW, hresvW, hn1, hnM, hp1, hpM, hsz, htotW,
    _, _, _, _, _, _, _, _, _, _, _,
    hxW, hyW, hwpW, hwnW, hdlW, hdhW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  have hnEq : ps.n.toNat = P.n := hval.hn
  have hpEq : ps.p.toNat = P.p := hval.hp
  have hnW' : (pws.getD 2 0#64).toNat = P.n := by rw [hnW, hnEq]
  have hpW' : (pws.getD 3 0#64).toNat = P.p := by rw [hpW, hpEq]
  have hszVal : pwq1ProbBytesSize P.n P.p = 64 + P.n * P.p * 8 + P.n * 40 + P.p * 40 :=
    pwq1ProbBytesSize_eq_of_valid hval.hn1 hval.hnM hval.hp1 hval.hpM
  have hszP : 8 * pws.length = pwq1ProbBytesSize P.n P.p := by rwa [hnEq, hpEq] at hsz
  have hlenGe8 : 8 ≤ pws.length := by
    have h64 : 8 * 8 ≤ 8 * pws.length := by
      rw [hszP, hszVal]
      exact Nat.le_trans (Nat.le_add_right 64 _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Nat.le_of_mul_le_mul_left h64 (by decide)
  have htotNat : (pws.getD 7 0#64).toNat = 8 * pws.length := by
    rw [htotW, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (hszP ▸ pwq1ProbBytesSize_lt_2_60 P.n P.p) (by decide))]
  have hExpNe0 : pwq1ProbBytesSize P.n P.p ≠ 0 := by
    rw [hszVal]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 64)
      (Nat.le_trans (Nat.le_add_right 64 _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hhdr : pws.getD 0 0#64 = pwq1Magic ∧ pws.getD 1 0#64 = pwq1Version ∧
      pws.getD 4 0#64 = 0#64 ∧ pws.getD 5 0#64 = 0#64 ∧ pws.getD 6 0#64 = 0#64 ∧
      1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ pwq1MaxDim ∧
      1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ pwq1MaxP ∧
      pwq1ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        pwq1ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat ∧
      pws.length * 8 = pwq1ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat := by
    rw [hmag, hver, hngW, hflW, hresvW, hnW', hpW', htotNat, Nat.mul_comm pws.length 8]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hval.hn1, hval.hnM, hval.hp1, hval.hpM, hExpNe0, hszP, hszP⟩
  have hgetX : ∀ (i : Fin P.n) (j : Fin P.p),
      pws.getD (8 + j.val * P.n + i.val) 0#64 = pb.xWs.getD (j.val * P.n + i.val) 0#64 := by
    intro i j
    have hlt : j.val * P.n + i.val < ps.n.toNat * ps.p.toNat := by
      have h1 : (j.val + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n j.isLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1
      have h2 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (j.val * P.n)) h1
      rwa [hnEq, hpEq]
    rw [hxW, list_getD_take_lt' _ _ _ _ hlt, list_getD_drop_eq', ← Nat.add_assoc]
  have hgetY : ∀ i : Fin P.n, pws.getD (8 + P.n * P.p + i.val) 0#64 = pb.yWs.getD i.val 0#64 := by
    intro i; rw [hyW, list_getD_take_lt' _ _ _ _ (hnEq.symm ▸ i.isLt), list_getD_drop_eq',
      hnEq, hpEq]
  have hgetWp : ∀ i : Fin P.n,
      pws.getD (8 + P.n * P.p + P.n + i.val) 0#64 = pb.wPosWs.getD i.val 0#64 := by
    intro i; rw [hwpW, list_getD_take_lt' _ _ _ _ (hnEq.symm ▸ i.isLt), list_getD_drop_eq',
      hnEq, hpEq]
  have hgetWn : ∀ i : Fin P.n,
      pws.getD (8 + P.n * P.p + P.n + P.n + i.val) 0#64 = pb.wNegWs.getD i.val 0#64 := by
    intro i; rw [hwnW, list_getD_take_lt' _ _ _ _ (hnEq.symm ▸ i.isLt), list_getD_drop_eq',
      hnEq, hpEq, Nat.two_mul, Nat.add_assoc (8 + P.n * P.p)]
  have hgetDl : ∀ i : Fin P.n,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + i.val) 0#64 = pb.dLoWs.getD i.val 0#64 := by
    intro i; rw [hdlW, list_getD_take_lt' _ _ _ _ (hnEq.symm ▸ i.isLt), list_getD_drop_eq',
      hnEq, hpEq, show 3 * P.n = P.n + P.n + P.n from by
        rw [show (3 : Nat) = 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]]
    simp only [Nat.add_assoc]
  have hgetDh : ∀ i : Fin P.n,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + i.val) 0#64 =
        pb.dHiWs.getD i.val 0#64 := by
    intro i; rw [hdhW, list_getD_take_lt' _ _ _ _ (hnEq.symm ▸ i.isLt), list_getD_drop_eq',
      hnEq, hpEq, show 4 * P.n = P.n + P.n + P.n + P.n from by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]]
    simp only [Nat.add_assoc]
  have h5n : 5 * P.n = P.n + P.n + P.n + P.n + P.n := by
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]
  have hgetLp : ∀ j : Fin P.p,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + j.val) 0#64 =
        pb.lpWs.getD j.val 0#64 := by
    intro j; rw [hlpW, list_getD_take_lt' _ _ _ _ (hpEq.symm ▸ j.isLt), list_getD_drop_eq',
      hnEq, hpEq, h5n]
    simp only [Nat.add_assoc]
  have hgetLn : ∀ j : Fin P.p,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + j.val) 0#64 =
        pb.lnWs.getD j.val 0#64 := by
    intro j; rw [hlnW, list_getD_take_lt' _ _ _ _ (hpEq.symm ▸ j.isLt), list_getD_drop_eq',
      hnEq, hpEq, h5n]
    simp only [Nat.add_assoc]
  have hgetRho : ∀ j : Fin P.p,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p + j.val) 0#64 =
        pb.rhoWs.getD j.val 0#64 := by
    intro j; rw [hrhoW, list_getD_take_lt' _ _ _ _ (hpEq.symm ▸ j.isLt), list_getD_drop_eq',
      hnEq, hpEq, h5n, Nat.two_mul]
    simp only [Nat.add_assoc]
  have hgetLo : ∀ j : Fin P.p,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p + P.p + j.val) 0#64 =
        pb.loWs.getD j.val 0#64 := by
    intro j; rw [hloW, list_getD_take_lt' _ _ _ _ (hpEq.symm ▸ j.isLt), list_getD_drop_eq',
      hnEq, hpEq, h5n, show 3 * P.p = P.p + P.p + P.p from by
        rw [show (3 : Nat) = 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]]
    simp only [Nat.add_assoc]
  have hgetHi : ∀ j : Fin P.p,
      pws.getD (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p + P.p + P.p + j.val)
        0#64 = pb.hiWs.getD j.val 0#64 := by
    intro j; rw [hhiW, list_getD_take_lt' _ _ _ _ (hpEq.symm ▸ j.isLt), list_getD_drop_eq',
      hnEq, hpEq, h5n, show 4 * P.p = P.p + P.p + P.p + P.p from by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]; simp only [Nat.add_mul, Nat.one_mul]]
    simp only [Nat.add_assoc]
  unfold decodePwqProbWords
  rw [ite_eq_right (Nat.not_lt_of_ge hlenGe8), dite_eq_left hhdr]
  have hBuild : buildPwqProbDataFromValidated pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      ⟨hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1⟩
      ⟨hhdr.2.2.2.2.2.2.2.1, Nat.le_trans hhdr.2.2.2.2.2.2.2.2.1 (by decide)⟩ =
      some ⟨P, ch, hval.hChValid⟩ := by
    have hCast : ∀ (n' p' : Nat) (hn' : 1 ≤ n' ∧ n' ≤ bwenMaxDim) (hp' : 1 ≤ p' ∧ p' ≤ bwenMaxDim),
        n' = P.n → p' = P.p →
        buildPwqProbDataFromValidated pws n' p' hn' hp' = some ⟨P, ch, hval.hChValid⟩ := by
      intro n' p' hn' hp' hne hpe; subst hne; subst hpe
      unfold buildPwqProbDataFromValidated; dsimp only
      have hvalCond :
          ((List.finRange P.n).all fun i =>
            (List.finRange P.p).all fun j =>
              f64IsFinite (pws.getD (8 + j.val * P.n + i.val) 0#64)) = true ∧
          probYOk pws P.n (8 + P.n * P.p) = true ∧
          pwqChansOk pws P.n (8 + P.n * P.p + P.n) (8 + P.n * P.p + P.n + P.n)
            (8 + P.n * P.p + P.n + P.n + P.n) (8 + P.n * P.p + P.n + P.n + P.n + P.n) = true ∧
          probNonnegVecOk pws P.p (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n) = true ∧
          probNonnegVecOk pws P.p (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p) = true ∧
          probNonnegVecOk pws P.p (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p) =
            true ∧
          pwqBoxZeroOk pws P.p
            (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p + P.p)
            (8 + P.n * P.p + P.n + P.n + P.n + P.n + P.n + P.p + P.p + P.p + P.p) = true := by
        refine ⟨all_finRange_eq_true fun i => all_finRange_eq_true fun j => ?_,
          all_finRange_eq_true fun i => ?_, all_finRange_eq_true fun i => ?_,
          all_finRange_eq_true fun j => ?_, all_finRange_eq_true fun j => ?_,
          all_finRange_eq_true fun j => ?_, all_finRange_eq_true fun j => ?_⟩
        · rw [hgetX i j]; exact hxFin i j
        · rw [hgetY i]; exact (hval.hyFin i).1
        · dsimp only; rw [hgetWp i, hgetWn i, hgetDl i, hgetDh i,
            hval.hdLoDec i, hval.hdHiDec i]
          have hwp := hval.hwPosFin i; have hwn := hval.hwNegFin i
          have hcv := hval.hChValid i
          simp only [hwp.1, hwp.2.1, hwn.1, hwn.2.1, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨trivial, hwp.2.2⟩, trivial⟩, hwn.2.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
          · cases hdl : ch.dLo i with
            | none => rfl
            | some dl =>
              have h1 := hcv.2.2.1; rw [hdl] at h1; exact decide_eq_true h1
          · cases hdh : ch.dHi i with
            | none => rfl
            | some dh =>
              have h1 := hcv.2.2.2.1; rw [hdh] at h1; exact decide_eq_true h1
          · by_cases hw0 : ch.wPos i = 0
            · simp only [beq_iff_eq.mpr hw0, ↓reduceIte, decide_eq_true_eq]
              exact hcv.2.2.2.2.1 hw0
            · simp [beq_eq_false_iff_ne.mpr hw0]
          · by_cases hw0 : ch.wNeg i = 0
            · simp only [beq_iff_eq.mpr hw0, ↓reduceIte, decide_eq_true_eq]
              exact hcv.2.2.2.2.2 hw0
            · simp [beq_eq_false_iff_ne.mpr hw0]
        · dsimp only; rw [hgetLp j]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(hval.hlpFin j).1, (hval.hlpFin j).2.1 ▸ (hval.hlpFin j).2.2⟩
        · dsimp only; rw [hgetLn j]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(hval.hlnFin j).1, (hval.hlnFin j).2.1 ▸ (hval.hlnFin j).2.2⟩
        · dsimp only; rw [hgetRho j]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(hval.hrhoFin j).1, (hval.hrhoFin j).2.1 ▸ (hval.hrhoFin j).2.2⟩
        · rw [hgetLo j, hgetHi j, hval.hloDec j, hval.hhiDec j]
          have hz := hval.hzero j
          simp only [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · cases hlo : P.lo j with
            | none => rfl
            | some l =>
              have h1 := hz.1; rw [hlo] at h1; exact decide_eq_true h1
          · cases hhi : P.hi j with
            | none => rfl
            | some u =>
              have h1 := hz.2; rw [hhi] at h1; exact decide_eq_true h1
      rw [dite_eq_left hvalCond]; congr 1
      refine pwqProbData_ext ?_ ?_ ?_ ?_ ?_
      · refine pwq_unifiedProb_ext _ P rfl rfl hval.hPng.symm
          (fun i j _ _ => by dsimp only; rw [hgetX i j]; exact hval.hxVal i j (hxFin i j))
          (fun i _ => by dsimp only; rw [hgetY i]; exact (hval.hyFin i).2)
          (fun j _ => by dsimp only; rw [hgetLp j]; exact (hval.hlpFin j).2.1)
          (fun j _ => by dsimp only; rw [hgetLn j]; exact (hval.hlnFin j).2.1)
          (fun j _ => by dsimp only; rw [hgetRho j]; exact (hval.hrhoFin j).2.1)
          (fun j _ => by dsimp only; rw [hgetLo j, hval.hloDec j]; rfl)
          (fun j _ => by dsimp only; rw [hgetHi j, hval.hhiDec j]; rfl)
          (fun k hk => by
            dsimp only
            by_cases hk0 : k.val = 0
            · rw [ite_eq_left hk0]
              have hkEq : (⟨k.val, hk⟩ : Fin (P.effNg + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
                Fin.ext hk0
              rw [hkEq, P.hgPtr0]
            · rw [ite_eq_right hk0]
              have hEff1 : P.effNg = 1 := by unfold UnifiedProb.effNg; rw [hval.hPng]; rfl
              have hk1 : k.val = 1 := by
                have hlt2 : k.val < 2 := by rw [hEff1] at hk; exact hk
                have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
                exact Nat.le_antisymm (Nat.le_of_lt_succ hlt2) hpos
              have hkEq : (⟨k.val, hk⟩ : Fin (P.effNg + 1)) = ⟨P.effNg, Nat.lt_succ_self _⟩ :=
                Fin.ext (hk1.trans hEff1.symm)
              rw [hkEq, P.hgPtrLast])
          (fun g hg => (hval.hPkind ⟨g.val, hg⟩).symm)
          (fun g hg => (hval.hPgWeight ⟨g.val, hg⟩).symm)
      · intro i; dsimp only; rw [hgetWp i]; exact (hval.hwPosFin i).2.1
      · intro i; dsimp only; rw [hgetWn i]; exact (hval.hwNegFin i).2.1
      · intro i; dsimp only; rw [hgetDl i, hval.hdLoDec i]; rfl
      · intro i; dsimp only; rw [hgetDh i, hval.hdHiDec i]; rfl
    exact hCast _ _ _ _ hnW' hpW'
  exact hBuild

/-! ## 5. Struct / List / Offset Helpers for `bwen_pwq_l0_check_bytes` -/

theorem validatedPwqProb_with_pHi {psP : BwenPwqProbStruct} {pbP : PwqProbBufs}
    {P : UnifiedProb} {ch : PwqChannels P.n}
    (hValP : ValidatedPwqProb psP pbP P ch) (pHi' : BitVec 64) :
    ValidatedPwqProb { psP with pHi := pHi' } pbP P ch :=
  { hn := hValP.hn, hp := hValP.hp, hPng := hValP.hPng,
    hPkind := hValP.hPkind, hPgWeight := hValP.hPgWeight,
    hn1 := hValP.hn1, hnM := hValP.hnM, hp1 := hValP.hp1, hpM := hValP.hpM,
    hxL := hValP.hxL, hyL := hValP.hyL, hwPosL := hValP.hwPosL, hwNegL := hValP.hwNegL,
    hdLoL := hValP.hdLoL, hdHiL := hValP.hdHiL, hlpL := hValP.hlpL, hlnL := hValP.hlnL,
    hrhoL := hValP.hrhoL, hloL := hValP.hloL, hhiL := hValP.hhiL,
    hxVal := hValP.hxVal, hyFin := hValP.hyFin, hwPosFin := hValP.hwPosFin,
    hwNegFin := hValP.hwNegFin, hdLoDec := hValP.hdLoDec, hdHiDec := hValP.hdHiDec,
    hChValid := hValP.hChValid, hlpFin := hValP.hlpFin, hlnFin := hValP.hlnFin,
    hrhoFin := hValP.hrhoFin, hloDec := hValP.hloDec, hhiDec := hValP.hhiDec,
    hzero := hValP.hzero }

theorem list_len8_elim {α : Type} (xs : List α) (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h; obtain ⟨x1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨x2, t3, rfl, h3⟩ := list_cons_of_len h2; obtain ⟨x3, t4, rfl, h4⟩ := list_cons_of_len h3
  obtain ⟨x4, t5, rfl, h5⟩ := list_cons_of_len h4; obtain ⟨x5, t6, rfl, h6⟩ := list_cons_of_len h5
  obtain ⟨x6, t7, rfl, h7⟩ := list_cons_of_len h6; obtain ⟨x7, t8, rfl, h8⟩ := list_cons_of_len h7
  rw [List.eq_nil_of_length_eq_zero h8]
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

theorem list_len10_elim {α : Type} (xs : List α) (h : xs.length = 10) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9, xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h; obtain ⟨x1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨x2, x3, x4, x5, x6, x7, x8, x9, rfl⟩ := list_len8_elim t2 h2
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, rfl⟩

theorem bwenPwqProb_of_words (a : BitVec 64) (ws : List (BitVec 64)) (hlen : ws.length = 13) :
    ∃ ps : BwenPwqProbStruct, array64 a ws = BwenPwqProbMem a ps := by
  obtain ⟨w0, t1, rfl, h1⟩ := list_cons_of_len hlen; obtain ⟨w1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨w2, t3, rfl, h3⟩ := list_cons_of_len h2
  obtain ⟨w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, rfl⟩ := list_len10_elim t3 h3
  exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩, rfl⟩

private theorem list_len38_elim {α : Type} {l : List α} (hl : l.length = 38) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
           x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
           x36, x37] := by
  have h10 : 10 ≤ l.length := hl ▸ (by decide : 10 ≤ 38)
  have h20 : 10 ≤ (l.drop 10).length := by rw [List.length_drop, hl]; decide
  have h30 : 10 ≤ (l.drop 20).length := by rw [List.length_drop, hl]; decide
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, ha⟩ :=
    list_len10_elim (l.take 10) (List.length_take_of_le h10)
  obtain ⟨x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, hb⟩ :=
    list_len10_elim ((l.drop 10).take 10) (List.length_take_of_le h20)
  obtain ⟨x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, hc⟩ :=
    list_len10_elim ((l.drop 20).take 10) (List.length_take_of_le h30)
  obtain ⟨x30, x31, x32, x33, x34, x35, x36, x37, hd⟩ :=
    list_len8_elim (l.drop 30) (by rw [List.length_drop, hl])
  have heq : l = l.take 10 ++ (l.drop 10).take 10 ++ (l.drop 20).take 10 ++ l.drop 30 := by
    rw [List.append_assoc, List.append_assoc,
      show l.drop 30 = (l.drop 20).drop 10 by rw [List.drop_drop], List.take_append_drop,
      show l.drop 20 = (l.drop 10).drop 10 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [ha, hb, hc, hd] at heq
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
    x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
    x36, x37, heq⟩

private theorem list_getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem list_getD_cons_succ {α : Type} (x : α) (xs : List α) (n : Nat) (d : α) :
    (x :: xs).getD (n + 1) d = xs.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

theorem list38_sets_ptrs_eq {α : Type} (l : List α) (hl : l.length = 38) (d : α)
    (v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 : α) :
    ((((((((((((((l.set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13
      v13).set 14 v14).set 15 v15).set 16 v16).set 17 v17).set 18 v18).set 19 v19).set 20 v20) =
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d, l.getD 4 d, l.getD 5 d, l.getD 6 d,
     v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
     l.getD 21 d, l.getD 22 d, l.getD 23 d, l.getD 24 d, l.getD 25 d, l.getD 26 d, l.getD 27 d,
     l.getD 28 d, l.getD 29 d, l.getD 30 d, l.getD 31 d, l.getD 32 d, l.getD 33 d, l.getD 34 d,
     l.getD 35 d, l.getD 36 d, l.getD 37 d] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, rfl⟩ := list_len38_elim hl
  simp only [List.set, list_getD_cons_succ, list_getD_cons_zero]

theorem list38_sets_scalars_eq {α : Type} (l : List α) (hl : l.length = 38)
    (v0 v4 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v35 : α) :
    (((((((((((((((l.set 21 v21).set 22 v22).set 23 v23).set 24 v24).set 25 v25).set 26 v26).set
      27 v27).set 28 v28).set 29 v29).set 30 v30).set 31 v31).set 32 v32).set 35 v35).set 0
      v0).set 4 v4) =
    [v0, l.getD 1 v0, l.getD 2 v0, l.getD 3 v0, v4, l.getD 5 v0, l.getD 6 v0,
     l.getD 7 v0, l.getD 8 v0, l.getD 9 v0, l.getD 10 v0, l.getD 11 v0, l.getD 12 v0,
     l.getD 13 v0, l.getD 14 v0, l.getD 15 v0, l.getD 16 v0, l.getD 17 v0, l.getD 18 v0,
     l.getD 19 v0, l.getD 20 v0,
     v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32,
     l.getD 33 v0, l.getD 34 v0, v35, l.getD 36 v0, l.getD 37 v0] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, rfl⟩ := list_len38_elim hl
  simp only [List.set, list_getD_cons_succ, list_getD_cons_zero]

theorem pwq_cb_work_ptrs {poolMBV ph3 : BitVec 64} {M : Nat}
    (hPoolMEq : poolMBV.toNat = M) (hMM : M ≤ pwq1MaxM) (hpM : ph3.toNat ≤ pwq1MaxP) :
    (64 + poolMBV * 8) = BitVec.ofNat 64 (64 + M * 8) ∧
    (64 + poolMBV * 8 + poolMBV * ph3 * 8) = BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat * 8) ∧
    (64 + poolMBV * 8 + poolMBV * ph3 * 8 + ((104 + 7) &&& ~~~7)) =
      BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat * 8 + 104) := by
  have hM64 : M ≤ 64 := hMM; have hp16k : ph3.toNat ≤ 16384 := hpM
  have hMp : M * ph3.toNat ≤ 64 * 16384 := Nat.mul_le_mul hM64 hp16k
  have hM8 : M * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hM64) (by decide)
  have h64M8 : 64 + M * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hM64) 64) (by decide)
  have hMpLt : M * ph3.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hMp (by decide)
  have hMp8Lt : M * ph3.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hMp) (by decide)
  have hSum : 64 + M * 8 + M * ph3.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hM64) 64)
      (Nat.mul_le_mul_right 8 hMp)) (by decide)
  have hSum104 : 64 + M * 8 + M * ph3.toNat * 8 + 104 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hM64) 64) (Nat.mul_le_mul_right 8 hMp)) 104)
      (by decide)
  have h104 : (((104 : BitVec 64) + 7) &&& ~~~7) = 104#64 := by decide
  have h64 : (64 : BitVec 64).toNat = 64 := rfl; have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h1 : (64 + poolMBV * 8) = BitVec.ofNat 64 (64 + M * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, hPoolMEq, h64, h8, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hM8, Nat.mod_eq_of_lt h64M8]
  have h2 : (64 + poolMBV * 8 + poolMBV * ph3 * 8) =
      BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat * 8) := by
    rw [h1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hPoolMEq, h8,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64M8, Nat.mod_eq_of_lt hMpLt, Nat.mod_eq_of_lt hMp8Lt,
      Nat.mod_eq_of_lt hSum]
  refine ⟨h1, h2, ?_⟩
  rw [h2, h104]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 64), Nat.mod_eq_of_lt hSum,
    Nat.mod_eq_of_lt hSum104]

theorem pwq_cb_st_offs {ph2 ph3 maxDBV : BitVec 64}
    {maxD o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : Nat}
    (hnM : ph2.toNat ≤ pwq1MaxDim) (hpM : ph3.toNat ≤ pwq1MaxP)
    (hdM : maxD ≤ ph3.toNat + 2) (hMaxDEq : maxDBV.toNat = maxD)
    (ho3 : o3 < 2 ^ 50)
    (ho4 : o3 + 304 = o4) (ho5 : o4 + 2 * ph2.toNat * 8 = o5) (ho6 : o5 + ph3.toNat * 8 = o6)
    (ho7 : o6 + bwenAlign8 ph3.toNat = o7) (ho8 : o7 + maxD * bwenAlign8 ph3.toNat = o8)
    (ho9 : o8 + maxD * 8 = o9) (ho10 : o9 + ph3.toNat * 8 = o10)
    (ho11 : o10 + 512 = o11) (ho12 : o11 + 512 = o12)
    (ho13 : o12 + ph3.toNat * 8 = o13) (ho14 : o13 + ph3.toNat * 8 = o14)
    (ho15 : o14 + ph3.toNat * 8 = o15) :
    BitVec.ofNat 64 o3 + (311#64 &&& ~~~7#64) = BitVec.ofNat 64 o4 ∧
    BitVec.ofNat 64 o4 + 2#64 * ph2 * 8#64 = BitVec.ofNat 64 o5 ∧
    BitVec.ofNat 64 o5 + ph3 * 8#64 = BitVec.ofNat 64 o6 ∧
    BitVec.ofNat 64 o6 + BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o7 ∧
    BitVec.ofNat 64 o7 + maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o8 ∧
    BitVec.ofNat 64 o8 + maxDBV * 8#64 = BitVec.ofNat 64 o9 ∧
    BitVec.ofNat 64 o9 + ph3 * 8#64 = BitVec.ofNat 64 o10 ∧
    BitVec.ofNat 64 o10 + 512#64 = BitVec.ofNat 64 o11 ∧
    BitVec.ofNat 64 o11 + 512#64 = BitVec.ofNat 64 o12 ∧
    BitVec.ofNat 64 o12 + ph3 * 8#64 = BitVec.ofNat 64 o13 ∧
    BitVec.ofNat 64 o13 + ph3 * 8#64 = BitVec.ofNat 64 o14 ∧
    BitVec.ofNat 64 o14 + ph3 * 8#64 = BitVec.ofNat 64 o15 := by
  have hn1M : ph2.toNat ≤ 1048576 := hnM; have hp16k : ph3.toNat ≤ 16384 := hpM
  have hd16k : maxD ≤ 16386 := Nat.le_trans hdM (Nat.add_le_add_right hp16k 2)
  have hStr : bwenAlign8 ph3.toNat ≤ 16391 := nat_bwenAlign8_ub hp16k
  have hStr30 : bwenAlign8 ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hStr (by decide)
  have hd30 : maxDBV.toNat < 2 ^ 30 := hMaxDEq ▸ Nat.lt_of_le_of_lt hd16k (by decide)
  have hp30 : ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hp16k (by decide)
  have hb4 : 304 < 2 ^ 40 := by decide
  have hb5 : 2 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn1M)) (by decide)
  have hb6 : ph3.toNat * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
  have hb7 : bwenAlign8 ph3.toNat < 2 ^ 40 := Nat.lt_of_le_of_lt hStr (by decide)
  have hb8 : maxD * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hd16k hStr) (by decide)
  have hb9 : maxD * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hd16k) (by decide)
  have hb11 : 512 < 2 ^ 40 := by decide
  have hBump : ∀ {x y z k : Nat}, x + y = z → x < 2 ^ 50 + k * 2 ^ 40 → y < 2 ^ 40 →
      z < 2 ^ 50 + (k + 1) * 2 ^ 40 := fun {x y z k} hxy hx hy => by
    have h1 : x + y < 2 ^ 50 + k * 2 ^ 40 + 2 ^ 40 := Nat.add_lt_add hx hy
    rw [hxy, Nat.add_assoc, ← Nat.succ_mul] at h1; exact h1
  have hLt60 : ∀ {x k : Nat}, k ≤ 12 → x < 2 ^ 50 + k * 2 ^ 40 → x < 2 ^ 60 := fun hk hx =>
    Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
      (by decide))
  have ho3' : o3 < 2 ^ 50 + 0 * 2 ^ 40 := ho3; have ho4' := hBump ho4 ho3' hb4
  have ho5' := hBump ho5 ho4' hb5; have ho6' := hBump ho6 ho5' hb6
  have ho7' := hBump ho7 ho6' hb7; have ho8' := hBump ho8 ho7' hb8
  have ho9' := hBump ho9 ho8' hb9; have ho10' := hBump ho10 ho9' hb6
  have ho11' := hBump ho11 ho10' hb11; have ho12' := hBump ho12 ho11' hb11
  have ho13' := hBump ho13 ho12' hb6; have ho14' := hBump ho14 ho13' hb6
  have h40_60 : ∀ {b : Nat}, b < 2 ^ 40 → b < 2 ^ 60 := fun h => Nat.lt_trans h (by decide)
  have h304 : (311#64 &&& ~~~7#64 : BitVec 64) = 304#64 := by decide
  have h2n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 2) (by decide) hn1M
  have hp8 := bv64_mul_ofNat_right (x := ph3) (c := 8) (by decide) hp30
  have hdsV : maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (maxD * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_right hStr30 hd30, hMaxDEq]
  have hd8V : maxDBV * 8#64 = BitVec.ofNat 64 (maxD * 8) := by
    rw [bv64_mul_ofNat_right (by decide) hd30, hMaxDEq]
  refine ⟨by rw [h304]; exact bv64_add_ofNat_small ho4 (hLt60 (by decide) ho3') (h40_60 hb4),
    by rw [h2n8]; exact bv64_add_ofNat_small ho5 (hLt60 (by decide) ho4') (h40_60 hb5),
    by rw [hp8]; exact bv64_add_ofNat_small ho6 (hLt60 (by decide) ho5') (h40_60 hb6),
    bv64_add_ofNat_small ho7 (hLt60 (by decide) ho6') (h40_60 hb7),
    by rw [hdsV]; exact bv64_add_ofNat_small ho8 (hLt60 (by decide) ho7') (h40_60 hb8),
    by rw [hd8V]; exact bv64_add_ofNat_small ho9 (hLt60 (by decide) ho8') (h40_60 hb9),
    by rw [hp8]; exact bv64_add_ofNat_small ho10 (hLt60 (by decide) ho9') (h40_60 hb6),
    bv64_add_ofNat_small ho11 (hLt60 (by decide) ho10') (h40_60 hb11),
    bv64_add_ofNat_small ho12 (hLt60 (by decide) ho11') (h40_60 hb11),
    by rw [hp8]; exact bv64_add_ofNat_small ho13 (hLt60 (by decide) ho12') (h40_60 hb6),
    by rw [hp8]; exact bv64_add_ofNat_small ho14 (hLt60 (by decide) ho13') (h40_60 hb6),
    by rw [hp8]; exact bv64_add_ofNat_small ho15 (hLt60 (by decide) ho14') (h40_60 hb6)⟩

/-! ## 6. 38-Word `BwenPwqState` Focused Splits & `array64` Column Split -/

@[expose] def pwqStCnOkRest (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  array64 stPtr ((pwqStList st).take 11) ⋆
  array64 (stPtr + 96#64) ((pwqStList st).drop 12)

theorem pwqStMem_split_cnOk (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st =
      (cell64 (stPtr + 88#64) st.pColNormOk ⋆ pwqStCnOkRest stPtr st) := by
  unfold BwenPwqStateMem pwqStCnOkRest; rw [pwqStList_eq]
  have h1 := array64_split_at stPtr (pwqStList st) 11 (show 11 ≤ 38 from by decide)
  have h2 := array64_split_at (stPtr + 88#64) ((pwqStList st).drop 11) 1
    (show 1 ≤ 27 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 11) = 88#64 from rfl, h2, List.drop_drop,
    bv64_add_ofNat_assoc stPtr 88 8 (by decide), show BitVec.ofNat 64 (88 + 8) = 96#64 from rfl]
  have he11 : ((pwqStList st).drop 11).take 1 = [st.pColNormOk] := rfl
  rw [he11, array64_one, ← sep_assoc, sep_comm (array64 stPtr _), sep_assoc]

@[expose] def pwqStErrRest (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  array64 stPtr ((pwqStList st).take 4) ⋆
  array64 (stPtr + 40#64) ((pwqStList st).drop 5)

theorem pwqStMem_split_err (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    array64 stPtr (pwqStList st) =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ pwqStErrRest stPtr st) := by
  unfold pwqStErrRest
  have h1 := array64_split_at stPtr (pwqStList st) 4 (show 4 ≤ 38 from by decide)
  have h2 := array64_split_at (stPtr + 32#64) ((pwqStList st).drop 4) 1
    (show 1 ≤ 34 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, h2, List.drop_drop,
    bv64_add_ofNat_assoc stPtr 32 8 (by decide), show BitVec.ofNat 64 (32 + 8) = 40#64 from rfl]
  have he4 : ((pwqStList st).drop 4).take 1 = [st.cert.err_code] := rfl
  rw [he4, array64_one]; ac_rfl

@[expose] def pwqStUnseenRest (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  array64 stPtr ((pwqStList st).take 5) ⋆
  array64 (stPtr + 56#64) (((pwqStList st).drop 7).take 4) ⋆
  array64 (stPtr + 96#64) ((pwqStList st).drop 12)

theorem pwqStMem_split_unseen (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    array64 stPtr (pwqStList st) =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
       cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
       cell64 (stPtr + 88#64) st.pColNormOk ⋆
       pwqStUnseenRest stPtr st) := by
  unfold pwqStUnseenRest
  have h1 := array64_split_at stPtr (pwqStList st) 5 (show 5 ≤ 38 from by decide)
  have h2 := array64_split_at (stPtr + 40#64) ((pwqStList st).drop 5) 2
    (show 2 ≤ 33 from by decide)
  have h3 := array64_split_at (stPtr + 56#64) ((pwqStList st).drop 7) 4
    (show 4 ≤ 31 from by decide)
  have h4 := array64_split_at (stPtr + 88#64) ((pwqStList st).drop 11) 1
    (show 1 ≤ 27 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 5) = 40#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 40 16 (by decide),
    show BitVec.ofNat 64 (40 + 16) = 56#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h3, List.drop_drop, bv64_add_ofNat_assoc stPtr 56 32 (by decide),
    show BitVec.ofNat 64 (56 + 32) = 88#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h4, List.drop_drop, bv64_add_ofNat_assoc stPtr 88 8 (by decide),
    show BitVec.ofNat 64 (88 + 8) = 96#64 from rfl]
  simp only [Nat.reduceAdd]
  have he5 : ((pwqStList st).drop 5).take 2 = [st.cert.tmp_lo, st.cert.tmp_hi] := rfl
  have he11 : ((pwqStList st).drop 11).take 1 = [st.pColNormOk] := rfl
  have h2c : array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
      (cell64 (stPtr + 40#64 + 8#64) st.cert.tmp_hi ⋆ emp)) = _
    rw [sep_emp, show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
  rw [he5, he11, h2c, array64_one]; ac_rfl

theorem pwqStMem_join_unseen (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (stPtr + 40#64) lo' ⋆
     cell64 (stPtr + 48#64) hi' ⋆
     cell64 (stPtr + 88#64) st.pColNormOk ⋆
     pwqStUnseenRest stPtr st) =
    array64 stPtr (pwqStList { st with cert := { st.cert with tmp_lo := lo', tmp_hi := hi' } }) :=
  (pwqStMem_split_unseen stPtr
    { st with cert := { st.cert with tmp_lo := lo', tmp_hi := hi' } }).symm

@[expose] def pwqStOut4Rest (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  array64 stPtr ((pwqStList st).take 7) ⋆
  array64 (stPtr + 64#64) (((pwqStList st).drop 8).take 20) ⋆
  array64 (stPtr + 232#64) (((pwqStList st).drop 29).take 2) ⋆
  array64 (stPtr + 256#64) (((pwqStList st).drop 32).take 3) ⋆
  array64 (stPtr + 288#64) ((pwqStList st).drop 36)

theorem pwqStMem_split_out4 (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    array64 stPtr (pwqStList st) =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆
       cell64 (stPtr + 224#64) st.poolLen ⋆
       cell64 (stPtr + 248#64) st.leavesChecked ⋆
       cell64 (stPtr + 280#64) st.minDLo ⋆
       pwqStOut4Rest stPtr st) := by
  unfold pwqStOut4Rest
  have h1 := array64_split_at stPtr (pwqStList st) 7 (show 7 ≤ 38 from by decide)
  have h2 := array64_split_at (stPtr + 56#64) ((pwqStList st).drop 7) 1
    (show 1 ≤ 31 from by decide)
  have h3 := array64_split_at (stPtr + 64#64) ((pwqStList st).drop 8) 20
    (show 20 ≤ 30 from by decide)
  have h4 := array64_split_at (stPtr + 224#64) ((pwqStList st).drop 28) 1
    (show 1 ≤ 10 from by decide)
  have h5 := array64_split_at (stPtr + 232#64) ((pwqStList st).drop 29) 2
    (show 2 ≤ 9 from by decide)
  have h6 := array64_split_at (stPtr + 248#64) ((pwqStList st).drop 31) 1
    (show 1 ≤ 7 from by decide)
  have h7 := array64_split_at (stPtr + 256#64) ((pwqStList st).drop 32) 3
    (show 3 ≤ 6 from by decide)
  have h8 := array64_split_at (stPtr + 280#64) ((pwqStList st).drop 35) 1
    (show 1 ≤ 3 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 7) = 56#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 56 8 (by decide),
    show BitVec.ofNat 64 (56 + 8) = 64#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h3, List.drop_drop, bv64_add_ofNat_assoc stPtr 64 160 (by decide),
    show BitVec.ofNat 64 (64 + 160) = 224#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h4, List.drop_drop, bv64_add_ofNat_assoc stPtr 224 8 (by decide),
    show BitVec.ofNat 64 (224 + 8) = 232#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h5, List.drop_drop, bv64_add_ofNat_assoc stPtr 232 16 (by decide),
    show BitVec.ofNat 64 (232 + 16) = 248#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h6, List.drop_drop, bv64_add_ofNat_assoc stPtr 248 8 (by decide),
    show BitVec.ofNat 64 (248 + 8) = 256#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h7, List.drop_drop, bv64_add_ofNat_assoc stPtr 256 24 (by decide),
    show BitVec.ofNat 64 (256 + 24) = 280#64 from rfl]
  simp only [Nat.reduceAdd]
  rw [h8, List.drop_drop, bv64_add_ofNat_assoc stPtr 280 8 (by decide),
    show BitVec.ofNat 64 (280 + 8) = 288#64 from rfl]
  simp only [Nat.reduceAdd]
  have he7 : ((pwqStList st).drop 7).take 1 = [st.pPoolPHi] := rfl
  have he28 : ((pwqStList st).drop 28).take 1 = [st.poolLen] := rfl
  have he31 : ((pwqStList st).drop 31).take 1 = [st.leavesChecked] := rfl
  have he35 : ((pwqStList st).drop 35).take 1 = [st.minDLo] := rfl
  rw [he7, he28, he31, he35, array64_one, array64_one, array64_one, array64_one]; ac_rfl

theorem array64_col_split_pwq {base : BitVec 64} {xs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP) :
    array64 base xs =
      (array64 (base + jBV * nBV * 8#64) ((xs.drop (jBV.toNat * n)).take n) ⋆
        (array64 base (xs.take (jBV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)))
           (xs.drop (jBV.toNat * n + n)))) := by
  have h1 : jBV.toNat * n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hj)
  have h2 : jBV.toNat * n + n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p,
      show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right n hj
  have hjLe : jBV.toNat ≤ 16384 := Nat.le_trans (Nat.le_of_lt hj) hpM
  have hprod : jBV.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul hjLe hnM
  have hprod64 : jBV.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hprod (by decide)
  have h8prod64 : jBV.toNat * n * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hprod) (by decide)
  have h8prod64' : 8 * (jBV.toNat * n) < 2 ^ 64 := Nat.mul_comm 8 _ ▸ h8prod64
  have h8n64 : 8 * n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnM) (by decide)
  have h8sum64 : 8 * (jBV.toNat * n + n) < 2 ^ 64 := by
    rw [Nat.mul_add]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left 8 hprod) (Nat.mul_le_mul_left 8 hnM)) (by decide)
  have haddr : base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = base + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [show 8 % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt h8prod64', Nat.mod_eq_of_lt hprod64, Nat.mod_eq_of_lt h8prod64,
      Nat.mul_comm 8 _]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) + BitVec.ofNat 64 (8 * n) =
        base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h8prod64', Nat.mod_eq_of_lt h8n64, ← Nat.mul_add,
      Nat.mod_eq_of_lt h8sum64]
  have hnDrop : n ≤ (xs.drop (jBV.toNat * n)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' h2
  rw [array64_split_at base xs (jBV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xs.drop (jBV.toNat * n)) n hnDrop,
    List.drop_drop, haddr2, haddr]
  ac_rfl

theorem pwq_col_take_len {xs : List (BitVec 64)} {n p j : Nat}
    (hlen : xs.length = n * p) (hj : j < p) :
    ((xs.drop (j * n)).take n).length = n := by
  have h2 : j * n + n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p, show j * n + n = (j + 1) * n from (Nat.succ_mul j n).symm]
    exact Nat.mul_le_mul_right n hj
  exact List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h2)

theorem pwq_col_take_getD {xs : List (BitVec 64)} {j n i : Nat} (hi : i < n) :
    ((xs.drop (j * n)).take n).getD i 0#64 = xs.getD (j * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

end

#assert_std3 pwq1_work_bytes_eq_o16
#assert_std3 pwq1_work_bytes_lt_pow60
#assert_std3 pwq1_work_carve
#assert_std3 pwq_cert_split_lam0_comp
#assert_std3 array64_cert_to_pwqCertRo
#assert_std3 parsedPwqProb_bytes_eq
#assert_std3 parsedPwqProb_split
#assert_std3 exists_decodePwqProbWords_of_validated_allXFin
#assert_std3 pwq_cb_work_ptrs
#assert_std3 pwq_cb_st_offs
#assert_std3 pwqStMem_split_cnOk
#assert_std3 pwqStMem_split_err
#assert_std3 pwqStMem_split_unseen
#assert_std3 pwqStMem_split_out4
#assert_std3 array64_col_split_pwq

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers
