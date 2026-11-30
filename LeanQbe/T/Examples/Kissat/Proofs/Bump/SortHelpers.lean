/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_queue_sift
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.MemLemmas
import Kraken.ToBytes

/-!
# Sorting, Packing, Radix & Permutation Helpers for `Proofs.Bump`
(`Proofs.Bump.SortHelpers`)

Pure `FullMem`-free helpers for `kissat_sort_bump_queue`:
1. `packPair64` / `packPairs64` / `unpackPairs32` bit-packing lemmas and
   `array64` ↔ `array (t := i32)` separation-logic equivalences.
2. `list_perm_take_split`, `ins_step_swap_eq`, `ana_copy_perm_cov`, `pack_rk_step`,
   `copy_ana_step`.
3. LSD radix-pass counting/permutation invariants (`rdxBkt`, `rdxSeen`, `rdxStart`,
   `rdx_hist_step_inv`, `rdx_scatter_step_inv`, `radix_pass_perm`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil

/-! ## 1. 64-Bit `(hi, lo)` Pair Packing & Array Bridges -/

@[expose] public def packPair64 (lo hi : BitVec 32) : BitVec 64 :=
  (BitVec.setWidth 64 hi <<< 32) ||| BitVec.setWidth 64 lo

@[expose] public def packPairs64 : List (BitVec 32) → List (BitVec 64)
  | lo :: hi :: rest => packPair64 lo hi :: packPairs64 rest
  | _ => []

@[expose] public def unpackPairs32 (xs : List (BitVec 64)) : List (BitVec 32) :=
  List.flatMap (fun (x : BitVec 64) => [x.setWidth 32, (x >>> 32).setWidth 32]) xs

private theorem bv32_getLsbD_ge (v : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    v.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk))

private theorem setWidth64_getLsbD_hi (lo : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    (BitVec.setWidth 64 lo).getLsbD k = false := by
  rw [BitVec.getLsbD_setWidth]
  by_cases hlt : k < 64
  · simp [hlt, bv32_getLsbD_ge lo hk]
  · simp [hlt]

public theorem packPair64_shr32 (lo hi : BitVec 32) :
    (packPair64 lo hi) >>> 32 = BitVec.setWidth 64 hi := by
  unfold packPair64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, setWidth64_getLsbD_hi lo (by omega)]
  by_cases hi32 : i < 32
  · simp [hi32, hi_lt, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega]
  · simp [show ¬ (32 + i < 64) by omega, hi_lt, bv32_getLsbD_ge hi (k := i) (by omega)]

public theorem packPair64_lo (lo hi : BitVec 32) : (packPair64 lo hi).setWidth 32 = lo := by
  unfold packPair64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp [hi_lt]

public theorem packPair64_hi (lo hi : BitVec 32) :
    ((packPair64 lo hi) >>> 32).setWidth 32 = hi := by
  rw [packPair64_shr32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp [hi_lt]

public theorem packPair64_hi_toNat (lo hi : BitVec 32) :
    ((packPair64 lo hi) >>> 32).toNat = hi.toNat := by
  rw [packPair64_shr32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]

public theorem packPairs64_length (xs : List (BitVec 32)) :
    (packPairs64 xs).length = xs.length / 2 := by
  match xs with
  | [] => simp [packPairs64]
  | [_] => simp [packPairs64]
  | _ :: _ :: rest =>
    simp only [packPairs64, List.length_cons]
    rw [packPairs64_length rest]; omega

public theorem unpackPairs32_length (xs : List (BitVec 64)) :
    (unpackPairs32 xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [unpackPairs32]
  | cons x xs ih =>
    simp only [unpackPairs32, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

public theorem unpackPairs32_packPairs64 (xs : List (BitVec 32)) (heven : xs.length % 2 = 0) :
    unpackPairs32 (packPairs64 xs) = xs := by
  match xs with
  | [] => simp [packPairs64, unpackPairs32]
  | [_] => simp at heven
  | lo :: hi :: rest =>
    simp only [packPairs64, unpackPairs32, List.flatMap_cons, List.cons_append,
      List.nil_append, packPair64_lo, packPair64_hi]
    exact congrArg (lo :: hi :: ·) (unpackPairs32_packPairs64 rest (by simp at heven; omega))

public theorem packPairs64_unpackPairs32 (xs : List (BitVec 64)) :
    packPairs64 (unpackPairs32 xs) = xs := by
  induction xs with
  | nil => simp [unpackPairs32, packPairs64]
  | cons x xs ih =>
    have hx : packPair64 (x.setWidth 32) ((x >>> 32).setWidth 32) = x := by
      unfold packPair64
      apply BitVec.eq_of_getLsbD_eq
      intro i hi_lt
      by_cases hi32 : i < 32
      · simp [hi32, hi_lt]
      · simp [hi32, show 32 ≤ i by omega, show i - 32 < 32 by omega, hi_lt]
    have hu : unpackPairs32 (x :: xs) =
        [x.setWidth 32, (x >>> 32).setWidth 32] ++ unpackPairs32 xs := rfl
    rw [hu]
    simp only [List.cons_append, List.nil_append, packPairs64, hx, ih]

private theorem int_take32_toInt (x : BitVec 64) :
    Int.take x.toInt 32 = Int.take (x.setWidth 32).toInt 32 := by
  dsimp only [Int.take]
  have h1 : x.toInt % (2 : Int) ^ 32 = ((x.toNat % 2 ^ 32 : Nat) : Int) := by
    simp only [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have h2 : (x.setWidth 32).toInt % (2 : Int) ^ 32 = ((x.toNat % 2 ^ 32 : Nat) : Int) := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    split <;> omega
  rw [h1, h2]

private theorem int_div4_take32_toInt (x : BitVec 64) :
    Int.take ((((x.toInt / 256) / 256) / 256) / 256) 32 =
      Int.take ((x >>> 32).setWidth 32).toInt 32 := by
  dsimp only [Int.take]
  have hdiv : (((x.toInt / 256) / 256) / 256) / 256 = x.toInt / (2 : Int) ^ 32 := by omega
  rw [hdiv]
  have hx : x.toInt / (2 : Int) ^ 32 % (2 : Int) ^ 32 =
      ((x.toNat / 2 ^ 32 % 2 ^ 32 : Nat) : Int) := by
    simp only [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have hy : ((x >>> 32).setWidth 32).toInt % (2 : Int) ^ 32 =
      ((x.toNat / 2 ^ 32 % 2 ^ 32 : Nat) : Int) := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    have hlt : x.toNat / 2 ^ 32 < 2 ^ 32 := by have := x.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    split <;> omega
  rw [hx, hy]

private theorem int_toBytes_8_split (v : Int) :
    Int.toBytes 8 v = Int.toBytes 4 v ++ Int.toBytes 4 ((((v / 256) / 256) / 256) / 256) := by
  rfl

private theorem toBits_i64_eq (x : BitVec 64) : toBits (t := i64) x = x := by
  simp [toBits]

private theorem toBits_i32_eq (x : BitVec 32) : toBits (t := i32) x = x := by
  simp [toBits]

private theorem sw_toBits_i64_eq (x : BitVec 64) :
    BitVec.setWidth (8 * i64.bytes) (toBits i64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toBits_i64_eq, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ (8 * i64.bytes) := by
    rw [show i64.bytes = 8 from rfl]; exact x.isLt
  exact Nat.mod_eq_of_lt hx

private theorem sw_toBits_i32_eq (x : BitVec 32) :
    BitVec.setWidth (8 * i32.bytes) (toBits i32 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toBits_i32_eq, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ (8 * i32.bytes) := by
    rw [show i32.bytes = 4 from rfl]; exact x.isLt
  exact Nat.mod_eq_of_lt hx

private theorem bytesOf_i64_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    bytesOf (t := i64) (x :: xs) = Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs := by
  conv => lhs; unfold bytesOf
  first
  | rw [List.map_cons, List.flatten_cons, sw_toBits_i64_eq, show i64.bytes = 8 from rfl]; rfl
  | rw [List.flatMap_cons, toBits_i64_eq, show i64.bytes = 8 from rfl]; rfl

private theorem bytesOf_i32_cons (x : BitVec 32) (xs : List (BitVec 32)) :
    bytesOf (t := i32) (x :: xs) = Int.toBytes 4 x.toInt ++ bytesOf (t := i32) xs := by
  conv => lhs; unfold bytesOf
  first
  | rw [List.map_cons, List.flatten_cons, sw_toBits_i32_eq, show i32.bytes = 4 from rfl]; rfl
  | rw [List.flatMap_cons, toBits_i32_eq, show i32.bytes = 4 from rfl]; rfl

private theorem bytesOf_i64_eq_i32_unpackPairs32 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytesOf (t := i32) (unpackPairs32 xs) := by
  induction xs with
  | nil => simp [bytesOf, unpackPairs32]
  | cons x xs ih =>
    have hu : unpackPairs32 (x :: xs) =
        x.setWidth 32 :: (x >>> 32).setWidth 32 :: unpackPairs32 xs := rfl
    rw [bytesOf_i64_cons, hu, bytesOf_i32_cons, bytesOf_i32_cons, ← List.append_assoc, ih]
    congr 1
    rw [int_toBytes_8_split x.toInt]
    have hlo : Int.toBytes 4 x.toInt = Int.toBytes 4 (x.setWidth 32).toInt := by
      rw [← Int.toBytes_emod 4 x.toInt, ← Int.toBytes_emod 4 (x.setWidth 32).toInt]
      exact congrArg (Int.toBytes 4) (int_take32_toInt x)
    have hhi : Int.toBytes 4 ((((x.toInt / 256) / 256) / 256) / 256) =
        Int.toBytes 4 ((x >>> 32).setWidth 32).toInt := by
      rw [← Int.toBytes_emod 4 _, ← Int.toBytes_emod 4 ((x >>> 32).setWidth 32).toInt]
      exact congrArg (Int.toBytes 4) (int_div4_take32_toInt x)
    rw [hlo, hhi]

public theorem array64_eq_array32_unpack (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = array (t := i32) a (unpackPairs32 xs) := by
  have h64 : Ty.bytes i64 * xs.length ≤ 2 ^ 64 := by
    simpa only [show Ty.bytes i64 = 8 from rfl] using h
  have h32 : Ty.bytes i32 * (unpackPairs32 xs).length ≤ 2 ^ 64 := by
    rw [unpackPairs32_length, show Ty.bytes i32 = 4 from rfl]; omega
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array a xs] at hm
    have hm_eq := array_eq_bytesOf (t := i64) a xs h64 hm
    rw [hm_eq, bytesOf_i64_eq_i32_unpackPairs32 xs]
    exact array_bytes (t := i32) a (unpackPairs32 xs) h32
  · intro hm
    have hm_eq := array_eq_bytesOf (t := i32) a (unpackPairs32 xs) h32 hm
    rw [array64_eq_array a xs, hm_eq, ← bytesOf_i64_eq_i32_unpackPairs32 xs]
    exact array_bytes (t := i64) a xs h64

public theorem array32_eq_array64_pack (a : BitVec 64) (xs : List (BitVec 32))
    (heven : xs.length % 2 = 0) (h : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = array64 a (packPairs64 xs) := by
  have h64 : 8 * (packPairs64 xs).length ≤ 2 ^ 64 := by
    rw [packPairs64_length]; omega
  rw [array64_eq_array32_unpack a (packPairs64 xs) h64, unpackPairs32_packPairs64 xs heven]

private theorem array32_nil_eq_emp (a : BitVec 64) : array (t := i32) a [] = emp := by
  first | rw [array_nil] | (funext m; apply propext; rw [array_nil])

public theorem array32_cnt256_focus (a : BitVec 64) (sbuf : List (BitVec 32))
    (hge : 256 ≤ sbuf.length) :
    array (t := i32) a sbuf =
      (array (t := i32) a (sbuf.take 256) ⋆
        array (t := i32) (a + 1024#64) (sbuf.drop 256)) := by
  have hsplit := array_slice_focus (t := i32) a sbuf (off := 0) (len := 256) hge
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_zero, Nat.zero_add,
    show Ty.bytes i32 * 256 = 1024 from rfl] at hsplit
  rw [array32_nil_eq_emp, sep_comm emp, sep_emp] at hsplit
  exact hsplit

public theorem array32_cnt256_replace (a : BitVec 64) (sbuf cnt : List (BitVec 32))
    (hge : 256 ≤ sbuf.length) (hcnt : cnt.length = 256) :
    (array (t := i32) a cnt ⋆ array (t := i32) (a + 1024#64) (sbuf.drop 256)) =
      array (t := i32) a (cnt ++ sbuf.drop 256) := by
  have hrep := array_slice_replace (t := i32) a sbuf cnt (off := 0) (len := 256) hge hcnt
  simp only [List.take_zero, List.nil_append, Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
    show Ty.bytes i32 * 256 = 1024 from rfl] at hrep
  rw [array32_nil_eq_emp, sep_comm emp, sep_emp] at hrep
  exact hrep.symm

/-! ## 2. Sort Permutation, Pack & Copy Helpers -/

public theorem list_perm_take_split {α : Type} [BEq α] [LawfulBEq α] (a b : List α)
    {m n : Nat} (hmn : m ≤ n) (hpm : (b.take m).Perm (a.take m))
    (htail : ∀ k, m ≤ k → b[k]? = a[k]?) :
    (b.take n).Perm (a.take n) := by
  have hsplit (xs : List α) : xs.take n = xs.take m ++ (xs.drop m).take (n - m) := by
    rw [← List.take_append_drop m (xs.take n), List.take_take, Nat.min_eq_left hmn, List.drop_take]
  have hdt : (b.drop m).take (n - m) = (a.drop m).take (n - m) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n - m
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop]
      exact htail (m + k) (by omega)
    · rw [List.getElem?_take, List.getElem?_take]; simp [hk]
  rw [hsplit b, hsplit a, hdt]
  exact hpm.append_right _

public theorem ins_step_swap_eq {α : Type} (xs : List α) {j : Nat} (hj0 : 0 < j)
    (hj : j < xs.length) (x : α) :
    ((xs.set j xs[j - 1]).set (j - 1) x) =
      listSwap (xs.set j x) (j - 1) j (by simp; omega) (by simp; omega) := by
  apply List.ext_getElem?; intro k
  have hj1 : j - 1 < xs.length := by omega
  have hne : j - 1 ≠ j := by omega
  unfold listSwap
  by_cases hk1 : k = j - 1
  · subst hk1
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega),
      List.getElem?_set_ne (Ne.symm hne),
      List.getElem?_set_self (by simp only [List.length_set]; omega),
      List.getElem_set_self (by simp only [List.length_set]; omega)]
  · by_cases hk2 : k = j
    · subst hk2
      have hk_x : k < (xs.set k x).length := by rw [List.length_set]; exact hj
      have hlen_in : k < ((xs.set k x).set (k - 1) ((xs.set k x)[k]'hk_x)).length := by
        rw [List.length_set, List.length_set]; exact hj
      rw [List.getElem?_set_ne (Ne.symm hk1), List.getElem?_set_self hj,
        List.getElem?_set_self hlen_in, List.getElem_set_ne (Ne.symm hne)]
    · rw [List.getElem?_set_ne (Ne.symm hk1), List.getElem?_set_ne (Ne.symm hk2),
        List.getElem?_set_ne (Ne.symm hk2), List.getElem?_set_ne (Ne.symm hk1),
        List.getElem?_set_ne (Ne.symm hk2)]

private theorem map_setWidth32_take_eq (rk : List (BitVec 64)) (ana : List (BitVec 32))
    {n : Nat} (hrk : n ≤ rk.length) (hana : n ≤ ana.length)
    (h : ∀ k < n, (rk[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) :
    (rk.take n).map (·.setWidth 32) = ana.take n := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < n
  · rw [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk]
    have h1 := h k hk
    simp only [List.getElem?_eq_getElem (by omega : k < rk.length),
      List.getElem?_eq_getElem (by omega : k < ana.length), Option.getD_some] at h1 ⊢
    exact congrArg some h1
  · rw [List.getElem?_map, List.getElem?_take, List.getElem?_take]; simp [hk]

public theorem ana_copy_perm_cov (ana0 ana_end : List (BitVec 32))
    (rk0 rk_end : List (BitVec 64)) {n cv : Nat}
    (hna0 : n ≤ ana0.length) (hna1 : ana_end.length = ana0.length)
    (hnrk0 : n ≤ rk0.length) (hrk1 : rk_end.length = rk0.length)
    (hinit : ∀ k < n, (rk0[k]?.getD 0#64).setWidth 32 = ana0[k]?.getD 0#32)
    (hperm : (rk_end.take n).Perm (rk0.take n))
    (hcopy : ∀ k < n, ana_end[k]? = some ((rk_end[k]?.getD 0#64).setWidth 32))
    (hcov0 : ∀ k < n, (ana0[k]?.getD 0#32).toNat < cv) :
    (ana_end.take n).Perm (ana0.take n) ∧
      ∀ k < n, (ana_end[k]?.getD 0#32).toNat < cv := by
  have htake : ana_end.take n = (rk_end.take n).map (·.setWidth 32) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n
    · rw [List.getElem?_take_of_lt hk, List.getElem?_map, List.getElem?_take_of_lt hk, hcopy k hk]
      simp [List.getElem?_eq_getElem (by omega : k < rk_end.length)]
    · rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]; simp [hk]
  have hinit_map := map_setWidth32_take_eq rk0 ana0 hnrk0 hna0 hinit
  have hpm : (ana_end.take n).Perm (ana0.take n) := by
    rw [htake, ← hinit_map]; exact hperm.map _
  exact ⟨hpm, ana_cov_of_perm ana0 ana_end hna0 (by omega) hpm hcov0⟩

public theorem pack_rk_step {rk1 : List (BitVec 64)} {ana0 : List (BitVec 32)}
    {i : Nat} (hi_ana : i < ana0.length) (hi_rk1 : i < rk1.length) (q : BitVec 32)
    (hpk1 : ∀ k < i, (rk1[k]?.getD 0#64).setWidth 32 = ana0[k]?.getD 0#32) :
    ∀ k < i + 1,
      ((rk1.set i (packPair64 (ana0[i]'hi_ana) q))[k]?.getD 0#64).setWidth 32 =
        ana0[k]?.getD 0#32 := by
  intro k hk
  by_cases hki : k = i
  · subst hki
    rw [List.getElem?_set_self hi_rk1, Option.getD_some, packPair64_lo]
    simp [List.getElem?_eq_getElem hi_ana]
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hpk1 k (by omega)

public theorem copy_ana_step {ana3 : List (BitVec 32)} {s_list : List (BitVec 64)}
    {k : Nat} (hk_sl : k < s_list.length) (hk_ana3 : k < ana3.length)
    (hcp3 : ∀ j < k, ana3[j]? = some ((s_list[j]?.getD 0#64).setWidth 32)) :
    ∀ j < k + 1,
      (ana3.set k ((s_list[k]'hk_sl).setWidth 32))[j]? =
        some ((s_list[j]?.getD 0#64).setWidth 32) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem?_set_self hk_ana3]
    simp [List.getElem?_eq_getElem hk_sl]
  · rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hcp3 j (by omega)

/-! ## 3. LSD Radix-Pass Counting & Permutation Lemmas -/

@[expose] public def rdxBkt (shift : Nat) (x : BitVec 64) : Nat :=
  ((x >>> shift) &&& 255#64).toNat

public theorem rdxBkt_lt (shift : Nat) (x : BitVec 64) : rdxBkt shift x < 256 := by
  unfold rdxBkt
  have h1 : (((x >>> shift) &&& 255#64).toNat) ≤ 255 := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl]
    exact Nat.le_trans (Nat.and_le_right) (by decide)
  omega

@[expose] public def rdxSeen (shift : Nat) (s_arr : List (BitVec 64)) (k b : Nat) : Nat :=
  ((s_arr.take k).filter (fun x => rdxBkt shift x == b)).length

public theorem rdxSeen_zero (shift : Nat) (s_arr : List (BitVec 64)) (b : Nat) :
    rdxSeen shift s_arr 0 b = 0 := by
  simp [rdxSeen]

private theorem list_take_succ {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simp at hi; omega
      change x :: xs.take (i + 1) = x :: (xs.take i ++ [xs[i]'hi'])
      rw [ih hi']

public theorem rdxSeen_succ (shift : Nat) (s_arr : List (BitVec 64)) {i : Nat}
    (hi : i < s_arr.length) (b : Nat) :
    rdxSeen shift s_arr (i + 1) b =
      rdxSeen shift s_arr i b + (if rdxBkt shift s_arr[i] = b then 1 else 0) := by
  simp only [rdxSeen, list_take_succ s_arr hi, List.filter_append, List.length_append]
  by_cases hb : rdxBkt shift s_arr[i] = b <;> simp [hb]

public theorem rdxSeen_mono (shift : Nat) (s_arr : List (BitVec 64)) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ s_arr.length) (b : Nat) :
    rdxSeen shift s_arr i b ≤ rdxSeen shift s_arr j b := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hle : i ≤ j
    · have := ih hle (by omega)
      rw [rdxSeen_succ shift s_arr (by omega) b]; omega
    · have : i = j + 1 := by omega
      subst this
      exact Nat.le_refl _

public theorem rdxSeen_le_self (shift : Nat) (s_arr : List (BitVec 64)) (i b : Nat) :
    rdxSeen shift s_arr i b ≤ i := by
  unfold rdxSeen
  have h1 := List.length_filter_le (fun x => rdxBkt shift x == b) (s_arr.take i)
  simp only [List.length_take] at h1
  omega

@[expose] public def rdxStart (tot : Nat → Nat) (b : Nat) : Nat :=
  ((List.range b).map tot).sum

public theorem rdxStart_zero (tot : Nat → Nat) : rdxStart tot 0 = 0 := rfl

public theorem rdxStart_succ (tot : Nat → Nat) (b : Nat) :
    rdxStart tot (b + 1) = rdxStart tot b + tot b := by
  simp [rdxStart, List.range_succ, List.sum_append]

public theorem rdxStart_mono (tot : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    rdxStart tot a ≤ rdxStart tot b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [rdxStart_succ]; exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · have : a = b + 1 := by omega
      subst this
      exact Nat.le_refl _

private theorem list_filter_lt_succ (shift k : Nat) (l : List (BitVec 64)) :
    (l.filter (fun x => decide (rdxBkt shift x < k + 1))).length =
      (l.filter (fun x => decide (rdxBkt shift x < k))).length +
      (l.filter (fun x => rdxBkt shift x == k)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : rdxBkt shift x < k
    · have h2 : rdxBkt shift x < k + 1 := by omega
      have h3 : (rdxBkt shift x == k) = false := by simp; omega
      simp [h1, h2, h3, ih]; omega
    · by_cases h2 : rdxBkt shift x = k
      · simp [h2, ih]; omega
      · have h3 : ¬ (rdxBkt shift x < k + 1) := by omega
        have h4 : (rdxBkt shift x == k) = false := by simp [h2]
        simp [h1, h3, h4, ih]

private theorem filter_false_nil {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs <;> simp [*]

public theorem rdxStart_sum_all (shift : Nat) (s_arr : List (BitVec 64)) {n : Nat}
    (hn : n ≤ s_arr.length) :
    rdxStart (fun b => rdxSeen shift s_arr n b) 256 = n := by
  have hgen : ∀ k : Nat, rdxStart (fun b => rdxSeen shift s_arr n b) k =
      ((s_arr.take n).filter (fun x => decide (rdxBkt shift x < k))).length := by
    intro k
    induction k with
    | zero => simp [rdxStart_zero, filter_false_nil]
    | succ k ih =>
      rw [rdxStart_succ, ih, list_filter_lt_succ]
      simp [rdxSeen]
  rw [hgen 256]
  have hall : (s_arr.take n).filter (fun x => decide (rdxBkt shift x < 256)) = s_arr.take n := by
    rw [List.filter_eq_self]
    intro x _; simp [rdxBkt_lt shift x]
  rw [hall, List.length_take_of_le hn]

private theorem list_take_add {α : Type} (xs : List α) (s t : Nat) :
    xs.take (s + t) = xs.take s ++ (xs.drop s).take t := by
  rw [← List.take_append_drop s (xs.take (s + t)), List.take_take,
    Nat.min_eq_left (Nat.le_add_right s t), List.drop_take, Nat.add_sub_cancel_left]

public theorem rdx_flatMap_range_full (tot : Nat → Nat) (d_arr : List (BitVec 64)) (m : Nat)
    (hle : rdxStart tot m ≤ d_arr.length) :
    (List.range m).flatMap (fun b => (d_arr.drop (rdxStart tot b)).take (tot b)) =
      d_arr.take (rdxStart tot m) := by
  induction m with
  | zero => simp [rdxStart_zero]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih (Nat.le_trans (rdxStart_mono tot (Nat.le_succ m)) hle),
      rdxStart_succ, list_take_add]

public theorem rdx_slice_set_ne (d_arr : List (BitVec 64)) (x : BitVec 64) {p s k : Nat}
    (hdisj : p < s ∨ s + k ≤ p) :
    ((d_arr.set p x).drop s).take k = (d_arr.drop s).take k := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_drop, List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_take, List.getElem?_take]; simp [hi]

public theorem rdx_slice_set_append (d_arr : List (BitVec 64)) (x : BitVec 64) {s k : Nat}
    (hp : s + k < d_arr.length) :
    ((d_arr.set (s + k) x).drop s).take (k + 1) = (d_arr.drop s).take k ++ [x] := by
  have hkd : k ≤ (d_arr.drop s).length := by simp [List.length_drop]; omega
  apply List.ext_getElem?; intro i
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt (by omega : i < k + 1), List.getElem?_drop,
      List.getElem?_set_ne (by omega)]
    rw [List.getElem?_append_left (by rw [List.length_take_of_le hkd]; exact hi),
      List.getElem?_take_of_lt hi, List.getElem?_drop]
  · by_cases hieq : i = k
    · subst hieq
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_drop,
        List.getElem?_set_self hp]
      rw [List.getElem?_append_right (by rw [List.length_take_of_le hkd]; exact Nat.le_refl _),
        List.length_take_of_le hkd, Nat.sub_self, List.getElem?_singleton]
      simp
    · rw [List.getElem?_take]; simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [List.length_take_of_le hkd]; omega),
        List.length_take_of_le hkd]
      have hne0 : i - k ≠ 0 := by omega
      simp [hne0]

public theorem rdx_flatMap_zero_count (shift : Nat) (s_arr d_arr : List (BitVec 64)) (n : Nat)
    (y : BitVec 64) :
    ((List.range 256).flatMap fun b =>
        (d_arr.drop (rdxStart (fun b => rdxSeen shift s_arr n b) b)).take
          (rdxSeen shift s_arr 0 b)).count y =
      (s_arr.take 0).count y := by
  have hall : (List.range 256).flatMap (fun b =>
      (d_arr.drop (rdxStart (fun b => rdxSeen shift s_arr n b) b)).take
        (rdxSeen shift s_arr 0 b)) = [] := by
    induction (List.range 256) with
    | nil => rfl
    | cons _ _ _ => simp [rdxSeen_zero]
  simp [hall]

public theorem rdx_flatMap_count_step (shift : Nat) (s_arr d_arr : List (BitVec 64))
    {i n : Nat} (hi : i < n) (hn : n ≤ s_arr.length) (hd : n ≤ d_arr.length) (y : BitVec 64) :
    let tot := fun b => rdxSeen shift s_arr n b
    let x := s_arr[i]'(by omega)
    let bv := rdxBkt shift x
    let p := rdxStart tot bv + rdxSeen shift s_arr i bv
    let d' := d_arr.set p x
    ((List.range 256).flatMap fun b =>
        (d'.drop (rdxStart tot b)).take (rdxSeen shift s_arr (i + 1) b)).count y =
      ((List.range 256).flatMap fun b =>
        (d_arr.drop (rdxStart tot b)).take (rdxSeen shift s_arr i b)).count y +
        (if x == y then 1 else 0) := by
  intro tot x bv p d'
  have hbv_lt : bv < 256 := rdxBkt_lt shift x
  have hseen_lt : rdxSeen shift s_arr i bv < tot bv := by
    have h1 := rdxSeen_succ shift s_arr (by omega : i < s_arr.length) bv
    have h2 := rdxSeen_mono shift s_arr (by omega : i + 1 ≤ n) hn bv
    have hbv_eq : rdxBkt shift (s_arr[i]'(by omega)) = bv := rfl
    simp only [hbv_eq, ↓reduceIte] at h1; dsimp only [tot]; omega
  have hp_lt_next : p < rdxStart tot (bv + 1) := by simp only [rdxStart_succ, p]; omega
  have hp_lt_n : p < n := by
    have hle := rdxStart_mono tot (by omega : bv + 1 ≤ 256)
    rw [rdxStart_sum_all shift s_arr hn] at hle; omega
  have hgen : ∀ m, m ≤ 256 →
      ((List.range m).flatMap fun b =>
          (d'.drop (rdxStart tot b)).take (rdxSeen shift s_arr (i + 1) b)).count y =
        ((List.range m).flatMap fun b =>
          (d_arr.drop (rdxStart tot b)).take (rdxSeen shift s_arr i b)).count y +
          (if bv < m then (if x == y then 1 else 0) else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.count_append, ih (by omega)]
      by_cases hbm : bv = m'
      · subst hbm
        have hsucc : rdxSeen shift s_arr (i + 1) bv = rdxSeen shift s_arr i bv + 1 := by
          rw [rdxSeen_succ shift s_arr (by omega : i < s_arr.length) bv]
          simp [show rdxBkt shift s_arr[i] = bv from rfl]
        rw [hsucc, rdx_slice_set_append d_arr x (by dsimp only [p] at hp_lt_n; omega),
          List.count_append, List.count_singleton]
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]; omega
      · have hsucc : rdxSeen shift s_arr (i + 1) m' = rdxSeen shift s_arr i m' := by
          rw [rdxSeen_succ shift s_arr (by omega : i < s_arr.length) m']
          simp [show rdxBkt shift s_arr[i] = bv from rfl, hbm]
        have hdisj : p < rdxStart tot m' ∨ rdxStart tot m' + rdxSeen shift s_arr i m' ≤ p := by
          by_cases hlt : bv < m'
          · left; have := rdxStart_mono tot (by omega : bv + 1 ≤ m'); omega
          · right
            have hle1 := rdxStart_mono tot (by omega : m' + 1 ≤ bv)
            have hle2 := rdxSeen_mono shift s_arr (by omega : i ≤ n) hn m'
            rw [rdxStart_succ] at hle1; dsimp only [p, tot] at *; omega
        rw [hsucc, rdx_slice_set_ne d_arr x hdisj]
        have hiff : (bv < m' + 1) ↔ (bv < m') := by omega
        by_cases hlt : bv < m'
        · simp [hlt, hiff.mpr hlt]; omega
        · simp [hlt, mt hiff.mp hlt]
  have h256 := hgen 256 (Nat.le_refl _)
  simpa [hbv_lt] using h256

public theorem radix_pass_perm (shift : Nat) (s_arr d_arr : List (BitVec 64)) {n : Nat}
    (hn : n ≤ s_arr.length) (hd : n ≤ d_arr.length)
    (hcnt : ∀ y, ((List.range 256).flatMap fun b =>
        (d_arr.drop (rdxStart (fun b => rdxSeen shift s_arr n b) b)).take
          (rdxSeen shift s_arr n b)).count y = (s_arr.take n).count y) :
    (d_arr.take n).Perm (s_arr.take n) := by
  rw [List.perm_iff_count]; intro y
  have hfull := rdx_flatMap_range_full (fun b => rdxSeen shift s_arr n b) d_arr 256
    (by rw [rdxStart_sum_all shift s_arr hn]; exact hd)
  rw [rdxStart_sum_all shift s_arr hn] at hfull
  rw [← hfull]; exact hcnt y

public theorem rdx_hist_step_inv {shift i n : Nat} {s_list : List (BitVec 64)}
    {cnt4 : List (BitVec 32)} (hi_sl : i < s_list.length) (hcl4 : cnt4.length = 256)
    (hi_lt : i < n) (hn32 : n < 2 ^ 32)
    (hhist4 : ∀ k < 256, (cnt4[k]?.getD 0#32).toNat = rdxSeen shift s_list i k) :
    let xi := s_list[i]'hi_sl
    let bvi := (xi >>> shift) &&& 255#64
    let cnt4' := cnt4.set bvi.toNat ((cnt4[bvi.toNat]'(by
      have hlt : bvi.toNat < 256 := rdxBkt_lt _ _; omega)) + 1#32)
    ∀ k < 256, (cnt4'[k]?.getD 0#32).toNat = rdxSeen shift s_list (i + 1) k := by
  intro xi bvi cnt4' k hk
  have hbvi_eq : bvi.toNat = rdxBkt shift xi := rfl
  have hbvi_lt : bvi.toNat < 256 := by rw [hbvi_eq]; exact rdxBkt_lt _ _
  have hbvi_c4 : bvi.toNat < cnt4.length := by rw [hcl4]; exact hbvi_lt
  have hcb_val : (cnt4[bvi.toNat]'hbvi_c4).toNat = rdxSeen shift s_list i bvi.toNat := by
    have h1 := hhist4 bvi.toNat hbvi_lt
    simpa [List.getElem?_eq_getElem hbvi_c4] using h1
  have hcb_p1 : ((cnt4[bvi.toNat]'hbvi_c4) + 1#32).toNat =
      (cnt4[bvi.toNat]'hbvi_c4).toNat + 1 := by
    have hseen_le := rdxSeen_le_self shift s_list i bvi.toNat
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, hcb_val,
      Nat.mod_eq_of_lt (by omega)]
  rw [rdxSeen_succ shift s_list hi_sl k]
  by_cases hkb : k = bvi.toNat
  · subst hkb
    dsimp only [cnt4']
    rw [List.getElem?_set_self hbvi_c4, Option.getD_some, hcb_p1, hcb_val]
    simp [show rdxBkt shift (s_list[i]'hi_sl) = bvi.toNat from hbvi_eq.symm]
  · dsimp only [cnt4']
    rw [List.getElem?_set_ne (Ne.symm hkb), hhist4 k hk]
    have hne : ¬ (rdxBkt shift (s_list[i]'hi_sl) = k) := by
      intro heq; exact hkb (by simpa [hbvi_eq, xi] using heq.symm)
    simp [hne]

public theorem rdx_scatter_step_inv {shift i n : Nat} {s_list d_list6 : List (BitVec 64)}
    {cnt6 : List (BitVec 32)}
    (hi_lt : i < n) (hn_sl : n ≤ s_list.length) (hn_dl : n ≤ d_list6.length)
    (hn32 : n < 2 ^ 32) (hcl6 : cnt6.length = 256)
    (hcnt6 : ∀ k < 256,
      (cnt6[k]?.getD 0#32).toNat = rdxStart (fun b => rdxSeen shift s_list n b) k +
        rdxSeen shift s_list i k)
    (hflat6 : ∀ y, ((List.range 256).flatMap fun b =>
        (d_list6.drop (rdxStart (fun b => rdxSeen shift s_list n b) b)).take
          (rdxSeen shift s_list i b)).count y = (s_list.take i).count y) :
    let tot := fun b => rdxSeen shift s_list n b
    let xi := s_list[i]'(by omega)
    let bvi := (xi >>> shift) &&& 255#64
    let hbvi_c6 : bvi.toNat < cnt6.length := by
      rw [hcl6]; exact rdxBkt_lt _ _
    let p32 := cnt6[bvi.toNat]'hbvi_c6
    let cnt6' := cnt6.set bvi.toNat (p32 + 1#32)
    let d_list6' := d_list6.set p32.toNat xi
    p32.toNat < d_list6.length ∧
      (∀ k < 256, (cnt6'[k]?.getD 0#32).toNat =
        rdxStart tot k + rdxSeen shift s_list (i + 1) k) ∧
      (∀ y, ((List.range 256).flatMap fun b =>
          (d_list6'.drop (rdxStart tot b)).take (rdxSeen shift s_list (i + 1) b)).count y =
        (s_list.take (i + 1)).count y) := by
  intro tot xi bvi hbvi_c6 p32 cnt6' d_list6'
  have hi_sl : i < s_list.length := by omega
  have hbvi_eq : bvi.toNat = rdxBkt shift xi := rfl
  have hbvi_lt : bvi.toNat < 256 := by rw [hbvi_eq]; exact rdxBkt_lt _ _
  have hp_eq : p32.toNat = rdxStart tot bvi.toNat + rdxSeen shift s_list i bvi.toNat := by
    have h1 := hcnt6 bvi.toNat hbvi_lt
    simpa [p32, List.getElem?_eq_getElem hbvi_c6] using h1
  have hseen_lt : rdxSeen shift s_list i bvi.toNat < tot bvi.toNat := by
    have h1 := rdxSeen_succ shift s_list hi_sl bvi.toNat
    have h2 := rdxSeen_mono shift s_list (by omega : i + 1 ≤ n) hn_sl bvi.toNat
    have h3 : rdxBkt shift (s_list[i]'hi_sl) = bvi.toNat := hbvi_eq.symm
    simp only [h3, ↓reduceIte] at h1; dsimp only [tot]; omega
  have hp_lt_n : p32.toNat < n := by
    have h1 := rdxStart_mono tot (by omega : bvi.toNat + 1 ≤ 256)
    rw [rdxStart_succ, rdxStart_sum_all shift s_list hn_sl] at h1
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk
    have hpp1 : (p32 + 1#32).toNat = p32.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [rdxSeen_succ shift s_list hi_sl k]
    by_cases hkb : k = bvi.toNat
    · subst hkb
      dsimp only [cnt6']
      rw [List.getElem?_set_self hbvi_c6, Option.getD_some, hpp1, hp_eq]
      simp [show rdxBkt shift (s_list[i]'hi_sl) = bvi.toNat from hbvi_eq.symm]; omega
    · dsimp only [cnt6']
      rw [List.getElem?_set_ne (Ne.symm hkb), hcnt6 k hk]
      have hne : ¬ (rdxBkt shift (s_list[i]'hi_sl) = k) := by
        intro heq; exact hkb (by simpa [hbvi_eq, xi] using heq.symm)
      dsimp only [tot]; simp [hne]
  · intro y
    have hstep := rdx_flatMap_count_step shift s_list d_list6 hi_lt hn_sl hn_dl y
    dsimp only at hstep
    have hd_eq : d_list6' = d_list6.set
        (rdxStart tot (rdxBkt shift (s_list[i]'hi_sl)) +
          rdxSeen shift s_list i (rdxBkt shift (s_list[i]'hi_sl)))
        (s_list[i]'hi_sl) := by
      change d_list6.set p32.toNat xi = _
      rw [hp_eq, hbvi_eq]
    rw [← hd_eq] at hstep
    rw [hstep, hflat6 y, list_take_succ s_list hi_sl, List.count_append, List.count_singleton]

end LeanQbe.T.Examples.Kissat.Proofs.Bump
