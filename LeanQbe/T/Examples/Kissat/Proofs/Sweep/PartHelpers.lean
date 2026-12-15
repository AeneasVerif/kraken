/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Shared `u64`↔`u32` Partition-Stack & Acyclic Schedule Helpers (`Proofs.Sweep.PartHelpers`)

Pure `FullMem`-free helpers shared by:
- `kissat_sweep_schedule_{inner,outer}`, `kissat_sweep_next_scheduled`,
  `kissat_sweep_collect_candidates`, `kissat_sweep_variables` (`SweepSchedList`).
- `kissat_sweep_refine_partition_stack`, `kissat_sweep_backbone_units`,
  `kissat_sweep_equivalence_classes` (`u64`↔`u32` `sim_sig` recast & `SweepPartStackOk`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Sweep

/-! ## 0. Pure `Nat` / `BitVec` Micro-Lemmas -/

private theorem n_lt32 {a cv : Nat} (ha : a < cv) (hcv : cv < 2 ^ 31) : a < 2 ^ 32 :=
  Nat.lt_trans ha (Nat.lt_trans hcv (by decide))
private theorem n_bv_toNat_ofNat {a cv : Nat} (ha : a < cv) (hcv : cv < 2 ^ 31) :
    (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_lt32 ha hcv)]
private theorem n_ne_add_lo {a cv b : Nat} (ha : a < cv) : a ≠ cv + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right cv b))
private theorem n_ne_add_hi {a cv b : Nat} (ha : a < cv) : cv + b ≠ a := (n_ne_add_lo ha).symm
private theorem n_add_ne {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem n_lt_2mul_lo {a cv len : Nat} (ha : a < cv) (h : 2 * cv ≤ len) : a < len :=
  Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_mul_of_pos_left cv Nat.zero_lt_two) h)
private theorem n_lt_2mul_hi {a cv len : Nat} (ha : a < cv) (h : 2 * cv ≤ len) : cv + a < len :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cv) (Nat.two_mul cv ▸ Nat.le_refl _)) h
private theorem n_pred_lt {k n : Nat} (hk : k < n) : k - 1 < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk
private theorem n_pred_lt_self {k : Nat} (h : 0 < k) : k - 1 < k := Nat.sub_lt h Nat.zero_lt_one
private theorem n_sub_one_lt_of_lt {i n : Nat} (h0 : 0 < i) (hi : i < n) : i - 1 < n :=
  Nat.lt_trans (n_pred_lt_self h0) hi
private theorem n_eq_of_le_of_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.not_lt.mp hnot)
private theorem n_eq_sub1_of_lt_not_succ {i n : Nat} (hi : i < n) (hnot : ¬ i + 1 < n) :
    i = n - 1 := by
  have h1 : i + 1 = n := n_eq_of_le_of_not_lt hi hnot
  rw [← h1, Nat.add_sub_cancel]
private theorem n_lt_of_succ_le_not_eq {a b : Nat} (hle : a + 1 ≤ b) (hne : a + 1 ≠ b) :
    a + 1 < b := Nat.lt_of_le_of_ne hle hne
private theorem n_pred_succ_eq {i : Nat} (h : 0 < i) : i - 1 + 1 = i := Nat.sub_add_cancel h
private theorem n_len_ite_set {α : Type _} (p : Prop) [Decidable p] (xs : List α) (i : Nat)
    (v : α) : (if p then xs else xs.set i v).length = xs.length := by by_cases hp : p <;> simp [hp]
private theorem n_len_ite_set_t {α : Type _} (p : Prop) [Decidable p] (xs : List α) (i : Nat)
    (v : α) : (if p then xs.set i v else xs).length = xs.length := by by_cases hp : p <;> simp [hp]
private theorem n_div_add_mul_left {a b m : Nat} (ha : a < m) : (a + m * b) / m = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le a) ha),
    Nat.div_eq_of_lt ha, Nat.zero_add]
private theorem n_add_mul_lt_mul {a b m : Nat} (ha : a < m) (hb : b < m) :
    a + m * b < m * m := by
  have h1 : a + m * b < m + m * b := Nat.add_lt_add_right ha (m * b)
  rw [show m + m * b = m * (b + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left m hb)
private theorem n_div2_add2 (i : Nat) : (i + 2) / 2 = i / 2 + 1 :=
  Nat.add_div_right i Nat.zero_lt_two
private theorem n_mod2_add2 (i : Nat) : (i + 2) % 2 = i % 2 := Nat.add_mod_right i 2
private theorem n_even_of_add2 {n : Nat} (h : (n + 2) % 2 = 0) : n % 2 = 0 := by
  rwa [n_mod2_add2] at h

private theorem bv32_bytes_nest (x : BitVec 32) :
    (x.setWidth 8).toNat + 256 * (((x >>> 8).setWidth 8).toNat +
      256 * (((x >>> 16).setWidth 8).toNat + 256 * ((x >>> 24).setWidth 8).toNat)) = x.toNat := by
  have h0 : (x.setWidth 8).toNat = x.toNat % 256 := BitVec.toNat_setWidth 8 x
  have h1 : ((x >>> 8).setWidth 8).toNat = (x.toNat / 256) % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : ((x >>> 16).setWidth 8).toNat = (x.toNat / 65536) % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : ((x >>> 24).setWidth 8).toNat = x.toNat / 16777216 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show x.toNat < 16777216 * 256 from x.isLt))
  rw [h0, h1, h2, h3]
  have d2 : x.toNat / 65536 % 256 + 256 * (x.toNat / 16777216) = x.toNat / 65536 := by
    have hd : x.toNat / 16777216 = x.toNat / 65536 / 256 :=
      (Nat.div_div_eq_div_mul x.toNat 65536 256).symm
    rw [hd, Nat.add_comm]; exact Nat.div_add_mod (x.toNat / 65536) 256
  have d1 : x.toNat / 256 % 256 + 256 * (x.toNat / 65536) = x.toNat / 256 := by
    have hd : x.toNat / 65536 = x.toNat / 256 / 256 :=
      (Nat.div_div_eq_div_mul x.toNat 256 256).symm
    rw [hd, Nat.add_comm]; exact Nat.div_add_mod (x.toNat / 256) 256
  rw [d2, d1, Nat.add_comm]; exact Nat.div_add_mod x.toNat 256

private theorem int_ofBytes_cons_bv8 (b : BitVec 8) (ys : List UInt8) :
    Int.ofBytes (UInt8.ofNat b.toNat :: ys) = (b.toNat : Int) + 256 * Int.ofBytes ys := by
  have hu : (UInt8.ofNat b.toNat).toNat = b.toNat := Nat.mod_eq_of_lt b.isLt
  rw [Int.ofBytes_cons, hu, Int.add_comm, Int.mul_comm]

private theorem int_ofBytes_4_nest (b0 b1 b2 b3 : BitVec 8) (ys : List UInt8) :
    Int.ofBytes (UInt8.ofNat b0.toNat :: UInt8.ofNat b1.toNat ::
      UInt8.ofNat b2.toNat :: UInt8.ofNat b3.toNat :: ys) =
      ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) +
        ((2 ^ 32 : Nat) : Int) * Int.ofBytes ys := by
  rw [int_ofBytes_cons_bv8, int_ofBytes_cons_bv8, int_ofBytes_cons_bv8, int_ofBytes_cons_bv8]
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, ← Int.mul_assoc, Int.add_assoc]
  rfl

/-! ## 1. `u64`↔`u32` Packing & `array (t := i64) ↔ array (t := i32)` Bridge -/

@[expose] public noncomputable def swpPackU32x2 (lo hi : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)

@[expose] public noncomputable def swpUnpackU64List : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.setWidth 32 :: (w >>> 32).setWidth 32 :: swpUnpackU64List ws

@[expose] public noncomputable def swpPackU32List : List (BitVec 32) → List (BitVec 64)
  | a :: b :: rest => swpPackU32x2 a b :: swpPackU32List rest
  | _ => []

private theorem swpPackU32x2_toNat (lo hi : BitVec 32) :
    (swpPackU32x2 lo hi).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  unfold swpPackU32x2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_add_mul_lt_mul lo.isLt hi.isLt)]

private theorem swpPackU32x2_lo (lo hi : BitVec 32) :
    (swpPackU32x2 lo hi).setWidth 32 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, swpPackU32x2_toNat, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lo.isLt]

private theorem swpPackU32x2_hi (lo hi : BitVec 32) :
    ((swpPackU32x2 lo hi) >>> 32).setWidth 32 = hi := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, swpPackU32x2_toNat,
    Nat.shiftRight_eq_div_pow, n_div_add_mul_left lo.isLt, Nat.mod_eq_of_lt hi.isLt]

private theorem swpPackU32x2_unpack (w : BitVec 64) :
    swpPackU32x2 (w.setWidth 32) ((w >>> 32).setWidth 32) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [swpPackU32x2_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show w.toNat < 2 ^ 32 * 2 ^ 32 from w.isLt)),
    Nat.add_comm]
  exact Nat.div_add_mod w.toNat (2 ^ 32)

public theorem swpUnpackU64List_length : ∀ (xs : List (BitVec 64)),
    (swpUnpackU64List xs).length = 2 * xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [swpUnpackU64List, List.length_cons, swpUnpackU64List_length xs, Nat.mul_add]

public theorem swpPackU32List_length : ∀ (xs : List (BitVec 32)),
    (swpPackU32List xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [swpPackU32List]
  | _ :: _ :: rest => by
    simp only [swpPackU32List, List.length_cons, swpPackU32List_length rest]
    exact (n_div2_add2 rest.length).symm

public theorem swpPackU32List_unpack : ∀ (xs : List (BitVec 64)),
    swpPackU32List (swpUnpackU64List xs) = xs
  | [] => rfl
  | w :: ws => by
    simp only [swpUnpackU64List, swpPackU32List, swpPackU32x2_unpack, swpPackU32List_unpack ws]

private theorem swpUnpackU64List_pack : ∀ (xs : List (BitVec 32)),
    xs.length % 2 = 0 → swpUnpackU64List (swpPackU32List xs) = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [swpPackU32List, swpUnpackU64List, swpPackU32x2_lo, swpPackU32x2_hi]
    rw [swpUnpackU64List_pack rest (n_even_of_add2 h)]

public theorem swpUnpackU64List_getElem? : ∀ (xs : List (BitVec 64)) (i : Nat),
    (swpUnpackU64List xs)[i]?.getD 0#32 = sweepSimU32At xs i
  | [], i => by
    unfold swpUnpackU64List sweepSimU32At
    simp only [List.getElem?_nil, Option.getD_none]
    exact (ite_self (0#32 : BitVec 32)).symm
  | w :: ws, 0 => by unfold swpUnpackU64List sweepSimU32At; simp
  | w :: ws, 1 => by unfold swpUnpackU64List sweepSimU32At; simp
  | w :: ws, i + 2 => by
    simp only [swpUnpackU64List, List.getElem?_cons_succ]
    rw [swpUnpackU64List_getElem? ws i]; unfold sweepSimU32At
    rw [n_div2_add2, n_mod2_add2, List.getElem?_cons_succ]

private theorem swpPackU32List_simU32At {xs : List (BitVec 32)} (hev : xs.length % 2 = 0)
    (i : Nat) : sweepSimU32At (swpPackU32List xs) i = xs[i]?.getD 0#32 := by
  rw [← swpUnpackU64List_getElem?, swpUnpackU64List_pack xs hev]

private theorem swp_int_toBytes_mod_eq {b : Nat} {x y : Int}
    (h : x % (2 : Int) ^ (8 * b) = y % (2 : Int) ^ (8 * b)) :
    Int.toBytes b x = Int.toBytes b y := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := y)]; congr 1

private theorem swp_int_toBytes_bv_toInt_eq {n b : Nat} (hn : n = 8 * b) (v : BitVec n) :
    Int.toBytes b v.toInt = Int.toBytes b (v.toNat : Int) := by
  apply swp_int_toBytes_mod_eq
  rw [BitVec.toInt_eq_msb_cond]
  cases v.msb
  · rfl
  · simp only [↓reduceIte, hn]
    rw [show ((2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) by push_cast; rfl,
      Int.sub_emod_right]

private theorem swp_ofBytes_4 (x : BitVec 32) :
    let bs : List UInt8 :=
      [UInt8.ofNat (x.setWidth 8).toNat, UInt8.ofNat ((x >>> 8).setWidth 8).toNat,
       UInt8.ofNat ((x >>> 16).setWidth 8).toNat, UInt8.ofNat ((x >>> 24).setWidth 8).toNat]
    Int.ofBytes bs = (x.toNat : Int) ∧ Int.toBytes 4 (x.toNat : Int) = bs := by
  intro bs
  have hof : Int.ofBytes bs = (x.toNat : Int) := by
    dsimp only [bs]
    rw [int_ofBytes_4_nest, bv32_bytes_nest, show Int.ofBytes [] = 0 from rfl, Int.mul_zero,
      Int.add_zero]
  exact ⟨hof, hof ▸ Int.toBytes_ofBytes_all bs⟩

private theorem swp_toBytes_bv32 (x : BitVec 32) :
    Int.toBytes (i32 : Ty).bytes ((toBits i32 x).setWidth (8 * (i32 : Ty).bytes)).toInt =
      Int.toBytes 4 (x.toNat : Int) := by
  change Int.toBytes 4 (BitVec.setWidth 32 x).toInt = Int.toBytes 4 (x.toNat : Int)
  rw [BitVec.setWidth_eq]; exact swp_int_toBytes_bv_toInt_eq (n := 32) (b := 4) rfl x

private theorem swp_bytesOf_packU32x2 (lo hi : BitVec 32) :
    Int.toBytes 8 ((toBits i64 (swpPackU32x2 lo hi)).setWidth 64).toInt =
      bytesOf (t := i32) [lo, hi] := by
  change Int.toBytes 8 (BitVec.setWidth 64 (swpPackU32x2 lo hi)).toInt =
    bytesOf (t := i32) [lo, hi]
  rw [BitVec.setWidth_eq, swp_int_toBytes_bv_toInt_eq (n := 64) (b := 8) rfl, swpPackU32x2_toNat]
  obtain ⟨hlo_of, hlo_tb⟩ := swp_ofBytes_4 lo
  obtain ⟨hhi_of, hhi_tb⟩ := swp_ofBytes_4 hi
  let bs (x : BitVec 32) : List UInt8 :=
    [UInt8.ofNat (x.setWidth 8).toNat, UInt8.ofNat ((x >>> 8).setWidth 8).toNat,
     UInt8.ofNat ((x >>> 16).setWidth 8).toNat, UInt8.ofNat ((x >>> 24).setWidth 8).toNat]
  have hcat_of : Int.ofBytes (bs lo ++ bs hi) = ((lo.toNat + 2 ^ 32 * hi.toNat : Nat) : Int) := by
    dsimp only [bs]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      int_ofBytes_4_nest, bv32_bytes_nest, hhi_of, Int.natCast_add, Int.natCast_mul]
  have hrhs : bytesOf (t := i32) [lo, hi] = bs lo ++ bs hi := by
    unfold bytesOf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, swp_toBytes_bv32,
      hlo_tb, hhi_tb]
    rfl
  rw [hrhs, ← hcat_of]
  exact Int.toBytes_ofBytes_all (bs lo ++ bs hi)

private theorem swp_bytesOf_packU32List : ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 →
    bytesOf (t := i64) (swpPackU32List xs) = bytesOf (t := i32) xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest := swp_bytesOf_packU32List rest (n_even_of_add2 h)
    have hw := swp_bytesOf_packU32x2 a b
    change Int.toBytes 8 ((toBits i64 (swpPackU32x2 a b)).setWidth 64).toInt ++
        bytesOf (t := i64) (swpPackU32List rest) =
      bytesOf (t := i32) [a, b] ++ bytesOf (t := i32) rest
    rw [hw, hrest]

public theorem swp_array_i64_pack_eq_i32 (a : BitVec 64) (xs : List (BitVec 32))
    (h2 : xs.length % 2 = 0) (hb : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i64) a (swpPackU32List xs) = array (t := i32) a xs := by
  have hlen64 : (i64 : Ty).bytes * (swpPackU32List xs).length ≤ 2 ^ 64 := by
    rw [swpPackU32List_length, show (i64 : Ty).bytes = 8 from rfl,
      show 8 * (xs.length / 2) = 4 * (2 * (xs.length / 2)) by rw [← Nat.mul_assoc]]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_div_le xs.length 2)) hb
  have hbytes := swp_bytesOf_packU32List xs h2
  funext m; apply propext; constructor
  · intro hm; rw [array_eq_bytesOf (t := i64) a _ hlen64 hm, hbytes]
    exact array_bytes (t := i32) a xs hb
  · intro hm; rw [array_eq_bytesOf (t := i32) a xs hb hm, ← hbytes]
    exact array_bytes (t := i64) a (swpPackU32List xs) hlen64

public theorem swp_array_i64_eq_i32_unpack (a : BitVec 64) (sig : List (BitVec 64))
    (hb : 8 * sig.length ≤ 2 ^ 64) :
    array (t := i64) a sig = array (t := i32) a (swpUnpackU64List sig) := by
  have h2 : (swpUnpackU64List sig).length % 2 = 0 := by
    rw [swpUnpackU64List_length]; exact Nat.mul_mod_right 2 sig.length
  have h4 : 4 * (swpUnpackU64List sig).length ≤ 2 ^ 64 := by
    rw [swpUnpackU64List_length, ← Nat.mul_assoc]; exact hb
  have h := swp_array_i64_pack_eq_i32 a (swpUnpackU64List sig) h2 h4
  rwa [swpPackU32List_unpack] at h

/-! ## 2. `SweepPartStackOk` U32 View & Pigeonhole Bound -/

/-- `u32`-array view of `SweepPartStackOk` (matches `part = (u32 *)h->sim_sig`). -/
@[expose] public def SweepPartU32Ok (ks_nv max_vars part_n : Nat) (part : List (BitVec 32)) :
    Prop :=
  part_n ≤ 2 * max_vars ∧
  (∀ i < part_n,
    let w := part[i]?.getD 0#32
    w = 0xFFFFFFFF#32 ∨ w.toNat < 2 * ks_nv) ∧
  (0 < part_n → part[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (2 < part_n → ∀ i < part_n, part[i]?.getD 0#32 = 0xFFFFFFFF#32 →
    2 ≤ i ∧ part[i - 1]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
    part[i - 2]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
  (∀ i < part_n, ∀ j < part_n, i ≠ j →
    part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
    (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2)

public theorem sweepPartStackOk_to_u32 {ks_nv max_vars part_n : Nat} {sig : List (BitVec 64)}
    (h : SweepPartStackOk ks_nv max_vars part_n sig) :
    SweepPartU32Ok ks_nv max_vars part_n (swpUnpackU64List sig) := by
  simpa only [SweepPartU32Ok, SweepPartStackOk, swpUnpackU64List_getElem?] using h

public theorem sweepPartStackOk_of_u32 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hev : part.length % 2 = 0) (h : SweepPartU32Ok ks_nv max_vars part_n part) :
    SweepPartStackOk ks_nv max_vars part_n (swpPackU32List part) := by
  simpa only [SweepPartStackOk, SweepPartU32Ok, swpPackU32List_simU32At hev] using h

/-- Count non-sentinel (`≠ 0xFFFFFFFF#32`) entries in `part[0 ..< n)`. -/
@[expose] public noncomputable def swpPartNonSent (part : List (BitVec 32)) (n : Nat) : Nat :=
  (List.range n).countP (fun i => part[i]?.getD 0#32 != 0xFFFFFFFF#32)

public theorem swpPartNonSent_zero (part : List (BitVec 32)) : swpPartNonSent part 0 = 0 := rfl

public theorem swpPartNonSent_succ (part : List (BitVec 32)) (n : Nat) :
    swpPartNonSent part (n + 1) =
      swpPartNonSent part n + if part[n]?.getD 0#32 ≠ 0xFFFFFFFF#32 then 1 else 0 := by
  unfold swpPartNonSent
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  by_cases h : part[n]?.getD 0#32 = 0xFFFFFFFF#32
  · simp [h]
  · simp [h]

private theorem swp_nodup_nat_length_le :
    ∀ {n : Nat} {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    have hfilt_nd : (xs.filter (· != n)).Nodup := hnd.sublist List.filter_sublist
    have hfilt_lt : ∀ x ∈ xs.filter (· != n), x < n := fun x hx => by
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x hm)) (bne_iff_ne.mp hne)
    have hstep : xs.length ≤ (xs.filter (· != n)).length + 1 := by
      clear hfilt_nd hfilt_lt hlt
      induction xs with
      | nil => exact Nat.zero_le 1
      | cons y ys ih =>
        rw [List.nodup_cons] at hnd
        by_cases hyn : y = n
        · subst y
          have hall : ys.filter (· != n) = ys :=
            List.filter_eq_self.mpr fun z hz => bne_iff_ne.mpr fun h => hnd.1 (h ▸ hz)
          simp [hall]
        · simp [bne_iff_ne.mpr hyn, Nat.add_le_add_right (ih hnd.2) 1]
    exact Nat.le_trans hstep (Nat.add_le_add_right (swp_nodup_nat_length_le hfilt_nd hfilt_lt) 1)

private theorem swp_list_split_last {α : Type _} :
    ∀ (xs : List α), xs = [] ∨ ∃ init last, xs = init ++ [last]
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl⟩
  | x :: y :: rest =>
    match swp_list_split_last (y :: rest) with
    | Or.inl h => nomatch h
    | Or.inr ⟨init, last, heq⟩ => Or.inr ⟨x :: init, last, by simp [heq]⟩

public theorem swpPartNonSent_le_ks_nv {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) :
    swpPartNonSent part part_n ≤ ks_nv := by
  let idxs := (List.range part_n).filter (fun i => part[i]?.getD 0#32 != 0xFFFFFFFF#32)
  let vars := idxs.map (fun i => (part[i]?.getD 0#32).toNat / 2)
  have hlen : swpPartNonSent part part_n = vars.length := by
    unfold swpPartNonSent; simp [vars, idxs, List.countP_eq_length_filter]
  rw [hlen]
  have hnd_idxs : idxs.Nodup := (List.nodup_range).filter _
  have hnd_vars : vars.Nodup := List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
    simp only [vars, List.length_map] at ha hb; simp only [vars, List.getElem_map]
    obtain ⟨ha_r, ha_ne⟩ := List.mem_filter.mp (List.getElem_mem ha)
    obtain ⟨hb_r, hb_ne⟩ := List.mem_filter.mp (List.getElem_mem hb)
    rw [List.mem_range] at ha_r hb_r
    exact hp.2.2.2.2 _ ha_r _ hb_r
      (Lib.KissatBvKit.list_nodup_getElem_ne hnd_idxs ha hb (Nat.ne_of_lt hab))
      (bne_iff_ne.mp ha_ne) (bne_iff_ne.mp hb_ne)
  refine swp_nodup_nat_length_le hnd_vars fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hi_r, hi_ne⟩ := List.mem_filter.mp hi
  rw [List.mem_range] at hi_r
  rcases hp.2.1 i hi_r with hff | hlt
  · exact absurd hff (bne_iff_ne.mp hi_ne)
  · exact Nat.div_lt_of_lt_mul (Nat.mul_comm 2 ks_nv ▸ hlt)

public theorem swpPartNonSent_mono {part : List (BitVec 32)} {a b : Nat} (hab : a ≤ b) :
    swpPartNonSent part a ≤ swpPartNonSent part b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [swpPartNonSent_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-! ## 3. Acyclic Doubly-Linked Schedule (`SweepSchedList`) Helpers -/

public theorem sweepSchedList_empty {cv : Nat} {gu trc : List (BitVec 32)}
    (hf : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hl : gu[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hprev : ∀ v < cv, trc[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hnext : ∀ v < cv, trc[cv + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    SweepSchedList cv gu trc [] :=
  ⟨List.nodup_nil, (fun _ hx => nomatch hx), hf, hl,
   (fun v hv _ => ⟨hprev v hv, hnext v hv⟩), (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩

public theorem sweepSchedList_len_le {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes) : nodes.length ≤ cv :=
  swp_nodup_nat_length_le hs.1 hs.2.1

public theorem sweepSchedList_gu_eq {cv : Nat} {gu gu' trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes)
    (hf : gu'[swpGuFirst]? = gu[swpGuFirst]?) (hl : gu'[swpGuLast]? = gu[swpGuLast]?) :
    SweepSchedList cv gu' trc nodes :=
  ⟨hs.1, hs.2.1, by rw [hf]; exact hs.2.2.1, by rw [hl]; exact hs.2.2.2.1,
   hs.2.2.2.2.1, hs.2.2.2.2.2⟩

private theorem swp_bv32_ne_ff_of_lt {x cv : Nat} (hx : x < cv) (hcv : cv < 2 ^ 31) :
    BitVec.ofNat 32 x ≠ 0xFFFFFFFF#32 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [n_bv_toNat_ofNat hx hcv] at h
  have hlt : x < (0xFFFFFFFF#32 : BitVec 32).toNat :=
    Nat.lt_trans hx (Nat.lt_trans hcv (by decide))
  exact Nat.ne_of_lt hlt h

private theorem swp_bv32_ofNat_inj {x y cv : Nat} (hx : x < cv) (hy : y < cv) (hcv : cv < 2 ^ 31)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have h' := congrArg BitVec.toNat h
  rwa [n_bv_toNat_ofNat hx hcv, n_bv_toNat_ofNat hy hcv] at h'

public theorem sweepSchedList_not_mem_iff {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) {v : Nat} (hv : v < cv) :
    v ∉ nodes ↔
      trc[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      trc[cv + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      gu[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v := by
  constructor
  · intro hnm
    refine ⟨(hs.2.2.2.2.1 v hv hnm).1, (hs.2.2.2.2.1 v hv hnm).2, ?_⟩
    rw [hs.2.2.1]
    cases hn : nodes with
    | nil => exact Ne.symm (swp_bv32_ne_ff_of_lt hv hcv)
    | cons a as =>
      simp only [List.head?_cons]
      intro heq
      have hav : a = v := swp_bv32_ofNat_inj (hs.2.1 a (by simp [hn])) hv hcv heq
      exact hnm (by simp [hn, hav])
  · rintro ⟨hp, hn, hf⟩ hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hslot := hs.2.2.2.2.2 i hi
    by_cases hi0 : 0 < i
    · have hp' := hslot.1; simp only [hi0, ↓reduceDIte] at hp'
      rw [hp] at hp'
      exact swp_bv32_ne_ff_of_lt (hs.2.1 _ (List.getElem_mem _)) hcv hp'.symm
    · have hi_eq : i = 0 := Nat.eq_zero_of_not_pos hi0
      subst hi_eq
      cases hns : nodes with
      | nil => simp [hns] at hi
      | cons a as =>
        have hhd : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 a := by
          rw [hs.2.2.1, hns]; rfl
        have hfa : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 a := by
          simpa [hns] using hf
        exact hfa hhd

public theorem sweepSchedList_first_lt {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (_hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) :
    (gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ v rest, nodes = v :: rest ∧ v < cv ∧
      gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 v) := by
  have hf := hs.2.2.1
  cases hn : nodes with
  | nil => left; exact ⟨by rw [hf, hn]; rfl, rfl⟩
  | cons v rest =>
    right
    exact ⟨v, rest, rfl, hs.2.1 v (by simp [hn]), by rw [hf, hn]; rfl⟩

private theorem swp_getLast?_append_ne {α : Type} (xs ys : List α) (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => cases ys with | nil => exact absurd rfl hy | cons b bs => rfl
    | cons b bs =>
      change (b :: bs ++ ys).getLast? = ys.getLast?
      exact ih

private theorem swp_getLast?_eq_some_getElem {α : Type} :
    ∀ (xs : List α) (h : 0 < xs.length),
      xs.getLast? = some (xs[xs.length - 1]'(n_pred_lt_self h))
  | [], h => absurd h (Nat.lt_irrefl 0)
  | [_], _ => rfl
  | _ :: b :: bs, _ => swp_getLast?_eq_some_getElem (b :: bs) (Nat.zero_lt_succ _)

public theorem sweepSchedList_last_lt {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (_hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) :
    (gu[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ init v, nodes = init ++ [v] ∧ v < cv ∧
      gu[swpGuLast]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 v) := by
  have hl := hs.2.2.2.1
  rcases swp_list_split_last nodes with hnil | ⟨init, v, happ⟩
  · left; exact ⟨by rw [hl, hnil]; rfl, hnil⟩
  · right
    refine ⟨init, v, happ, hs.2.1 v (by simp [happ]), ?_⟩
    rw [hl, happ, swp_getLast?_append_ne _ _ (List.cons_ne_nil v [])]; rfl

public theorem sweepSchedList_prepend {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    {v : BitVec 32} (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv) (hnm : v.toNat ∉ nodes) :
    let first := gu[swpGuFirst]?.getD 0xFFFFFFFF#32
    let gu1 := if first = 0xFFFFFFFF#32 then gu.set swpGuLast v else gu
    let trc1 := if first = 0xFFFFFFFF#32 then trc else trc.set first.toNat v
    let trc2 := (trc1.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) first
    let gu2 := gu1.set swpGuFirst v
    SweepSchedList cv gu2 trc2 (v.toNat :: nodes) := by
  intro first gu1 trc1 trc2 gu2
  have hv_of : BitVec.ofNat 32 v.toNat = v := by simp
  have htrc1_len : trc1.length = trc.length := n_len_ite_set _ _ _ _
  have hgu1_len : gu1.length = 64 := (n_len_ite_set_t _ _ _ _).trans hgu_len
  have hgu_first : swpGuFirst < gu1.length := by rw [hgu1_len]; decide
  have hgu_last : swpGuLast < gu.length := by rw [hgu_len]; decide
  have hf_case := sweepSchedList_first_lt hcv hs
  change (first = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ a rest, nodes = a :: rest ∧ a < cv ∧ first = BitVec.ofNat 32 a) at hf_case
  have htrc1_next : ∀ u : Nat,
      trc1[cv + u]?.getD 0xFFFFFFFF#32 = trc[cv + u]?.getD 0xFFFFFFFF#32 := fun u => by
    dsimp only [trc1]
    rcases hf_case with ⟨hff, _⟩ | ⟨a, _, _, ha, hfa⟩
    · simp [hff]
    · have hne_ff : first ≠ 0xFFFFFFFF#32 := hfa ▸ swp_bv32_ne_ff_of_lt ha hcv
      have hf_nat : first.toNat = a := hfa ▸ n_bv_toNat_ofNat ha hcv
      simp only [hne_ff, ↓reduceIte, hf_nat, List.getElem?_set_ne (n_ne_add_lo ha)]
  refine ⟨List.nodup_cons.mpr ⟨hnm, hs.1⟩, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hv; exact hs.2.1 x hx
  · dsimp only [gu2]; rw [List.getElem?_set_self hgu_first, Option.getD_some]; simp [hv_of]
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by decide : swpGuFirst ≠ swpGuLast)]
    rcases hf_case with ⟨hff, hnil⟩ | ⟨a, rest, hcons, ha, hfa⟩
    · have hg1 : gu1 = gu.set swpGuLast v := by dsimp only [gu1]; simp only [hff, ↓reduceIte]
      rw [hg1, List.getElem?_set_self hgu_last, Option.getD_some, hnil]; simp [hv_of]
    · have hne_ff : first ≠ 0xFFFFFFFF#32 := hfa ▸ swp_bv32_ne_ff_of_lt ha hcv
      have hg1 : gu1 = gu := by dsimp only [gu1]; simp only [hne_ff, ↓reduceIte]
      rw [hg1, hs.2.2.2.1, hcons]; simp
  · intro u hu hnu
    simp only [List.mem_cons, not_or] at hnu
    have hprev_u : trc1[u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      dsimp only [trc1]
      rcases hf_case with ⟨hff, _⟩ | ⟨a, rest, hcons, ha, hfa⟩
      · simp [hff]; exact (hs.2.2.2.2.1 u hu hnu.2).1
      · have hne_ff : first ≠ 0xFFFFFFFF#32 := hfa ▸ swp_bv32_ne_ff_of_lt ha hcv
        have hf_nat : first.toNat = a := hfa ▸ n_bv_toNat_ofNat ha hcv
        have hua : u ≠ a := fun h => hnu.2 (by simp [hcons, h])
        simp only [hne_ff, ↓reduceIte, hf_nat, List.getElem?_set_ne (Ne.symm hua)]
        exact (hs.2.2.2.2.1 u hu hnu.2).1
    dsimp only [trc2]
    exact ⟨by rw [List.getElem?_set_ne (n_ne_add_hi hu), List.getElem?_set_ne (Ne.symm hnu.1)]
              exact hprev_u,
           by rw [List.getElem?_set_ne (n_add_ne (Ne.symm hnu.1)),
                  List.getElem?_set_ne (n_ne_add_lo hv), htrc1_next]
              exact (hs.2.2.2.2.1 u hu hnu.2).2⟩
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_cons]
      dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (n_ne_add_hi hv),
            List.getElem?_set_self (n_lt_2mul_lo hv (htrc1_len.symm ▸ htrc_len)), Option.getD_some]
        simp
      · rw [List.getElem?_set_self
              (by rw [List.length_set]; exact n_lt_2mul_hi hv (htrc1_len.symm ▸ htrc_len)),
            Option.getD_some]
        rcases hf_case with ⟨hff, hnil⟩ | ⟨a, rest, hcons, _, hfa⟩
        · simp [hnil, hff]
        · simp [hcons, hfa]
    | succ j =>
      have hj : j < nodes.length := Nat.lt_of_succ_lt_succ hi
      have hnj_ne : nodes[j]'hj ≠ v.toNat := fun heq => hnm (heq ▸ List.getElem_mem hj)
      have hnj_lt : nodes[j]'hj < cv := hs.2.1 _ (List.getElem_mem hj)
      have hslot := hs.2.2.2.2.2 j hj
      dsimp only [trc2]
      constructor
      · simp only [List.getElem_cons_succ]
        rw [List.getElem?_set_ne (n_ne_add_hi hnj_lt), List.getElem?_set_ne (Ne.symm hnj_ne)]
        rcases hf_case with ⟨_, hnil⟩ | ⟨a, rest, hcons, ha, hfa⟩
        · simp [hnil] at hj
        · have hne_ff : first ≠ 0xFFFFFFFF#32 := hfa ▸ swp_bv32_ne_ff_of_lt ha hcv
          have hf_nat : first.toNat = a := hfa ▸ n_bv_toNat_ofNat ha hcv
          cases j with
          | zero =>
            have h0_eq : nodes[0]'hj = a := by simp [hcons]
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hf_nat, h0_eq]
            rw [List.getElem?_set_self (n_lt_2mul_lo ha htrc_len), Option.getD_some]
            simp [hv_of]
          | succ k =>
            have h0lt : 0 < nodes.length := Nat.lt_trans (Nat.zero_lt_succ k) hj
            have h0_eq : nodes[0]'h0lt = a := by simp [hcons]
            have hne_a : nodes[k + 1]'hj ≠ a := by
              rw [← h0_eq]
              exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hj h0lt (Nat.succ_ne_zero k)
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hf_nat, List.getElem?_set_ne (Ne.symm hne_a)]
            have h1 := hslot.1
            simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h1
            simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ]
            exact h1
      · simp only [List.getElem_cons_succ]
        rw [List.getElem?_set_ne (n_add_ne (Ne.symm hnj_ne)),
            List.getElem?_set_ne (n_ne_add_lo hv), htrc1_next]
        simp only [List.length_cons]
        have h2 := hslot.2
        by_cases hlt : j + 1 < nodes.length
        · simp only [hlt, ↓reduceDIte] at h2
          simp only [Nat.add_lt_add_right hlt 1, ↓reduceDIte]; exact h2
        · simp only [hlt, ↓reduceDIte] at h2
          have hnot : ¬ (j + 1 + 1 < nodes.length + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
          simp only [hnot, ↓reduceDIte]; exact h2

public theorem sweepSchedList_popLast {cv : Nat} {gu trc : List (BitVec 32)}
    {init : List Nat} {res : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hres_lt : res.toNat < cv)
    (hs : SweepSchedList cv gu trc (init ++ [res.toNat])) :
    let prev := trc[res.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set res.toNat 0xFFFFFFFF#32
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst 0xFFFFFFFF#32 else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) 0xFFFFFFFF#32
    let gu2 := gu1.set swpGuLast prev
    SweepSchedList cv gu2 trc2 init := by
  intro prev trc1 gu1 trc2 gu2
  have hnd_all := hs.1
  have hnd_init : init.Nodup := (List.nodup_append.mp hnd_all).1
  have hres_nm : res.toNat ∉ init := fun hm =>
    (List.nodup_append.mp hnd_all).2.2 res.toNat hm res.toNat List.mem_cons_self rfl
  have hinit_lt : ∀ x ∈ init, x < cv := fun x hx => hs.2.1 x (List.mem_append_left _ hx)
  have hlast_idx : init.length < (init ++ [res.toNat]).length := by
    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
  have hlast_slot := hs.2.2.2.2.2 init.length hlast_idx
  have hlast_el : (init ++ [res.toNat])[init.length]'hlast_idx = res.toNat := by simp
  rw [hlast_el] at hlast_slot
  have hprev_eq : prev =
      if h0 : 0 < init.length then
        BitVec.ofNat 32 (init[init.length - 1]'(n_pred_lt_self h0))
      else 0xFFFFFFFF#32 := by
    have h1 := hlast_slot.1
    by_cases h0 : 0 < init.length
    · simp only [h0, ↓reduceDIte] at h1 ⊢
      simpa [prev, List.getElem_append_left (n_pred_lt_self h0)] using h1
    · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
  have hprev_pos : ∀ h0 : 0 < init.length,
      prev ≠ 0xFFFFFFFF#32 ∧ prev.toNat = init[init.length - 1]'(n_pred_lt_self h0) ∧
      prev.toNat < cv := fun h0 => by
    have hlt := hinit_lt _ (List.getElem_mem (n_pred_lt_self h0))
    have hne : prev ≠ 0xFFFFFFFF#32 := by
      rw [hprev_eq]; simp only [h0, ↓reduceDIte]; exact swp_bv32_ne_ff_of_lt hlt hcv
    have hnat : prev.toNat = init[init.length - 1]'(n_pred_lt_self h0) := by
      rw [hprev_eq]; simp only [h0, ↓reduceDIte]; exact n_bv_toNat_ofNat hlt hcv
    exact ⟨hne, hnat, hnat ▸ hlt⟩
  have hres_next : trc[cv + res.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    have h2 := hlast_slot.2
    simp only [List.length_append, List.length_singleton, Nat.lt_irrefl, ↓reduceDIte] at h2
    exact h2
  have hgu1_len : gu1.length = 64 := (n_len_ite_set_t _ _ _ _).trans hgu_len
  have hgu_first : swpGuFirst < gu.length := by rw [hgu_len]; decide
  have hgu_last : swpGuLast < gu1.length := by rw [hgu1_len]; decide
  refine ⟨hnd_init, hinit_lt, ?_, ?_, ?_, ?_⟩
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by decide : swpGuLast ≠ swpGuFirst)]
    rcases swp_list_split_last init with hnil | ⟨init', a, happ⟩
    · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [hnil]
      dsimp only [gu1]; simp only [hpf, ↓reduceIte]
      rw [List.getElem?_set_self hgu_first, Option.getD_some, hnil]; rfl
    · have hpos : 0 < init.length := by rw [happ, List.length_append]; exact Nat.zero_lt_succ _
      dsimp only [gu1]; simp only [(hprev_pos hpos).1, ↓reduceIte]
      rw [hs.2.2.1, happ]
      cases init' <;> simp
  · dsimp only [gu2]
    rw [List.getElem?_set_self hgu_last, Option.getD_some, hprev_eq]
    rcases swp_list_split_last init with hnil | ⟨init', a, happ⟩
    · simp [hnil]
    · have hpos : 0 < init.length := by rw [happ, List.length_append]; exact Nat.zero_lt_succ _
      have hel : init[init.length - 1]'(n_pred_lt_self hpos) = a := by simp [happ]
      simp only [hpos, ↓reduceDIte, hel]
      rw [happ, swp_getLast?_append_ne _ _ (List.cons_ne_nil a [])]; rfl
  · intro u hu hnu
    have htrc2_u : ∀ (hne_p : ∀ h0 : 0 < init.length, u ≠ prev.toNat),
        trc2[u]?.getD 0xFFFFFFFF#32 = trc1[u]?.getD 0xFFFFFFFF#32 ∧
        trc2[cv + u]?.getD 0xFFFFFFFF#32 = trc1[cv + u]?.getD 0xFFFFFFFF#32 := fun hne_p => by
      dsimp only [trc2]
      by_cases h0 : 0 < init.length
      · obtain ⟨hpne, _, _⟩ := hprev_pos h0
        simp only [hpne, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (n_ne_add_hi hu)],
               by rw [List.getElem?_set_ne (n_add_ne (Ne.symm (hne_p h0)))]⟩
      · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
        simp [hpf]
    have hne_p : ∀ h0 : 0 < init.length, u ≠ prev.toNat := fun h0 => by
      rw [(hprev_pos h0).2.1]; exact fun h => hnu (h ▸ List.getElem_mem _)
    have h2 := htrc2_u hne_p
    rw [h2.1, h2.2]; dsimp only [trc1]
    by_cases hur : u = res.toNat
    · subst hur
      exact ⟨by rw [List.getElem?_set_self (n_lt_2mul_lo hres_lt htrc_len), Option.getD_some],
             by rw [List.getElem?_set_ne (n_ne_add_lo hres_lt)]; exact hres_next⟩
    · have hnm_all : u ∉ init ++ [res.toNat] := by simp [hnu, hur]
      have horig := hs.2.2.2.2.1 u hu hnm_all
      exact ⟨by rw [List.getElem?_set_ne (Ne.symm hur)]; exact horig.1,
             by rw [List.getElem?_set_ne (n_ne_add_lo hres_lt)]; exact horig.2⟩
  · intro i hi
    have hpos : 0 < init.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    obtain ⟨hpne, hp_nat, hp_lt⟩ := hprev_pos hpos
    have hni_lt : init[i]'hi < cv := hinit_lt _ (List.getElem_mem hi)
    have hni_ne_r : init[i]'hi ≠ res.toNat := fun h => hres_nm (h ▸ List.getElem_mem hi)
    have hi_all : i < (init ++ [res.toNat]).length := by
      rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hi
    have hslot := hs.2.2.2.2.2 i hi_all
    have hel_i : (init ++ [res.toNat])[i]'hi_all = init[i]'hi := List.getElem_append_left hi
    rw [hel_i] at hslot
    dsimp only [trc2, trc1]; simp only [hpne, ↓reduceIte]
    constructor
    · rw [List.getElem?_set_ne (n_ne_add_hi hni_lt), List.getElem?_set_ne (Ne.symm hni_ne_r)]
      have h1 := hslot.1
      by_cases h0 : 0 < i
      · simp only [h0, ↓reduceDIte] at h1 ⊢
        rwa [List.getElem_append_left (n_sub_one_lt_of_lt h0 hi)] at h1
      · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
    · by_cases hlt : i + 1 < init.length
      · have hne_last : init[i]'hi ≠ prev.toNat := by
          rw [hp_nat]
          have hne_idx : i ≠ init.length - 1 := by
            intro h; rw [h, n_pred_succ_eq hpos] at hlt; exact Nat.lt_irrefl _ hlt
          exact Lib.KissatBvKit.list_nodup_getElem_ne hnd_init hi (n_pred_lt_self hpos) hne_idx
        rw [List.getElem?_set_ne (n_add_ne (Ne.symm hne_last)),
            List.getElem?_set_ne (n_ne_add_lo hres_lt)]
        have h2 := hslot.2
        have hlt_all : i + 1 < (init ++ [res.toNat]).length := by
          rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt
        simp only [hlt_all, ↓reduceDIte] at h2
        simp only [hlt, ↓reduceDIte]
        rwa [List.getElem_append_left hlt] at h2
      · have hieq : i = init.length - 1 := n_eq_sub1_of_lt_not_succ hi hlt
        have heq_p : init[i]'hi = prev.toNat := by rw [hp_nat]; congr 1
        rw [heq_p, List.getElem?_set_self
              (by rw [List.length_set]; exact n_lt_2mul_hi hp_lt htrc_len), Option.getD_some]
        simp [hlt]

public theorem sweepSchedList_append_new {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv) (hnm : v.toNat ∉ nodes) :
    let last := gu[swpGuLast]?.getD 0xFFFFFFFF#32
    let gu1 := if last = 0xFFFFFFFF#32 then gu.set swpGuFirst v else gu
    let trc1 := if last = 0xFFFFFFFF#32 then trc else trc.set (cv + last.toNat) v
    let trc2 := (trc1.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32
    let gu2 := gu1.set swpGuLast v
    SweepSchedList cv gu2 trc2 (nodes ++ [v.toNat]) := by
  intro last gu1 trc1 trc2 gu2
  have hv_of : BitVec.ofNat 32 v.toNat = v := by simp
  have htrc1_len : trc1.length = trc.length := n_len_ite_set _ _ _ _
  have hgu1_len : gu1.length = 64 := (n_len_ite_set_t _ _ _ _).trans hgu_len
  have hgu_first : swpGuFirst < gu.length := by rw [hgu_len]; decide
  have hgu_last : swpGuLast < gu1.length := by rw [hgu1_len]; decide
  have hl_case := sweepSchedList_last_lt hcv hs
  change (last = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ init a, nodes = init ++ [a] ∧ a < cv ∧ last = BitVec.ofNat 32 a) at hl_case
  have htrc1_prev : ∀ u < cv,
      trc1[u]?.getD 0xFFFFFFFF#32 = trc[u]?.getD 0xFFFFFFFF#32 := fun u hu => by
    dsimp only [trc1]
    rcases hl_case with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
    · simp [hff]
    · have hne_ff : last ≠ 0xFFFFFFFF#32 := hla ▸ swp_bv32_ne_ff_of_lt ha hcv
      simp only [hne_ff, ↓reduceIte, List.getElem?_set_ne (n_ne_add_hi hu)]
  refine ⟨List.nodup_append.mpr ⟨hs.1, by simp, fun x hx y hy heq => by
      simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnm hx⟩,
    fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hs.2.1 x hx; exact hv,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by decide : swpGuLast ≠ swpGuFirst)]
    rcases hl_case with ⟨hff, hnil⟩ | ⟨init, a, happ, ha, hla⟩
    · dsimp only [gu1]; simp only [hff, ↓reduceIte]
      rw [List.getElem?_set_self hgu_first, Option.getD_some, hnil]; simp [hv_of]
    · have hne_ff : last ≠ 0xFFFFFFFF#32 := hla ▸ swp_bv32_ne_ff_of_lt ha hcv
      dsimp only [gu1]; simp only [hne_ff, ↓reduceIte]
      rw [hs.2.2.1, happ]; cases init <;> simp
  · dsimp only [gu2]
    rw [List.getElem?_set_self hgu_last, Option.getD_some]; simp [hv_of]
  · intro u hu hnu
    simp only [List.mem_append, List.mem_singleton, not_or] at hnu
    have horig := hs.2.2.2.2.1 u hu hnu.1
    have htrc1_next : trc1[cv + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      dsimp only [trc1]
      rcases hl_case with ⟨hff, _⟩ | ⟨init, a, happ, ha, hla⟩
      · simp [hff]; exact horig.2
      · have hne_ff : last ≠ 0xFFFFFFFF#32 := hla ▸ swp_bv32_ne_ff_of_lt ha hcv
        have hl_nat : last.toNat = a := hla ▸ n_bv_toNat_ofNat ha hcv
        have hua : u ≠ a := fun h => hnu.1 (by simp [happ, h])
        simp only [hne_ff, ↓reduceIte, hl_nat, List.getElem?_set_ne (n_add_ne (Ne.symm hua))]
        exact horig.2
    dsimp only [trc2]
    exact ⟨by rw [List.getElem?_set_ne (n_ne_add_hi hu), List.getElem?_set_ne (Ne.symm hnu.2),
                  htrc1_prev u hu]
              exact horig.1,
           by rw [List.getElem?_set_ne (n_add_ne (Ne.symm hnu.2)),
                  List.getElem?_set_ne (n_ne_add_lo hv)]
              exact htrc1_next⟩
  · intro i hi
    by_cases hilt : i < nodes.length
    · have hel : (nodes ++ [v.toNat])[i]'hi = nodes[i]'hilt := List.getElem_append_left hilt
      have hni_lt : nodes[i]'hilt < cv := hs.2.1 _ (List.getElem_mem hilt)
      have hni_ne_v : nodes[i]'hilt ≠ v.toNat := fun h => hnm (h ▸ List.getElem_mem hilt)
      have hslot := hs.2.2.2.2.2 i hilt
      rw [hel]; dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (n_ne_add_hi hni_lt), List.getElem?_set_ne (Ne.symm hni_ne_v),
            htrc1_prev _ hni_lt]
        have h1 := hslot.1
        by_cases h0 : 0 < i
        · simp only [h0, ↓reduceDIte] at h1 ⊢
          rw [List.getElem_append_left (n_sub_one_lt_of_lt h0 hilt)]; exact h1
        · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
      · rw [List.getElem?_set_ne (n_add_ne (Ne.symm hni_ne_v)),
            List.getElem?_set_ne (n_ne_add_lo hv)]
        rcases hl_case with ⟨_, hnil⟩ | ⟨init, a, happ, ha, hla⟩
        · simp [hnil] at hilt
        · have hne_ff : last ≠ 0xFFFFFFFF#32 := hla ▸ swp_bv32_ne_ff_of_lt ha hcv
          have hl_nat : last.toNat = a := hla ▸ n_bv_toNat_ofNat ha hcv
          have hpos : 0 < nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hilt
          by_cases hnext : i + 1 < nodes.length
          · have hlast_idx : nodes[nodes.length - 1]'(n_pred_lt_self hpos) = a := by simp [happ]
            have hne_idx : i ≠ nodes.length - 1 := by
              intro h; rw [h, n_pred_succ_eq hpos] at hnext; exact Nat.lt_irrefl _ hnext
            have hne_a : nodes[i]'hilt ≠ a := by
              rw [← hlast_idx]
              exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hilt (n_pred_lt_self hpos) hne_idx
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hl_nat, List.getElem?_set_ne (n_add_ne (Ne.symm hne_a))]
            have h2 := hslot.2
            simp only [hnext, ↓reduceDIte] at h2
            have hnext_all : i + 1 < (nodes ++ [v.toNat]).length := by
              rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hnext
            simp only [hnext_all, ↓reduceDIte, List.getElem_append_left hnext]
            exact h2
          · have hln : nodes.length = init.length + 1 := by simp [happ]
            have hi_eq : i = init.length := by
              have h1 := n_eq_sub1_of_lt_not_succ hilt hnext
              rw [hln, Nat.add_sub_cancel] at h1; exact h1
            have hna : nodes[i]'hilt = a := by subst hi_eq; simp [happ]
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hl_nat, hna]
            rw [List.getElem?_set_self (n_lt_2mul_hi ha htrc_len), Option.getD_some]
            have hlt' : i + 1 < (nodes ++ [v.toNat]).length := by
              rw [List.length_append, List.length_singleton, hln, hi_eq]; exact Nat.lt_succ_self _
            simp only [hlt', ↓reduceDIte]
            have hel' : (nodes ++ [v.toNat])[i + 1]'hlt' = v.toNat := by
              have heq : i + 1 = nodes.length := by rw [hln, hi_eq]
              simp [heq]
            rw [hel', hv_of]
    · have hi_le : i ≤ nodes.length := by
        rw [List.length_append, List.length_singleton] at hi; exact Nat.le_of_lt_succ hi
      have hi_eq : i = nodes.length := n_eq_of_le_of_not_lt hi_le hilt
      subst hi_eq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (n_ne_add_hi hv),
            List.getElem?_set_self (n_lt_2mul_lo hv (htrc1_len.symm ▸ htrc_len)), Option.getD_some]
        rcases hl_case with ⟨hff, hnil⟩ | ⟨init, a, happ, _, hla⟩
        · simp [hnil, hff]
        · have hpos : 0 < nodes.length := by
            rw [happ, List.length_append]; exact Nat.zero_lt_succ _
          simp only [hpos, ↓reduceDIte, List.getElem_append_left (n_pred_lt_self hpos)]
          have hna : nodes[nodes.length - 1]'(n_pred_lt_self hpos) = a := by simp [happ]
          rw [hna, hla]
      · rw [List.getElem?_set_self
              (by rw [List.length_set]; exact n_lt_2mul_hi hv (htrc1_len.symm ▸ htrc_len)),
            Option.getD_some]
        simp

public theorem sweepSchedList_unlink_nonLast {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv)
    (hnext_ne : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let next := trc[cv + v.toNat]?.getD 0xFFFFFFFF#32
    let prev := trc[v.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set next.toNat prev
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) next
    let trc_u := (trc2.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) 0xFFFFFFFF#32
    next.toNat < cv ∧
    (prev = 0xFFFFFFFF#32 ∨ prev.toNat < cv) ∧
    v.toNat ∈ nodes ∧
    SweepSchedList cv gu1 trc_u (nodes.erase v.toNat) ∧
    (∀ u < cv, u ≠ v.toNat →
      trc2[u]? = trc_u[u]? ∧ trc2[cv + u]? = trc_u[cv + u]?) := by
  intro next prev trc1 gu1 trc2 trc_u
  have hv_mem : v.toNat ∈ nodes :=
    Classical.byContradiction fun hnm => hnext_ne (hs.2.2.2.2.1 v.toNat hv hnm).2
  obtain ⟨k, hk, hnk⟩ := List.getElem_of_mem hv_mem
  have hslot := hs.2.2.2.2.2 k hk
  rw [hnk] at hslot
  have hk1 : k + 1 < nodes.length :=
    Classical.byContradiction fun hge => by
      have h2 := hslot.2; simp only [hge, ↓reduceDIte] at h2; exact hnext_ne h2
  have hnext_eq : next = BitVec.ofNat 32 (nodes[k + 1]'hk1) := by
    have h2 := hslot.2; simp only [hk1, ↓reduceDIte] at h2; exact h2
  have hnext_lt_el : nodes[k + 1]'hk1 < cv := hs.2.1 _ (List.getElem_mem hk1)
  have hnext_nat : next.toNat = nodes[k + 1]'hk1 := hnext_eq ▸ n_bv_toNat_ofNat hnext_lt_el hcv
  have hnext_lt : next.toNat < cv := hnext_nat ▸ hnext_lt_el
  have hprev_eq : prev =
      if h0 : 0 < k then BitVec.ofNat 32 (nodes[k - 1]'(n_pred_lt hk)) else 0xFFFFFFFF#32 :=
    hslot.1
  have hprev_pos : ∀ h0 : 0 < k,
      prev ≠ 0xFFFFFFFF#32 ∧ prev.toNat = nodes[k - 1]'(n_pred_lt hk) ∧ prev.toNat < cv :=
    fun h0 => by
      have hlt := hs.2.1 _ (List.getElem_mem (n_pred_lt hk))
      have hne : prev ≠ 0xFFFFFFFF#32 := by
        rw [hprev_eq]; simp only [h0, ↓reduceDIte]; exact swp_bv32_ne_ff_of_lt hlt hcv
      have hnat : prev.toNat = nodes[k - 1]'(n_pred_lt hk) := by
        rw [hprev_eq]; simp only [h0, ↓reduceDIte]; exact n_bv_toNat_ofNat hlt hcv
      exact ⟨hne, hnat, hnat ▸ hlt⟩
  have hprev_dom : prev = 0xFFFFFFFF#32 ∨ prev.toNat < cv := by
    by_cases h0 : 0 < k
    · exact Or.inr (hprev_pos h0).2.2
    · exact Or.inl (by rw [hprev_eq]; simp [h0])
  have hsplit : nodes = nodes.take k ++ v.toNat :: nodes.drop (k + 1) := by
    have h1 := (List.take_append_drop k nodes).symm
    have h2 : nodes.drop k = v.toNat :: nodes.drop (k + 1) := by
      rw [← hnk]; exact List.drop_eq_getElem_cons hk
    rw [h2] at h1; exact h1
  have herase : nodes.erase v.toNat = nodes.take k ++ nodes.drop (k + 1) := by
    have hv_not_tk : v.toNat ∉ nodes.take k := fun hm => by
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
      rw [List.length_take] at hj; rw [List.getElem_take] at hje
      have hjk : j < k := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 (Nat.lt_trans hjk hk) hk
        (Nat.ne_of_lt hjk) (hje.trans hnk.symm)
    rw [show nodes.erase v.toNat = (nodes.take k ++ v.toNat :: nodes.drop (k + 1)).erase v.toNat
      from congrArg (·.erase v.toNat) hsplit]
    rw [List.erase_append_right _ hv_not_tk, List.erase_cons_head]
  have htrc1_len : trc1.length = trc.length := List.length_set
  have htrc2_len : trc2.length = trc.length := (n_len_ite_set _ _ _ _).trans htrc1_len
  have hgu_first : swpGuFirst < gu.length := by rw [hgu_len]; decide
  have hnd_er : (nodes.erase v.toNat).Nodup := hs.1.erase v.toNat
  have hv_nm_er : v.toNat ∉ nodes.erase v.toNat := fun hm => by
    rw [herase, List.mem_append] at hm
    rcases hm with h1 | h2
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h1
      rw [List.length_take] at hj; rw [List.getElem_take] at hje
      have hjk : j < k := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 (Nat.lt_trans hjk hk) hk
        (Nat.ne_of_lt hjk) (hje.trans hnk.symm)
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h2
      rw [List.length_drop] at hj; rw [List.getElem_drop] at hje
      have hlt : k + 1 + j < nodes.length := Nat.add_lt_of_lt_sub' hj
      have hne : k + 1 + j ≠ k :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _))
      exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hlt hk hne (hje.trans hnk.symm)
  have hlen_er : (nodes.erase v.toNat).length = nodes.length - 1 := by
    rw [herase, List.length_append, List.length_take_of_le (Nat.le_of_lt hk), List.length_drop,
      Nat.add_comm]
    have hle : k + 1 ≤ nodes.length := Nat.le_of_lt hk1
    rw [← Nat.sub_add_comm hle, Nat.add_comm k 1, ← Nat.sub_sub, Nat.sub_right_comm,
      Nat.add_sub_cancel]
  have hlen_er_add1 : ∀ {i : Nat}, i < (nodes.erase v.toNat).length → i + 1 < nodes.length := by
    intro i hi; rw [hlen_er] at hi
    have hpos : 0 < nodes.length := Nat.lt_trans (Nat.zero_lt_succ k) hk1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) (Nat.sub_add_cancel hpos ▸ Nat.le_refl _)
  have hel_er : ∀ (i : Nat) (hi : i < (nodes.erase v.toNat).length),
      (nodes.erase v.toNat)[i]'hi =
        if hlt : i < k then nodes[i]'(Nat.lt_trans hlt hk)
        else nodes[i + 1]'(hlen_er_add1 hi) := fun i hi => by
    have hi' : i < (nodes.take k ++ nodes.drop (k + 1)).length := by rwa [← herase]
    have htk : (nodes.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceDIte]
      calc (nodes.erase v.toNat)[i]'hi = (nodes.take k ++ nodes.drop (k + 1))[i]'hi' := by
            simp [herase]
        _ = (nodes.take k)[i]'(htk.symm ▸ hlt) := List.getElem_append_left (htk.symm ▸ hlt)
        _ = nodes[i]'(Nat.lt_trans hlt hk) := List.getElem_take
    · simp only [hlt, ↓reduceDIte]
      have hge : k ≤ i := Nat.not_lt.mp hlt
      have hsub_lt : i - k < (nodes.drop (k + 1)).length := by
        rw [List.length_drop]
        have hi1 := hlen_er_add1 hi
        have heq : (i - k) + (k + 1) = i + 1 := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hge]
        exact Nat.lt_sub_of_add_lt (heq.symm ▸ hi1)
      calc (nodes.erase v.toNat)[i]'hi = (nodes.take k ++ nodes.drop (k + 1))[i]'hi' := by
            simp [herase]
        _ = (nodes.drop (k + 1))[i - k]'hsub_lt := by
            rw [List.getElem_append_right (htk.symm ▸ hge)]; simp [htk]
        _ = nodes[i + 1]'(hlen_er_add1 hi) := by
            rw [List.getElem_drop]; congr 1
            rw [Nat.add_right_comm, Nat.add_sub_cancel' hge]
  have htrc2_u : ∀ u < cv, u ≠ v.toNat →
      trc2[u]? = trc_u[u]? ∧ trc2[cv + u]? = trc_u[cv + u]? := fun u hu hne => by
    dsimp only [trc_u]
    exact ⟨by rw [List.getElem?_set_ne (n_ne_add_hi hu), List.getElem?_set_ne (Ne.symm hne)],
           by rw [List.getElem?_set_ne (n_add_ne (Ne.symm hne)),
                  List.getElem?_set_ne (n_ne_add_lo hv)]⟩
  have hprev_set : ∀ (x : Nat), x < cv →
      trc2[x]?.getD 0xFFFFFFFF#32 = trc1[x]?.getD 0xFFFFFFFF#32 := fun x hx => by
    dsimp only [trc2]
    by_cases hpf : prev = 0xFFFFFFFF#32
    · simp [hpf]
    · simp only [hpf, ↓reduceIte, List.getElem?_set_ne (n_ne_add_hi hx)]
  have htrc2_nx_of_ne : ∀ (x : Nat), (∀ h0 : 0 < k, x ≠ prev.toNat) →
      trc2[cv + x]?.getD 0xFFFFFFFF#32 = trc[cv + x]?.getD 0xFFFFFFFF#32 := fun x hne => by
    dsimp only [trc2, trc1]
    by_cases h0 : 0 < k
    · obtain ⟨hpne, _, _⟩ := hprev_pos h0
      simp only [hpne, ↓reduceIte,
        List.getElem?_set_ne (n_add_ne (Ne.symm (hne h0))),
        List.getElem?_set_ne (n_ne_add_lo hnext_lt)]
    · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
      simp only [hpf, ↓reduceIte, List.getElem?_set_ne (n_ne_add_lo hnext_lt)]
  refine ⟨hnext_lt, hprev_dom, hv_mem, ⟨hnd_er,
    fun x hx => hs.2.1 x (List.mem_of_mem_erase hx), ?_, ?_, ?_, ?_⟩, htrc2_u⟩
  · by_cases h0 : 0 < k
    · dsimp only [gu1]; simp only [(hprev_pos h0).1, ↓reduceIte]
      rw [hs.2.2.1, herase]
      cases hn : nodes with
      | nil => simp [hn] at hk
      | cons a as =>
        cases k with
        | zero => exact absurd h0 (Nat.lt_irrefl 0)
        | succ k' => simp
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      subst hk0
      have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp
      dsimp only [gu1]; simp only [hpf, ↓reduceIte]
      rw [List.getElem?_set_self hgu_first, Option.getD_some, herase, hnext_eq]
      simp only [List.take_zero, List.nil_append]
      rw [List.drop_eq_getElem_cons hk1]; rfl
  · have hgu1_last : gu1[swpGuLast]?.getD 0xFFFFFFFF#32 = gu[swpGuLast]?.getD 0xFFFFFFFF#32 := by
      dsimp only [gu1]
      by_cases hpf : prev = 0xFFFFFFFF#32
      · simp only [hpf, ↓reduceIte, List.getElem?_set_ne (by decide : swpGuFirst ≠ swpGuLast)]
      · simp [hpf]
    rw [hgu1_last, hs.2.2.2.1, herase]
    have hdrop_pos : 0 < (nodes.drop (k + 1)).length := by
      rw [List.length_drop]; exact Nat.sub_pos_of_lt hk1
    have hdrop_ne : nodes.drop (k + 1) ≠ [] := by
      intro h; rw [h] at hdrop_pos; exact Nat.lt_irrefl 0 hdrop_pos
    have hnodes_pos : 0 < nodes.length := Nat.lt_trans (Nat.zero_lt_succ k) hk1
    rw [swp_getLast?_append_ne _ _ hdrop_ne,
      swp_getLast?_eq_some_getElem nodes hnodes_pos,
      swp_getLast?_eq_some_getElem (nodes.drop (k + 1)) hdrop_pos]
    dsimp only
    congr 1
    simp only [List.length_drop, List.getElem_drop]
    congr 1
    rw [Nat.sub_right_comm, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hk1)]
  · intro u hu hnu
    by_cases huv : u = v.toNat
    · subst huv; dsimp only [trc_u]
      exact ⟨by rw [List.getElem?_set_ne (n_ne_add_hi hv),
                    List.getElem?_set_self (n_lt_2mul_lo hv (htrc2_len.symm ▸ htrc_len)),
                    Option.getD_some],
             by rw [List.getElem?_set_self
                      (by rw [List.length_set]; exact n_lt_2mul_hi hv (htrc2_len.symm ▸ htrc_len)),
                    Option.getD_some]⟩
    · have hnu_orig : u ∉ nodes := fun hm =>
        hnu (by rw [herase]; rw [hsplit] at hm; simp [huv] at hm ⊢; exact hm)
      have horig := hs.2.2.2.2.1 u hu hnu_orig
      have hne_next : u ≠ next.toNat := by
        rw [hnext_nat]; exact fun h => hnu_orig (h ▸ List.getElem_mem hk1)
      rw [← (htrc2_u u hu huv).1, ← (htrc2_u u hu huv).2]
      refine ⟨by rw [hprev_set u hu]; dsimp only [trc1]
                 rw [List.getElem?_set_ne (Ne.symm hne_next)]; exact horig.1,
              by rw [htrc2_nx_of_ne u fun h0 => by
                     rw [(hprev_pos h0).2.1]
                     exact fun h => hnu_orig (h ▸ List.getElem_mem (n_pred_lt hk))]
                 exact horig.2⟩
  · intro i hi
    have hni_er := hel_er i hi
    have hni_lt : (nodes.erase v.toNat)[i]'hi < cv :=
      hs.2.1 _ (List.mem_of_mem_erase (List.getElem_mem hi))
    have hni_ne_v : (nodes.erase v.toNat)[i]'hi ≠ v.toNat := fun h => by
      have hm := List.getElem_mem hi; rw [h] at hm; exact hv_nm_er hm
    rw [← (htrc2_u _ hni_lt hni_ne_v).1, ← (htrc2_u _ hni_lt hni_ne_v).2, hni_er]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hi_nodes : i < nodes.length := Nat.lt_trans hik hk
      have hslot_i := hs.2.2.2.2.2 i hi_nodes
      have hne_next : nodes[i]'hi_nodes ≠ next.toNat := by
        rw [hnext_nat]
        exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hi_nodes hk1
          (Nat.ne_of_lt (Nat.lt_succ_of_lt hik))
      constructor
      · rw [hprev_set _ (hs.2.1 _ (List.getElem_mem hi_nodes))]
        dsimp only [trc1]; rw [List.getElem?_set_ne (Ne.symm hne_next)]
        have h1 := hslot_i.1
        by_cases h0 : 0 < i
        · simp only [h0, ↓reduceDIte] at h1 ⊢
          rw [hel_er (i - 1) (n_pred_lt hi)]
          simp [Nat.lt_trans (n_pred_lt_self h0) hik, h1]
        · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
      · have hlt' : i + 1 < (nodes.erase v.toNat).length := by
          rw [hlen_er]
          exact Nat.lt_of_le_of_lt hik (Nat.lt_sub_of_add_lt hk1)
        by_cases hik1 : i + 1 = k
        · have h0 : 0 < k := hik1 ▸ Nat.zero_lt_succ i
          obtain ⟨hpne, hp_nat0, hp_lt⟩ := hprev_pos h0
          have hp_nat : prev.toNat = nodes[i]'hi_nodes := by
            rw [hp_nat0]; congr 1; rw [← hik1, Nat.add_sub_cancel]
          dsimp only [trc2]; simp only [hpne, ↓reduceIte, ← hp_nat]
          rw [List.getElem?_set_self (n_lt_2mul_hi hp_lt (htrc1_len.symm ▸ htrc_len)),
              Option.getD_some]
          have hnot_lt : ¬ (i + 1 < k) := hik1 ▸ Nat.lt_irrefl k
          simp only [hlt', ↓reduceDIte, hel_er (i + 1) hlt', hnot_lt, ↓reduceDIte, hnext_eq]
          congr 2; exact congrArg (· + 1) hik1.symm
        · have hik_lt : i + 1 < k := n_lt_of_succ_le_not_eq hik hik1
          have htrc2_nx : trc2[cv + nodes[i]'hi_nodes]?.getD 0xFFFFFFFF#32 =
              trc[cv + nodes[i]'hi_nodes]?.getD 0xFFFFFFFF#32 :=
            htrc2_nx_of_ne _ fun h0 => by
              rw [(hprev_pos h0).2.1]
              have hne_idx : i ≠ k - 1 := by
                intro h; rw [h, n_pred_succ_eq h0] at hik1; exact hik1 rfl
              exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hi_nodes (n_pred_lt hk) hne_idx
          rw [htrc2_nx]
          have h2 := hslot_i.2
          simp only [Nat.lt_trans hik_lt hk, ↓reduceDIte] at h2
          simp only [hlt', ↓reduceDIte, hel_er (i + 1) hlt', hik_lt, ↓reduceDIte]
          exact h2
    · simp only [hik, ↓reduceDIte]
      have hge : k ≤ i := Nat.not_lt.mp hik
      have hi1_nodes : i + 1 < nodes.length := hlen_er_add1 hi
      have hslot_i := hs.2.2.2.2.2 (i + 1) hi1_nodes
      constructor
      · rw [hprev_set _ (hs.2.1 _ (List.getElem_mem hi1_nodes))]
        by_cases hik_eq : i = k
        · subst hik_eq
          dsimp only [trc1]
          rw [← hnext_nat, List.getElem?_set_self (n_lt_2mul_lo hnext_lt htrc_len),
              Option.getD_some, hprev_eq]
          by_cases h0 : 0 < i
          · simp only [h0, ↓reduceDIte, hel_er (i - 1) (n_pred_lt hi), n_pred_lt_self h0]
          · simp [h0]
        · have hk_lt_i : k < i := Nat.lt_of_le_of_ne hge (Ne.symm hik_eq)
          have hne_next : nodes[i + 1]'hi1_nodes ≠ next.toNat := by
            rw [hnext_nat]
            exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hi1_nodes hk1
              (fun h => hik_eq (Nat.add_right_cancel h))
          dsimp only [trc1]; rw [List.getElem?_set_ne (Ne.symm hne_next)]
          have h1 := hslot_i.1
          simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h1
          have hi_pos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt_i
          have hnot_lt : ¬ (i - 1 < k) := by
            rw [Nat.not_lt]; exact Nat.le_sub_one_of_lt hk_lt_i
          simp only [hi_pos, ↓reduceDIte, hel_er (i - 1) (n_pred_lt hi), hnot_lt, ↓reduceDIte,
            n_pred_succ_eq hi_pos]
          exact h1
      · have htrc2_nx : trc2[cv + nodes[i + 1]'hi1_nodes]?.getD 0xFFFFFFFF#32 =
            trc[cv + nodes[i + 1]'hi1_nodes]?.getD 0xFFFFFFFF#32 :=
          htrc2_nx_of_ne _ fun h0 => by
            rw [(hprev_pos h0).2.1]
            have hne_idx : i + 1 ≠ k - 1 :=
              Nat.ne_of_gt (Nat.lt_trans (n_pred_lt_self h0) (Nat.lt_succ_of_le hge))
            exact Lib.KissatBvKit.list_nodup_getElem_ne hs.1 hi1_nodes (n_pred_lt hk) hne_idx
        rw [htrc2_nx]
        have h2 := hslot_i.2
        by_cases hlt : i + 1 < (nodes.erase v.toNat).length
        · have hlt2 : i + 1 + 1 < nodes.length := hlen_er_add1 hlt
          simp only [hlt2, ↓reduceDIte] at h2
          have hnot_lt : ¬ (i + 1 < k) := Nat.not_lt.mpr (Nat.le_succ_of_le hge)
          simp only [hlt, ↓reduceDIte, hel_er (i + 1) hlt, hnot_lt, ↓reduceDIte]
          exact h2
        · have hge2 : ¬ (i + 1 + 1 < nodes.length) := fun h => by
            apply hlt; rw [hlen_er]; exact Nat.lt_sub_of_add_lt h
          simp only [hge2, ↓reduceDIte] at h2
          simp only [hlt, ↓reduceDIte]; exact h2

public theorem sweepSchedList_move_to_end {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv)
    (hnext_ne : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let next := trc[cv + v.toNat]?.getD 0xFFFFFFFF#32
    let prev := trc[v.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set next.toNat prev
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) next
    let last := gu1[swpGuLast]?.getD 0xFFFFFFFF#32
    let gu2 := if last = 0xFFFFFFFF#32 then gu1.set swpGuFirst v else gu1
    let trc3 := if last = 0xFFFFFFFF#32 then trc2 else trc2.set (cv + last.toNat) v
    let trc4 := (trc3.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32
    let gu3 := gu2.set swpGuLast v
    SweepSchedList cv gu3 trc4 (nodes.erase v.toNat ++ [v.toNat]) := by
  intro next prev trc1 gu1 trc2 last gu2 trc3 trc4 gu3
  obtain ⟨_, _, _, hs_u, _⟩ :=
    sweepSchedList_unlink_nonLast hcv hgu_len htrc_len hs hv hnext_ne
  let trc_u := (trc2.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) 0xFFFFFFFF#32
  have hgu1_len : gu1.length = 64 := (n_len_ite_set_t _ _ _ _).trans hgu_len
  have htrc2_len : trc2.length = trc.length := (n_len_ite_set _ _ _ _).trans List.length_set
  have htrc_u_len : trc_u.length = trc.length := by simp [trc_u, htrc2_len]
  have hv_nm : v.toNat ∉ nodes.erase v.toNat := by
    rw [List.Nodup.mem_erase_iff hs.1]; intro ⟨hne, _⟩; exact hne rfl
  have happ := sweepSchedList_append_new hcv hgu1_len (htrc_u_len.symm ▸ htrc_len) hs_u hv hv_nm
  have htrc_eq :
      let trc3_u := if last = 0xFFFFFFFF#32 then trc_u else trc_u.set (cv + last.toNat) v
      (trc3_u.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32 = trc4 := by
    intro trc3_u
    have htrc3_u_len : trc3_u.length = trc.length := (n_len_ite_set _ _ _ _).trans htrc_u_len
    have htrc3_len : trc3.length = trc.length := (n_len_ite_set _ _ _ _).trans htrc2_len
    apply List.ext_getElem
    · dsimp only [trc4]; simp [htrc3_u_len, htrc3_len]
    · intro i hi1 hi2
      by_cases hi_nv : i = cv + v.toNat
      · subst hi_nv; dsimp only [trc4]
        exact (List.getElem_set_self hi1).trans (List.getElem_set_self hi2).symm
      · by_cases hi_v : i = v.toNat
        · subst hi_v; dsimp only [trc4]
          rw [List.getElem_set_ne (n_ne_add_hi hv), List.getElem_set_ne (n_ne_add_hi hv)]
          exact (List.getElem_set_self (by rwa [List.length_set] at hi1)).trans
            (List.getElem_set_self (by dsimp only [trc4] at hi2; rwa [List.length_set] at hi2)).symm
        · dsimp only [trc4]
          rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v),
            List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
          dsimp only [trc3_u, trc3]
          by_cases hlf : last = 0xFFFFFFFF#32
          · simp only [hlf, ↓reduceIte]; dsimp only [trc_u]
            rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
          · simp only [hlf, ↓reduceIte]
            by_cases hi_l : i = cv + last.toNat
            · subst hi_l; rw [List.getElem_set_self, List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hi_l), List.getElem_set_ne (Ne.symm hi_l)]
              dsimp only [trc_u]
              rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
  dsimp only at htrc_eq; rw [← htrc_eq]; exact happ

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
