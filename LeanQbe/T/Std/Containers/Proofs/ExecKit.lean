/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Spec.ExecCommon
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Shared Container Driver Proof Harness (`Std/Containers/Proofs/ExecKit.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) proof primitives and memory-carving
harnesses shared across `Proofs/{BitSetBase,BitSet,RingBuf,BinaryHeap}`:
- `BitVec 64` word-offset arithmetic and list indexing bridges (`bv64_toNat_of_lt61`,
  `u64_ofNat_mul8_div8`, `list_getElem_eq_getElem!`)
- Little-endian `u64ToLeBytes` / `bytesToU64At` / `opsBytes_as_array64` separation-logic bridges
- Generic prefix-accumulator loop model (`execPrefixGen`, `execLoopGen_eq_prefix`)
- Shared `c0_*_exec` preamble/epilogue carving (`exec_preamble_carve`, `exec_slot64_carve`,
  `exec_slot64_epilogue`, `exec_dual_bitset_split`)
- Shared `c0_*_fi6` output-copy carving, `QbeCallSpec` (`NativeProc`), and `FastInterp.Spec6At`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Containers.Proofs.ExecKit

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Spec.ExecCommon
local macro "u64ToLeBytes" : term => `(LeanQbe.T.Std.Containers.Spec.ExecCommon.u64ToLeBytes)

private theorem ek_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ek_assoc3_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rwa [sep_assoc] at h

private theorem ek_swap_top2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rwa [ek_swap12 A B] at h

private theorem ek_swap_l2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_assoc, ek_swap12 A B] at h; exact h

/-! ## 1. `BitVec 64` Word-Offset Arithmetic, List Indexing, & Module Helpers -/

public theorem bv64_toNat_of_lt61 {n : Nat} (hn : n < 2 ^ 61) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem u64_ofNat_mul8_div8 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64), Nat.mul_div_cancel _ (by omega)]

public theorem list_getElem_eq_getElem! {α : Type _} [Inhabited α] (xs : List α)
    {i j : Nat} (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]! := by
  subst heq; exact (getElem!_pos xs i hi).symm

public theorem bv64_mul8_ofNat_eq {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64), Nat.mod_eq_of_lt hk, Nat.mul_comm]

public theorem bv64_add_ofNat_eq {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hab]

public theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt (by omega)]; exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

public theorem allFns_wf_of_forall : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs
  | [], _ => trivial
  | f :: fs, h =>
    ⟨h f List.mem_cons_self,
      allFns_wf_of_forall (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-! ## 2. Region, `array64`, Little-Endian `u64`, & Opcode-Stream Bridges -/

public theorem region_to_bytes_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hbs, rfl⟩, hm2⟩
  exact ⟨bs, hbs, sep_iff.mpr ⟨_, m2, hu, hd, rfl, hm2⟩⟩

public theorem region_to_array64_frame {a : BitVec 64} (k : Nat) (hk : 8 * k < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  obtain ⟨xs, hxsLen, hxsArr⟩ := region_to_word8Array k (Nat.le_of_lt hk) hm1
  rw [← array64_eq_word8Array, array64_eq_array] at hxsArr
  exact ⟨xs, hxsLen, sep_iff.mpr ⟨m1, m2, hu, hd, hxsArr, hm2⟩⟩

public theorem region8_to_cell64_frame {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  obtain ⟨xs, hxsLen, hm1⟩ := region_to_array64_frame 1 (by decide) hm
  rcases xs with _ | ⟨v, _ | _⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hxsLen; omega)
  refine ⟨v, ?_⟩
  rwa [← array64_eq_array, array64_isArray.cons, array64_isArray.nil, sep_emp] at hm1

public theorem region8_to_cell64 {a : BitVec 64} {m : Mem 64} (hm : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  simpa only [sep_emp] using region8_to_cell64_frame (R := emp) (by rwa [sep_emp])

public theorem array64_split_idx (a : BitVec 64) (xs : List (BitVec 64))
    (k : Nat) (hk : k < xs.length) :
    array64 a xs =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) xs[k] ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_mul a xs k hk

public theorem array64_set_idx (a : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64)
    (k : Nat) (hk : k < xs.length) :
    array64 a (xs.set k v) =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) v ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_replace_mul a xs v k hk

public theorem bytes_ext_eq {a : BitVec 64} {xs ys : List UInt8} {m : Mem 64}
    (hlen : xs.length = ys.length) (hfit : xs.length ≤ 2 ^ 64)
    (hx : bytes a xs m) (hy : bytes a ys m) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hl1 := load_bytes_at (base := a) (bs := xs) (i := i) (R := emp) (m := m)
    hi1 hfit (by rwa [sep_emp])
  have hl2 := load_bytes_at (base := a) (bs := ys) (i := i) (R := emp) (m := m)
    hi2 (hlen ▸ hfit) (by rwa [sep_emp])
  rw [hl1, Option.some.injEq] at hl2
  have hmod := congrArg BitVec.toNat hl2
  simp only [BitVec.toNat_ofNat] at hmod
  rw [Nat.mod_eq_of_lt xs[i].toNat_lt, Nat.mod_eq_of_lt ys[i].toNat_lt] at hmod
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
    rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]; exact hmod))

public theorem loadBytes_of_byteArr_sep {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length < 2 ^ 64)
    (hm : (byteArr a bs ⋆ R) m) : m.loadBytes a bs.length = some bs := by
  rw [byteArr_eq_At a bs (by omega)] at hm
  exact Mem.loadBytes_sep bs a bs.length R m hm rfl (by omega)

private theorem u64ToLeBytes_length (x : BitVec 64) : (u64ToLeBytes x).length = 8 := by
  simp only [Spec.ExecCommon.u64ToLeBytes, List.length_map, List.length_range]

private theorem int_toBytes_nat_eq (k : Nat) :
    ∀ n : Nat,
      Int.toBytes k (n : Int) =
        (List.range k).map (fun i => UInt8.ofNat ((n / 2 ^ (8 * i)) % 256)) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro n
    rw [Int.toBytes, list_range_succ_shift k, List.map_cons, List.map_map]
    have hhd : ((n : Int).take 8).toNat.toUInt8 = UInt8.ofNat ((n / 2 ^ (8 * 0)) % 256) := by
      dsimp only [Int.take]
      rw [show (2 : Int) ^ 8 = ((256 : Nat) : Int) from rfl,
        ← Int.natCast_emod, Int.toNat_natCast, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by
      rw [show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_ediv]
    rw [hhd, hdiv, ih (n / 256)]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_def]
    rw [Nat.div_div_eq_div_mul, show 256 * 2 ^ (8 * i) = 2 ^ 8 * 2 ^ (8 * i) from rfl,
      ← Nat.pow_add, show 8 + 8 * i = 8 * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]]

public theorem u64Le_eq_bytesOf1 (x : BitVec 64) :
    (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)) =
      bytesOf (t := i64) [x] := by
  have h1 : bytesOf (t := i64) [x] = Int.toBytes 8 x.toInt := by
    simp only [bytesOf, toBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show i64.bytes = 8 from rfl]
    rw [show (8 * i64.bytes : Nat) = 64 from rfl, BitVec.setWidth_eq, BitVec.toInt_eq_toNat_bmod]
  have hmod : Int.toBytes 8 x.toInt = Int.toBytes 8 (x.toNat : Int) := by
    have hx := x.isLt
    by_cases h : x.toNat < 2 ^ 63
    · rw [show x.toInt = (x.toNat : Int) by simp only [BitVec.toInt]; omega]
    · have hneg : x.toInt = (x.toNat : Int) - 2 ^ 64 := by simp only [BitVec.toInt]; omega
      rw [← Int.toBytes_emod (x := x.toInt), ← Int.toBytes_emod (x := (x.toNat : Int)), hneg]
      have htake : ((x.toNat : Int) - 2 ^ 64).take (8 * 8) = (x.toNat : Int).take (8 * 8) := by
        simp only [Int.take]; omega
      rw [htake]
  rw [h1, hmod, int_toBytes_nat_eq 8 x.toNat]
  symm
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  have hsh : x >>> BitVec.ofNat 64 (8 * i) = x >>> (8 * i) := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64)]
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem array64_two_eq_byteArr (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (u64ToLeBytes a ++ u64ToLeBytes b) := by
  have hlenA : (u64ToLeBytes a).length = 8 := u64ToLeBytes_length a
  have hlenB : (u64ToLeBytes b).length = 8 := u64ToLeBytes_length b
  rw [byteArr_append, hlenA, byteArr_eq_bytes p _ (by omega),
    byteArr_eq_bytes (p + 8#64) _ (by omega),
    show u64ToLeBytes a = bytesOf (t := i64) [a] from u64Le_eq_bytesOf1 a,
    show u64ToLeBytes b = bytesOf (t := i64) [b] from u64Le_eq_bytesOf1 b,
    ← array64_eq_bytes p [a] (by simp only [List.length_singleton]; omega),
    ← array64_eq_bytes (p + 8#64) [b] (by simp only [List.length_singleton]; omega),
    array64_eq_array, array64_eq_array]
  change array (t := i64) p ([a] ++ [b]) = _
  rw [array_append (t := i64) p [a] [b], List.length_singleton, Nat.mul_one,
    show i64.bytes = 8 from rfl]

public theorem array64_two_eq_byteArr_gen {enc : BitVec 64 → List UInt8}
    (henc : ∀ x, enc x =
      (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)))
    (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (enc a ++ enc b) := by
  rw [henc a, henc b]
  exact array64_two_eq_byteArr p a b

private theorem u8_testBit_shift (x : BitVec 64) {k j : Nat} (hk : k < 8) (hj : j < 64) :
    (BitVec.ofNat 64 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) <<<
      BitVec.ofNat 64 (8 * k)).getLsbD j =
      (decide (j / 8 = k) && x.getLsbD j) := by
  have hshR : x >>> BitVec.ofNat 64 (8 * k) = x >>> (8 * k) := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
  have hshL : ∀ y : BitVec 64, y <<< BitVec.ofNat 64 (8 * k) = y <<< (8 * k) := by
    intro y
    rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
  rw [hshR, hshL, BitVec.getLsbD_shiftLeft]
  by_cases hle : 8 * k ≤ j
  · simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
      show j - 8 * k < 64 by omega]
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    by_cases hlt8 : j - 8 * k < 8
    · simp only [hlt8, decide_true, Bool.true_and, show j / 8 = k by omega,
        BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, show 8 * k + (j - 8 * k) = j by omega,
        show ¬ j < 8 * k by omega, decide_false, Bool.not_false, Bool.true_and]
      rfl
    · rw [decide_eq_false hlt8, decide_eq_false (by omega : j / 8 ≠ k),
        decide_eq_false (by omega : ¬ j < 8 * k)]
      rfl
  · rw [decide_eq_true hj, decide_eq_true (by omega : j < 8 * k),
      decide_eq_false (by omega : j / 8 ≠ k)]
    rfl

private theorem bytesOf_i64_flatMap_u64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = ws.flatMap u64ToLeBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcons : bytesOf (t := i64) (w :: ws) =
        bytesOf (t := i64) [w] ++ bytesOf (t := i64) ws := by
      simp only [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hcons, List.flatMap_cons, ← show u64ToLeBytes w = bytesOf (t := i64) [w] from
      u64Le_eq_bytesOf1 w, ih]

private theorem bytesToU64At_zero_cons8 (x : BitVec 64) (rest : List UInt8) :
    bytesToU64At (u64ToLeBytes x ++ rest) 0 = x := by
  have hget : ∀ k, k < 8 → ((u64ToLeBytes x ++ rest).getD (0 + k) 0).toNat =
      (x >>> BitVec.ofNat 64 (8 * k)).toNat % 256 := by
    intro k hk
    have hlen : (u64ToLeBytes x).length = 8 := u64ToLeBytes_length x
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hlen ▸ hk), List.getElem?_eq_getElem (hlen ▸ hk),
      Option.getD_some]
    simp only [Spec.ExecCommon.u64ToLeBytes, List.getElem_map, List.getElem_range]
    have hbv : UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) =
        UInt8.ofBitVec (BitVec.ofNat 8 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256)) := rfl
    rw [hbv, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp only [bytesToU64At, List.range_succ, List.range_zero, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hget 0 (by decide), hget 1 (by decide),
    hget 2 (by decide), hget 3 (by decide), hget 4 (by decide), hget 5 (by decide),
    hget 6 (by decide), hget 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or,
    u8_testBit_shift x (by decide : 0 < 8) hj, u8_testBit_shift x (by decide : 1 < 8) hj,
    u8_testBit_shift x (by decide : 2 < 8) hj, u8_testBit_shift x (by decide : 3 < 8) hj,
    u8_testBit_shift x (by decide : 4 < 8) hj, u8_testBit_shift x (by decide : 5 < 8) hj,
    u8_testBit_shift x (by decide : 6 < 8) hj, u8_testBit_shift x (by decide : 7 < 8) hj]
  rcases (show j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
      j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (rw [h]; cases x.getLsbD j <;> decide)

private theorem bytesToU64At_drop (bs : List UInt8) (a b : Nat) :
    bytesToU64At bs (a + b) = bytesToU64At (bs.drop a) b := by
  have hget : ∀ i, bs.getD (a + b + i) 0 = (bs.drop a).getD (b + i) 0 := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  simp only [bytesToU64At, hget]

private theorem flatMap_u64_bytesToU64At (ws : List (BitVec 64)) (tail : List UInt8)
    {j : Nat} (hj : j < ws.length) :
    bytesToU64At (ws.flatMap u64ToLeBytes ++ tail) (8 * j) = ws[j]! := by
  have hsplit : ws.flatMap u64ToLeBytes =
      (ws.take j).flatMap u64ToLeBytes ++ u64ToLeBytes ws[j] ++
        (ws.drop (j + 1)).flatMap u64ToLeBytes := by
    have hs : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    calc ws.flatMap u64ToLeBytes
        = (ws.take j ++ ws[j] :: ws.drop (j + 1)).flatMap u64ToLeBytes := by rw [← hs]
      _ = (ws.take j).flatMap u64ToLeBytes ++
            (u64ToLeBytes ws[j] ++ (ws.drop (j + 1)).flatMap u64ToLeBytes) := by
          rw [List.flatMap_append, List.flatMap_cons]
      _ = _ := by rw [← List.append_assoc]
  have hpreLen : ((ws.take j).flatMap u64ToLeBytes).length = 8 * j := by
    have hlen : ∀ xs : List (BitVec 64), (xs.flatMap u64ToLeBytes).length = 8 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => rw [List.flatMap_cons, List.length_append, u64ToLeBytes_length, ih,
          List.length_cons]; omega
    rw [hlen, List.length_take, Nat.min_eq_left (by omega)]
  rw [hsplit, List.append_assoc, List.append_assoc, ← hpreLen,
    ← Nat.add_zero ((ws.take j).flatMap u64ToLeBytes).length,
    bytesToU64At_drop, List.drop_left, getElem!_pos ws j hj]
  exact bytesToU64At_zero_cons8 ws[j] _

private theorem decodeOpPairs_length (bs : List UInt8) :
    (decodeOpPairs bs).length = bs.length / 16 := by
  simp only [decodeOpPairs, List.length_map, List.length_range]

public theorem opsBytes_as_array64 (opsPtr : BitVec 64) (opsBytes : List UInt8)
    (hfit : opsBytes.length < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (byteArr opsPtr opsBytes ⋆ R) m) :
    ∃ opWords : List (BitVec 64),
      opWords.length = 2 * (opsBytes.length / 16) ∧
      (∀ oi, oi < opsBytes.length / 16 →
        opWords[2 * oi]! = bytesToU64At opsBytes (16 * oi) ∧
        opWords[2 * oi + 1]! = bytesToU64At opsBytes (16 * oi + 8)) ∧
      byteArr opsPtr opsBytes =
        (array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16)))) ∧
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
  let npairs := opsBytes.length / 16
  have htake : opsBytes = opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs) :=
    (List.take_append_drop (16 * npairs) opsBytes).symm
  have htakeLen : (opsBytes.take (16 * npairs)).length = 8 * (2 * npairs) := by
    rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le _ 16)]; omega
  have hm_pre :
      (byteArr opsPtr (opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs)) ⋆ R) m :=
    htake ▸ hm
  rw [byteArr_append] at hm_pre
  have hpt : opsPtr + BitVec.ofNat 64 (opsBytes.take (16 * npairs)).length =
      opsPtr + BitVec.ofNat 64 (16 * npairs) := by
    rw [htakeLen, show 8 * (2 * npairs) = 16 * npairs by omega]
  rw [hpt] at hm_pre
  have hm1 : (byteArr opsPtr (opsBytes.take (16 * npairs)) ⋆
      (byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs)) ⋆ R)) m :=
    ek_assoc3_r hm_pre
  rcases sep_iff.mp hm1 with ⟨ml, mr, hu, hd, hl, hr⟩
  rw [byteArr_eq_bytes opsPtr _ (by rw [htakeLen]; omega)] at hl
  obtain ⟨opWords, hopLen, hopArr⟩ :=
    bytes_to_array64 (2 * npairs) htakeLen (by rw [← htakeLen]; omega) hl
  rw [array64_eq_array] at hopArr
  have hopBytes : bytes opsPtr (bytesOf (t := i64) opWords) ml := by
    rw [← array64_eq_bytes opsPtr opWords (by rw [hopLen]; omega), array64_eq_array]
    exact hopArr
  have hlenEq : (bytesOf (t := i64) opWords).length = (opsBytes.take (16 * npairs)).length := by
    rw [bytesOf_i64_length, hopLen, htakeLen]
  have heqBytes := bytes_ext_eq hlenEq (by rw [bytesOf_i64_length, hopLen]; omega) hopBytes hl
  have heqFlat : opWords.flatMap u64ToLeBytes = opsBytes.take (16 * npairs) := by
    rwa [← bytesOf_i64_flatMap_u64]
  have hopsEq : opsBytes = opWords.flatMap u64ToLeBytes ++ opsBytes.drop (16 * npairs) := by
    rw [heqFlat]; exact (List.take_append_drop _ _).symm
  have heqArr : byteArr opsPtr opsBytes =
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
    calc byteArr opsPtr opsBytes
        = byteArr opsPtr (opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs)) := by
          rw [← htake]
      _ = (byteArr opsPtr (opsBytes.take (16 * npairs)) ⋆
            byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
          rw [byteArr_append, hpt]
      _ = (array (t := i64) opsPtr opWords ⋆
            byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
          rw [byteArr_eq_bytes opsPtr _ (by rw [htakeLen]; omega), ← heqBytes,
            ← array64_eq_bytes opsPtr opWords (by rw [hopLen]; omega), array64_eq_array]
  refine ⟨opWords, hopLen, fun oi hoi => ?_, heqArr, ?_⟩
  · have h1 := flatMap_u64_bytesToU64At opWords (opsBytes.drop (16 * npairs))
      (j := 2 * oi) (by omega)
    have h2 := flatMap_u64_bytesToU64At opWords (opsBytes.drop (16 * npairs))
      (j := 2 * oi + 1) (by omega)
    rw [← hopsEq, show 8 * (2 * oi) = 16 * oi by omega] at h1
    rw [← hopsEq, show 8 * (2 * oi + 1) = 16 * oi + 8 by omega] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rw [heqArr] at hm; exact hm

public theorem opsBytes_as_array64_gen
    {enc : BitVec 64 → List UInt8}
    {dec : List UInt8 → Nat → BitVec 64}
    (_henc : ∀ x, enc x =
      (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)))
    (hdec : ∀ xs off, dec xs off =
      (List.range 8).foldl
        (fun acc i => acc |||
          (BitVec.ofNat 64 (xs.getD (off + i) 0).toNat <<< BitVec.ofNat 64 (8 * i)))
        0#64)
    (opsPtr : BitVec 64) (opsBytes : List UInt8)
    (hfit : opsBytes.length < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (byteArr opsPtr opsBytes ⋆ R) m) :
    ∃ opWords : List (BitVec 64),
      opWords.length = 2 * (opsBytes.length / 16) ∧
      (∀ oi, oi < opsBytes.length / 16 →
        opWords[2 * oi]! = dec opsBytes (16 * oi) ∧
        opWords[2 * oi + 1]! = dec opsBytes (16 * oi + 8)) ∧
      byteArr opsPtr opsBytes =
        (array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16)))) ∧
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
  obtain ⟨opWords, hLen, hGet, hEq, hMem⟩ := opsBytes_as_array64 opsPtr opsBytes hfit hm
  refine ⟨opWords, hLen, fun oi hoi => ?_, hEq, hMem⟩
  rw [hdec opsBytes (16 * oi), hdec opsBytes (16 * oi + 8)]
  exact hGet oi hoi

public theorem fi6_spec6_mem_split (bs1 bs2 : List UInt8) (n : Nat)
    (h16_2 : 16 ≤ bs2.length) (h16_n : 16 ≤ n)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) 16 ⋆
      region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
      region (FastInterp.po bs1.length bs2.length) 16 ⋆
      region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have hm0 : byteArr FastInterp.p1 (bs1 ++ bs2 ++ List.replicate n 0)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [byteArr_eq_bytes _ _
      (by simp only [List.length_append, List.length_replicate]; omega)]; rfl
  rw [byteArr_append, byteArr_append] at hm0
  have hp2 : FastInterp.p1 + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    dsimp [FastInterp.p1, FastInterp.p2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpo : FastInterp.p1 + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    dsimp [FastInterp.p1, FastInterp.po]; rw [List.length_append]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hp2, hpo] at hm0
  have hm_a : ((byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) bs2.length) ⋆
      region (FastInterp.po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    sep_mono_r (fun _ hc => by
      rw [byteArr_eq_bytes _ _ (by rw [List.length_replicate]; omega)] at hc
      simpa only [List.length_replicate] using bytes_to_region hc)
      (sep_mono (fun _ h => sep_mono_r (fun _ hb => by
        rw [byteArr_eq_bytes _ _ (by omega)] at hb; exact bytes_to_region hb) h) hm0)
  rw [region_split_eq (a := FastInterp.p2 bs1.length) (n := bs2.length) (n1 := 16)
      (n2 := bs2.length - 16) (by omega) (by omega),
    region_split_eq (a := FastInterp.po bs1.length bs2.length) (n := n) (n1 := 16)
      (n2 := n - 16) (by omega) (by omega)] at hm_a
  rw [← sep_assoc (byteArr _ _) (region _ _) (region _ _),
    ← sep_assoc (_ ⋆ region _ _) (region _ _) (region _ _)] at hm_a
  rwa [sep_emp]

/-! ## 3. Generic Prefix-Accumulator Loop Model & Index Arithmetic -/

/-- Generic prefix-accumulator trace for a 16-byte `(opcode, arg)` driver loop. -/
@[expose] public def execPrefixGen {S : Type} (s0 : S)
    (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (ops : List (BitVec 64 × BitVec 64)) : Nat → BitVec 64 × S
  | 0 => (0#64, s0)
  | k + 1 =>
    let st := execPrefixGen s0 step ops k
    if h : k < ops.length then
      let r := step st.2 (ops[k]'h).1 (ops[k]'h).2
      (execAccStep st.1 r.2 k, r.1)
    else st

public theorem execPrefixGen_succ_of_lt {S : Type} (s0 : S)
    (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (ops : List (BitVec 64 × BitVec 64)) {k : Nat} (hk : k < ops.length) :
    execPrefixGen s0 step ops (k + 1) =
      let st := execPrefixGen s0 step ops k
      let r := step st.2 (ops[k]'hk).1 (ops[k]'hk).2
      (execAccStep st.1 r.2 k, r.1) := by
  dsimp only [execPrefixGen]
  exact dite_eq_left hk

public theorem execPrefixGen_inv {S : Type} (P : S → Prop) (s0 : S)
    (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (h0 : P s0) (hstep : ∀ s c a, P s → P (step s c a).1)
    (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    P (execPrefixGen s0 step ops k).2 := by
  induction k with
  | zero => dsimp only [execPrefixGen]; exact h0
  | succ k ih =>
    dsimp only [execPrefixGen]
    by_cases hk : k < ops.length
    · rw [dite_eq_left hk]; exact hstep _ _ _ ih
    · rw [dite_eq_right hk]; exact ih

private theorem execLoopGen_drop_eq {S : Type} (s0 : S)
    (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (loop : List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → S → BitVec 64 × S)
    (hnil : ∀ oi acc s, loop [] oi acc s = (acc, s))
    (hcons : ∀ c a rest oi acc s,
      loop ((c, a) :: rest) oi acc s =
        let r := step s c a
        loop rest (oi + 1) (execAccStep acc r.2 oi) r.1)
    (ops : List (BitVec 64 × BitVec 64)) :
    ∀ n k, n + k = ops.length →
      loop (ops.drop k) k (execPrefixGen s0 step ops k).1 (execPrefixGen s0 step ops k).2 =
        execPrefixGen s0 step ops ops.length
  | 0, k, h => by
    have heq : k = ops.length := by omega
    subst heq; rw [List.drop_length, hnil]
  | n + 1, k, h => by
    have hk : k < ops.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    rcases hp : ops[k]'hk with ⟨c, a⟩
    rw [hcons]
    have hrec := execLoopGen_drop_eq s0 step loop hnil hcons ops n (k + 1) (by omega)
    rw [execPrefixGen_succ_of_lt s0 step ops hk] at hrec
    dsimp only at hrec ⊢
    simpa only [hp] using hrec

public theorem execLoopGen_eq_prefix {S : Type} (s0 : S)
    (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (loop : List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → S → BitVec 64 × S)
    (hnil : ∀ oi acc s, loop [] oi acc s = (acc, s))
    (hcons : ∀ c a rest oi acc s,
      loop ((c, a) :: rest) oi acc s =
        let r := step s c a
        loop rest (oi + 1) (execAccStep acc r.2 oi) r.1)
    (ops : List (BitVec 64 × BitVec 64)) :
    loop ops 0 0#64 s0 = execPrefixGen s0 step ops ops.length :=
  execLoopGen_drop_eq s0 step loop hnil hcons ops ops.length 0 (Nat.add_zero _)

public theorem bv64_succ_of_lt60 {oi nops : Nat} (hoi : oi < nops) (hfit : nops < 2 ^ 60) :
    (BitVec.ofNat 64 oi + 1 : BitVec 64) = BitVec.ofNat 64 (oi + 1) :=
  bv64_add_ofNat_eq (a := oi) (b := 1) (by omega)

/-! ## 4. Shared `c0_*_exec` & `c0_*_fi6` Separation-Logic Carving Harnesses -/

/-- Common outer preamble/epilogue harness for `c0_*_exec`: decodes `opsBytes` into `opWords`,
carves the 16-byte `[ow0, ow1]` result header and `(minCap - 16)`-byte active workspace, and
packages the static tail resources into an opaque frame `Rframe` with a one-shot reassembly
continuation `hFinish`. -/
public theorem exec_preamble_carve {minCap : Nat} (h16 : 16 ≤ minCap) (hCap61 : minCap < 2 ^ 61)
    {model : List UInt8 → BitVec 64 × BitVec 64}
    {opsPtr opsLen workPtr workCap : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSpec : c0ContainerExecSpec minCap model (opsPtr, opsLen, workPtr, workCap, ()) m Q X) :
    minCap ≤ workCap.toNat ∧
    ∃ (opsBytes : List UInt8) (opWords : List (BitVec 64))
      (ow0 ow1 : BitVec 64) (Rframe : Mem 64 → Prop),
      let ops := decodeOpPairs opsBytes
      (opsLen >>> 4).toNat = ops.length ∧
      ops.length < 2 ^ 60 ∧
      opWords.length = 2 * ops.length ∧
      (∀ (oi : Nat) (hoi : oi < ops.length),
         ∃ (h0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 < opWords.length)
           (h1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 < opWords.length),
           opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0 = (ops[oi]'hoi).1 ∧
           opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1 = (ops[oi]'hoi).2) ∧
      (region (workPtr + 16#64) (minCap - 16) ⋆
        array (t := i64) workPtr [ow0, ow1] ⋆
        array (t := i64) opsPtr opWords ⋆ Rframe) m ∧
      ∀ ms,
        let (acc, out2) := model opsBytes
        (region (workPtr + 16#64) (minCap - 16) ⋆
          array (t := i64) workPtr [acc, out2] ⋆
          array (t := i64) opsPtr opWords ⋆ Rframe) ms →
        Q (acc, ()) ms := by
  rcases hSpec with ⟨hMin, hworkLt, opsBytes, workRem, R, hopsLen, hopsLt, hrem, hm, hQ⟩
  refine ⟨hMin, ?_⟩
  have hm_top : (byteArr opsPtr opsBytes ⋆
      (region workPtr 16 ⋆ region (workPtr + 16#64) workRem ⋆ R)) m := by framecalc
  obtain ⟨opWords, hopLen, hopGet, heqOps, hm_ops⟩ :=
    opsBytes_as_array64 opsPtr opsBytes hopsLt hm_top
  let ops := decodeOpPairs opsBytes
  have hopsLen_eq : ops.length = opsBytes.length / 16 := decodeOpPairs_length opsBytes
  have hnops_bv : (opsLen >>> 4).toNat = ops.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hopsLen, hopsLen_eq]
  have hopsLt60 : ops.length < 2 ^ 60 := by rw [hopsLen_eq]; omega
  have hm_out16 : (region workPtr 16 ⋆ (region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m :=
    sep_cast hm_ops (by ac_rfl)
  clear hm hm_top hm_ops
  obtain ⟨outInit, houtInitLen, hm_outArr⟩ := region_to_array64_frame 2 (by decide) hm_out16
  clear hm_out16
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at houtInitLen; omega)
  have hm_arrOut : (region (workPtr + 16#64) workRem ⋆
      (array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m :=
    sep_cast hm_outArr (by ac_rfl)
  clear hm_outArr
  have hwork_sp : region (workPtr + 16#64) workRem =
      (region (workPtr + 16#64) (minCap - 16) ⋆
        region (workPtr + BitVec.ofNat 64 minCap) (workCap.toNat - minCap)) := by
    have hs := region_split_eq (a := workPtr + 16#64) (n := workRem) (n1 := minCap - 16)
      (n2 := workCap.toNat - minCap) (by omega) (by omega)
    have ha : workPtr + 16#64 + BitVec.ofNat 64 (minCap - 16) =
        workPtr + BitVec.ofNat 64 minCap := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        bv64_add_ofNat_eq (by omega), show 16 + (minCap - 16) = minCap by omega]
    rwa [ha] at hs
  rw [hwork_sp] at hm_arrOut
  let Rframe : Mem 64 → Prop :=
    region (workPtr + BitVec.ofNat 64 minCap) (workCap.toNat - minCap) ⋆
    byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
      (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
  refine ⟨opsBytes, opWords, ow0, ow1, Rframe, hnops_bv, hopsLt60,
    by rw [hopLen, ← hopsLen_eq], ?_, sep_cast hm_arrOut (by dsimp only [Rframe]; ac_rfl), ?_⟩
  · intro oi hoi
    have hoi60 : oi < 2 ^ 60 := Nat.lt_trans hoi hopsLt60
    have hoi_16 : (BitVec.ofNat 64 oi <<< 1) = BitVec.ofNat 64 (2 * oi) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hbase0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 = 2 * oi := by
      rw [hoi_16]; exact u64_ofNat_mul8_div8 (by omega)
    have hbase1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * oi + 1 := by
      rw [hoi_16, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_add_ofNat_eq (by omega)]
      exact u64_ofNat_mul8_div8 (by omega)
    have hop_lt : oi < opsBytes.length / 16 := hopsLen_eq ▸ hoi
    have h0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 < opWords.length := by
      rw [hbase0, hopLen]; omega
    have h1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 < opWords.length := by
      rw [hbase1, hopLen]; omega
    have hop_p := hopGet oi hop_lt
    have hops_oi : ops[oi]'hoi =
        (bytesToU64At opsBytes (16 * oi), bytesToU64At opsBytes (16 * oi + 8)) := by
      simp only [ops, decodeOpPairs, List.getElem_map, List.getElem_range]
    refine ⟨h0, h1, ?_, ?_⟩
    · rw [list_getElem_eq_getElem! opWords h0 hbase0, hop_p.1, hops_oi]
    · rw [list_getElem_eq_getElem! opWords h1 hbase1, hop_p.2, hops_oi]
  · intro ms hms
    apply hQ ms
    rw [heqOps, hwork_sp, ← array64_two_eq_byteArr]
    dsimp only [Rframe] at hms
    exact sep_cast hms (by ac_rfl)

private theorem slot64_region_split {hdrSz : Nat} {workPtr offTmp offData : BitVec 64}
    (hFit : hdrSz + 520 < 2 ^ 60)
    (hTmp : (16#64 : BitVec 64) + BitVec.ofNat 64 hdrSz = offTmp)
    (hData : offTmp + 8#64 = offData) :
    region (workPtr + 16#64) (hdrSz + 520) =
      (region (workPtr + 16#64) hdrSz ⋆
        region (workPtr + offTmp) 8 ⋆
        region (workPtr + offData) 512) := by
  have hs1 := region_split_eq (a := workPtr + 16#64) (n := hdrSz + 520)
    (n1 := hdrSz) (n2 := 520) (by omega) (by omega)
  have hs2 := region_split_eq (a := workPtr + offTmp) (n := 520)
    (n1 := 8) (n2 := 512) rfl (by decide)
  rw [BitVec.add_assoc, hTmp] at hs1
  rw [BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hData] at hs2
  rw [hs1, hs2, sep_assoc]

/-- Carves `(hdrSz + 8 + 512)` bytes at `workPtr + 16#64` into `(hdr0, tv0, initSlots[64])`
for single-container + `u64 tmp` drivers (`RingBuf` with `hdrSz = 32` and `BinaryHeap` with
`hdrSz = 24`). -/
public theorem exec_slot64_carve {hdrSz : Nat} {workPtr offTmp offData : BitVec 64}
    (hFit : hdrSz + 520 < 2 ^ 60)
    (hTmp : (16#64 : BitVec 64) + BitVec.ofNat 64 hdrSz = offTmp)
    (hData : offTmp + 8#64 = offData)
    {Rrest : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (workPtr + 16#64) (hdrSz + 520) ⋆ Rrest) m) :
    ∃ (hdr0 : List UInt8) (tv0 : BitVec 64) (initSlots : List (BitVec 64)),
      hdr0.length = hdrSz ∧
      initSlots.length = 64 ∧
      (bytes (workPtr + 16#64) hdr0 ⋆
        array (t := i64) (workPtr + offData) initSlots ⋆
        cell64 (workPtr + offTmp) tv0 ⋆ Rrest) m := by
  rw [slot64_region_split hFit hTmp hData] at hm
  have hm0 : (region (workPtr + 16#64) hdrSz ⋆
      (region (workPtr + offTmp) 8 ⋆ region (workPtr + offData) 512 ⋆ Rrest)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hdr0, hhdr0, hm1⟩ := region_to_bytes_frame hm0
  have hm1' : (region (workPtr + offTmp) 8 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ region (workPtr + offData) 512 ⋆ Rrest)) m :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨tv0, hm2⟩ := region8_to_cell64_frame hm1'
  have hm2' : (region (workPtr + offData) 512 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ cell64 (workPtr + offTmp) tv0 ⋆ Rrest)) m :=
    sep_cast hm2 (by ac_rfl)
  obtain ⟨initSlots, hInitLen, hm3⟩ := region_to_array64_frame 64 (by decide) hm2'
  exact ⟨hdr0, tv0, initSlots, hhdr0, hInitLen, sep_cast hm3 (by ac_rfl)⟩

/-- Reassembles `(bytes hdrFin ⋆ array slotsFin ⋆ cell64 tv)` back into
`region (workPtr + 16#64) (hdrSz + 520)` at the end of `c0_{ring,bheap}_exec`. -/
public theorem exec_slot64_epilogue {hdrSz : Nat} {workPtr offTmp offData : BitVec 64}
    (hFit : hdrSz + 520 < 2 ^ 60)
    (hTmp : (16#64 : BitVec 64) + BitVec.ofNat 64 hdrSz = offTmp)
    (hData : offTmp + 8#64 = offData)
    {hdrFin : List UInt8} (hhdr : hdrFin.length = hdrSz)
    {slotsFin : List (BitVec 64)} (hslots : slotsFin.length = 64)
    {tv : BitVec 64} {Rrest : Mem 64 → Prop} {ms : Mem 64}
    (hm : (bytes (workPtr + 16#64) hdrFin ⋆
      array (t := i64) (workPtr + offData) slotsFin ⋆
      cell64 (workPtr + offTmp) tv ⋆ Rrest) ms) :
    (region (workPtr + 16#64) (hdrSz + 520) ⋆ Rrest) ms := by
  have hreg_h : ∀ f, bytes (workPtr + 16#64) hdrFin f → region (workPtr + 16#64) hdrSz f :=
    fun _ hf => hhdr ▸ bytes_to_region hf
  have hreg_t : ∀ f, cell64 (workPtr + offTmp) tv f → region (workPtr + offTmp) 8 f := by
    intro f hf
    have hf64 : array64 (workPtr + offTmp) [tv] f := by
      rwa [array64_isArray.cons, array64_isArray.nil, sep_emp]
    exact array64_to_region_len (n := 1) rfl (by decide) hf64
  have hreg_d :
      ∀ f, array (t := i64) (workPtr + offData) slotsFin f → region (workPtr + offData) 512 f := by
    intro f hf
    have hf64 : array64 (workPtr + offData) slotsFin f := by rwa [array64_eq_array]
    rw [← show 8 * slotsFin.length = 512 by rw [hslots]]
    exact array64_to_region_len rfl (by omega) hf64
  have hm1 : (region (workPtr + 16#64) hdrSz ⋆
      (array (t := i64) (workPtr + offData) slotsFin ⋆
        cell64 (workPtr + offTmp) tv ⋆ Rrest)) ms :=
    sep_mono hreg_h (sep_cast hm (by ac_rfl))
  have hm2 : (region (workPtr + offData) 512 ⋆
      (region (workPtr + 16#64) hdrSz ⋆ cell64 (workPtr + offTmp) tv ⋆ Rrest)) ms :=
    sep_mono hreg_d (sep_cast hm1 (by ac_rfl))
  have hm3 : (region (workPtr + offTmp) 8 ⋆
      (region (workPtr + 16#64) hdrSz ⋆ region (workPtr + offData) 512 ⋆ Rrest)) ms :=
    sep_mono hreg_t (sep_cast hm2 (by ac_rfl))
  rw [slot64_region_split hFit hTmp hData]
  exact sep_cast hm3 (by ac_rfl)

/-- Four-way workspace decomposition for `c0_bitset_exec` (`112 = 24 + 24 + 32 + 32`). -/
public theorem exec_dual_bitset_split (workPtr : BitVec 64) :
    region (workPtr + 16#64) 112 =
      (region (workPtr + 16#64) 24 ⋆
        region (workPtr + 40#64) 24 ⋆
        region (workPtr + 64#64) 32 ⋆
        region (workPtr + 96#64) 32) := by
  have hs1 := region_split_eq (a := workPtr + 16#64) (n := 112) (n1 := 24) (n2 := 88)
    rfl (by decide)
  have hs2 := region_split_eq (a := workPtr + 40#64) (n := 88) (n1 := 24) (n2 := 64)
    rfl (by decide)
  have hs3 := region_split_eq (a := workPtr + 64#64) (n := 64) (n1 := 32) (n2 := 32)
    rfl (by decide)
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 24 = 40#64 from rfl] at hs1
  rw [BitVec.add_assoc, show (40#64 : BitVec 64) + BitVec.ofNat 64 24 = 64#64 from rfl] at hs2
  rw [BitVec.add_assoc, show (64#64 : BitVec 64) + BitVec.ofNat 64 32 = 96#64 from rfl] at hs3
  rw [hs1, hs2, hs3]
  simp only [sep_assoc]

/-- Carves the post-`c0_*_exec` memory inside `c0_*_fi6` into two 2-element `u64` arrays at `p2`
and `po` plus an opaque frame `Rf`, and returns a one-shot continuation `hOut`. -/
public theorem fi6_copy_carve {p1 p2 po : BitVec 64} {opsBytes : List UInt8}
    {workRem outTail : Nat} {res : BitVec 64 × BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (byteArr p1 opsBytes ⋆
      byteArr p2 (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      region (p2 + 16#64) workRem ⋆
      (region po 16 ⋆ region (po + 16#64) outTail ⋆ R)) m1) :
    ∃ (ow0 ow1 : BitVec 64) (Rf : Mem 64 → Prop),
      (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [ow0, ow1] ⋆ Rf) m1 ∧
      ∀ m',
        (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [res.1, res.2] ⋆ Rf) m' →
        (byteArr p1 opsBytes ⋆
          byteArr p2 (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
          region (p2 + 16#64) workRem ⋆
          byteArr po (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
          region (po + 16#64) outTail ⋆ R) m' := by
  let Rf : Mem 64 → Prop :=
    byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆ region (po + 16#64) outTail ⋆ R
  have hm1' : (region po 16 ⋆ (array (t := i64) p2 [res.1, res.2] ⋆ Rf)) m1 := by
    rw [← array64_two_eq_byteArr] at hm1
    exact sep_cast hm1 (by dsimp only [Rf]; ac_rfl)
  obtain ⟨outInit, houtLen, hm2⟩ := region_to_array64_frame 2 (by decide) hm1'
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at houtLen; omega)
  refine ⟨ow0, ow1, Rf, sep_cast hm2 (by ac_rfl), fun m' hm' => ?_⟩
  rw [array64_two_eq_byteArr p2 res.1 res.2, array64_two_eq_byteArr po res.1 res.2] at hm'
  exact sep_cast hm' (by dsimp only [Rf]; ac_rfl)

/-! ## 5. Shared `QbeCallSpec` (`NativeProc`) & `FastInterp.Spec6At` Harness -/

/-- Generic `QbeCallSpec` proof for any `c0_*_exec` container entrypoint. -/
public theorem containerExecCallSpec (minCap : Nat) (h16 : 16 ≤ minCap) (hCapFit : minCap < 2 ^ 61)
    (model : List UInt8 → BitVec 64 × BitVec 64)
    (U : Native.QbeUnit) (fn : Fn)
    (hMem : fn ∈ U.mod.fns)
    (hAs : fn.as = [i64, i64, i64, i64])
    (hRs : fn.rs = [i64])
    {abi : Native.NativeAbi}
    (habi : abi =
      Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[minCap] #[(0, 16)])
    {dom : Native.NativeDom}
    (hdomDef : ∀ ins, dom ins =
      (decide (ins.size = 1) && Native.nativeArenaDom abi Native.maxNativeArenaBytes ins))
    {post : Native.NativePost}
    (hpostDef : ∀ ins obs, post ins obs ↔
      (let res := model (ins.getD 0 [])
       obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]))
    (hHas : U.env.Has fn.name (c0ContainerExecSpec minCap model)) :
    Native.QbeCallSpec U fn.name abi dom post := by
  cases fn with | mk fnName fnAs fnRs fnBody =>
  dsimp only at hAs hRs hHas ⊢
  subst hAs; subst hRs; subst habi
  have hWfOuts :
      (Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0]
        #[minCap] #[(0, 16)]).outsWellFormed = true := by
    change (decide (16 ≤ minCap) && true) = true
    rw [decide_eq_true h16]
    rfl
  refine Native.QbeCallSpec.ofIn ⟨⟨_, hMem, rfl⟩, hWfOuts, ?_, ?_⟩
  · intro ins hdom
    rw [hdomDef, Bool.and_eq_true] at hdom
    exact hdom.2
  · intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m hm
    rw [hdomDef, Bool.and_eq_true, decide_eq_true_eq] at hdom
    rcases hin with ⟨hinLen, hinGet⟩; rcases hscr with ⟨hscrLen, hscrGet⟩
    have hlen1 : inBufs.length = 1 := hinLen.trans hdom.1
    have hlenS : scrBufs.length = 1 := hscrLen
    rcases inBufs with _ | ⟨⟨pOps, bOps⟩, _ | _⟩ <;>
      try (simp only [List.length_nil, List.length_cons] at hlen1; omega)
    rcases scrBufs with _ | ⟨⟨pWork, bWork⟩, _ | _⟩ <;>
      try (simp only [List.length_nil, List.length_cons] at hlenS; omega)
    have hbOps : bOps = ins[0] := hinGet 0 (by omega)
    have hOpsD : ins.getD 0 [] = bOps := by
      rw [Array.getD, dite_eq_left (by omega)]; exact hbOps.symm
    have hbWork : bWork = List.replicate minCap 0 := by
      dsimp only [Native.NativeAbi.ofArgs] at hscrGet
      exact hscrGet 0 (by show 0 < 1; omega)
    have hWorkNw : pWork.toNat + bWork.length < 2 ^ 64 := hnwScr (pWork, bWork) List.mem_cons_self
    have hOpsNw : pOps.toNat + bOps.length < 2 ^ 64 := hnwIn (pOps, bOps) List.mem_cons_self
    dsimp only [Native.arenaMem] at hm
    rw [sep_emp, sep_emp] at hm
    dsimp only [Native.NativeAbi.ofArgs, Native.nativeArgs, Native.evalNativeArg, Native.nativeSig,
      Array.toList, List.toArray, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.map]
    have hm1 :
        (byteArr pOps bOps ⋆ region pWork 16 ⋆
          region (pWork + 16#64) (minCap - 16) ⋆ emp) m := by
      have h1 : (bytes pOps bOps ⋆ region pWork minCap) m :=
        sep_mono_r (fun _ hb => ⟨bWork, by rw [hbWork, List.length_replicate], hb.symm⟩) hm
      rw [← byteArr_eq_bytes pOps bOps (by omega),
        region_split_eq (a := pWork) (n1 := 16) (n2 := minCap - 16) (n := minCap)
          (by omega) (by omega)] at h1
      framecalc
    refine hHas _ m _ _ ?_
    have hlen_fit : bOps.length < 2 ^ 64 := by omega
    have hlen_bv : bOps.length = (BitVec.ofNat 64 bOps.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_fit]
    have hlen_w : (BitVec.ofNat 64 bWork.length).toNat = minCap := by
      rw [hbWork, List.length_replicate, bv64_toNat_of_lt61 hCapFit]
    refine ⟨by rw [hlen_w]; exact Nat.le_refl _, by rw [hlen_w]; omega, bOps, minCap - 16, emp,
      hlen_bv, hlen_fit, by rw [hlen_w], hm1, fun (m' : Mem 64) hm' => ?_⟩
    let res := model bOps
    have hm'_f : (byteArr pWork (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
        (byteArr pOps bOps ⋆ region (pWork + 16#64) (minCap - 16) ⋆ emp)) m' := by
      dsimp only [res]; framecalc
    have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
      rw [List.length_append, u64ToLeBytes_length, u64ToLeBytes_length]; omega
    have hload : m'.loadBytes pWork 16 = some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
      loadBytes_of_byteArr_sep hlen16 hm'_f
    refine ⟨#[u64ToLeBytes res.1 ++ u64ToLeBytes res.2],
      Native.ArenaReadsOuts.singleton (j := 0) (len := 16) hload, ?_⟩
    rw [hpostDef, hOpsD]
    exact ⟨rfl, rfl⟩

/-- Generic `FastInterp.Spec6At` proof for any `c0_*_fi6` 6-argument container wrapper. -/
public theorem containerFi6Spec6_of (minCap : Nat) (h16Cap : 16 ≤ minCap)
    (model : List UInt8 → BitVec 64 × BitVec 64)
    {mod : LeanQbe.T.Module} {env : Env}
    (fi6Fn : Fn)
    (hAs : fi6Fn.as = [i64, i64, i64, i64, i64, i64])
    (hRs : fi6Fn.rs = [i64])
    (pre : List UInt8 → List UInt8 → Nat → Prop)
    (hpre : ∀ bs1 bs2 n, pre bs1 bs2 n → minCap ≤ bs2.length ∧ 16 ≤ n)
    (post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop)
    (hpost : ∀ bs1 bs2 n rc m',
      (let res := model bs1
       rc = res.1 ∧
         m'.loadBytes (FastInterp.po bs1.length bs2.length) 16 =
           some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)) →
      post bs1 bs2 n rc m')
    (hFi6Wp : ∀ (xs : Tup Val fi6Fn.as) (m : Mem 64) (Q : Post fi6Fn.rs) (X : XPost),
      c0ContainerFi6Spec minCap model (hAs ▸ xs) m (hRs ▸ Q) X →
      Func.wp (Env.ofModule mod env) fi6Fn.body xs m Q X) :
    FastInterp.Spec6At env mod fi6Fn pre post := by
  cases fi6Fn with | mk fnName fnAs fnRs fnBody =>
  dsimp only at hAs hRs hFi6Wp ⊢
  subst hAs; subst hRs
  refine FastInterp.Spec6At.mk ⟨rfl, rfl⟩ fun bs1 bs2 n hPre hfit => ?_
  rcases hpre bs1 bs2 n hPre with ⟨hCap, h16⟩
  have hm1 := fi6_spec6_mem_split bs1 bs2 n (Nat.le_trans h16Cap hCap) h16 hfit
  refine hFi6Wp _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  have htoNat (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  refine ⟨by rw [htoNat _ (by omega)]; exact hCap, by rw [htoNat _ (by omega)]; omega,
    by rw [htoNat _ (by omega)]; exact h16, by rw [htoNat _ (by omega)]; omega,
    bs1, bs2.length - 16, n - 16, emp, (htoNat _ (by omega)).symm, by omega,
    by rw [htoNat _ (by omega)], by rw [htoNat _ (by omega)], hm1, ?_⟩
  intro (m' : Mem 64) hm'
  let res := model bs1
  have hm'_f : (byteArr (FastInterp.po bs1.length bs2.length)
        (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      (byteArr FastInterp.p1 bs1 ⋆
       byteArr (FastInterp.p2 bs1.length) (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
       region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
       region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)) m' := by
    dsimp only [res]; framecalc
  have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
    rw [List.length_append, u64ToLeBytes_length, u64ToLeBytes_length]; omega
  have hload : Mem.loadBytes m' (FastInterp.po bs1.length bs2.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
    loadBytes_of_byteArr_sep hlen16 hm'_f
  exact hpost bs1 bs2 n res.1 m' ⟨rfl, hload⟩

end LeanQbe.T.Std.Containers.Proofs.ExecKit
