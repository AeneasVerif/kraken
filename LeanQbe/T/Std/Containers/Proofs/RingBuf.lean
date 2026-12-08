/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.RingBuf
public import LeanQbe.T.Std.Containers.Spec.RingBuf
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
# `C0RingBuf` WP Proofs, `ModuleOk`, `NativeProc`, `Spec6At` (`Std/Containers/Proofs/RingBuf.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) weakest-precondition proofs for all
14 functions of `c0RingBufMod`, plus `c0RingBufMod_moduleOk`, `c0RingBufUnit`,
`c0RingBufExecProc` (`NativeProc`), and `c0RingFi6Spec6` (`Spec6At`).
Also exports shared byte/array/ops/`Spec6At` layout helpers reused by `Proofs.BinaryHeap`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.RingBuf

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.RingBuf
open LeanQbe.T.Std.Containers.Spec.RingBuf

public section

/-! ## 1. Shared Byte, Opcode-Array, `loadBytes`, & `Spec6At` Layout Helpers -/

theorem u64_ofNat_mul8_div8 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64), Nat.mul_div_cancel _ (by omega)]

theorem list_getElem_eq_getElem! {α : Type _} [Inhabited α] (xs : List α)
    {i j : Nat} (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]! := by
  subst heq; exact (getElem!_pos xs i hi).symm

theorem bv64_mul8_ofNat_eq {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64), Nat.mod_eq_of_lt hk, Nat.mul_comm]

theorem bv64_add_ofNat_eq {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hab]

theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt (by omega)]; exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

theorem region_to_bytes_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hbs, rfl⟩, hm2⟩
  exact ⟨bs, hbs, sep_iff.mpr ⟨_, m2, hu, hd, rfl, hm2⟩⟩

theorem region_to_array64_frame {a : BitVec 64} (k : Nat) (hk : 8 * k < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  obtain ⟨xs, hxsLen, hxsArr⟩ := region_to_word8Array k (Nat.le_of_lt hk) hm1
  rw [← array64_eq_word8Array, array64_eq_array] at hxsArr
  exact ⟨xs, hxsLen, sep_iff.mpr ⟨m1, m2, hu, hd, hxsArr, hm2⟩⟩

theorem region8_to_cell64_frame {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  obtain ⟨xs, hxsLen, hm1⟩ := region_to_array64_frame 1 (by decide) hm
  rcases xs with _ | ⟨v, _ | _⟩ <;> try (simp at hxsLen; done)
  refine ⟨v, ?_⟩
  rwa [← array64_eq_array, array64_isArray.cons, array64_isArray.nil, sep_emp] at hm1

theorem array64_split_idx (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length) :
    array64 a xs =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) xs[k] ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_mul a xs k hk

theorem array64_set_idx (a : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64)
    (k : Nat) (hk : k < xs.length) :
    array64 a (xs.set k v) =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) v ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_replace_mul a xs v k hk

theorem region8_to_cell64 {a : BitVec 64} {m : Mem 64} (hm : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨xs, hxLen, hxArr⟩ := region_to_word8Array 1 (by decide) hm
  rcases xs with _ | ⟨v, _ | _⟩ <;> try (simp at hxLen; done)
  refine ⟨v, ?_⟩
  rwa [← array64_eq_word8Array, array64_isArray.cons, array64_isArray.nil, sep_emp] at hxArr

theorem bytes_ext_eq {a : BitVec 64} {xs ys : List UInt8} {m : Mem 64}
    (hlen : xs.length = ys.length) (hfit : xs.length ≤ 2 ^ 64)
    (hx : bytes a xs m) (hy : bytes a ys m) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hl1 := load_bytes_at (base := a) (bs := xs) (i := i) (R := emp) (m := m)
    hi1 hfit (by simpa [sep_emp] using hx)
  have hl2 := load_bytes_at (base := a) (bs := ys) (i := i) (R := emp) (m := m)
    hi2 (hlen ▸ hfit) (by simpa [sep_emp] using hy)
  rw [hl1, Option.some.injEq] at hl2
  have hmod := congrArg BitVec.toNat hl2
  have hx8 : xs[i].toNat < 2 ^ 8 := xs[i].toNat_lt
  have hy8 : ys[i].toNat < 2 ^ 8 := ys[i].toNat_lt
  simp only [BitVec.toNat_ofNat] at hmod
  rw [Nat.mod_eq_of_lt hx8, Nat.mod_eq_of_lt hy8] at hmod
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
    rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]; exact hmod))

theorem loadBytes_of_byteArr_sep {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length < 2 ^ 64)
    (hm : (byteArr a bs ⋆ R) m) : m.loadBytes a bs.length = some bs := by
  rw [byteArr_eq_At a bs (by omega)] at hm
  exact Mem.loadBytes_sep bs a bs.length R m hm rfl (by omega)

private theorem u64Le_eq_intToBytes_aux (n : Nat) :
    Int.toBytes 8 (n : Int) =
      (List.range 8).map (fun i => UInt8.ofNat ((n / 2 ^ (8 * i)) % 256)) := by
  apply List.ext_getElem (by rw [Int.toBytes_length]; simp)
  intro i hi _
  have hi8 : i < 8 := by rwa [Int.toBytes_length] at hi
  simp only [Int.toBytes, Int.take, List.getElem_map, List.getElem_range]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact congrArg UInt8.ofNat (by omega)

theorem u64Le_eq_bytesOf1 (x : BitVec 64) :
    (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)) =
      bytesOf (t := i64) [x] := by
  have h1 : bytesOf (t := i64) [x] = Int.toBytes 8 x.toInt := by
    simp only [bytesOf, toBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show i64.bytes = 8 from rfl]
    rw [show (8 * i64.bytes : Nat) = 64 from rfl, BitVec.setWidth_eq, BitVec.toInt_eq_toNat_bmod]
  have hmod : Int.toBytes 8 x.toInt = Int.toBytes 8 (x.toNat : Int) := by
    have hx := x.isLt
    by_cases h : x.toNat < 2 ^ 63
    · have : x.toInt = (x.toNat : Int) := by simp [BitVec.toInt]; omega
      rw [this]
    · have : x.toInt = (x.toNat : Int) - 2 ^ 64 := by simp [BitVec.toInt]; omega
      rw [← Int.toBytes_emod (x := x.toInt), ← Int.toBytes_emod (x := (x.toNat : Int)), this]
      have htake : ((x.toNat : Int) - 2 ^ 64).take (8 * 8) = (x.toNat : Int).take (8 * 8) := by
        simp only [Int.take]; omega
      rw [htake]
  rw [h1, hmod, u64Le_eq_intToBytes_aux]
  symm
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  have hsh : x >>> BitVec.ofNat 64 (8 * i) = x >>> (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64)]
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem array64_two_eq_byteArr_gen {enc : BitVec 64 → List UInt8}
    (henc : ∀ x, enc x =
      (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)))
    (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (enc a ++ enc b) := by
  have henc1 : ∀ x, enc x = bytesOf (t := i64) [x] := fun x =>
    (henc x).trans (u64Le_eq_bytesOf1 x)
  have hlen : ∀ x, (enc x).length = 8 := fun x => by rw [henc]; simp
  rw [byteArr_append, hlen a, byteArr_eq_bytes p _ (by rw [hlen]; omega),
    byteArr_eq_bytes (p + 8#64) _ (by rw [hlen]; omega),
    henc1 a, henc1 b,
    ← array64_eq_bytes p [a] (by simp), ← array64_eq_bytes (p + 8#64) [b] (by simp),
    array64_eq_array, array64_eq_array]
  change array (t := i64) p ([a] ++ [b]) = _
  rw [array_append (t := i64) p [a] [b], List.length_singleton, Nat.mul_one,
    show i64.bytes = 8 from rfl]

private theorem u8_testBit_shift (x : BitVec 64) {k j : Nat} (hk : k < 8) (hj : j < 64) :
    (BitVec.ofNat 64 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) <<<
      BitVec.ofNat 64 (8 * k)).getLsbD j =
      (decide (j / 8 = k) && x.getLsbD j) := by
  have hshR : x >>> BitVec.ofNat 64 (8 * k) = x >>> (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
  have hshL : ∀ y : BitVec 64, y <<< BitVec.ofNat 64 (8 * k) = y <<< (8 * k) := by
    intro y; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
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
    · simp [hlt8, show j / 8 ≠ k by omega]
  · simp [hle, show j / 8 ≠ k by omega]

theorem opsBytes_as_array64_gen
    {enc : BitVec 64 → List UInt8}
    {dec : List UInt8 → Nat → BitVec 64}
    (henc : ∀ x, enc x =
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
  have henc1 : ∀ x, enc x = bytesOf (t := i64) [x] := fun x =>
    (henc x).trans (u64Le_eq_bytesOf1 x)
  have hencLen : ∀ x, (enc x).length = 8 := fun x => by rw [henc]; simp
  have hflat : ∀ ws : List (BitVec 64), bytesOf (t := i64) ws = ws.flatMap enc := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hcons : bytesOf (t := i64) (w :: ws) =
          bytesOf (t := i64) [w] ++ bytesOf (t := i64) ws := by simp [bytesOf]
      rw [hcons, List.flatMap_cons, ← henc1 w, ih]
  have hdec0 : ∀ x rest, dec (enc x ++ rest) 0 = x := by
    intro x rest
    have hget : ∀ k, k < 8 → ((enc x ++ rest).getD (0 + k) 0).toNat =
        (x >>> BitVec.ofNat 64 (8 * k)).toNat % 256 := by
      intro k hk
      rw [Nat.zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hencLen]; exact hk),
        List.getElem?_eq_getElem (by rw [hencLen]; exact hk), Option.getD_some]
      simp only [henc, List.getElem_map, List.getElem_range]
      have hbv : UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) =
          UInt8.ofBitVec (BitVec.ofNat 8 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256)) := rfl
      rw [hbv, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    simp only [hdec, List.range_succ, List.range_zero, List.foldl_append,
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
    have hdiv : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
        j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
    rcases hdiv with h | h | h | h | h | h | h | h <;> simp [h]
  have hdecDrop : ∀ xs a b, dec xs (a + b) = dec (xs.drop a) b := by
    intro xs a b
    have hget : ∀ i, xs.getD (a + b + i) 0 = (xs.drop a).getD (b + i) 0 := by
      intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
    simp only [hdec, hget]
  have hflatDec : ∀ (ws : List (BitVec 64)) (tail : List UInt8) {j : Nat},
      j < ws.length → dec (ws.flatMap enc ++ tail) (8 * j) = ws[j]! := by
    intro ws tail j hj
    have hsplit : ws.flatMap enc =
        (ws.take j).flatMap enc ++ (enc ws[j] ++ (ws.drop (j + 1)).flatMap enc) := by
      have hs : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
        rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
      calc ws.flatMap enc
          = (ws.take j ++ ws[j] :: ws.drop (j + 1)).flatMap enc := by rw [← hs]
        _ = (ws.take j).flatMap enc ++ (enc ws[j] ++ (ws.drop (j + 1)).flatMap enc) := by
            rw [List.flatMap_append, List.flatMap_cons]
    have hpreLen : ((ws.take j).flatMap enc).length = 8 * j := by
      have hlen : ∀ xs : List (BitVec 64), (xs.flatMap enc).length = 8 * xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp [hencLen, ih]; omega
      rw [hlen, List.length_take, Nat.min_eq_left (by omega)]
    rw [hsplit, List.append_assoc, List.append_assoc, ← hpreLen,
      ← Nat.add_zero ((ws.take j).flatMap enc).length,
      hdecDrop, List.drop_left, getElem!_pos ws j hj]
    exact hdec0 ws[j] _
  let npairs := opsBytes.length / 16
  have htake : opsBytes = opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs) :=
    (List.take_append_drop (16 * npairs) opsBytes).symm
  have htakeLen : (opsBytes.take (16 * npairs)).length = 8 * (2 * npairs) := by
    simp [npairs]; omega
  have hm_pre : (byteArr opsPtr (opsBytes.take (16 * npairs) ++
      opsBytes.drop (16 * npairs)) ⋆ R) m := htake ▸ hm
  rw [byteArr_append] at hm_pre
  have hpt : opsPtr + BitVec.ofNat 64 (opsBytes.take (16 * npairs)).length =
      opsPtr + BitVec.ofNat 64 (16 * npairs) := by
    rw [htakeLen, show 8 * (2 * npairs) = 16 * npairs by omega]
  rw [hpt] at hm_pre
  have hm1 : (byteArr opsPtr (opsBytes.take (16 * npairs)) ⋆
      (byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs)) ⋆ R)) m :=
    sep_cast hm_pre (by ac_rfl)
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
  have heqFlat : opWords.flatMap enc = opsBytes.take (16 * npairs) := by
    rwa [← hflat]
  have hopsEq : opsBytes = opWords.flatMap enc ++ opsBytes.drop (16 * npairs) := by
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
  · have h1 := hflatDec opWords (opsBytes.drop (16 * npairs)) (j := 2 * oi) (by omega)
    have h2 := hflatDec opWords (opsBytes.drop (16 * npairs)) (j := 2 * oi + 1) (by omega)
    rw [← hopsEq, show 8 * (2 * oi) = 16 * oi by omega] at h1
    rw [← hopsEq, show 8 * (2 * oi + 1) = 16 * oi + 8 by omega] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rw [heqArr] at hm; exact hm

theorem fi6_spec6_mem_split (bs1 bs2 : List UInt8) (n : Nat)
    (h16_2 : 16 ≤ bs2.length) (h16_n : 16 ≤ n)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) 16 ⋆
      region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
      region (FastInterp.po bs1.length bs2.length) 16 ⋆
      region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have hm0 : byteArr FastInterp.p1 (bs1 ++ bs2 ++ List.replicate n 0)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [byteArr_eq_bytes _ _ (by simp [List.length_append, List.length_replicate]; omega)]; rfl
  rw [byteArr_append, byteArr_append] at hm0
  have hp2 : FastInterp.p1 + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    dsimp [FastInterp.p1, FastInterp.p2]; apply BitVec.eq_of_toNat_eq; simp
  have hpo : FastInterp.p1 + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    dsimp [FastInterp.p1, FastInterp.po]; rw [List.length_append]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hp2, hpo] at hm0
  have hm_a : ((byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) bs2.length) ⋆
      region (FastInterp.po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    sep_mono_r (fun _ hc => by
      rw [byteArr_eq_bytes _ _ (by rw [List.length_replicate]; omega)] at hc
      simpa [List.length_replicate] using bytes_to_region hc)
      (sep_mono (fun _ h => sep_mono_r (fun _ hb => by
        rw [byteArr_eq_bytes _ _ (by omega)] at hb; exact bytes_to_region hb) h) hm0)
  rw [region_split_eq (a := FastInterp.p2 bs1.length) (n := bs2.length) (n1 := 16)
      (n2 := bs2.length - 16) (by omega) (by omega),
    region_split_eq (a := FastInterp.po bs1.length bs2.length) (n := n) (n1 := 16)
      (n2 := n - 16) (by omega) (by omega)] at hm_a
  framecalc

end

/-! ## 2. `RingBuf.At` Frame Helpers & Primitives (`c0_ring_init` .. `c0_ring_pop_back`) -/

private theorem u64ToLeBytes_length (x : BitVec 64) : (u64ToLeBytes x).length = 8 := by
  simp [u64ToLeBytes]

private theorem ringBuf_at_elim {pR pData : BitVec 64} {q : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (RingBuf.At pR pData q cap ⋆ R) m) :
    ∃ (head : Nat) (slots : List (BitVec 64)),
      RingBuf.Wf cap head q.length slots ∧
      q = ringView slots head q.length ∧
      (bytes pR ({ data := pData
                 , cap := BitVec.ofNat 64 cap
                 , head := BitVec.ofNat 64 head
                 , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hd, ⟨head, slots, hwf, hq, hm1⟩, hm2⟩
  exact ⟨head, slots, hwf, hq, sep_cast (sep_iff.mpr ⟨m1, m2, hun, hd, hm1, hm2⟩) (by ac_rfl)⟩

private theorem ringBuf_at_cell_elim {pR pData pOut oldOut : BitVec 64}
    {q : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m) :
    ∃ (head : Nat) (slots : List (BitVec 64)),
      RingBuf.Wf cap head q.length slots ∧
      q = ringView slots head q.length ∧
      (bytes pR ({ data := pData
                 , cap := BitVec.ofNat 64 cap
                 , head := BitVec.ofNat 64 head
                 , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots ⋆ cell64 pOut oldOut ⋆ R) m := by
  obtain ⟨head, slots, hwf, hq, hm1⟩ :=
    ringBuf_at_elim (R := cell64 pOut oldOut ⋆ R) (sep_cast hm (by ac_rfl))
  exact ⟨head, slots, hwf, hq, sep_cast hm1 (by ac_rfl)⟩

private theorem ringBuf_at_intro {pR pData : BitVec 64} {q : List (BitVec 64)} {cap head : Nat}
    {slots : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : RingBuf.Wf cap head q.length slots) (hq : q = ringView slots head q.length)
    (hm : (bytes pR ({ data := pData
                      , cap := BitVec.ofNat 64 cap
                      , head := BitVec.ofNat 64 head
                      , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
      array (t := i64) pData slots ⋆ R) m) :
    (RingBuf.At pR pData q cap ⋆ R) m := by
  have hm' :
      ((bytes pR ({ data := pData
                   , cap := BitVec.ofNat 64 cap
                   , head := BitVec.ofNat 64 head
                   , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rcases sep_iff.mp hm' with ⟨m1, m2, hun, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hun, hd, ⟨head, slots, hwf, hq, hm1⟩, hm2⟩

private theorem wf_head_lt {cap head len : Nat} {slots : List (BitVec 64)}
    (hwf : RingBuf.Wf cap head len slots) (hpos : 0 < cap) : head < cap := by
  have h := hwf.2.2.2
  rw [ite_eq_right (by omega)] at h
  exact h

private theorem bv64_toNat_of_lt61 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem c0_ring_init_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_init.as) (m : Mem 64)
      (Q : Post c0_ring_init.rs) (X : XPost),
    c0RingInitSpec xs m Q X → Func.wp Γ c0_ring_init.body xs m Q X := by
  dsimp only [c0_ring_init]
  rintro ⟨pR, pData, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0RingInitSpec] at hSpec
  rcases hSpec with ⟨hlt61, hdr0, initSlots, R, hLen0, hInitLen, hm0, hQ⟩
  have hm_reg : (region pR C0RingBuf.sizeof ⋆ (array (t := i64) pData initSlots ⋆ R)) m := by
    have hm1 : (bytes pR hdr0 ⋆ (array (t := i64) pData initSlots ⋆ R)) m :=
      sep_cast hm0 (by ac_rfl)
    have h2 := sep_mono (fun _ h => bytes_to_region h) hm1
    rwa [hLen0] at h2
  obtain ⟨s0, hm_s0⟩ := C0RingBuf.of_region_frame hm_reg
  clear hm0 hm_reg
  have hcap_eq : BitVec.ofNat 64 cap.toNat = cap := by simp
  unfold Func.wp c0_ring_init_body
  sym =>
    fsteps
    ftactic =>
      refine ringBuf_at_intro (head := 0) (slots := initSlots)
        ⟨hlt61, hInitLen, Nat.zero_le _, by split <;> omega⟩ (by unfold ringView; simp) ?_
      rw [hcap_eq]; simp only [List.length_nil]; framecalc

theorem c0_ring_clear_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_clear.as) (m : Mem 64)
      (Q : Post c0_ring_clear.rs) (X : XPost),
    c0RingClearSpec xs m Q X → Func.wp Γ c0_ring_clear.body xs m Q X := by
  dsimp only [c0_ring_clear]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_clear_body
  sym =>
    fsteps
    ftactic =>
      refine ringBuf_at_intro (head := 0) (slots := slots)
        ⟨hwf.1, hwf.2.1, Nat.zero_le _, by split <;> omega⟩ (by unfold ringView; simp) ?_
      simp only [List.length_nil]; framecalc

theorem c0_ring_len_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_len.as) (m : Mem 64)
      (Q : Post c0_ring_len.rs) (X : XPost),
    c0RingLenSpec xs m Q X → Func.wp Γ c0_ring_len.body xs m Q X := by
  dsimp only [c0_ring_len]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_len_body
  sym =>
    fsteps
    ftactic => exact hm_at

theorem c0_ring_cap_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_cap.as) (m : Mem 64)
      (Q : Post c0_ring_cap.rs) (X : XPost),
    c0RingCapSpec xs m Q X → Func.wp Γ c0_ring_cap.body xs m Q X := by
  dsimp only [c0_ring_cap]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_cap_body
  sym =>
    fsteps
    ftactic => exact hm_at

theorem c0_ring_empty_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_empty.as) (m : Mem 64)
      (Q : Post c0_ring_empty.rs) (X : XPost),
    c0RingEmptySpec xs m Q X → Func.wp Γ c0_ring_empty.body xs m Q X := by
  dsimp only [c0_ring_empty]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.1; have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_empty_body
  by_cases hemp : q.length = 0
  · simp only [hemp, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; have := hemp; rw [this] at *; omega)
        | exact hm_at
  · have hnz : BitVec.ofNat 64 q.length ≠ 0#64 := by
      intro h; apply hemp
      have ht := congrArg BitVec.toNat h
      rw [bv64_toNat_of_lt61 hlen61] at ht; exact ht
    simp only [mt beq_iff_eq.mp hemp, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; exact hnz ‹_›)
        | exact hm_at

theorem c0_ring_full_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_full.as) (m : Mem 64)
      (Q : Post c0_ring_full.rs) (X : XPost),
    c0RingFullSpec xs m Q X → Func.wp Γ c0_ring_full.body xs m Q X := by
  dsimp only [c0_ring_full]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_full_body
  by_cases hfull : cap ≤ q.length
  · simp only [hfull, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at
  · simp only [hfull, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_push_back_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_push_back.as) (m : Mem 64)
      (Q : Post c0_ring_push_back.rs) (X : XPost),
    c0RingPushBackSpec xs m Q X → Func.wp Γ c0_ring_push_back.body xs m Q X := by
  dsimp only [c0_ring_push_back]
  rintro ⟨pR, val, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_push_back_body
  by_cases hok : q.length < cap
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    have hpos : 0 < cap := by omega
    have hhead : head < cap := wf_head_lt hwf hpos
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length < slots.length := by rw [hwf.2.1]; exact hok
    have hphys_s : ringPhysIdx cap head q.length < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead hok
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hlen1_eq : BitVec.ofNat 64 q.length + 1#64 = BitVec.ofNat 64 (q.length + 1) :=
      bv64_add_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head q.length) hphys_s]
      at hm
    by_cases hrem : q.length < cap - head
    · have hphys_val : ringPhysIdx cap head q.length = head + q.length := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (BitVec.ofNat 64 head + BitVec.ofNat 64 q.length) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head q.length) := by
        rw [hphys_val, bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hrem_lt] at *;
             omega)
          | (rename_i m' hm'
             dsimp only at hm'
             refine ringBuf_at_intro (head := head)
               (slots := slots.set (ringPhysIdx cap head q.length) val)
               ⟨hwf.1, by simp [hwf.2.1], by simp; omega, hwf.2.2.2⟩ ?_ ?_
             · rw [List.length_append, List.length_singleton]
               conv => lhs; rw [hq]
               have hpb := (ringView_push_back val hhead_s hlen_s).symm
               rwa [hwf.2.1] at hpb
             · simp only [List.length_append, List.length_singleton]
               rw [hlen1_eq] at hm'
               have hback := array64_set_idx pData slots val (ringPhysIdx cap head q.length) hphys_s
               rw [← hmul_eq] at hback
               rw [← array64_eq_array, hback]; framecalc)
    · have hphys_val : ringPhysIdx cap head q.length = q.length - (cap - head) := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (BitVec.ofNat 64 q.length - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head q.length) := by
        rw [hphys_val, bv64_sub_ofNat_eq (by omega) (by omega), bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hrem_lt] at *;
             omega)
          | (rename_i m' hm'
             dsimp only at hm'
             refine ringBuf_at_intro (head := head)
               (slots := slots.set (ringPhysIdx cap head q.length) val)
               ⟨hwf.1, by simp [hwf.2.1], by simp; omega, hwf.2.2.2⟩ ?_ ?_
             · rw [List.length_append, List.length_singleton]
               conv => lhs; rw [hq]
               have hpb := (ringView_push_back val hhead_s hlen_s).symm
               rwa [hwf.2.1] at hpb
             · simp only [List.length_append, List.length_singleton]
               simp only [hlen1_eq] at hm'
               have hback := array64_set_idx pData slots val (ringPhysIdx cap head q.length) hphys_s
               rw [← hmul_eq] at hback
               rw [← array64_eq_array, hback]; framecalc)
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_pop_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_pop_front.as) (m : Mem 64)
      (Q : Post c0_ring_pop_front.rs) (X : XPost),
    c0RingPopFrontSpec xs m Q X → Func.wp Γ c0_ring_pop_front.body xs m Q X := by
  dsimp only [c0_ring_pop_front]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_pop_front_body
  cases q with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    have hpos_len : 0 < (v :: rest).length := by simp
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; simp only [List.length_cons] at *; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : (v :: rest).length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hpop := ringView_pop_front hhead_s hpos_len hlen_s
    have hv_eq : slots[head]'hhead_s = v := by
      have hp := hpop.2
      rw [list_getElem_eq_getElem! (ringView slots head (v :: rest).length) _ rfl, ← hq] at hp
      exact hp
    have hrest_eq : rest = ringView slots (ringNextHead cap head) rest.length := by
      have hr : (v :: rest).drop 1 = rest := rfl
      have hl : (v :: rest).length - 1 = rest.length := rfl
      rw [← hwf.2.1, ← hl, hpop.1, ← hq, hr]
    have hlen_sub : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      simpa using bv64_sub_ofNat_eq (a := rest.length + 1) (b := 1) (by omega) (by
        simp only [List.length_cons] at hlen61; omega)
    have hnh_eq : BitVec.ofNat 64 head + 1#64 = BitVec.ofNat 64 (head + 1) :=
      bv64_add_ofNat_eq (by omega)
    have hmul_eq : BitVec.ofNat 64 head * 8#64 = BitVec.ofNat 64 (8 * head) :=
      bv64_mul8_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots head hhead_s, ← hmul_eq, hv_eq] at hm
    by_cases hwrap : head + 1 < cap
    · sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso
             have hbad : BitVec.ofNat 64 (v :: rest).length = 0#64 := ‹_›
             have ht := congrArg BitVec.toNat hbad
             simp only [List.length_cons] at ht hlen61
             rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso
             rename_i hc
             rw [hnh_eq, bv64_toNat_of_lt61 (by omega), bv64_toNat_of_lt61 hcap61] at hc
             omega)
          | (rename_i m' hm'
             dsimp only at hm'
             have hback := array64_split_idx pData slots head hhead_s
             rw [← hmul_eq, hv_eq] at hback
             have hnh_val : ringNextHead cap head = head + 1 := by simp [ringNextHead, hwrap]
             have hlen_le : rest.length ≤ cap := by
               have h0 := hwf.2.2.1; simp only [List.length_cons] at h0; omega
             refine sep_cast (ringBuf_at_intro (head := ringNextHead cap head) (slots := slots)
               ⟨hwf.1, hwf.2.1, hlen_le, by rw [ite_eq_right (by omega), hnh_val]; omega⟩
               hrest_eq (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
             rw [hnh_val, ← array64_eq_array, hback]
             simp only [List.length_cons] at hm' ⊢
             simp only [hlen_sub, hnh_eq] at hm'
             framecalc)
    · sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso
             have hbad : BitVec.ofNat 64 (v :: rest).length = 0#64 := ‹_›
             have ht := congrArg BitVec.toNat hbad
             simp only [List.length_cons] at ht hlen61
             rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso
             rename_i hc
             rw [hnh_eq, bv64_toNat_of_lt61 (by omega), bv64_toNat_of_lt61 hcap61] at hc
             omega)
          | (rename_i m' hm'
             dsimp only at hm'
             have hback := array64_split_idx pData slots head hhead_s
             rw [← hmul_eq, hv_eq] at hback
             have hnh_val : ringNextHead cap head = 0 := by simp [ringNextHead, hwrap]
             have hlen_le : rest.length ≤ cap := by
               have h0 := hwf.2.2.1; simp only [List.length_cons] at h0; omega
             refine sep_cast (ringBuf_at_intro (head := ringNextHead cap head) (slots := slots)
               ⟨hwf.1, hwf.2.1, hlen_le, by rw [ite_eq_right (by omega), hnh_val]; exact hpos_cap⟩
               hrest_eq (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
             rw [hnh_val, ← array64_eq_array, hback]
             simp only [List.length_cons] at hm' ⊢
             simp only [hlen_sub] at hm'
             framecalc)

theorem c0_ring_peek_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_peek_front.as) (m : Mem 64)
      (Q : Post c0_ring_peek_front.rs) (X : XPost),
    c0RingPeekFrontSpec xs m Q X → Func.wp Γ c0_ring_peek_front.body xs m Q X := by
  dsimp only [c0_ring_peek_front]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_peek_front_body
  cases q with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; simp only [List.length_cons] at *; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hv_eq : slots[head]'hhead_s = v := by
      have hp := (ringView_pop_front hhead_s (Nat.zero_lt_succ _)
        (by rw [hwf.2.1]; exact hwf.2.2.1)).2
      rw [list_getElem_eq_getElem! (ringView slots head rest.length.succ) _ rfl] at hp
      have hq' : v :: rest = ringView slots head rest.length.succ := hq
      rw [← hq'] at hp
      exact hp
    have hmul_eq : BitVec.ofNat 64 head * 8#64 = BitVec.ofNat 64 (8 * head) :=
      bv64_mul8_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots head hhead_s, ← hmul_eq, hv_eq] at hm
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso
           have ht := congrArg BitVec.toNat hc
           rw [bv64_toNat_of_lt61 hlen61, show (0 : BitVec 64).toNat = 0 from rfl] at ht
           simp only [List.length_cons] at ht
           omega)
        | (have hback := array64_split_idx pData slots head hhead_s
           rw [← hmul_eq, hv_eq] at hback
           refine sep_cast (ringBuf_at_intro (head := head) (slots := slots) hwf hq
             (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
           rw [← array64_eq_array, hback]; framecalc)

theorem c0_ring_peek_at_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_peek_at.as) (m : Mem 64)
      (Q : Post c0_ring_peek_at.rs) (X : XPost),
    c0RingPeekAtSpec xs m Q X → Func.wp Γ c0_ring_peek_at.body xs m Q X := by
  dsimp only [c0_ring_peek_at]
  rintro ⟨pR, idx, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_peek_at_body
  by_cases hidx : idx.toNat < q.length
  · simp only [hidx, ↓reduceDIte] at hQ ⊢
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hphys_s : ringPhysIdx cap head idx.toNat < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead (by have := hwf.2.2.1; omega)
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hv_eq : slots[ringPhysIdx cap head idx.toNat]'hphys_s = q[idx.toNat]'hidx := by
      have hp := ringView_peek_at hhead_s hidx hlen_s
      rw [list_getElem_eq_getElem! slots _ (by rw [hwf.2.1]),
        list_getElem_eq_getElem! (ringView slots head q.length) _ rfl, ← hq,
        ← list_getElem_eq_getElem! q hidx rfl,
        ← list_getElem_eq_getElem! slots hphys_s rfl] at hp
      exact hp
    have hidx_eq : BitVec.ofNat 64 idx.toNat = idx := by simp
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head idx.toNat) hphys_s,
      hv_eq] at hm
    by_cases hrem : idx.toNat < cap - head
    · have hphys_val : ringPhysIdx cap head idx.toNat = head + idx.toNat := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (BitVec.ofNat 64 head + idx) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head idx.toNat) := by
        rw [hphys_val]
        conv => lhs; rw [← hidx_eq, bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (have hback := array64_split_idx pData slots (ringPhysIdx cap head idx.toNat) hphys_s
             rw [← hmul_eq, hv_eq] at hback
             refine sep_cast (ringBuf_at_intro hwf hq (R := cell64 pOut (q[idx.toNat]'hidx) ⋆ R)
               ?_) (by ac_rfl)
             rw [← array64_eq_array, hback]; framecalc)
    · have hphys_val : ringPhysIdx cap head idx.toNat = idx.toNat - (cap - head) := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (idx - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head idx.toNat) := by
        rw [hphys_val]
        conv => lhs; rw [← hidx_eq, bv64_sub_ofNat_eq (by omega) (by omega),
          bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (have hback := array64_split_idx pData slots (ringPhysIdx cap head idx.toNat) hphys_s
             rw [← hmul_eq, hv_eq] at hback
             try simp only [hrem_eq] at *
             refine sep_cast (ringBuf_at_intro hwf hq (R := cell64 pOut (q[idx.toNat]'hidx) ⋆ R)
               ?_) (by ac_rfl)
             rw [← array64_eq_array, hback]; framecalc)
  · simp only [hidx, ↓reduceDIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61] at *; omega)
        | exact hm_at

theorem c0_ring_push_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_push_front.as) (m : Mem 64)
      (Q : Post c0_ring_push_front.rs) (X : XPost),
    c0RingPushFrontSpec xs m Q X → Func.wp Γ c0_ring_push_front.body xs m Q X := by
  dsimp only [c0_ring_push_front]
  rintro ⟨pR, val, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_push_front_body
  by_cases hok : q.length < cap
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    have hpos : 0 < cap := by omega
    have hhead : head < cap := wf_head_lt hwf hpos
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length < slots.length := by rw [hwf.2.1]; exact hok
    have hprev_lt : ringPrevHead cap head < cap := by unfold ringPrevHead; split <;> omega
    have hprev_s : ringPrevHead cap head < slots.length := by rw [hwf.2.1]; exact hprev_lt
    have hlen1_eq : BitVec.ofNat 64 q.length + 1#64 = BitVec.ofNat 64 (q.length + 1) :=
      bv64_add_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPrevHead cap head) hprev_s] at hm
    by_cases h0 : head = 0
    · have hprev_val : ringPrevHead cap head = cap - 1 := by simp [ringPrevHead, h0]
      have hprev_bv : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (ringPrevHead cap head) := by
        rw [hprev_val]; exact bv64_sub_ofNat_eq (by omega) (by omega)
      have hmul_eq : (BitVec.ofNat 64 cap - 1#64) * 8#64 =
          BitVec.ofNat 64 (8 * ringPrevHead cap head) := by
        rw [hprev_bv, bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; simp only [h0, BitVec.ofNat_zero] at *; exact absurd rfl ‹_›)
          | (rename_i m' hm'
             dsimp only at hm'
             refine ringBuf_at_intro (head := ringPrevHead cap head)
               (slots := slots.set (ringPrevHead cap head) val)
               ⟨hwf.1, by simp [hwf.2.1], by simp; omega,
                 by rw [ite_eq_right (by omega)]; exact hprev_lt⟩ ?_ ?_
             · rw [List.length_cons]
               conv => lhs; rw [hq]
               have hpf := (ringView_push_front val hhead_s hlen_s).symm
               rwa [hwf.2.1] at hpf
             · simp only [List.length_cons]
               simp only [h0] at hm'
               rw [hlen1_eq, hprev_bv] at hm'
               have hback := array64_set_idx pData slots val (ringPrevHead cap head) hprev_s
               rw [← hmul_eq] at hback
               rw [← array64_eq_array, hback]; framecalc)
    · have hprev_val : ringPrevHead cap head = head - 1 := by simp [ringPrevHead, h0]
      have hprev_bv : BitVec.ofNat 64 head - 1#64 = BitVec.ofNat 64 (ringPrevHead cap head) := by
        rw [hprev_val]; exact bv64_sub_ofNat_eq (by omega) (by omega)
      have hmul_eq : (BitVec.ofNat 64 head - 1#64) * 8#64 =
          BitVec.ofNat 64 (8 * ringPrevHead cap head) := by
        rw [hprev_bv, bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; have ht := congrArg BitVec.toNat ‹_›
             rw [bv64_toNat_of_lt61 (by omega)] at ht; exact h0 ht)
          | (rename_i m' hm'
             dsimp only at hm'
             refine ringBuf_at_intro (head := ringPrevHead cap head)
               (slots := slots.set (ringPrevHead cap head) val)
               ⟨hwf.1, by simp [hwf.2.1], by simp; omega,
                 by rw [ite_eq_right (by omega)]; exact hprev_lt⟩ ?_ ?_
             · rw [List.length_cons]
               conv => lhs; rw [hq]
               have hpf := (ringView_push_front val hhead_s hlen_s).symm
               rwa [hwf.2.1] at hpf
             · simp only [List.length_cons]
               rw [hlen1_eq, hprev_bv] at hm'
               have hback := array64_set_idx pData slots val (ringPrevHead cap head) hprev_s
               rw [← hmul_eq] at hback
               rw [← array64_eq_array, hback]; framecalc)
  · simp only [hok, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_pop_back_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_pop_back.as) (m : Mem 64)
      (Q : Post c0_ring_pop_back.rs) (X : XPost),
    c0RingPopBackSpec xs m Q X → Func.wp Γ c0_ring_pop_back.body xs m Q X := by
  dsimp only [c0_ring_pop_back]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_pop_back_body
  by_cases hpos : 0 < q.length
  · simp only [hpos, ↓reduceDIte] at hQ ⊢
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hphys_s : ringPhysIdx cap head (q.length - 1) < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead (by have := hwf.2.2.1; omega)
    have hpb := ringView_pop_back hhead_s hpos hlen_s
    have hv_eq : slots[ringPhysIdx cap head (q.length - 1)]'hphys_s =
        q[q.length - 1]'(by omega) := by
      have hp := hpb.2
      rw [list_getElem_eq_getElem! slots _ (by rw [hwf.2.1]),
        list_getElem_eq_getElem! (ringView slots head q.length) _ rfl, ← hq,
        ← list_getElem_eq_getElem! q (by omega) rfl,
        ← list_getElem_eq_getElem! slots hphys_s rfl] at hp
      exact hp
    have hdrop_len : q.dropLast.length = q.length - 1 := by simp [List.length_dropLast]
    have hdrop_eq : q.dropLast = ringView slots head q.dropLast.length := by
      rw [hdrop_len]; conv => lhs; rw [hq]
      exact hpb.1.symm
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hlast_eq : BitVec.ofNat 64 q.length - 1#64 = BitVec.ofNat 64 (q.length - 1) :=
      bv64_sub_ofNat_eq (a := q.length) (b := 1) (by omega) (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head (q.length - 1))
        hphys_s, hv_eq] at hm
    by_cases hrem : q.length - 1 < cap - head
    · have hphys_val : ringPhysIdx cap head (q.length - 1) = head + (q.length - 1) := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (BitVec.ofNat 64 head + BitVec.ofNat 64 (q.length - 1)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head (q.length - 1)) := by
        rw [hphys_val, bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; have ht := congrArg BitVec.toNat ‹_›
             rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso; rw [hlast_eq, hrem_eq, bv64_toNat_of_lt61 (by omega),
               bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (rename_i m' hm'
             dsimp only at hm'
             have hback :=
               array64_split_idx pData slots (ringPhysIdx cap head (q.length - 1)) hphys_s
             rw [← hmul_eq, hv_eq] at hback
             rw [hlast_eq] at hm'
             refine sep_cast (ringBuf_at_intro (head := head) (slots := slots)
               ⟨hwf.1, hwf.2.1, by simp [List.length_dropLast]; omega, hwf.2.2.2⟩ hdrop_eq
               (R := cell64 pOut (q[q.length - 1]'(by omega)) ⋆ R) ?_) (by ac_rfl)
             simp only [hdrop_len]; rw [← array64_eq_array, hback]; framecalc)
    · have hphys_val : ringPhysIdx cap head (q.length - 1) = (q.length - 1) - (cap - head) := by
        simp [ringPhysIdx, hrem]
      have hmul_eq : (BitVec.ofNat 64 (q.length - 1) - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head (q.length - 1)) := by
        rw [hphys_val, bv64_sub_ofNat_eq (by omega) (by omega), bv64_mul8_ofNat_eq (by omega)]
      rw [← hmul_eq] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; have ht := congrArg BitVec.toNat ‹_›
             rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso; rw [hlast_eq, hrem_eq, bv64_toNat_of_lt61 (by omega),
               bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (rename_i m' hm'
             dsimp only at hm'
             have hback :=
               array64_split_idx pData slots (ringPhysIdx cap head (q.length - 1)) hphys_s
             rw [← hmul_eq, hv_eq] at hback
             simp only [hlast_eq] at hm'
             refine sep_cast (ringBuf_at_intro (head := head) (slots := slots)
               ⟨hwf.1, hwf.2.1, by have h0 := hwf.2.2.1; simp [List.length_dropLast]; omega,
                 hwf.2.2.2⟩ hdrop_eq
               (R := cell64 pOut (q[q.length - 1]'(by omega)) ⋆ R) ?_) (by ac_rfl)
             simp only [hdrop_len]; rw [← array64_eq_array, hback]; framecalc)
  · have hnil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [List.length_nil, show ¬ (0 < 0) by omega, ↓reduceDIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at

/-! ## 3. Driver Step, Loop, `fi6`, Certificate, `NativeProc`, & `Spec6At` -/

private def execPrefix (ops : List (BitVec 64 × BitVec 64)) :
    Nat → BitVec 64 × List (BitVec 64)
  | 0 => (0#64, [])
  | k + 1 =>
    let (acc, q) := execPrefix ops k
    if _h : k < ops.length then
      let (q', res) := ringExecStep q 64 ops[k].1 ops[k].2
      (acc * 1315423911#64 ^^^ (res + BitVec.ofNat 64 k * 17#64 + 1#64), q')
    else (acc, q)

private theorem execRingLoop_drop_eq (ops : List (BitVec 64 × BitVec 64)) :
    ∀ n k, n + k = ops.length →
      let st := execPrefix ops k
      execRingLoop (ops.drop k) k st.1 st.2 = execPrefix ops ops.length
  | 0, k, h => by
    have heq : k = ops.length := by omega
    subst heq; simp [List.drop_length, execRingLoop]
  | n + 1, k, h => by
    have hk : k < ops.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    simp only [execRingLoop]
    simpa [execPrefix, hk] using execRingLoop_drop_eq ops n (k + 1) (by omega)

private theorem ringExecStep_len {q : List (BitVec 64)} (hq : q.length ≤ 64)
    (code arg : BitVec 64) :
    (ringExecStep q 64 code arg).1.length ≤ 64 := by
  unfold ringExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]; split <;> simp <;> omega
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]; cases q <;> simp at hq ⊢ <;> omega
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; split <;> simp <;> omega
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]
          have hlen : q.reverse.length = q.length := List.length_reverse
          cases hrev : q.reverse with
          | nil => simp
          | cons v rest =>
            simp only [List.length_reverse]
            rw [hrev, List.length_cons] at hlen
            omega
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]; cases q <;> simp at hq ⊢ <;> omega
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; split <;> simp <;> omega
            · rw [ite_eq_right c5]
              by_cases c6 : code == 6#64
              · rw [ite_eq_left c6]; simp
              · rw [ite_eq_right c6]; exact hq

private theorem execPrefix_len (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.length ≤ 64 := by
  induction k with
  | zero => simp [execPrefix]
  | succ k ih =>
    dsimp only [execPrefix]
    split
    · exact ringExecStep_len ih _ _
    · exact ih

private theorem c0_ring_exec_step_wp (Γ : Env)
    (hPushB : Γ.Has "c0_ring_push_back" c0RingPushBackSpec)
    (hPopF : Γ.Has "c0_ring_pop_front" c0RingPopFrontSpec)
    (hPushF : Γ.Has "c0_ring_push_front" c0RingPushFrontSpec)
    (hPopB : Γ.Has "c0_ring_pop_back" c0RingPopBackSpec)
    (hPeekF : Γ.Has "c0_ring_peek_front" c0RingPeekFrontSpec)
    (hPeekA : Γ.Has "c0_ring_peek_at" c0RingPeekAtSpec)
    (hClear : Γ.Has "c0_ring_clear" c0RingClearSpec)
    (hEmpty : Γ.Has "c0_ring_empty" c0RingEmptySpec)
    (hFull : Γ.Has "c0_ring_full" c0RingFullSpec)
    (hLen : Γ.Has "c0_ring_len" c0RingLenSpec)
    (pR pData pTmp code arg tmpVal : BitVec 64) (q : List (BitVec 64)) (_hq64 : q.length ≤ 64)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (RingBuf.At pR pData q 64 ⋆ cell64 pTmp tmpVal ⋆ R) m)
    (hQ : ∀ (m' : Mem 64) (t' : BitVec 64),
      let st := ringExecStep q 64 code arg
      (RingBuf.At pR pData st.1 64 ⋆ cell64 pTmp t' ⋆ R) m' → J (st.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_ring_push_back" (as := [i64, i64]) (bs := [i64])
            (Arg.var pR, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                  (.call "c0_ring_pop_front" (as := [i64, i64]) (bs := [i64])
                    (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                    .load i64 (Arg.var pTmp) fun tv =>
                      .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 3, ())⟩ fun pm =>
                        .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                          .jump Js.fst (Arg.var px.fst, ())))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                      (Arg.var code, Arg.imm 2, ())⟩ fun p =>
                    .jnz (Arg.var p.fst)
                      (.call "c0_ring_push_front" (as := [i64, i64]) (bs := [i64])
                        (Arg.var pR, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                              (.call "c0_ring_pop_back" (as := [i64, i64]) (bs := [i64])
                                (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                                .load i64 (Arg.var pTmp) fun tv =>
                                  .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 5, ())⟩ fun pm =>
                                    .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩
                                      fun px => .jump Js.fst (Arg.var px.fst, ())))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                                    (.call "c0_ring_peek_front" (as := [i64, i64]) (bs := [i64])
                                      (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                                      .load i64 (Arg.var pTmp) fun tv =>
                                        .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 7, ())⟩
                                          fun pm =>
                                          .let_ ⟨OpCode.xor i64,
                                              (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                                            .jump Js.fst (Arg.var px.fst, ())))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                                          (.call "c0_ring_peek_at" (as := [i64, i64, i64])
                                            (bs := [i64])
                                            (Arg.var pR, Arg.var arg, Arg.var pTmp, ()) fun ok =>
                                            .load i64 (Arg.var pTmp) fun tv =>
                                              .let_ ⟨OpCode.mul i64,
                                                  (Arg.var tv, Arg.imm 11, ())⟩ fun pm =>
                                                .let_ ⟨OpCode.xor i64,
                                                    (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                                                  .jump Js.fst (Arg.var px.fst, ())))
                                        (.group (fun _ =>
                                            Blocks.cons (fun (p : Tup Val [i64]) =>
                                              .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                            fun Js =>
                                          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                              (Arg.var code, Arg.imm 6, ())⟩ fun p =>
                                            .jnz (Arg.var p.fst)
                                              (.call "c0_ring_clear" (as := [i64]) (bs := [])
                                                (Arg.var pR, ()) fun _ =>
                                                .jump Js.fst (Arg.imm 1, ()))
                                              (.call "c0_ring_empty" (as := [i64]) (bs := [i64])
                                                (Arg.var pR, ()) fun e =>
                                                .call "c0_ring_full" (as := [i64]) (bs := [i64])
                                                  (Arg.var pR, ()) fun fl =>
                                                  .call "c0_ring_len" (as := [i64]) (bs := [i64])
                                                    (Arg.var pR, ()) fun ln =>
                                                    .let_ ⟨OpCode.shl i64,
                                                        (Arg.var e.fst, Arg.imm 32, ())⟩ fun s1 =>
                                                      .let_ ⟨OpCode.xor i64,
                                                          (Arg.var ln.fst, Arg.var s1.fst, ())⟩
                                                          fun x1 =>
                                                        .let_ ⟨OpCode.shl i64,
                                                            (Arg.var fl.fst, Arg.imm 33, ())⟩
                                                            fun s2 =>
                                                          .let_ ⟨OpCode.xor i64,
                                                              (Arg.var x1.fst, Arg.var s2.fst, ())⟩
                                                              fun x2 =>
                                                            .jump Js.fst
                                                              (Arg.var x2.fst, ())))))))))
      m := by
  let R1 := cell64 pTmp tmpVal ⋆ R
  by_cases h0 : code = 0#64
  · subst h0; simp only [ringExecStep, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    by_cases hcap : q.length < 64
    · simp only [hcap, ↓reduceIte] at hQ ⊢
      have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hPushB; dsimp only [vals, Arg.val, c0RingPushBackSpec]
        refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
        simp only [hcap, ↓reduceIte] at hm' ⊢
        rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
    · simp only [hcap, ↓reduceIte] at hQ ⊢
      have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hPushB; dsimp only [vals, Arg.val, c0RingPushBackSpec]
        refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
        simp only [hcap, ↓reduceIte] at hm' ⊢
        rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [ringExecStep, show (1#64 == 0#64) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hPopF; dsimp only [vals, Arg.val, c0RingPopFrontSpec]
          rename_i m1 hm1
          refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
          cases q with
          | nil =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
          | cons v rest =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [ringExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        by_cases hcap : q.length < 64
        · simp only [hcap, ↓reduceIte] at hQ ⊢
          have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPushF; dsimp only [vals, Arg.val, c0RingPushFrontSpec]
            refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
            simp only [hcap, ↓reduceIte] at hm' ⊢
            sym => fsteps; ftactic => exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
        · simp only [hcap, ↓reduceIte] at hQ ⊢
          have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPushF; dsimp only [vals, Arg.val, c0RingPushFrontSpec]
            refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
            simp only [hcap, ↓reduceIte] at hm' ⊢
            sym => fsteps; ftactic => exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [ringExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hPopB; dsimp only [vals, Arg.val, c0RingPopBackSpec]
              rename_i m1 hm1
              refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
              rcases hrev : q.reverse with _ | ⟨v, rest⟩
              · have hq0 : q = [] := List.reverse_eq_nil_iff.mp hrev
                subst hq0
                simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte, List.reverse_nil] at hQ ⊢
                intro hm2
                sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
              · have hq_eq : q = rest.reverse ++ [v] := by
                  simpa [List.reverse_cons] using congrArg List.reverse hrev
                have hpos : 0 < q.length := by rw [hq_eq]; simp
                have hdrop : q.dropLast = rest.reverse := by
                  rw [hq_eq, List.dropLast_append_of_ne_nil (by simp),
                    List.dropLast_singleton, List.append_nil]
                have hlast : q[q.length - 1] = v := by
                  simp only [hq_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
                    List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem_singleton]
                simp only [hpos, ↓reduceDIte, hdrop, hlast, hrev] at hQ ⊢
                intro hm2
                sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [ringExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hPeekF; dsimp only [vals, Arg.val, c0RingPeekFrontSpec]
                rename_i m1 hm1
                refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
                cases q with
                | nil =>
                  intro hm2; sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
                | cons v rest =>
                  intro hm2; sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [ringExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
              sym =>
                fsteps
                ftactic =>
                  apply wp_call_of_spec; apply hPeekA; dsimp only [vals, Arg.val, c0RingPeekAtSpec]
                  rename_i m1 hm1
                  refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
                  by_cases hidx : arg.toNat < q.length
                  · simp only [hidx, ↓reduceDIte] at hQ ⊢
                    intro hm2
                    sym => fsteps; ftactic => exact hQ m2 q[arg.toNat] (sep_cast hm2 (by ac_rfl))
                  · simp only [hidx, ↓reduceDIte] at hQ ⊢
                    intro hm2
                    sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
            · by_cases h6 : code = 6#64
              · subst h6
                simp only [ringExecStep, show (6#64 == 0#64) = false by decide,
                  show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
                  show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
                  show (6#64 == 5#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte] at hQ ⊢
                have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m :=
                  sep_cast hm (by dsimp only [R1]; ac_rfl)
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, c0RingClearSpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
                  sym => fsteps; ftactic =>
                    exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
              · have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m :=
                  sep_cast hm (by dsimp only [R1]; ac_rfl)
                simp only [ringExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                  mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                  mt beq_iff_eq.mp h5, mt beq_iff_eq.mp h6, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hEmpty; dsimp only [vals, Arg.val, c0RingEmptySpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m1 hm1 => ?_⟩
                  apply wp_call_of_spec; apply hFull; dsimp only [vals, Arg.val, c0RingFullSpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m2 hm2 => ?_⟩
                  apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0RingLenSpec]
                  refine ⟨pData, q, 64, R1, hm2, fun m3 hm3 => ?_⟩
                  sym => fsteps; ftactic =>
                    exact hQ m3 tmpVal (sep_cast hm3 (by dsimp [R1]; ac_rfl))

theorem c0_ring_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_ring_init" c0RingInitSpec)
    (hPushB : Γ.Has "c0_ring_push_back" c0RingPushBackSpec)
    (hPopF : Γ.Has "c0_ring_pop_front" c0RingPopFrontSpec)
    (hPushF : Γ.Has "c0_ring_push_front" c0RingPushFrontSpec)
    (hPopB : Γ.Has "c0_ring_pop_back" c0RingPopBackSpec)
    (hPeekF : Γ.Has "c0_ring_peek_front" c0RingPeekFrontSpec)
    (hPeekA : Γ.Has "c0_ring_peek_at" c0RingPeekAtSpec)
    (hClear : Γ.Has "c0_ring_clear" c0RingClearSpec)
    (hEmpty : Γ.Has "c0_ring_empty" c0RingEmptySpec)
    (hFull : Γ.Has "c0_ring_full" c0RingFullSpec)
    (hLen : Γ.Has "c0_ring_len" c0RingLenSpec) :
    ∀ (xs : Tup Val c0_ring_exec.as) (m : Mem 64)
      (Q : Post c0_ring_exec.rs) (X : XPost),
    c0RingExecSpec xs m Q X → Func.wp Γ c0_ring_exec.body xs m Q X := by
  dsimp only [c0_ring_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0RingExecSpec] at hSpec
  rcases hSpec with ⟨h568, hworkLt, opsBytes, workRem, R, hopsLen, hopsLt, hrem, hm, hQ⟩
  have hm_top : (byteArr opsPtr opsBytes ⋆
      (region workPtr 16 ⋆ region (workPtr + 16#64) workRem ⋆ R)) m := by framecalc
  obtain ⟨opWords, hopLen, hopGet, heqOps, hm_ops⟩ :=
    opsBytes_as_array64_gen (enc := u64ToLeBytes) (dec := bytesToU64At)
      (fun _ => rfl) (fun _ _ => rfl) opsPtr opsBytes hopsLt hm_top
  let ops := decodeOpPairs opsBytes
  have hopsLen_eq : ops.length = opsBytes.length / 16 := by simp [ops, decodeOpPairs]
  have hm_out16 : (region workPtr 16 ⋆ (region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by framecalc
  clear hm hm_top hm_ops
  obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm_out16
  clear hm_out16
  obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
  rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
  have hm_arrOut : (region (workPtr + 16#64) workRem ⋆
      (array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m :=
    sep_cast (sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩) (by ac_rfl)
  clear f_out f_r hu_o hd_o hf_o hf_r houtInitArr
  have hrem_sp : region (workPtr + 16#64) workRem =
      (region (workPtr + 16#64) 32 ⋆ (region (workPtr + 48#64) 8 ⋆
       (region (workPtr + 56#64) 512 ⋆ region (workPtr + 568#64) (workLen.toNat - 568)))) := by
    have hs1 := region_split_eq (a := workPtr + 16#64) (n := workRem) (n1 := 32)
      (n2 := workRem - 32) (by omega) (by omega)
    have hs2 := region_split_eq (a := workPtr + 48#64) (n := workRem - 32) (n1 := 8)
      (n2 := workRem - 40) (by omega) (by omega)
    have hs3 := region_split_eq (a := workPtr + 56#64) (n := workRem - 40) (n1 := 512)
      (n2 := workLen.toNat - 568) (by omega) (by omega)
    have ha1 : workPtr + 16#64 + BitVec.ofNat 64 32 = workPtr + 48#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    have ha2 : workPtr + 48#64 + BitVec.ofNat 64 8 = workPtr + 56#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    have ha3 : workPtr + 56#64 + BitVec.ofNat 64 512 = workPtr + 568#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [ha1] at hs1; rw [ha2] at hs2; rw [ha3] at hs3
    rw [hs1, hs2, hs3]
  have hm_sp0 : (region (workPtr + 16#64) 32 ⋆ (region (workPtr + 48#64) 8 ⋆
      (region (workPtr + 56#64) 512 ⋆ region (workPtr + 568#64) (workLen.toNat - 568) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R))) m := by
    rw [hrem_sp] at hm_arrOut; framecalc
  clear hm_arrOut
  obtain ⟨hdr0, hhdr0, hm_sp1⟩ := region_to_bytes_frame hm_sp0; clear hm_sp0
  have hm_sp1' : (region (workPtr + 48#64) 8 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ region (workPtr + 56#64) 512 ⋆
       region (workPtr + 568#64) (workLen.toNat - 568) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := sep_cast hm_sp1 (by ac_rfl)
  clear hm_sp1
  obtain ⟨tv0, hm_sp2⟩ := region8_to_cell64_frame hm_sp1'; clear hm_sp1'
  have hm_sp2' : (region (workPtr + 56#64) 512 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ cell64 (workPtr + 48#64) tv0 ⋆
       region (workPtr + 568#64) (workLen.toNat - 568) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := sep_cast hm_sp2 (by ac_rfl)
  clear hm_sp2
  obtain ⟨initSlots, hInitLen, hm_sp3⟩ :=
    region_to_array64_frame 64 (by decide) hm_sp2'; clear hm_sp2'
  have hm_init : (bytes (workPtr + 16#64) hdr0 ⋆ array (t := i64) (workPtr + 56#64) initSlots ⋆
      cell64 (workPtr + 48#64) tv0 ⋆ region (workPtr + 568#64) (workLen.toNat - 568) ⋆
      array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
    framecalc
  clear hm_sp3
  let Rbase : Mem 64 → Prop := region (workPtr + 568#64) (workLen.toNat - 568) ⋆
    array (t := i64) opsPtr opWords ⋆
    byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
      (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
  let Rtail : Mem 64 → Prop := array (t := i64) workPtr [ow0, ow1] ⋆ Rbase
  have hnops_bv : (opsLen >>> 4).toNat = ops.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hopsLen, hopsLen_eq]
  unfold Func.wp c0_ring_exec_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (exfalso
         rw [bv64_toNat_of_lt61 (by decide : 568 < 2 ^ 61)] at *
         omega)
      | (apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0RingInitSpec]
         refine ⟨by decide, hdr0, initSlots, cell64 (workPtr + 48#64) 0#64 ⋆ Rtail,
           by simpa [C0RingBuf.sizeof] using hhdr0, hInitLen,
           by dsimp only [Rtail, Rbase]; framecalc, fun m1 hm1 => ?_⟩
         clear hm_init
         refine wp_while_record_mem (ts := [i64, i64]) (α := Nat)
           (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
           (fun oi => ops.length - oi)
           (fun oi ml => oi ≤ ops.length ∧ ∃ tv : BitVec 64,
             (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) (execPrefix ops oi).2 64 ⋆
               cell64 (workPtr + 48#64) tv ⋆ array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) ml)
           ?_ ?_
         · intro J hJ
           sym =>
             fsteps_nogrp
             · tactic =>
                 have hm1' :
                     (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) (execPrefix ops 0).2 64 ⋆
                       cell64 (workPtr + 48#64) 0#64 ⋆
                       array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) m1 := by
                   dsimp only [Rtail] at hm1
                   change (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) [] 64 ⋆
                     (cell64 (workPtr + 48#64) 0#64 ⋆
                       (array (t := i64) workPtr [ow0, ow1] ⋆ Rbase))) m1 at hm1
                   dsimp only [execPrefix]
                   exact sep_cast hm1 (by ac_rfl)
                 have hj := hJ 0 m1 ⟨Nat.zero_le _, 0#64, hm1'⟩
                 dsimp only [execPrefix] at hj
                 exact hj
         · intro J oi ml ⟨hoi, tv, hml⟩ ih
           by_cases hdone : ops.length ≤ oi
           · have heq : oi = ops.length := by omega
             subst heq
             have hloop_eq : execRingLoop ops 0 0#64 [] = execPrefix ops ops.length := by
               simpa only [List.drop_zero, execPrefix] using
                 execRingLoop_drop_eq ops ops.length 0 (by omega)
             let stFinal := execPrefix ops ops.length
             sym =>
               fsteps_nogrp
               · tactic =>
                   rename_i hc
                   change ops.length % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                   rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; omega
               · ftactic =>
                   apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0RingLenSpec]
                   refine ⟨workPtr + 56#64, stFinal.2, 64,
                     cell64 (workPtr + 48#64) tv ⋆
                       array (t := i64) workPtr [stFinal.1, ow1] ⋆ Rbase,
                     by framecalc, fun m2 hm2 => ?_⟩
                   clear hml
                   rw [← array64_eq_array,
                     array64_split_idx workPtr [stFinal.1, ow1] 1 (by simp)] at hm2
                   simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                     List.drop_nil, array64_isArray.cons, array64_isArray.nil, sep_emp,
                     List.getElem_cons_succ, List.getElem_cons_zero] at hm2
                   have hsp8 : workPtr + BitVec.ofNat 64 (8 * 1) = workPtr + 8#64 := rfl
                   rw [hsp8] at hm2
                   change (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) stFinal.2 64 ⋆
                     (cell64 (workPtr + 48#64) tv ⋆
                       (cell64 (workPtr + 8#64) ow1 ⋆ cell64 workPtr stFinal.1) ⋆ Rbase)) m2 at hm2
                   rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) * 8 : BitVec 64) =
                     8#64 from rfl]
                   refine wp_store_cell64 (v0 := ow1) (a := Arg.var (workPtr + 8#64))
                     (v := Arg.var (BitVec.ofNat 64 stFinal.2.length))
                     (R := RingBuf.At (workPtr + 16#64) (workPtr + 56#64) stFinal.2 64 ⋆
                       cell64 (workPtr + 48#64) tv ⋆ cell64 workPtr stFinal.1 ⋆ Rbase)
                     (sep_cast hm2 (by ac_rfl)) fun ms hm_stored => ?_
                   dsimp only [Arg.val] at hm_stored
                   rw [wp_ret]
                   have hm_st' : (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) stFinal.2 64 ⋆
                       (cell64 (workPtr + 48#64) tv ⋆
                        cell64 (workPtr + 8#64) (BitVec.ofNat 64 stFinal.2.length) ⋆
                        cell64 workPtr stFinal.1 ⋆ Rbase)) ms := sep_cast hm_stored (by ac_rfl)
                   obtain ⟨head, slots, hwf, _, hm_raw⟩ := ringBuf_at_elim hm_st'
                   have hreass :
                       array (t := i64) workPtr [stFinal.1, BitVec.ofNat 64 stFinal.2.length] =
                         (cell64 (workPtr + 8#64) (BitVec.ofNat 64 stFinal.2.length) ⋆
                           cell64 workPtr stFinal.1) := by
                     rw [← array64_eq_array, array64_split_idx workPtr
                       [stFinal.1, BitVec.ofNat 64 stFinal.2.length] 1 (by simp)]
                     simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                       List.drop_nil, array64_isArray.cons, array64_isArray.nil, sep_emp,
                       List.getElem_cons_succ, List.getElem_cons_zero, hsp8]
                   have h2b := array64_two_eq_byteArr_gen (enc := u64ToLeBytes) (fun _ => rfl)
                     workPtr stFinal.1 (BitVec.ofNat 64 stFinal.2.length)
                   let hdrFin : List UInt8 :=
                     ({ data := workPtr + 56#64
                      , cap := BitVec.ofNat 64 64
                      , head := BitVec.ofNat 64 head
                      , len := BitVec.ofNat 64 stFinal.2.length } : C0RingBuf).toBytes
                   have hm_unp : (bytes (workPtr + 16#64) hdrFin ⋆
                       (array (t := i64) (workPtr + 56#64) slots ⋆
                        (cell64 (workPtr + 48#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms := by
                     rw [← h2b, hreass]; exact sep_cast hm_raw (by ac_rfl)
                   have hreg_r :
                       ∀ f, bytes (workPtr + 16#64) hdrFin f → region (workPtr + 16#64) 32 f :=
                     fun _ hf => by
                       simpa [hdrFin, C0RingBuf.toBytes_length] using bytes_to_region hf
                   have hreg_t :
                       ∀ f, cell64 (workPtr + 48#64) tv f → region (workPtr + 48#64) 8 f := by
                     intro f hf
                     have hf64 : array64 (workPtr + 48#64) [tv] f := by
                       rwa [array64_isArray.cons, array64_isArray.nil, sep_emp]
                     exact array64_to_region_len (n := 1) (by simp) (by simp) hf64
                   have hreg_d : ∀ f, array (t := i64) (workPtr + 56#64) slots f →
                       region (workPtr + 56#64) 512 f := by
                     intro f hf
                     have hf64 : array64 (workPtr + 56#64) slots f := by rwa [array64_eq_array]
                     have h512 : 8 * slots.length = 512 := by rw [hwf.2.1]
                     rw [← h512]
                     exact array64_to_region_len rfl (by omega) hf64
                   have hm_a1 : (region (workPtr + 16#64) 32 ⋆
                       (array (t := i64) (workPtr + 56#64) slots ⋆
                        (cell64 (workPtr + 48#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_r hm_unp
                   have hm_a2 : (region (workPtr + 56#64) 512 ⋆
                       (region (workPtr + 16#64) 32 ⋆
                        (cell64 (workPtr + 48#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_d (sep_cast hm_a1 (by ac_rfl))
                   have hm_all : (region (workPtr + 48#64) 8 ⋆
                       (region (workPtr + 16#64) 32 ⋆
                        (region (workPtr + 56#64) 512 ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_t (sep_cast hm_a2 (by ac_rfl))
                   have hm_fin : (byteArr opsPtr opsBytes ⋆
                       byteArr workPtr (u64ToLeBytes stFinal.1 ++
                         u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆
                       region (workPtr + 16#64) workRem ⋆ R) ms := by
                     rw [hrem_sp, heqOps]; dsimp only [Rbase] at hm_all ⊢; framecalc
                   dsimp only [ops] at hloop_eq
                   dsimp only [vals, Arg.val, execRingModel, ops, stFinal] at hQ hm_fin ⊢
                   rw [hloop_eq] at hQ; exact hQ _ hm_fin
           · have hoi_lt : oi < ops.length := by omega
             have hinv_len : (execPrefix ops oi).2.length ≤ 64 := execPrefix_len ops oi
             have hoi_16 : (BitVec.ofNat 64 oi <<< 1) = BitVec.ofNat 64 (2 * oi) := by
               apply BitVec.eq_of_toNat_eq
               rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                 BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               omega
             have hbase0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 = 2 * oi := by
               rw [hoi_16]; exact u64_ofNat_mul8_div8 (by omega)
             have hbase1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * oi + 1 := by
               rw [hoi_16, show BitVec.ofNat 64 (2 * oi) + 1#64 = BitVec.ofNat 64 (2 * oi + 1) from
                 by apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : 2 * oi < 2 ^ 64),
                      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 2 * oi + 1 < 2 ^ 64)]]
               exact u64_ofNat_mul8_div8 (by omega)
             dsimp only [Rbase] at hml
             sym =>
               fsteps_nogrp
               · ftactic =>
                   first
                   | (exfalso; rename_i hc _; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                      rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc)
                   | (rw [wp]; intro Js hJs
                      apply @c0_ring_exec_step_wp Γ hPushB hPopF hPushF hPopB hPeekF hPeekA
                        hClear hEmpty hFull hLen (workPtr + 16#64) (workPtr + 56#64)
                        (workPtr + 48#64)
                        opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                        opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]
                        tv (execPrefix ops oi).2 hinv_len
                        (array (t := i64) workPtr [ow0, ow1] ⋆ Rbase)
                        ml [i64] Q X Js.fst (sep_cast hml (by dsimp only [Rbase]; ac_rfl))
                      dsimp only; intro m' t' hm'
                      apply hJs.1 ((ringExecStep (execPrefix ops oi).2 64
                        opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                        opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]).2, ()) m'
                      have hop_p := hopGet oi (by rw [← hopsLen_eq]; exact hoi_lt)
                      rw [list_getElem_eq_getElem! opWords _ hbase0,
                        list_getElem_eq_getElem! opWords _ hbase1, hop_p.1, hop_p.2] at hm' ⊢
                      have h1 : bytesToU64At opsBytes (16 * oi) = ops[oi].1 := by
                        simp [ops, decodeOpPairs]
                      have h2 : bytesToU64At opsBytes (16 * oi + 8) = ops[oi].2 := by
                        simp [ops, decodeOpPairs]
                      rw [h1, h2] at hm' ⊢
                      have hoi1 :
                          (BitVec.ofNat 64 oi + 1 : BitVec 64) = BitVec.ofNat 64 (oi + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega : oi < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : oi + 1 < 2 ^ 64)]
                      have hpf : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((ringExecStep (execPrefix ops oi).2 64 ops[oi].1 ops[oi].2).2 +
                              BitVec.ofNat 64 oi * 17 + 1) := by
                        simp only [execPrefix, hoi_lt, ↓reduceDIte]; rfl
                      t_wp_unfold
                      dsimp only [vals, Arg.val]
                      rw [hoi1, ← hpf]
                      refine ih (oi + 1) m' (by omega) ⟨by omega, t', ?_⟩
                      dsimp only [execPrefix]; simp only [hoi_lt, ↓reduceDIte]
                      exact sep_cast hm' (by dsimp only [Rbase]; ac_rfl))
               · tactic =>
                   rename_i hc _ _; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                   rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc)

theorem c0_ring_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_ring_exec" c0RingExecSpec) :
    ∀ (xs : Tup Val c0_ring_fi6.as) (m : Mem 64)
      (Q : Post c0_ring_fi6.rs) (X : XPost),
    c0RingFi6Spec xs m Q X → Func.wp Γ c0_ring_fi6.body xs m Q X := by
  dsimp only [c0_ring_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0RingFi6Spec] at hSpec
  rcases hSpec with ⟨h568, hl2, h16, houtLt, opsBytes, workRem, outTail, R,
    hl1, hopsLt, hwRem, hoTail, hm, hQ⟩
  unfold Func.wp c0_ring_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0RingExecSpec]
      have hm_exec : (byteArr p1 opsBytes ⋆ region p2 16 ⋆ region (p2 + 16#64) workRem ⋆
          (region po 16 ⋆ region (po + 16#64) outTail ⋆ R)) m := by framecalc
      clear hm
      refine ⟨h568, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, hm_exec, fun m1 hm1 => ?_⟩
      let res := execRingModel opsBytes
      have h2b := array64_two_eq_byteArr_gen (enc := u64ToLeBytes) (fun _ => rfl)
      have hm1' : (region po 16 ⋆ (array (t := i64) p2 [res.1, res.2] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R)) m1 := by
        rw [← h2b p2 res.1 res.2] at hm1; framecalc
      clear hm1
      obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm1'; clear hm1'
      obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
      rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
      rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
      have hm_go : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [ow0, ow1] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R) m1 := by
        have hm_tmp := sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩; framecalc
      sym =>
        fsteps
        all_goals ftactic =>
          first | (exfalso; omega) |
          (rename_i m' hm_fin
           have hm_out : (byteArr p1 opsBytes ⋆
               byteArr p2 (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (p2 + 16#64) workRem ⋆
               byteArr po (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (po + 16#64) outTail ⋆ R) m' := by
             have hm_f : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [res.1, res.2] ⋆
                 byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
                 region (po + 16#64) outTail ⋆ R) m' := by framecalc
             rw [h2b p2 res.1 res.2, h2b po res.1 res.2] at hm_f
             clear hm_fin; framecalc
           clear hm_fin; dsimp only [res, execRingModel] at hQ hm_out ⊢; exact hm_out)

public section

/-- Segment certificate for `c0RingBuf_fns` (`14` functions). -/
theorem c0RingBufSegCert : SegCert [] c0RingBuf_fns Spec.RingBuf.specs := by
  intro Γ _ hSat
  simp only [TableImpl, c0RingBuf_fns, Spec.RingBuf.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_init_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_len_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_cap_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_empty_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_full_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_push_back_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_pop_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_peek_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_peek_at_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_push_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_pop_back_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_exec_wp Γ
      (has_c0_ring_init hSat) (has_c0_ring_push_back hSat) (has_c0_ring_pop_front hSat)
      (has_c0_ring_push_front hSat) (has_c0_ring_pop_back hSat) (has_c0_ring_peek_front hSat)
      (has_c0_ring_peek_at hSat) (has_c0_ring_clear hSat) (has_c0_ring_empty hSat)
      (has_c0_ring_full hSat) (has_c0_ring_len hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_fi6_wp Γ (has_c0_ring_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0RingBufMod`. -/
theorem c0RingBufMod_moduleOk : ModuleOk (Env.ofTable Spec.RingBuf.specs) c0RingBufMod := by
  have hWf : AllFns Fn.Wf c0RingBufMod.fns := by
    repeat
      first
      | refine ⟨c0RingBufMod_fns_wf _ (by simp [c0RingBufMod, c0RingBuf_fns]), ?_⟩
      | exact trivial
  exact ModuleOk.ofCanonical c0RingBufMod_checkAcyclic hWf rfl
    (fun Γ hSat => c0RingBufSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0RingBuf`. -/
@[expose] def c0RingBufUnit : Native.QbeUnit where
  mod := c0RingBufMod
  env := Env.ofTable Spec.RingBuf.specs
  modOk := c0RingBufMod_moduleOk

/-- Canonical native ABI for `c0_ring_exec` (`1` read-only ops input, `568` B scratch). -/
@[expose] def c0RingExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[568] #[(0, 16)]

/-- Decidable native domain guard for `c0_ring_exec`. -/
@[expose] def c0RingExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0RingExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_ring_exec`. -/
@[expose] def c0RingExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execRingModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

/-- Verified `NativeProc` for `c0_ring_exec`. -/
@[expose] def c0RingExecProc : Native.NativeProc where
  unit := c0RingBufUnit
  fn := "c0_ring_exec"
  abi := c0RingExecAbi
  dom := c0RingExecDom
  post := c0RingExecPost
  spec := by
    refine ⟨c0_ring_exec.body, ?_, rfl, ?_, ?_⟩
    · simp only [c0RingBufUnit, c0RingBufMod, c0RingBuf_fns, List.mem_cons]
      repeat (first | exact Or.inl rfl | apply Or.inr)
    · intro ins hdom
      simp only [c0RingExecDom, Bool.and_eq_true] at hdom; exact hdom.2
    · intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m hm
      simp only [c0RingExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
      rcases hin with ⟨hinLen, hinGet⟩; rcases hscr with ⟨hscrLen, hscrGet⟩
      have hlen1 : inBufs.length = 1 := hinLen.trans hdom.1
      have hlenS : scrBufs.length = 1 := by
        simpa [c0RingExecAbi, Native.NativeAbi.ofArgs] using hscrLen
      rcases inBufs with _ | ⟨⟨pOps, bOps⟩, _ | _⟩ <;> simp at hlen1
      rcases scrBufs with _ | ⟨⟨pWork, bWork⟩, _ | _⟩ <;> simp at hlenS
      have hbOps : bOps = ins[0] := hinGet 0 (by omega)
      have hOpsD : ins.getD 0 [] = bOps := by simp [Array.getD, hdom.1, hbOps]
      have hbWork : bWork = List.replicate 568 0 := hscrGet 0 (by decide)
      have hWorkNw : pWork.toNat + bWork.length < 2 ^ 64 := hnwScr (pWork, bWork) (by simp)
      have hOpsNw : pOps.toNat + bOps.length < 2 ^ 64 := hnwIn (pOps, bOps) (by simp)
      simp only [Native.arenaMem, sep_emp, Native.nativeArgs, Native.evalNativeArg,
        c0RingExecAbi, Native.NativeAbi.ofArgs, List.getD, List.getElem?_cons_zero,
        Option.getD_some] at hm ⊢
      have hm1 : (byteArr pOps bOps ⋆ region pWork 16 ⋆ region (pWork + 16#64) 552 ⋆ emp) m := by
        have h1 : (bytes pOps bOps ⋆ region pWork 568) m :=
          sep_mono_r (fun _ hb => ⟨bWork, by rw [hbWork, List.length_replicate], hb.symm⟩) hm
        rw [← byteArr_eq_bytes pOps bOps (by omega),
          region_split_eq (a := pWork) (n1 := 16) (n2 := 552) (n := 568) rfl (by decide)] at h1
        framecalc
      have hNodup : (Spec.RingBuf.specs.map SpecEntry.name).Nodup :=
        Module.fns_namesNodup_of_checkAcyclic c0RingBufMod_checkAcyclic
      have hSat : Env.Sat (Env.ofTable Spec.RingBuf.specs) Spec.RingBuf.specs :=
        Env.Sat.ofTable hNodup (fun _ h => h)
      refine c0_ring_exec_wp (Env.ofTable Spec.RingBuf.specs)
        (has_c0_ring_init hSat) (has_c0_ring_push_back hSat) (has_c0_ring_pop_front hSat)
        (has_c0_ring_push_front hSat) (has_c0_ring_pop_back hSat) (has_c0_ring_peek_front hSat)
        (has_c0_ring_peek_at hSat) (has_c0_ring_clear hSat) (has_c0_ring_empty hSat)
        (has_c0_ring_full hSat) (has_c0_ring_len hSat) _ m _ _ ?_
      have hlen_fit : bOps.length < 2 ^ 64 := by omega
      have hlen_bv : bOps.length = (BitVec.ofNat 64 bOps.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_fit]
      have hlen_w : (BitVec.ofNat 64 bWork.length).toNat = 568 := by
        rw [hbWork, List.length_replicate]; decide
      refine ⟨by rw [hlen_w]; decide, by rw [hlen_w]; decide, bOps, 552, emp,
        hlen_bv, hlen_fit, by rw [hlen_w], hm1, fun (m' : Mem 64) hm' => ?_⟩
      let res := execRingModel bOps
      have hm'_f : (byteArr pWork (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
          (byteArr pOps bOps ⋆ region (pWork + 16#64) 552 ⋆ emp)) m' := by
        dsimp only [res, execRingModel]; framecalc
      have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
        simp [u64ToLeBytes_length]
      have hload : m'.loadBytes pWork 16 = some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
        loadBytes_of_byteArr_sep hlen16 hm'_f
      refine ⟨#[u64ToLeBytes res.1 ++ u64ToLeBytes res.2],
        Native.ArenaReadsOuts.singleton (j := 0) (len := 16) (by simpa using hload), ?_⟩
      simp only [c0RingExecPost, hOpsD]; exact ⟨rfl, rfl⟩

/-- Precondition for `base = 0` FastInterp entrypoint `c0_ring_fi6`. -/
@[expose] public def c0RingFi6Pre (_opsBytes workBytes : List UInt8) (outCap : Nat) : Prop :=
  568 ≤ workBytes.length ∧ 16 ≤ outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_ring_fi6`. -/
@[expose] public def c0RingFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execRingModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

/-- Verified fuel-free `Spec6At` contract for `c0_ring_fi6`. -/
theorem c0RingFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.RingBuf.specs) c0RingBufMod c0_ring_fi6
      c0RingFi6Pre c0RingFi6Post := by
  refine FastInterp.Spec6At.mk ⟨rfl, rfl⟩ fun bs1 bs2 n hPre hfit => ?_
  rcases hPre with ⟨h568, h16⟩
  have hm1 := fi6_spec6_mem_split bs1 bs2 n (by omega) h16 hfit
  have hNodup : (Spec.RingBuf.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0RingBufMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.RingBuf.specs) Spec.RingBuf.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod : (Env.ofModule c0RingBufMod (Env.ofTable Spec.RingBuf.specs)).Has
      "c0_ring_exec" c0RingExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_ring_exec hSat xs mx Qx Xx hsp⟩
  refine c0_ring_fi6_wp (Env.ofModule c0RingBufMod (Env.ofTable Spec.RingBuf.specs)) hExecMod
    _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  have htoNat (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  refine ⟨by rw [htoNat _ (by omega)]; exact h568, by rw [htoNat _ (by omega)]; omega,
    by rw [htoNat _ (by omega)]; exact h16, by rw [htoNat _ (by omega)]; omega,
    bs1, bs2.length - 16, n - 16, emp, (htoNat _ (by omega)).symm, by omega,
    by rw [htoNat _ (by omega)], by rw [htoNat _ (by omega)], hm1, ?_⟩
  intro (m' : Mem 64) hm'
  let res := execRingModel bs1
  have hm'_f : (byteArr (FastInterp.po bs1.length bs2.length)
        (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      (byteArr FastInterp.p1 bs1 ⋆
       byteArr (FastInterp.p2 bs1.length) (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
       region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
       region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)) m' := by
    dsimp only [res, execRingModel]; framecalc
  have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
    simp [u64ToLeBytes_length]
  have hload : Mem.loadBytes m' (FastInterp.po bs1.length bs2.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
    loadBytes_of_byteArr_sep hlen16 hm'_f
  dsimp only [c0RingFi6Post, res, execRingModel]
  exact ⟨rfl, hload⟩

end

end LeanQbe.T.Std.Containers.Proofs.RingBuf
