/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Spec.BitSet
public import LeanQbe.T.Std.Containers.Proofs.BitSetBase
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# `C0BitSet` WP Proofs, `ModuleOk`, `NativeProc`, `Spec6At` (`Std/Containers/Proofs/BitSet.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) weakest-precondition proofs for all
12 functions of `c0BitSetMod`, plus `c0BitSetMod_moduleOk`, `c0BitSetUnit`, `c0BitSetExecProc`
(`NativeProc`), and `c0BitSetFi6Spec6` (`Spec6At`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.BitSet

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Spec.BitSet

open Std.ExtHashMap
open LeanQbe.T.Native

/-! ## Opcode Byte Decoder, `u64ToLeBytes` Bridges, & `exec` Loop Helpers -/

private theorem u64ToLeBytes_length (x : BitVec 64) : (u64ToLeBytes x).length = 8 := by
  simp [u64ToLeBytes]

private theorem u64ToLeBytes_eq_intToBytes_aux (n : Nat) :
    Int.toBytes 8 (n : Int) =
      (List.range 8).map (fun i => UInt8.ofNat ((n / 2 ^ (8 * i)) % 256)) := by
  apply List.ext_getElem (by rw [Int.toBytes_length]; simp)
  intro i hi _
  have hi8 : i < 8 := by rwa [Int.toBytes_length] at hi
  simp only [Int.toBytes, Int.take, List.getElem_map, List.getElem_range]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact congrArg UInt8.ofNat (by omega)

private theorem u64ToLeBytes_eq_intToBytes (x : BitVec 64) :
    Int.toBytes 8 x.toInt = u64ToLeBytes x := by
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
  rw [hmod, u64ToLeBytes_eq_intToBytes_aux]
  unfold u64ToLeBytes
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  have hpow : (x >>> BitVec.ofNat 64 (8 * i)).toNat = x.toNat / 2 ^ (8 * i) := by
    have hsh : x >>> BitVec.ofNat 64 (8 * i) = x >>> (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64)]
    rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hpow]

private theorem u64ToLeBytes_eq_bytesOf1 (x : BitVec 64) :
    u64ToLeBytes x = bytesOf (t := i64) [x] := by
  have h1 : bytesOf (t := i64) [x] = Int.toBytes 8 x.toInt := by
    simp only [bytesOf, toBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show i64.bytes = 8 from rfl]
    rw [show (8 * i64.bytes : Nat) = 64 from rfl, BitVec.setWidth_eq, BitVec.toInt_eq_toNat_bmod]
  rw [h1]
  exact (u64ToLeBytes_eq_intToBytes x).symm

private theorem array64_two_eq_byteArr (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (u64ToLeBytes a ++ u64ToLeBytes b) := by
  have hlenA : (u64ToLeBytes a).length = 8 := u64ToLeBytes_length a
  have hlenB : (u64ToLeBytes b).length = 8 := u64ToLeBytes_length b
  rw [byteArr_append, hlenA, byteArr_eq_bytes p _ (by omega),
    byteArr_eq_bytes (p + 8#64) _ (by omega),
    u64ToLeBytes_eq_bytesOf1 a, u64ToLeBytes_eq_bytesOf1 b,
    ← array64_eq_bytes p [a] (by simp),
    ← array64_eq_bytes (p + 8#64) [b] (by simp),
    array64_eq_array, array64_eq_array]
  change array (t := i64) p ([a] ++ [b]) = _
  rw [array_append (t := i64) p [a] [b], List.length_singleton, Nat.mul_one,
    show i64.bytes = 8 from rfl]

private theorem bytes_ext_eq {a : BitVec 64} {xs ys : List UInt8} {m : Mem 64}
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

private theorem bytesOf_i64_flatMap_u64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = ws.flatMap u64ToLeBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcons : bytesOf (t := i64) (w :: ws) =
        bytesOf (t := i64) [w] ++ bytesOf (t := i64) ws := by
      simp [bytesOf]
    rw [hcons, List.flatMap_cons, ← u64ToLeBytes_eq_bytesOf1 w, ih]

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

private theorem bytesToU64At_zero_cons8 (x : BitVec 64) (rest : List UInt8) :
    bytesToU64At (u64ToLeBytes x ++ rest) 0 = x := by
  have hget : ∀ k, k < 8 → ((u64ToLeBytes x ++ rest).getD (0 + k) 0).toNat =
      (x >>> BitVec.ofNat 64 (8 * k)).toNat % 256 := by
    intro k hk
    have hlen : (u64ToLeBytes x).length = 8 := u64ToLeBytes_length x
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hlen ▸ hk), List.getElem?_eq_getElem (hlen ▸ hk),
      Option.getD_some]
    simp only [u64ToLeBytes, List.getElem_map, List.getElem_range]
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
  have hdiv : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
      j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
  rcases hdiv with h | h | h | h | h | h | h | h <;> simp [h]

private theorem bytesToU64At_drop (bs : List UInt8) (a b : Nat) :
    bytesToU64At bs (a + b) = bytesToU64At (bs.drop a) b := by
  have hget : ∀ i, bs.getD (a + b + i) 0 = (bs.drop a).getD (b + i) 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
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
      | nil => simp
      | cons _ _ ih => simp [u64ToLeBytes_length, ih]; omega
    rw [hlen, List.length_take, Nat.min_eq_left (by omega)]
  rw [hsplit, List.append_assoc, List.append_assoc, ← hpreLen,
    ← Nat.add_zero ((ws.take j).flatMap u64ToLeBytes).length,
    bytesToU64At_drop, List.drop_left, getElem!_pos ws j hj]
  exact bytesToU64At_zero_cons8 ws[j] _

private theorem decodeOpPairs_length (bs : List UInt8) :
    (decodeOpPairs bs).length = bs.length / 16 := by
  simp [decodeOpPairs]

private theorem opsBytes_as_array64 (opsPtr : BitVec 64) (opsBytes : List UInt8)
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
    simp [npairs]; omega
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

private theorem loadBytes_of_byteArr_sep {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length < 2 ^ 64)
    (hm : (byteArr a bs ⋆ R) m) : m.loadBytes a bs.length = some bs := by
  rw [byteArr_eq_At a bs (by omega)] at hm
  exact Mem.loadBytes_sep bs a bs.length R m hm rfl (by omega)

private def execPrefix (ops : List (BitVec 64 × BitVec 64)) :
    Nat → BitVec 64 × List Bool × List Bool
  | 0 => (0#64, List.replicate 256 false, List.replicate 256 false)
  | k + 1 =>
    let (acc, bs1, bs2) := execPrefix ops k
    if _h : k < ops.length then
      let (bs1', bs2', res) := bitsetExecStep bs1 bs2 ops[k].1 ops[k].2
      (acc * 1315423911#64 ^^^ (res + BitVec.ofNat 64 k * 17#64 + 1#64), bs1', bs2')
    else (acc, bs1, bs2)

private theorem bitsetExecStep_length (bs1 bs2 : List Bool) (code arg : BitVec 64)
    (h1 : bs1.length ≤ 256) (h2 : bs2.length ≤ 256) :
    (bitsetExecStep bs1 bs2 code arg).1.length ≤ 256 ∧
    (bitsetExecStep bs1 bs2 code arg).2.1.length ≤ 256 := by
  unfold bitsetExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]; simp [bsSet_length, h1, h2]
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]; simp [bsClr_length, h1, h2]
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; simp [h1, h2]
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]; simp [h1, h2]
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]; simp [h1, h2]
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; simp [bsSet_length, h1, h2]
            · rw [ite_eq_right c5]
              by_cases c6 : code == 6#64
              · rw [ite_eq_left c6]
                by_cases heq : bs1.length = bs2.length
                · have hu : (bsUnion bs1 bs2).length = bs1.length := bsUnion_length heq
                  simp [beq_iff_eq.mpr heq, hu, h1, h2]
                · simp [mt beq_iff_eq.mp heq, h1, h2]
              · rw [ite_eq_right c6]
                by_cases c7 : code == 7#64
                · rw [ite_eq_left c7]
                  by_cases heq : bs1.length = bs2.length
                  · have hi : (bsInter bs1 bs2).length = bs1.length := bsInter_length heq
                    simp [beq_iff_eq.mpr heq, hi, h1, h2]
                  · simp [mt beq_iff_eq.mp heq, h1, h2]
                · rw [ite_eq_right c7]
                  by_cases c8 : code == 8#64
                  · rw [ite_eq_left c8]; simp [List.length_replicate, h1, h2]
                  · rw [ite_eq_right c8]
                    have hmod : (arg &&& 255#64).toNat < 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    simp only [List.length_replicate]
                    omega

private theorem execPrefix_length (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.1.length ≤ 256 ∧ (execPrefix ops k).2.2.length ≤ 256 := by
  induction k with
  | zero => simp only [execPrefix, List.length_replicate]; exact ⟨by decide, by decide⟩
  | succ k ih =>
    dsimp only [execPrefix]
    split
    · exact bitsetExecStep_length _ _ _ _ ih.1 ih.2
    · exact ih

private theorem execBitSetLoop_drop_eq (ops : List (BitVec 64 × BitVec 64)) :
    ∀ n k, n + k = ops.length →
      let st := execPrefix ops k
      execBitSetLoop (ops.drop k) k st.1 st.2.1 st.2.2 = execPrefix ops ops.length
  | 0, k, h => by
    have heq : k = ops.length := by omega
    subst heq
    simp [List.drop_length, execBitSetLoop]
  | n + 1, k, h => by
    have hk : k < ops.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    simp only [execBitSetLoop]
    have hstep := execBitSetLoop_drop_eq ops n (k + 1) (by omega)
    simpa [execPrefix, hk] using hstep

private theorem numWords_le4_of_le256 {n : Nat} (h : n ≤ 256) : numWords n ≤ 4 := by
  simp [numWords]; omega

private theorem bitSet_at_word_tail_elim {pBs w1 : BitVec 64} {bs : List Bool}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 256)
    (hm : (BitSet.At pBs w1 bs ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
      (32 - 8 * numWords bs.length) ⋆ R) m) :
    (region pBs 24 ⋆ region w1 32 ⋆ R) m := by
  have hm' : (BitSet.At pBs w1 bs ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨_, ws, hmatch, hm0⟩ := bitSet_at_elim hm'
  have hnw : ws.length = numWords bs.length := hmatch.2.1
  have hnw4 := numWords_le4_of_le256 hlen
  let hdr : C0BitSet :=
    { words := w1, nbits := BitVec.ofNat 64 bs.length, nwords := BitVec.ofNat 64 ws.length }
  have hreg1 : ∀ f, bytes pBs hdr.toBytes f → region pBs 24 f :=
    fun _ hf => by simpa [hdr, C0BitSet.toBytes_length] using bytes_to_region hf
  have hreg2 : ∀ f, array (t := i64) w1 ws f → region w1 (8 * numWords bs.length) f := by
    intro f hf
    rw [← hnw]
    have hf64 : array64 w1 ws f := by rwa [array64_eq_array]
    exact array64_to_region_len rfl (by omega) hf64
  have hm1 : (region pBs 24 ⋆ region w1 (8 * numWords bs.length) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R) m := by
    have hA : (bytes pBs hdr.toBytes ⋆ (array (t := i64) w1 ws ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_cast hm0 (by ac_rfl)
    have hB1 : (bytes pBs hdr.toBytes ⋆ (region w1 (8 * numWords bs.length) ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_mono_r (fun _ h => sep_mono hreg2 h) hA
    have hB2 : (region pBs 24 ⋆ (region w1 (8 * numWords bs.length) ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_mono hreg1 hB1
    exact sep_cast hB2 (by ac_rfl)
  have hmerge : (region w1 (8 * numWords bs.length) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length)) (32 - 8 * numWords bs.length)) =
      region w1 32 :=
    region_merge_eq (by omega) (by decide)
  have hm2 : (region pBs 24 ⋆
      ((region w1 (8 * numWords bs.length) ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length)) ⋆ R)) m := sep_cast hm1 (by ac_rfl)
  rw [hmerge] at hm2
  exact sep_cast hm2 (by ac_rfl)

private theorem region32_split_init {pBs w1 : BitVec 64} {nb : Nat} (hnb : nb ≤ 256)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region pBs 24 ⋆ region w1 32 ⋆ R) m) :
    ∃ hdr ws, hdr.length = C0BitSet.sizeof ∧ ws.length = numWords nb ∧
      (bytes pBs hdr ⋆ array (t := i64) w1 ws ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R) m := by
  have hnw4 := numWords_le4_of_le256 hnb
  have hsplit : region w1 32 = (region w1 (8 * numWords nb) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb)) :=
    region_split_eq (by omega) (by decide)
  have hm_w : (region pBs 24 ⋆ (region w1 32 ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [hsplit] at hm_w
  obtain ⟨f1, f2, hu1, hd1, ⟨hdr, hhdr, rfl⟩, hf2⟩ := sep_iff.mp hm_w
  obtain ⟨f2a, f2b, hu2, hd2, hf2a, hf2b⟩ := sep_iff.mp hf2
  obtain ⟨f2a1, f2a2, hu3, hd3, hwa, htail⟩ := sep_iff.mp hf2a
  obtain ⟨ws, hws, hws_arr⟩ := region_to_word8Array (numWords nb) (by omega) hwa
  rw [← array64_eq_word8Array, array64_eq_array] at hws_arr
  refine ⟨hdr, ws, hhdr, hws, ?_⟩
  exact sep_cast (sep_iff.mpr ⟨_, f2, hu1, hd1, rfl, sep_iff.mpr ⟨f2a, f2b, hu2, hd2,
    sep_iff.mpr ⟨f2a1, f2a2, hu3, hd3, hws_arr, htail⟩, hf2b⟩⟩) (by ac_rfl)

public section

private theorem c0_bitset_exec_step_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec)
    (pBs1 w1 pBs2 w2 code arg : BitVec 64)
    (bs1 bs2 : List Bool) (hbs1 : bs1.length ≤ 256) (hbs2 : bs2.length ≤ 256)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (BitSet.At pBs1 w1 bs1 ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length)) (32 - 8 * numWords bs1.length) ⋆
      BitSet.At pBs2 w2 bs2 ⋆
      region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R) m)
    (hQ : ∀ m',
      let st := bitsetExecStep bs1 bs2 code arg
      (BitSet.At pBs1 w1 st.1 ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords st.1.length)) (32 - 8 * numWords st.1.length) ⋆
        BitSet.At pBs2 w2 st.2.1 ⋆
        region (w2 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
          (32 - 8 * numWords st.2.1.length) ⋆ R) m' →
      J (st.2.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
            (Arg.var pBs1, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.call "c0_bitset_clr" (as := [i64, i64]) (bs := [i64])
                  (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 2, ())⟩
                    fun p =>
                    .jnz (Arg.var p.fst)
                      (.call "c0_bitset_test" (as := [i64, i64]) (bs := [i64])
                        (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.call "c0_bitset_count" (as := [i64]) (bs := [i64])
                              (Arg.var pBs1, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.call "c0_bitset_next_set" (as := [i64, i64]) (bs := [i64])
                                    (Arg.var pBs1, Arg.var arg, ()) fun r =>
                                    .jump Js.fst (Arg.var r.fst, ()))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
                                          (Arg.var pBs2, Arg.var arg, ()) fun r =>
                                          .jump Js.fst (Arg.var r.fst, ()))
                                        (.group (fun _ =>
                                            Blocks.cons (fun (p : Tup Val [i64]) =>
                                              .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                            fun Js =>
                                          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                              (Arg.var code, Arg.imm 6, ())⟩ fun p =>
                                            .jnz (Arg.var p.fst)
                                              (.call "c0_bitset_union" (as := [i64, i64])
                                                (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                fun r => .jump Js.fst (Arg.var r.fst, ()))
                                              (.group (fun _ =>
                                                  Blocks.cons (fun (p : Tup Val [i64]) =>
                                                    .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                                  fun Js =>
                                                .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                                    (Arg.var code, Arg.imm 7, ())⟩ fun p =>
                                                  .jnz (Arg.var p.fst)
                                                    (.call "c0_bitset_inter" (as := [i64, i64])
                                                      (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                      fun r => .jump Js.fst (Arg.var r.fst, ()))
                                                    (.group (fun _ =>
                                                        Blocks.cons (fun (p : Tup Val [i64]) =>
                                                          .jump Js.fst (Arg.var p.fst, ()))
                                                          Blocks.nil) fun Js =>
                                                      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool
                                                          (by simp), (Arg.var code, Arg.imm 8, ())⟩
                                                          fun p =>
                                                        .jnz (Arg.var p.fst)
                                                          (.call "c0_bitset_clear" (as := [i64])
                                                            (bs := []) (Arg.var pBs1, ()) fun _ =>
                                                            .jump Js.fst (Arg.imm 1, ()))
                                                          (.let_ ⟨OpCode.and i64,
                                                              (Arg.var arg, Arg.imm 255, ())⟩
                                                              fun pnb =>
                                                            .call "c0_bitset_init"
                                                              (as := [i64, i64, i64]) (bs := [i64])
                                                              (Arg.var pBs1, Arg.var w1,
                                                                Arg.var pnb.fst, ()) fun r =>
                                                              .call "c0_bitset_init"
                                                                (as := [i64, i64, i64])
                                                                (bs := [i64]) (Arg.var pBs2,
                                                                  Arg.var w2, Arg.var pnb.fst, ())
                                                                fun _ => .jump Js.fst
                                                                  (Arg.var r.fst, ())))))))))))
      m := by
  let R1 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆ BitSet.At pBs2 w2 bs2 ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  let R12 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  by_cases h0 : code = 0#64
  · subst h0
    simp only [bitsetExecStep, beq_self_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
    have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
    clear hm
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
      refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
      clear hm1; rw [wp_jump]; exact hQ m' (by dsimp only [R1] at hm'; framecalc)
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [bitsetExecStep, show (1#64 == 0#64) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsClr_length] at hQ ⊢
      have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
      clear hm; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, c0BitSetClrSpec]
        refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
        clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [bitsetExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
        clear hm; sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTest; dsimp only [vals, Arg.val, c0BitSetTestSpec]
          refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
          clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [bitsetExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
          clear hm; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
            refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
            clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [bitsetExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
            clear hm; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val, c0BitSetNextSetSpec]
              refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
              clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [bitsetExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
              let R2 := BitSet.At pBs1 w1 bs1 ⋆
                region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
                  (32 - 8 * numWords bs1.length) ⋆
                region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                  (32 - 8 * numWords bs2.length) ⋆ R
              have hm2 : (BitSet.At pBs2 w2 bs2 ⋆ R2) m := by dsimp only [R2]; framecalc
              clear hm
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
                refine ⟨w2, bs2, R2, hm2, fun m' hm' => ?_⟩
                clear hm2; sym => fsteps; ftactic => dsimp only [R2] at hm'; framecalc
            · by_cases h6 : code = 6#64
              · subst h6
                simp only [bitsetExecStep, show (6#64 == 0#64) = false by decide,
                  show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
                  show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
                  show (6#64 == 5#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte] at hQ ⊢
                have hm12 : (BitSet.At pBs1 w1 bs1 ⋆ BitSet.At pBs2 w2 bs2 ⋆ R12) m := by
                  dsimp only [R12]; framecalc
                clear hm
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hUnion; dsimp only [vals, Arg.val, c0BitSetUnionSpec]
                  refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                  clear hm12; sym => fsteps; ftactic =>
                    try rw [wp_jump]
                    by_cases heql : bs1.length = bs2.length
                    · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsUnion_length heql] at hm' hQ ⊢
                      exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                    · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte] at hm' hQ ⊢
                      exact hQ m' (by dsimp only [R12] at hm'; framecalc)
              · by_cases h7 : code = 7#64
                · subst h7
                  simp only [bitsetExecStep, show (7#64 == 0#64) = false by decide,
                    show (7#64 == 1#64) = false by decide, show (7#64 == 2#64) = false by decide,
                    show (7#64 == 3#64) = false by decide, show (7#64 == 4#64) = false by decide,
                    show (7#64 == 5#64) = false by decide, show (7#64 == 6#64) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                  have hm12 : (BitSet.At pBs1 w1 bs1 ⋆ BitSet.At pBs2 w2 bs2 ⋆ R12) m := by
                    dsimp only [R12]; framecalc
                  clear hm
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hInter
                    dsimp only [vals, Arg.val, c0BitSetInterSpec]
                    refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                    clear hm12; sym => fsteps; ftactic =>
                      try rw [wp_jump]
                      by_cases heql : bs1.length = bs2.length
                      · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsInter_length heql] at hm' hQ ⊢
                        exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                      · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte]
                          at hm' hQ ⊢
                        exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                · by_cases h8 : code = 8#64
                  · subst h8
                    simp only [bitsetExecStep, show (8#64 == 0#64) = false by decide,
                      show (8#64 == 1#64) = false by decide, show (8#64 == 2#64) = false by decide,
                      show (8#64 == 3#64) = false by decide, show (8#64 == 4#64) = false by decide,
                      show (8#64 == 5#64) = false by decide, show (8#64 == 6#64) = false by decide,
                      show (8#64 == 7#64) = false by decide, beq_self_eq_true,
                      Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    have hm_c : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
                    clear hm
                    obtain ⟨h58_1, ws1, hm1, hm_sep⟩ := bitSet_at_elim hm_c
                    clear hm_c
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hClear
                      dsimp only [vals, Arg.val, c0BitSetClearSpec]
                      refine ⟨w1, bs1.length, ws1, R1, by omega, hm1.2.1, hm_sep, fun m' hm' => ?_⟩
                      clear hm_sep; sym => fsteps; ftactic =>
                        dsimp only [R1] at hm'; simp only [List.length_replicate]; framecalc
                  · simp only [bitsetExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                      mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                      mt beq_iff_eq.mp h5, mt beq_iff_eq.mp h6, mt beq_iff_eq.mp h7,
                      mt beq_iff_eq.mp h8, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    let nb := (arg &&& 255#64).toNat
                    have hnb : nb < 256 := by
                      dsimp [nb]; change (arg.toNat &&& 255) < 256
                      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    have hm_a1 : (BitSet.At pBs1 w1 bs1 ⋆
                        region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
                          (32 - 8 * numWords bs1.length) ⋆
                        (BitSet.At pBs2 w2 bs2 ⋆
                         region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                           (32 - 8 * numWords bs2.length) ⋆ R)) m := by framecalc
                    clear hm
                    have hm_reg1 := bitSet_at_word_tail_elim hbs1 hm_a1; clear hm_a1
                    have hm_a2 : (BitSet.At pBs2 w2 bs2 ⋆
                        region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                          (32 - 8 * numWords bs2.length) ⋆
                        (region pBs1 24 ⋆ region w1 32 ⋆ R)) m := by framecalc
                    clear hm_reg1
                    have hm_reg2 := bitSet_at_word_tail_elim hbs2 hm_a2; clear hm_a2
                    have hm_sp1 : (region pBs1 24 ⋆ region w1 32 ⋆
                        (region pBs2 24 ⋆ region w2 32 ⋆ R)) m := by framecalc
                    clear hm_reg2
                    obtain ⟨hdr1, ws1, hhdr1, hws1, hm_i1⟩ :=
                      region32_split_init (nb := nb) (by omega) hm_sp1
                    clear hm_sp1
                    let Ri1 := region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                        (32 - 8 * numWords nb) ⋆ region pBs2 24 ⋆ region w2 32 ⋆ R
                    have hm_i1' : (bytes pBs1 hdr1 ⋆ array (t := i64) w1 ws1 ⋆ Ri1) m := by
                      dsimp only [Ri1]; framecalc
                    clear hm_i1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr1, ws1, Ri1, hhdr1,
                        hws1, hm_i1', fun m1 hm1 => ?_⟩
                      clear hm_i1'
                      have hm_i2a : (region pBs2 24 ⋆ region w2 32 ⋆
                          (BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                           region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                             (32 - 8 * numWords nb) ⋆ R)) m1 := by
                        dsimp only [Ri1] at hm1; framecalc
                      clear hm1
                      obtain ⟨hdr2, ws2, hhdr2, hws2, hm_i2⟩ :=
                        region32_split_init (nb := nb) (by omega) hm_i2a
                      clear hm_i2a
                      let Ri2 := region (w2 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆
                        BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                        region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆ R
                      have hm_i2' : (bytes pBs2 hdr2 ⋆ array (t := i64) w2 ws2 ⋆ Ri2) m1 := by
                        dsimp only [Ri2]; framecalc
                      clear hm_i2
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr2, ws2, Ri2, hhdr2,
                        hws2, hm_i2', fun m2 hm2 => ?_⟩
                      clear hm_i2'
                      sym => fsteps; ftactic =>
                        dsimp only [Ri2] at hm2; simp only [List.length_replicate]; framecalc

/-- WP proof for `c0_bitset_exec`. -/
theorem c0_bitset_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec) :
    ∀ (xs : Tup Val c0_bitset_exec.as) (m : Mem 64)
      (Q : Post c0_bitset_exec.rs) (X : XPost),
    c0BitSetExecSpec xs m Q X → Func.wp Γ c0_bitset_exec.body xs m Q X := by
  dsimp only [c0_bitset_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetExecSpec] at hSpec
  rcases hSpec with ⟨h128, hworkLt, opsBytes, workRem, R, hopsLen, hopsLt, hrem, hm, hQ⟩
  have hm_top : (byteArr opsPtr opsBytes ⋆
      (region workPtr 16 ⋆ region (workPtr + 16#64) workRem ⋆ R)) m := by framecalc
  obtain ⟨opWords, hopLen, hopGet, heqOps, hm_ops⟩ :=
    opsBytes_as_array64 opsPtr opsBytes hopsLt hm_top
  let ops := decodeOpPairs opsBytes
  have hopsLen_eq : ops.length = opsBytes.length / 16 := decodeOpPairs_length opsBytes
  have hm_out16 : (region workPtr 16 ⋆ (region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by
    framecalc
  clear hm hm_top hm_ops
  obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm_out16
  clear hm_out16
  obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
  rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
  have hm_arrOut : (array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
    have hm_tmp := sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩
    framecalc
  have hrem_sp : region (workPtr + 16#64) workRem =
      (region (workPtr + 16#64) 24 ⋆
       region (workPtr + 40#64) 24 ⋆
       region (workPtr + 64#64) 32 ⋆
       region (workPtr + 96#64) 32 ⋆
       region (workPtr + 128#64) (workLen.toNat - 128)) := by
    have ha40 : workPtr + 16#64 + BitVec.ofNat 64 24 = workPtr + 40#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
    have ha64 : workPtr + 40#64 + BitVec.ofNat 64 24 = workPtr + 64#64 := by
      rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ptr_add_ofNat_assoc]
    have ha96 : workPtr + 64#64 + BitVec.ofNat 64 32 = workPtr + 96#64 := by
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ptr_add_ofNat_assoc]
    have ha128 : workPtr + 96#64 + BitVec.ofNat 64 32 = workPtr + 128#64 := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ptr_add_ofNat_assoc]
    have hs1 := region_split_eq (a := workPtr + 16#64) (n1 := 24) (n2 := workRem - 24)
      (n := workRem) (by omega) (by omega)
    have hs2 := region_split_eq (a := workPtr + 40#64) (n1 := 24) (n2 := workRem - 48)
      (n := workRem - 24) (by omega) (by omega)
    have hs3 := region_split_eq (a := workPtr + 64#64) (n1 := 32) (n2 := workRem - 80)
      (n := workRem - 48) (by omega) (by omega)
    have hs4 := region_split_eq (a := workPtr + 96#64) (n1 := 32) (n2 := workLen.toNat - 128)
      (n := workRem - 80) (by omega) (by omega)
    rw [hs1, ha40, hs2, ha64, hs3, ha96, hs4, ha128]
    simp only [sep_assoc]
  rw [hrem_sp] at hm_arrOut
  have hm_init1 : (region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
      (array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 40#64) 24 ⋆
       region (workPtr + 96#64) 32 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
       array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by
    framecalc
  clear hm_arrOut
  obtain ⟨hdr1, ws1, hhdr1, hws1, hm_bs1⟩ := region32_split_init (nb := 256) (by decide) hm_init1
  clear hm_init1
  let Rinit1 := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords 256))
      (32 - 8 * numWords 256) ⋆
    array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 40#64) 24 ⋆
    region (workPtr + 96#64) 32 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
    array (t := i64) opsPtr opWords ⋆
    byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
      (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
  have hm_bs1' : (bytes (workPtr + 16#64) hdr1 ⋆
      array (t := i64) (workPtr + 64#64) ws1 ⋆ Rinit1) m := by
    dsimp only [Rinit1]; framecalc
  clear hm_bs1
  unfold Func.wp c0_bitset_exec_body
  sym =>
    fsteps_nogrp
    · tactic =>
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr1, ws1, Rinit1, hhdr1, hws1, hm_bs1', fun m1 hm1 => ?_⟩
        clear hm_bs1'
        have hm_init2 : (region (workPtr + 40#64) 24 ⋆ region (workPtr + 96#64) 32 ⋆
            (array (t := i64) workPtr [ow0, ow1] ⋆ BitSet.At (workPtr + 16#64) (workPtr + 64#64)
              (List.replicate 256 false) ⋆
             region (workPtr + 128#64) (workLen.toNat - 128) ⋆
             array (t := i64) opsPtr opWords ⋆
             byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
               (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m1 := by
          dsimp only [Rinit1] at hm1
          simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero] at hm1
          framecalc
        clear hm1
        obtain ⟨hdr2, ws2, hhdr2, hws2, hm_bs2⟩ :=
          region32_split_init (nb := 256) (by decide) hm_init2
        clear hm_init2
        let Rinit2 := region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords 256))
            (32 - 8 * numWords 256) ⋆
          array (t := i64) workPtr [ow0, ow1] ⋆ BitSet.At (workPtr + 16#64) (workPtr + 64#64)
            (List.replicate 256 false) ⋆
          region (workPtr + 128#64) (workLen.toNat - 128) ⋆
          array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
        have hm_bs2' : (bytes (workPtr + 40#64) hdr2 ⋆
            array (t := i64) (workPtr + 96#64) ws2 ⋆ Rinit2) m1 := by
          dsimp only [Rinit2]; framecalc
        clear hm_bs2
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr2, ws2, Rinit2, hhdr2, hws2, hm_bs2', fun m2 hm2 => ?_⟩
        clear hm_bs2'
        have hnops_bv : (opsLen >>> 4).toNat = ops.length := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hopsLen, hopsLen_eq]
        let tailR : Mem 64 → Prop :=
          array (t := i64) workPtr [ow0, ow1] ⋆
          region (workPtr + 128#64) (workLen.toNat - 128) ⋆
          array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
        refine wp_while_record
          (ts := [i64, i64]) (α := Nat)
          (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
          (fun oi => ops.length - oi)
          (fun oi => oi ≤ ops.length)
          (fun oi =>
            let st := execPrefix ops oi
            BitSet.At (workPtr + 16#64) (workPtr + 64#64) st.2.1 ⋆
            region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
              (32 - 8 * numWords st.2.1.length) ⋆
            BitSet.At (workPtr + 40#64) (workPtr + 96#64) st.2.2 ⋆
            region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords st.2.2.length))
              (32 - 8 * numWords st.2.2.length) ⋆ tailR)
          emp
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              apply hJ (st := 0)
              · exact Nat.zero_le _
              · have hm_start : (BitSet.At (workPtr + 16#64) (workPtr + 64#64)
                    (List.replicate 256 false) ⋆
                    BitSet.At (workPtr + 40#64) (workPtr + 96#64) (List.replicate 256 false) ⋆
                    tailR) m2 := by
                  rw [show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hm2
                  dsimp only [Rinit2] at hm2
                  simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide,
                    region_zero] at hm2
                  dsimp only [tailR] at hm2 ⊢; framecalc
                clear hm2
                have hst0 : execPrefix ops 0 =
                    (0#64, List.replicate 256 false, List.replicate 256 false) := rfl
                dsimp only; rw [hst0, List.length_replicate, sep_emp]
                simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero]
                dsimp only [tailR] at hm_start ⊢; framecalc
        · intro J oi ml hoi hml ih
          by_cases hdone : ops.length ≤ oi
          · have heq : oi = ops.length := by omega
            subst heq
            have hloop_eq : execBitSetLoop ops 0 0#64 (List.replicate 256 false)
                (List.replicate 256 false) = execPrefix ops ops.length := by
              have h := execBitSetLoop_drop_eq ops ops.length 0 (by omega)
              have h0 : execPrefix ops 0 =
                  (0#64, List.replicate 256 false, List.replicate 256 false) := rfl
              simpa only [List.drop_zero, h0] using h
            let stFinal := execPrefix ops ops.length
            let Rcnt := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                (32 - 8 * numWords stFinal.2.1.length) ⋆
              BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
              region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                (32 - 8 * numWords stFinal.2.2.length) ⋆ tailR
            dsimp only [tailR] at hml
            rw [sep_emp] at hml
            have hml' : (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆ Rcnt) ml := by
              dsimp only [stFinal, Rcnt, tailR]; framecalc
            clear hml
            sym =>
              fsteps_nogrp
              · tactic =>
                  rename_i hc
                  change ops.length % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                  rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc
                  omega
              · ftactic =>
                  apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
                  refine ⟨workPtr + 64#64, stFinal.2.1, Rcnt, hml', fun m3 hm3 => ?_⟩
                  clear hml'
                  have hst_len := execPrefix_length ops ops.length
                  have hm3' : (array (t := i64) workPtr [ow0, ow1] ⋆
                      (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆
                       region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                         (32 - 8 * numWords stFinal.2.1.length) ⋆
                       BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                       region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                         (32 - 8 * numWords stFinal.2.2.length) ⋆
                       region (workPtr + 128#64) (workLen.toNat - 128) ⋆
                       array (t := i64) opsPtr opWords ⋆
                       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m3 := by
                    dsimp only [Rcnt, tailR] at hm3; framecalc
                  clear hm3
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i ms hm_stored
                      let Rbase := region (workPtr + 128#64) (workLen.toNat - 128) ⋆
                        array (t := i64) opsPtr opWords ⋆
                        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
                      have hm_a1 : (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆
                          region (workPtr + 64#64 +
                              BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                            (32 - 8 * numWords stFinal.2.1.length) ⋆
                          (array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆
                           BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                           region (workPtr + 96#64 +
                               BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                             (32 - 8 * numWords stFinal.2.2.length) ⋆ Rbase)) ms := by
                        clear hm3'; dsimp only [Rbase]; framecalc
                      clear hm_stored
                      have hm_regA := bitSet_at_word_tail_elim hst_len.1 hm_a1; clear hm_a1
                      have hm_b1 : (BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                          region (workPtr + 96#64 +
                              BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                            (32 - 8 * numWords stFinal.2.2.length) ⋆
                          (region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
                           array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆ Rbase)) ms := by
                        dsimp only [Rbase] at hm_regA ⊢; framecalc
                      clear hm_regA
                      have hm_regB := bitSet_at_word_tail_elim hst_len.2 hm_b1; clear hm_b1
                      have hm_glued : (byteArr opsPtr opsBytes ⋆
                          byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 (bsCount stFinal.2.1))) ⋆
                          region (workPtr + 16#64) workRem ⋆ R) ms := by
                        rw [← array64_two_eq_byteArr, hrem_sp, heqOps]
                        dsimp only [Rbase] at hm_regB; framecalc
                      clear hm_regB
                      dsimp only [ops] at hloop_eq
                      dsimp only [execBitSetModel, ops, stFinal] at hQ hm_glued ⊢
                      rw [hloop_eq] at hQ
                      exact hQ _ hm_glued
          · have hoi_lt : oi < ops.length := by omega
            have hinv_len := execPrefix_length ops oi
            have hoi_16 : (BitVec.ofNat 64 oi <<< 1) = BitVec.ofNat 64 (2 * oi) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            have hbase0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 = 2 * oi := by
              rw [hoi_16]; exact bs_u64_mul8_div8 (by omega)
            have hbase1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * oi + 1 := by
              rw [hoi_16, show BitVec.ofNat 64 (2 * oi) + 1#64 = BitVec.ofNat 64 (2 * oi + 1) from
                by apply BitVec.eq_of_toNat_eq
                   simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                     Nat.mod_eq_of_lt (by omega : 2 * oi < 2 ^ 64),
                     Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                     Nat.mod_eq_of_lt (by omega : 2 * oi + 1 < 2 ^ 64)]]
              exact bs_u64_mul8_div8 (by omega)
            let Rstep := region (workPtr + 128#64) (workLen.toNat - 128) ⋆
              byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆
              array (t := i64) workPtr [ow0, ow1] ⋆ R
            have hm_step : (array (t := i64) opsPtr opWords ⋆
                BitSet.At (workPtr + 16#64) (workPtr + 64#64) (execPrefix ops oi).2.1 ⋆
                region (workPtr + 64#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.1.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.1.length) ⋆
                BitSet.At (workPtr + 40#64) (workPtr + 96#64) (execPrefix ops oi).2.2 ⋆
                region (workPtr + 96#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.2.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.2.length) ⋆ Rstep) ml := by
              dsimp only [Rstep, tailR] at hml ⊢; rw [sep_emp] at hml; framecalc
            clear hml
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [wp]
                  intro Js hJs
                  apply @c0_bitset_exec_step_wp Γ hInit hClear hTest hSet hClr hCount hNext hUnion
                    hInter (workPtr + 16#64) (workPtr + 64#64) (workPtr + 40#64) (workPtr + 96#64)
                    opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                    opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]
                    (execPrefix ops oi).2.1 (execPrefix ops oi).2.2 hinv_len.1 hinv_len.2
                    (array (t := i64) opsPtr opWords ⋆ Rstep) ml [i64] Q X Js.fst (by framecalc)
                  clear hm_step; dsimp only; intro m' hm'
                  apply hJs.1 ((bitsetExecStep _ _ _ _).2.2, ()) m'; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [bs_getElem_eq_bang opWords _ hbase0,
                        bs_getElem_eq_bang opWords _ hbase1] at hm' ⊢
                      have hop_p := hopGet oi (by rw [← hopsLen_eq]; exact hoi_lt)
                      have hops_oi : ops[oi] = (bytesToU64At opsBytes (16 * oi),
                          bytesToU64At opsBytes (16 * oi + 8)) := by simp [ops, decodeOpPairs]
                      have h1 : ops[oi].1 = bytesToU64At opsBytes (16 * oi) :=
                        congrArg Prod.fst hops_oi
                      have h2 : ops[oi].2 = bytesToU64At opsBytes (16 * oi + 8) :=
                        congrArg Prod.snd hops_oi
                      rw [hop_p.1, hop_p.2, ← h1, ← h2] at hm' ⊢
                      have hoi1 :
                          (BitVec.ofNat 64 oi + 1 : BitVec 64) = BitVec.ofNat 64 (oi + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega : oi < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : oi + 1 < 2 ^ 64)]
                      have hpf : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((bitsetExecStep (execPrefix ops oi).2.1 (execPrefix ops oi).2.2
                              ops[oi].1 ops[oi].2).2.2 + BitVec.ofNat 64 oi * 17 + 1) := by
                        simp only [execPrefix, hoi_lt, ↓reduceDIte]; rfl
                      rw [hoi1, ← hpf]
                      refine ih (oi + 1) m' (by omega) (by omega) ?_
                      rw [sep_emp]; dsimp only [Rstep, tailR, execPrefix] at hm' ⊢
                      simp only [hoi_lt, ↓reduceDIte]; framecalc
              · tactic =>
                  rename_i hc; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                  rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc

/-- WP proof for `c0_bitset_fi6`. -/
theorem c0_bitset_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bitset_exec" c0BitSetExecSpec) :
    ∀ (xs : Tup Val c0_bitset_fi6.as) (m : Mem 64)
      (Q : Post c0_bitset_fi6.rs) (X : XPost),
    c0BitSetFi6Spec xs m Q X → Func.wp Γ c0_bitset_fi6.body xs m Q X := by
  dsimp only [c0_bitset_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetFi6Spec] at hSpec
  rcases hSpec with ⟨h128, hl2, h16, houtLt, opsBytes, workRem, outTail, R,
    hl1, hopsLt, hwRem, hoTail, hm, hQ⟩
  unfold Func.wp c0_bitset_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0BitSetExecSpec]
      have hm_exec : (byteArr p1 opsBytes ⋆ region p2 16 ⋆ region (p2 + 16#64) workRem ⋆
          (region po 16 ⋆ region (po + 16#64) outTail ⋆ R)) m := by framecalc
      clear hm
      refine ⟨h128, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, hm_exec, fun m1 hm1 => ?_⟩
      let res := execBitSetModel opsBytes
      have hm1' : (region po 16 ⋆ (array (t := i64) p2 [res.1, res.2] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R)) m1 := by
        rw [← array64_two_eq_byteArr] at hm1; clear hm_exec; framecalc
      obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm1'; clear hm1 hm1'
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
             rw [array64_two_eq_byteArr p2 res.1 res.2,
               array64_two_eq_byteArr po res.1 res.2] at hm_f
             clear hm_fin; framecalc
           dsimp only [res, execBitSetModel] at hQ hm_out ⊢; exact hm_out)

/-- Segment certificate for `c0BitSet_fns` (`12` functions). -/
theorem c0BitSetSegCert : SegCert [] c0BitSet_fns Spec.BitSet.specs := by
  intro Γ _ hSat
  simp only [TableImpl, c0BitSet_fns, Spec.BitSet.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_swar_popcnt64_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_init_wp Γ (has_c0_bitset_clear hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_test_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_count_wp Γ (has_c0_swar_popcnt64 hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_next_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_union_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_inter_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_exec_wp Γ
      (has_c0_bitset_init hSat) (has_c0_bitset_clear hSat) (has_c0_bitset_test hSat)
      (has_c0_bitset_set hSat) (has_c0_bitset_clr hSat) (has_c0_bitset_count hSat)
      (has_c0_bitset_next_set hSat) (has_c0_bitset_union hSat) (has_c0_bitset_inter hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_fi6_wp Γ (has_c0_bitset_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0BitSetMod`. -/
theorem c0BitSetMod_moduleOk : ModuleOk (Env.ofTable Spec.BitSet.specs) c0BitSetMod := by
  have hWf : AllFns Fn.Wf c0BitSetMod.fns := by
    repeat first
      | refine ⟨c0BitSetMod_fns_wf _ (by simp [c0BitSetMod, c0BitSet_fns]), ?_⟩
      | exact trivial
  exact ModuleOk.ofCanonical c0BitSetMod_checkAcyclic hWf rfl
    (fun Γ hSat => c0BitSetSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0BitSet`. -/
@[expose] def c0BitSetUnit : Native.QbeUnit where
  mod := c0BitSetMod
  env := Env.ofTable Spec.BitSet.specs
  modOk := c0BitSetMod_moduleOk

/-- Canonical native ABI for `c0_bitset_exec` (`1` read-only ops input, `128` B scratch). -/
@[expose] def c0BitSetExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[128] #[(0, 16)]

/-- Decidable native domain guard for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BitSetExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBitSetModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

/-- Verified `NativeProc` for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecProc : Native.NativeProc where
  unit := c0BitSetUnit
  fn := "c0_bitset_exec"
  abi := c0BitSetExecAbi
  dom := c0BitSetExecDom
  post := c0BitSetExecPost
  spec := by
    refine ⟨c0_bitset_exec.body, ?_, rfl, ?_, ?_⟩
    · simp only [c0BitSetUnit, c0BitSetMod, c0BitSet_fns, List.mem_cons]
      repeat (first | exact Or.inl rfl | apply Or.inr)
    · intro ins hdom; simp only [c0BitSetExecDom, Bool.and_eq_true] at hdom; exact hdom.2
    · intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m hm
      simp only [c0BitSetExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
      rcases hin with ⟨hinLen, hinGet⟩; rcases hscr with ⟨hscrLen, hscrGet⟩
      have hlen1 : inBufs.length = 1 := hinLen.trans hdom.1
      have hlenS : scrBufs.length = 1 := by
        simpa [c0BitSetExecAbi, Native.NativeAbi.ofArgs] using hscrLen
      rcases inBufs with _ | ⟨⟨pOps, bOps⟩, _ | _⟩ <;> simp at hlen1
      rcases scrBufs with _ | ⟨⟨pWork, bWork⟩, _ | _⟩ <;> simp at hlenS
      have hbOps : bOps = ins[0] := hinGet 0 (by omega)
      have hOpsD : ins.getD 0 [] = bOps := by simp [Array.getD, hdom.1, hbOps]
      have hbWork : bWork = List.replicate 128 0 := hscrGet 0 (by decide)
      have hWorkNw : pWork.toNat + bWork.length < 2 ^ 64 := hnwScr (pWork, bWork) (by simp)
      have hOpsNw : pOps.toNat + bOps.length < 2 ^ 64 := hnwIn (pOps, bOps) (by simp)
      simp only [Native.arenaMem, sep_emp, Native.nativeArgs, Native.evalNativeArg,
        c0BitSetExecAbi, Native.NativeAbi.ofArgs, List.getD, List.getElem?_cons_zero,
        Option.getD_some] at hm ⊢
      have hm1 : (byteArr pOps bOps ⋆ region pWork 16 ⋆ region (pWork + 16#64) 112 ⋆ emp) m := by
        have h1 : (bytes pOps bOps ⋆ region pWork 128) m := by
          refine sep_mono_r (fun _ hb => ⟨bWork, by simp [hbWork], hb.symm⟩) hm
        rw [← byteArr_eq_bytes pOps bOps (by omega),
          region_split_eq (a := pWork) (n1 := 16) (n2 := 112) (n := 128) rfl (by decide)] at h1
        framecalc
      have hNodup : (Spec.BitSet.specs.map SpecEntry.name).Nodup :=
        Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic
      have hSat : Env.Sat (Env.ofTable Spec.BitSet.specs) Spec.BitSet.specs :=
        Env.Sat.ofTable hNodup (fun _ h => h)
      refine c0_bitset_exec_wp (Env.ofTable Spec.BitSet.specs)
        (has_c0_bitset_init hSat) (has_c0_bitset_clear hSat) (has_c0_bitset_test hSat)
        (has_c0_bitset_set hSat) (has_c0_bitset_clr hSat) (has_c0_bitset_count hSat)
        (has_c0_bitset_next_set hSat) (has_c0_bitset_union hSat) (has_c0_bitset_inter hSat)
        _ m _ _ ?_
      have hlen_fit : bOps.length < 2 ^ 64 := by omega
      have hlen_bv : bOps.length = (BitVec.ofNat 64 bOps.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_fit]
      have hlen_w : (BitVec.ofNat 64 bWork.length).toNat = 128 := by simp [hbWork]
      refine ⟨by rw [hlen_w]; decide, by rw [hlen_w]; decide, bOps, 112, emp,
        hlen_bv, hlen_fit, by rw [hlen_w], hm1, fun (m' : Mem 64) hm' => ?_⟩
      let res := execBitSetModel bOps
      have hm'_f : (byteArr pWork (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
          (byteArr pOps bOps ⋆ region (pWork + 16#64) 112 ⋆ emp)) m' := by
        dsimp only [res, execBitSetModel]; framecalc
      have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
        simp [u64ToLeBytes_length]
      have hload : m'.loadBytes pWork 16 = some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
        loadBytes_of_byteArr_sep hlen16 hm'_f
      refine ⟨#[u64ToLeBytes res.1 ++ u64ToLeBytes res.2],
        Native.ArenaReadsOuts.singleton (j := 0) (len := 16) (by simpa using hload), ?_⟩
      simp only [c0BitSetExecPost, hOpsD]
      exact ⟨rfl, rfl⟩

/-- Precondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Pre (_opsBytes workBytes : List UInt8) (_outCap : Nat) : Prop :=
  128 ≤ workBytes.length ∧ 16 ≤ _outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execBitSetModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

/-- Verified fuel-free `Spec6At` contract for `c0_bitset_fi6`. -/
theorem c0BitSetFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.BitSet.specs) c0BitSetMod c0_bitset_fi6
      c0BitSetFi6Pre c0BitSetFi6Post := by
  refine FastInterp.Spec6At.mk ⟨rfl, rfl⟩ fun bs1 bs2 n hPre hfit => ?_
  rcases hPre with ⟨h128, h16⟩
  have hm0 : byteArr FastInterp.p1 (bs1 ++ bs2 ++ List.replicate n 0)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [byteArr_eq_bytes _ _ (by simp [List.length_append, List.length_replicate]; omega)]
    rfl
  rw [byteArr_append, byteArr_append] at hm0
  have hp2_eq : FastInterp.p1 + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    dsimp [FastInterp.p1, FastInterp.p2]; apply BitVec.eq_of_toNat_eq; simp
  have hpo_eq : FastInterp.p1 + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    dsimp [FastInterp.p1, FastInterp.po]; rw [List.length_append]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hp2_eq, hpo_eq] at hm0
  have hm_a : ((byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) bs2.length) ⋆
      region (FastInterp.po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    sep_mono_r (fun _ hc => by
      rw [byteArr_eq_bytes _ _ (by rw [List.length_replicate]; omega)] at hc
      simpa [List.length_replicate] using bytes_to_region hc)
      (sep_mono (fun _ h => sep_mono_r (fun _ hb => by
        rw [byteArr_eq_bytes _ _ (by omega)] at hb; exact bytes_to_region hb) h) hm0)
  rw [region_split_eq (a := FastInterp.p2 bs1.length) (n1 := 16) (n2 := bs2.length - 16)
      (by omega) (by omega),
    region_split_eq (a := FastInterp.po bs1.length bs2.length) (n1 := 16) (n2 := n - 16)
      (by omega) (by omega)] at hm_a
  have hm1 : (byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) 16 ⋆
      region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
      region (FastInterp.po bs1.length bs2.length) 16 ⋆
      region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    clear hm0; framecalc
  have hNodup : (Spec.BitSet.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.BitSet.specs) Spec.BitSet.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod : (Env.ofModule c0BitSetMod (Env.ofTable Spec.BitSet.specs)).Has
      "c0_bitset_exec" c0BitSetExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_bitset_exec hSat xs mx Qx Xx hsp⟩
  refine c0_bitset_fi6_wp (Env.ofModule c0BitSetMod (Env.ofTable Spec.BitSet.specs)) hExecMod
    _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  have htoNat (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  refine ⟨by rw [htoNat _ (by omega)]; exact h128, by rw [htoNat _ (by omega)]; omega,
    by rw [htoNat _ (by omega)]; exact h16, by rw [htoNat _ (by omega)]; omega,
    bs1, bs2.length - 16, n - 16, emp, (htoNat _ (by omega)).symm, by omega,
    by rw [htoNat _ (by omega)], by rw [htoNat _ (by omega)], hm1, ?_⟩
  intro (m' : Mem 64) hm'
  let res := execBitSetModel bs1
  have hm'_f : (byteArr (FastInterp.po bs1.length bs2.length)
        (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      (byteArr FastInterp.p1 bs1 ⋆
       byteArr (FastInterp.p2 bs1.length) (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
       region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
       region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)) m' := by
    dsimp only [res, execBitSetModel]; framecalc
  have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
    simp [u64ToLeBytes_length]
  have hload : Mem.loadBytes m' (FastInterp.po bs1.length bs2.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
    loadBytes_of_byteArr_sep hlen16 hm'_f
  dsimp only [c0BitSetFi6Post, res, execBitSetModel]
  exact ⟨rfl, hload⟩

end

end LeanQbe.T.Std.Containers.Proofs.BitSet
