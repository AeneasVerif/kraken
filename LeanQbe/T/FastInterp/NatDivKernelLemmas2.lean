/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernelLemmas1
public import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.VMSuperLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# `NatDivKernel` Proofs Part 2: `Mem 64` ↔ `ByteArray` Bridge & `natDivModMemFast`
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 3. `Mem 64` ↔ `ByteArray` Bridge & Exact `ByteArray` Uniqueness -/

private theorem int_toBytes_bv64_eq_nat_toBytes (x : BitVec 64) :
    Int.toBytes 8 x.toInt = Nat.toBytes 8 x.toNat := by
  rw [← Int.toBytes_emod]
  have hmod : x.toInt.take (8 * 8) = (x.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hx := x.isLt
    cases x.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · simp only [↓reduceIte]
      rw [show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) by decide,
        Int.sub_emod_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [hmod]
  exact int_toBytes_natCast' 8 x.toNat

private theorem nat_ofBytes_lt (bs : List UInt8) : Nat.ofBytes bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [Nat.ofBytes]
  | cons b bs ih =>
    have hcons : Nat.ofBytes (b :: bs) = Nat.ofBytes bs * 256 + b.toNat := rfl
    rw [hcons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toFin.isLt
    omega

private theorem bytes64_baLimbs_eq (mem : ByteArray) (off n : Nat)
    (h : off + n * 8 ≤ mem.size) :
    bytes64 (baLimbs mem off n) = baSlice mem off (n * 8) := by
  induction n generalizing off with
  | zero => simp [baLimbs, bytes64, baSlice]
  | succ k ih =>
    simp only [baLimbs, bytes64, List.flatMap_cons]
    have h8 : Int.toBytes 8 (BitVec.ofNat 64 (readBytesNatIn mem off 8)).toInt =
        baSlice mem off 8 := by
      rw [int_toBytes_bv64_eq_nat_toBytes, BitVec.toNat_ofNat, readBytesNatIn_eq]
      have hlt : Nat.ofBytes (baSlice mem off 8) < 2 ^ 64 := by
        have := nat_ofBytes_lt (baSlice mem off 8)
        rw [baSlice_length] at this
        simpa using this
      have h8len : (baSlice mem off 8).length = 8 := baSlice_length mem off 8
      rw [Nat.mod_eq_of_lt hlt]
      exact (Nat.toBytes_ofBytes 8 (baSlice mem off 8) (by omega)).trans
        (by rw [← h8len]; exact List.take_of_length_le (Nat.le_refl _))
    have hsl : baSlice mem off ((k + 1) * 8) =
        baSlice mem off 8 ++ baSlice mem (off + 8) (k * 8) := by
      have hadd : ∀ (a b o : Nat),
          baSlice mem o (a + b) = baSlice mem o a ++ baSlice mem (o + a) b := by
        intro a
        induction a with
        | zero => intro b o; simp [baSlice]
        | succ a' iha =>
          intro b o
          rw [show a' + 1 + b = (a' + b) + 1 by omega]
          simp only [baSlice, List.cons_append]
          congr 1
          rw [iha b (o + 1), show o + 1 + a' = o + (a' + 1) by omega]
      rw [show (k + 1) * 8 = 8 + k * 8 by omega]
      exact hadd 8 (k * 8) off
    change Int.toBytes 8 (BitVec.ofNat 64 (readBytesNatIn mem off 8)).toInt ++
        bytes64 (baLimbs mem (off + 8) k) = baSlice mem off ((k + 1) * 8)
    rw [h8, ih (off + 8) (by omega), hsl]

private theorem baSlice_getElem (mem : ByteArray) (off len i : Nat)
    (hfit : off + len ≤ mem.size) (hi : i < len) :
    (baSlice mem off len)[i]'(by rw [baSlice_length]; exact hi) = mem[off + i]'(by omega) := by
  induction len generalizing off i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [baSlice, List.getElem_cons_zero, Nat.add_zero]
      exact ba_get!_eq mem off (by omega)
    | succ j =>
      simp only [baSlice, List.getElem_cons_succ]
      have hih := ih (off + 1) j (by omega) (by omega)
      rw [hih]
      congr 1; omega
namespace NatDivImpl

public theorem mem_At_getElem_byte (mem : ByteArray) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < mem.size) :
    (mem.data.toList.At 0#64).get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  have h1 := get?_At_idx mem.data.toList 0#64 j (by omega) (by omega)
  simp only [BitVec.zero_add] at h1
  rw [h1, List.getElem?_eq_getElem (by omega)]
  rfl

public theorem mem_At_mem_iff (mem : ByteArray) (hsz : mem.size < USize.size) (p : BitVec 64) :
    p ∈ mem.data.toList.At 0#64 ↔ p.toNat < mem.size := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  rw [mem_At_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    omega
  · intro hp
    refine ⟨p.toNat, by omega, ?_⟩
    simp
end NatDivImpl
open NatDivImpl

private theorem array64_At_mem_iff {p : BitVec 64} {xs : List (BitVec 64)}
    (hfit : p.toNat + 8 * xs.length ≤ 2 ^ 64) (x : BitVec 64) :
    x ∈ (bytes64 xs).At p ↔ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 * xs.length := by
  rw [mem_At_iff, bytes64_length]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro ⟨hlo, hhi⟩
    refine ⟨x.toNat - p.toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem array64_At_get? {p : BitVec 64} {xs : List (BitVec 64)}
    (hfit : p.toNat + 8 * xs.length ≤ 2 ^ 64) {j : Nat}
    (hlo : p.toNat ≤ j) (hhi : j < p.toNat + 8 * xs.length) :
    ((bytes64 xs).At p).get? (BitVec.ofNat 64 j) =
      some ((bytes64 xs)[j - p.toNat]'(by rw [bytes64_length]; omega)) := by
  have hlen : (bytes64 xs).length = 8 * xs.length := bytes64_length xs
  have hadd : p + BitVec.ofNat 64 (j - p.toNat) = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← hadd, get?_At_idx (bytes64 xs) p (j - p.toNat) (by omega) (by omega),
    List.getElem?_eq_getElem (by omega)]

private theorem map_disjoint_of_mem_iff {m1 m2 : Mem 64}
    (h : ∀ x, x ∈ m1 → x ∉ m2) : m1.inter m2 = ∅ := by
  apply ExtHashMap.ext_getElem?
  intro x
  rw [ExtHashMap.getElem?_empty, ExtHashMap.getElem?_eq_none]
  intro hmem
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
  exact h x hmem.1 hmem.2

private theorem array64_eq_bytes64_At {p : BitVec 64} {xs : List (BitVec 64)}
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    induction xs generalizing p m with
    | nil =>
      rw [array64_nil, emp_iff] at hm
      rw [hm, bytes64, List.flatMap_nil, list_At_nil_eq_empty]
    | cons x xs ih =>
      rw [array64_cons, sep_iff] at hm
      rcases hm with ⟨m1, m2, hu, hd, h1, h2⟩
      have hlen : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
        simp only [Int.toBytes_length, bytes64_length]; simp at hfit; omega
      have hm2 : (bytes64 xs).At (p + 8#64) = m2 :=
        ih (p := p + 8#64) (m := m2) (by simp at hfit; omega) h2
      have hm1 : (Int.toBytes 8 x.toInt).At p = m1 := h1
      rw [← hu, ← hm1, ← hm2]
      have hcat : bytes64 (x :: xs) = Int.toBytes 8 x.toInt ++ bytes64 xs := rfl
      rw [hcat, List.At_append _ _ _ hlen, Int.toBytes_length]
  · rintro rfl
    exact array64_bytes p xs hfit
namespace NatDivImpl

public structure NatDivRanges (memSize : Nat) (a na b nb q r : UInt64) : Prop where
  naGe : 4 ≤ na.toNat
  naLt : na.toNat < 0x10000000
  nbGe : 2 ≤ nb.toNat
  nbLt : nb.toNat < 0x10000000
  aU : a.toUSize.toNat = a.toNat
  bU : b.toUSize.toNat = b.toNat
  qU : q.toUSize.toNat = q.toNat
  rU : r.toUSize.toNat = r.toNat
  aFit : a.toNat + na.toNat * 8 ≤ memSize
  bFit : b.toNat + nb.toNat * 8 ≤ memSize
  qFit : q.toNat + na.toNat * 8 ≤ memSize
  rFit : r.toNat + nb.toNat * 8 ≤ memSize
  dQA : q.toNat + na.toNat * 8 ≤ a.toNat ∨ a.toNat + na.toNat * 8 ≤ q.toNat
  dQB : q.toNat + na.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ q.toNat
  dRA : r.toNat + nb.toNat * 8 ≤ a.toNat ∨ a.toNat + na.toNat * 8 ≤ r.toNat
  dRB : r.toNat + nb.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ r.toNat
  dQR : q.toNat + na.toNat * 8 ≤ r.toNat ∨ r.toNat + nb.toNat * 8 ≤ q.toNat
  dAB : a.toNat + na.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ a.toNat
  topOff : (b + ((nb - 1) <<< 3)).toUSize.toNat = b.toNat + (nb.toNat - 1) * 8

public theorem natDivModRangesOk_unpack {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size)
    (hcore : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    NatDivRanges memSize a na b nb q r := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz' : memSize < 2 ^ System.Platform.numBits := hsz
  unfold natDivModRangesOk at hcore
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcore
  have hnaGe : 4 ≤ na.toNat := hcore.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hnaLt : na.toNat < 0x10000000 := hcore.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnbGe : 2 ≤ nb.toNat := hcore.1.1.1.1.1.1.1.1.1.1.1.2
  have hnbLt : nb.toNat < 0x10000000 := hcore.1.1.1.1.1.1.1.1.1.1.2
  have haShl : (na <<< 3).toNat = na.toNat * 8 := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbShl : (nb <<< 3).toNat = nb.toNat * 8 := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hRange : ∀ {p bytes : UInt64}, rangeInBoundsU64 memSize.toUInt64 p bytes = true →
      p.toUSize.toNat = p.toNat ∧ p.toNat + bytes.toNat ≤ memSize := fun {p bytes} hr => by
    unfold rangeInBoundsU64 at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hszNat : memSize.toUInt64.toNat = memSize := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hpLe : p.toNat ≤ memSize := by
      have : p.toNat ≤ memSize.toUInt64.toNat := hr.1; omega
    have hdiff : (memSize.toUInt64 - p).toNat = memSize - p.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hr.1, hszNat]
    have hbLe : bytes.toNat ≤ memSize - p.toNat := by
      have : bytes.toNat ≤ (memSize.toUInt64 - p).toNat := hr.2; omega
    have hpU : p.toUSize.toNat = p.toNat := by
      rw [UInt64.toNat_toUSize]
      exact Nat.mod_eq_of_lt
        (by simpa [USize.size] using (show p.toNat < 2 ^ System.Platform.numBits by omega))
    exact ⟨hpU, by omega⟩
  have ⟨haU, haFit⟩ := hRange hcore.1.1.1.1.1.1.1.1.1.2
  have ⟨hbU, hbFit⟩ := hRange hcore.1.1.1.1.1.1.1.1.2
  have ⟨hqU, hqFit⟩ := hRange hcore.1.1.1.1.1.1.1.2
  have ⟨hrU, hrFit⟩ := hRange hcore.1.1.1.1.1.1.2
  rw [haShl] at haFit hqFit; rw [hbShl] at hbFit hrFit
  have hDisj : ∀ {l1 len1 l2 len2 : UInt64},
      l1.toNat + len1.toNat ≤ memSize → l2.toNat + len2.toNat ≤ memSize →
      rangesDisjointU64 l1 len1 l2 len2 = true →
      l1.toNat + len1.toNat ≤ l2.toNat ∨ l2.toNat + len2.toNat ≤ l1.toNat :=
      fun {l1 len1 l2 len2} hf1 hf2 hd => by
    unfold rangesDisjointU64 at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    have h1 : (l1 + len1).toNat = l1.toNat + len1.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have h2 : (l2 + len2).toNat = l2.toNat + len2.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rcases hd with h1' | h2'
    · left; have : (l1 + len1).toNat ≤ l2.toNat := h1'; omega
    · right; have : (l2 + len2).toNat ≤ l1.toNat := h2'; omega
  have htopOff : (b + ((nb - 1) <<< 3)).toUSize.toNat = b.toNat + (nb.toNat - 1) * 8 := by
    have h1Le : (1 : UInt64) ≤ nb :=
      UInt64.le_iff_toNat_le.mpr (by change 1 ≤ nb.toNat; omega)
    have hsub : (nb - 1).toNat = nb.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ h1Le]; rfl
    have hsh : ((nb - 1) <<< 3).toNat = (nb.toNat - 1) * 8 := by
      rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, hsub,
        Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hadd : (b + ((nb - 1) <<< 3)).toNat = b.toNat + (nb.toNat - 1) * 8 := by
      rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_toUSize, hadd]
    exact Nat.mod_eq_of_lt (by
      simpa [USize.size] using
        (show b.toNat + (nb.toNat - 1) * 8 < 2 ^ System.Platform.numBits by omega))
  exact ⟨hnaGe, hnaLt, hnbGe, hnbLt, haU, hbU, hqU, hrU, haFit, hbFit, hqFit, hrFit,
    by have := hDisj (haShl ▸ hqFit) (haShl ▸ haFit) hcore.1.1.1.1.1.2; rwa [haShl] at this,
    by have := hDisj (haShl ▸ hqFit) (hbShl ▸ hbFit) hcore.1.1.1.1.2; rwa [haShl, hbShl] at this,
    by have := hDisj (hbShl ▸ hrFit) (haShl ▸ haFit) hcore.1.1.1.2; rwa [haShl, hbShl] at this,
    by have := hDisj (hbShl ▸ hrFit) (hbShl ▸ hbFit) hcore.1.1.2; rwa [hbShl] at this,
    by have := hDisj (haShl ▸ hqFit) (hbShl ▸ hrFit) hcore.1.2; rwa [haShl, hbShl] at this,
    by have := hDisj (haShl ▸ haFit) (hbShl ▸ hbFit) hcore.2; rwa [haShl, hbShl] at this,
    htopOff⟩
end NatDivImpl

private theorem bytes64_baLimbs_getElem (mem : ByteArray) (off n j : Nat)
    (hfit : off + n * 8 ≤ mem.size) (hlo : off ≤ j) (hhi : j < off + n * 8) :
    (bytes64 (baLimbs mem off n))[j - off]'(by rw [bytes64_length, baLimbs_length]; omega) =
      mem[j]'(by omega) := by
  have hsl := bytes64_baLimbs_eq mem off n hfit
  have hget : (bytes64 (baLimbs mem off n))[j - off]'(by
        rw [bytes64_length, baLimbs_length]; omega) =
      (baSlice mem off (n * 8))[j - off]'(by rw [baSlice_length]; omega) := by
    simp only [hsl]
  rw [hget, baSlice_getElem mem off (n * 8) (j - off) hfit (by omega)]
  congr 1; omega
namespace NatDivImpl

public theorem mem_At_split_4_array64 (mem : ByteArray) (hsz : mem.size < USize.size)
    (a na b nb q r : UInt64)
    (hcore : natDivModRangesOk mem.size.toUInt64 a na b nb q r = true) :
    let aXs := baLimbs mem a.toNat na.toNat
    let bXs := baLimbs mem b.toNat nb.toNat
    let qXs := baLimbs mem q.toNat na.toNat
    let rXs := baLimbs mem r.toNat nb.toNat
    let m0 := mem.data.toList.At 0#64
    ∃ mRest : Mem 64,
      (array64 a.toBitVec aXs ⋆ array64 b.toBitVec bXs ⋆
        array64 q.toBitVec qXs ⋆ array64 r.toBitVec rXs ⋆ Eq mRest) m0 ∧
      (∀ (j : Nat) (hj : j < mem.size),
        ¬(a.toNat ≤ j ∧ j < a.toNat + na.toNat * 8) →
        ¬(b.toNat ≤ j ∧ j < b.toNat + nb.toNat * 8) →
        ¬(q.toNat ≤ j ∧ j < q.toNat + na.toNat * 8) →
        ¬(r.toNat ≤ j ∧ j < r.toNat + nb.toNat * 8) →
        mRest.get? (BitVec.ofNat 64 j) = some (mem[j]'hj)) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hr := natDivModRangesOk_unpack hsz hcore
  have haFit := hr.aFit; have hbFit := hr.bFit
  have hqFit := hr.qFit; have hrFit := hr.rFit
  have hdQA := hr.dQA; have hdQB := hr.dQB; have hdRA := hr.dRA
  have hdRB := hr.dRB; have hdQR := hr.dQR; have hdAB := hr.dAB
  intro aXs bXs qXs rXs m0
  let mA : Mem 64 := (bytes64 aXs).At a.toBitVec
  let mB : Mem 64 := (bytes64 bXs).At b.toBitVec
  let mQ : Mem 64 := (bytes64 qXs).At q.toBitVec
  let mR : Mem 64 := (bytes64 rXs).At r.toBitVec
  let in4 (p : BitVec 64) : Bool :=
    decide (a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + na.toNat * 8) ||
    decide (b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + nb.toNat * 8) ||
    decide (q.toNat ≤ p.toNat ∧ p.toNat < q.toNat + na.toNat * 8) ||
    decide (r.toNat ≤ p.toNat ∧ p.toNat < r.toNat + nb.toNat * 8)
  let mRest : Mem 64 := m0.filter fun p _ => !in4 p
  have hmemIff : ∀ (p : UInt64) (n : Nat) (_ : p.toNat + n * 8 ≤ mem.size) (x : BitVec 64),
      x ∈ (bytes64 (baLimbs mem p.toNat n)).At p.toBitVec ↔
        p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n * 8 := by
    intro p n hf x
    have hpf : p.toBitVec.toNat + 8 * (baLimbs mem p.toNat n).length ≤ 2 ^ 64 := by
      rw [baLimbs_length]; change p.toNat + 8 * n ≤ 2 ^ 64; omega
    rw [array64_At_mem_iff hpf, baLimbs_length]
    change (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 * n) ↔ _; omega
  have hsubEq : ∀ (p : UInt64) (n : Nat) (hf : p.toNat + n * 8 ≤ mem.size) (x : BitVec 64),
      ((bytes64 (baLimbs mem p.toNat n)).At p.toBitVec).get? x =
        if p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n * 8 then m0.get? x else none := by
    intro p n hf x
    have hpf : p.toBitVec.toNat + 8 * (baLimbs mem p.toNat n).length ≤ 2 ^ 64 := by
      rw [baLimbs_length]; change p.toNat + 8 * n ≤ 2 ^ 64; omega
    by_cases hin : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n * 8
    · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
      have hxEq : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)
      rw [← hxEq,
        array64_At_get? hpf hin.1
          (by rw [baLimbs_length]; change x.toNat < p.toNat + 8 * n; omega),
        mem_At_getElem_byte mem hsz x.toNat (by omega)]
      exact congrArg some (bytes64_baLimbs_getElem mem p.toNat n x.toNat hf hin.1 hin.2)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hin),
        ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_eq_none]
      intro hm; exact hin ((hmemIff p n hf x).mp hm)
  have hRestGet : ∀ x, mRest.get? x = if !in4 x then m0.get? x else none := by
    intro x
    by_cases hmem : x ∈ m0
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hmem)
      simp only [mRest, ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_filter, hv]
      have hk : m0.getKey x hmem = x := ExtHashMap.getKey_eq hmem
      cases h4 : in4 x <;> simp [Option.pfilter, h4]
    · simp [mRest, ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_eq_none hmem]
  have hUnion : ∀ (m1 m2 : Mem 64) (x : BitVec 64),
      (m1.union m2).get? x = match m2.get? x with | some v => some v | none => m1.get? x := by
    intro m1 m2 x
    simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases m2[x]? <;> rfl
  have hm0Eq : (((mA.union mB).union mQ).union mR).union mRest = m0 := by
    apply ExtHashMap.ext_getElem?
    intro x
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
      hUnion, hUnion, hUnion, hUnion, hRestGet,
      hsubEq a na.toNat haFit x, hsubEq b nb.toNat hbFit x,
      hsubEq q na.toNat hqFit x, hsubEq r nb.toNat hrFit x]
    by_cases hA : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + na.toNat * 8
    · have hB : ¬(b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + nb.toNat * 8) := by omega
      have hQ : ¬(q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + na.toNat * 8) := by omega
      have hR : ¬(r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + nb.toNat * 8) := by omega
      cases m0.get? x <;> simp [in4, hA, hB, hQ, hR]
    · by_cases hB : b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + nb.toNat * 8
      · have hQ : ¬(q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + na.toNat * 8) := by omega
        have hR : ¬(r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + nb.toNat * 8) := by omega
        cases m0.get? x <;> simp [in4, hA, hB, hQ, hR]
      · by_cases hQ : q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + na.toNat * 8
        · have hR : ¬(r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + nb.toNat * 8) := by omega
          cases m0.get? x <;> simp [in4, hA, hB, hQ, hR]
        · by_cases hR : r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + nb.toNat * 8
          · cases m0.get? x <;> simp [in4, hA, hB, hQ, hR]
          · have hin4 : in4 x = false := by
              simp only [in4, Bool.or_eq_false_iff, decide_eq_false_iff_not]
              exact ⟨⟨⟨hA, hB⟩, hQ⟩, hR⟩
            cases m0.get? x <;> simp [hA, hB, hQ, hR, hin4]
  have hdAB_m : mA.inter mB = ∅ := map_disjoint_of_mem_iff fun x hxA hxB => by
    rw [hmemIff a _ haFit] at hxA; rw [hmemIff b _ hbFit] at hxB; omega
  have hdAB_Q : (mA.union mB).inter mQ = ∅ := map_disjoint_of_mem_iff fun x hxAB hxQ => by
    rw [hmemIff q _ hqFit] at hxQ
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hxAB
    rcases hxAB with hxA | hxB
    · rw [hmemIff a _ haFit] at hxA; omega
    · rw [hmemIff b _ hbFit] at hxB; omega
  have hdABQ_R : ((mA.union mB).union mQ).inter mR = ∅ :=
    map_disjoint_of_mem_iff fun x hxABQ hxR => by
      rw [hmemIff r _ hrFit] at hxR
      simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hxABQ
      rcases hxABQ with (hxA | hxB) | hxQ
      · rw [hmemIff a _ haFit] at hxA; omega
      · rw [hmemIff b _ hbFit] at hxB; omega
      · rw [hmemIff q _ hqFit] at hxQ; omega
  have hdABQR_Rest : (((mA.union mB).union mQ).union mR).inter mRest = ∅ :=
    map_disjoint_of_mem_iff fun x hx4 hxRest => by
      have h1 : mRest.get? x ≠ none := by
        rw [ExtHashMap.get?_eq_getElem?]
        exact Option.isSome_iff_ne_none.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hxRest)
      rw [hRestGet] at h1
      have hin4 : in4 x = true := by
        simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hx4
        rcases hx4 with ((hxA | hxB) | hxQ) | hxR
        · rw [hmemIff a _ haFit] at hxA; simp [in4, hxA]
        · rw [hmemIff b _ hbFit] at hxB; simp [in4, hxB]
        · rw [hmemIff q _ hqFit] at hxQ; simp [in4, hxQ]
        · rw [hmemIff r _ hrFit] at hxR; simp [in4, hxR]
      simp [hin4] at h1
  refine ⟨mRest, ?_, ?_⟩
  · rw [array64_eq_bytes64_At (by rw [baLimbs_length]; omega),
      array64_eq_bytes64_At (by rw [baLimbs_length]; omega),
      array64_eq_bytes64_At (by rw [baLimbs_length]; omega),
      array64_eq_bytes64_At (by rw [baLimbs_length]; omega)]
    exact sep_iff.mpr ⟨((mA.union mB).union mQ).union mR, mRest, hm0Eq, hdABQR_Rest,
      sep_iff.mpr ⟨(mA.union mB).union mQ, mR, rfl, hdABQ_R,
      sep_iff.mpr ⟨mA.union mB, mQ, rfl, hdAB_Q,
      sep_iff.mpr ⟨mA, mB, rfl, hdAB_m, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · intro j hj hna hnb hnq hnr
    rw [hRestGet]
    have hto : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hin4 : in4 (BitVec.ofNat 64 j) = false := by
      simp only [in4, hto, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨hna, hnb⟩, hnq⟩, hnr⟩
    simp only [hin4, Bool.not_false, ↓reduceIte]
    exact mem_At_getElem_byte mem hsz j hj
end NatDivImpl

private theorem sep_union_get?_left {m1 m2 : Mem 64} {p : BitVec 64} {b : UInt8}
    (hd : m1.inter m2 = ∅) (h1 : m1.get? p = some b) : (m1.union m2).get? p = some b := by
  have hm1 : p ∈ m1 := by
    rw [ExtHashMap.get?_eq_getElem?] at h1
    exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl)
  have hnm2 : p ∉ m2 := by
    intro hm2
    have hi : p ∈ m1.inter m2 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm1, hm2⟩
    rw [hd] at hi
    exact ExtHashMap.not_mem_empty hi
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    ExtHashMap.getElem?_eq_none hnm2]
  simpa [ExtHashMap.get?_eq_getElem?] using h1

private theorem sep_union_get?_right {m1 m2 : Mem 64} {p : BitVec 64} {b : UInt8}
    (h2 : m2.get? p = some b) : (m1.union m2).get? p = some b := by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  rw [ExtHashMap.get?_eq_getElem?] at h2
  rw [h2]; rfl
namespace NatDivImpl

public theorem natDivMod_topLimb_nz {mem : ByteArray} (hsz : mem.size < USize.size)
    {a na b nb q r : UInt64}
    (hcore : natDivModRangesOk mem.size.toUInt64 a na b nb q r = true)
    (htop : (mem.ugetUInt64LE (b + ((nb - 1) <<< 3)).toUSize
      (natDivMod_topLimb_lt hsz hcore) != 0) = true) :
    (baLimbs mem b.toNat nb.toNat)[nb.toNat - 1]'(by
      have hr := natDivModRangesOk_unpack hsz hcore; rw [baLimbs_length]; have := hr.nbGe; omega)
      ≠ 0#64 := by
  have hr := natDivModRangesOk_unpack hsz hcore
  have hnbGe := hr.nbGe
  rw [baLimbs_getElem _ _ _ _ (by omega)]
  intro hz
  have htop_bv := ugetUInt64LE_toBitVec mem (b + ((nb - 1) <<< 3)).toUSize
    (natDivMod_topLimb_lt hsz hcore) hsz
  rw [hr.topOff, hz] at htop_bv
  have h0 : mem.ugetUInt64LE (b + ((nb - 1) <<< 3)).toUSize
      (natDivMod_topLimb_lt hsz hcore) = 0 := UInt64.toBitVec_inj.mp htop_bv
  rw [h0] at htop; simp at htop
end NatDivImpl

/-- `natDivModMemFast` preserves `mem.size`. -/
public theorem natDivModMemFast_size {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {a na b nb q r : UInt64} (h : natDivModMemFast mem hsz a na b nb q r = some mem') :
    mem'.size = mem.size := by
  unfold natDivModMemFast at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact (encodeLimbsLEAux _ _ _ _ _ _ _ _).2
    · cases h
  · cases h

/-- Standalone functional specification of `natDivModMemFast`: outputs `q = a / b` and `r = a % b`,
preserving `mem.size` and every byte outside `[q, q + 8*na) ∪ [r, r + 8*nb)`. -/
public theorem natDivModMemFast_spec {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {a na b nb q r : UInt64} (h : natDivModMemFast mem hsz a na b nb q r = some mem') :
    let aVal := limbsVal (baLimbs mem a.toNat na.toNat)
    let bVal := limbsVal (baLimbs mem b.toNat nb.toNat)
    mem'.size = mem.size ∧
    natDivModRangesOk mem.size.toUInt64 a na b nb q r = true ∧
    0 < bVal ∧
    baLimbs mem' q.toNat na.toNat = natToLimbs (aVal / bVal) na.toNat ∧
    baLimbs mem' r.toNat nb.toNat = natToLimbs (aVal % bVal) nb.toNat ∧
    limbsVal (baLimbs mem' q.toNat na.toNat) = aVal / bVal ∧
    limbsVal (baLimbs mem' r.toNat nb.toNat) = aVal % bVal ∧
    (∀ j (hj : j < mem'.size),
      ¬(q.toNat ≤ j ∧ j < q.toNat + na.toNat * 8) →
      ¬(r.toNat ≤ j ∧ j < r.toNat + nb.toNat * 8) →
      mem'[j]'hj = mem[j]'(by rw [← natDivModMemFast_size hsz h]; exact hj)) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold natDivModMemFast at h
  split at h
  · next hcore =>
    dsimp only at h
    split at h
    · next htop =>
      cases h
      have hcore0 := hcore
      have haLt := natDivMod_a_lt hsz hcore
      have hbLt := natDivMod_b_lt hsz hcore
      have hqLt := natDivMod_q_lt hsz hcore
      have hrLt := natDivMod_r_lt hsz hcore
      have hrg := natDivModRangesOk_unpack hsz hcore
      have hnbGe := hrg.nbGe
      have haU := hrg.aU; have hbU := hrg.bU; have hqU := hrg.qU; have hrU := hrg.rU
      have hqFit := hrg.qFit; have hdQR := hrg.dQR
      let aVal := decodeLimbsLE mem a.toUSize na.toNat haLt hsz
      let bVal := decodeLimbsLE mem b.toUSize nb.toNat hbLt hsz
      have haEq : aVal = limbsVal (baLimbs mem a.toNat na.toNat) := by
        simpa [haU] using decodeLimbsLE_eq_limbsVal mem a.toUSize na.toNat haLt hsz
      have hbEq : bVal = limbsVal (baLimbs mem b.toNat nb.toNat) := by
        simpa [hbU] using decodeLimbsLE_eq_limbsVal mem b.toUSize nb.toNat hbLt hsz
      have hbTopNz := natDivMod_topLimb_nz hsz hcore0 htop
      have hbPos : 0 < limbsVal (baLimbs mem b.toNat nb.toNat) := by
        have hsplit := baLimbs_add mem b.toNat (nb.toNat - 1) 1
        rw [show nb.toNat - 1 + 1 = nb.toNat by omega] at hsplit
        rw [hsplit, limbsVal_append, baLimbs_length]
        have hlast : baLimbs mem (b.toNat + (nb.toNat - 1) * 8) 1 =
            [(baLimbs mem b.toNat nb.toNat)[nb.toNat - 1]'(by rw [baLimbs_length]; omega)] := by
          rw [baLimbs_getElem _ _ _ _ (by omega)]; rfl
        rw [hlast, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
        have hpos1 :
            0 < ((baLimbs mem b.toNat nb.toNat)[nb.toNat - 1]'(by
              rw [baLimbs_length]; omega)).toNat := by
          cases hval : ((baLimbs mem b.toNat nb.toNat)[nb.toNat - 1]'(by
              rw [baLimbs_length]; omega)).toNat with
          | zero => exact False.elim (hbTopNz (BitVec.eq_of_toNat_eq hval))
          | succ _ => exact Nat.succ_pos _
        have hpow : 0 < 2 ^ (64 * (nb.toNat - 1)) := Nat.two_pow_pos _
        have hmul : 0 < 2 ^ (64 * (nb.toNat - 1)) *
            ((baLimbs mem b.toNat nb.toNat)[nb.toNat - 1]'(by rw [baLimbs_length]; omega)).toNat :=
          Nat.mul_pos hpow hpos1
        omega
      have hrValEq : aVal - aVal / bVal * bVal = aVal % bVal := by
        have hdm := Nat.div_add_mod aVal bVal
        rw [Nat.mul_comm] at hdm; omega
      let res1 := encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize (aVal / bVal) hqLt
      let res2 := encodeLimbsLEAux mem.size hsz nb.toNat res1.1 res1.2 r.toUSize
        (aVal - aVal / bVal * bVal) hrLt
      have hres1_eq : res1.1 = encodeLimbsLE mem q.toUSize na.toNat (aVal / bVal) hqLt hsz := rfl
      have hres2_eq : res2.1 =
          encodeLimbsLE res1.1 r.toUSize nb.toNat (aVal - aVal / bVal * bVal)
            (by rw [res1.2]; exact hrLt) (by rw [res1.2]; exact hsz) := by
        dsimp only [res2, encodeLimbsLE]
        have hcongr : ∀ (s1 s2 : Nat) (hsEq : s1 = s2) (h1 : s1 < USize.size) (h2 : s2 < USize.size)
            (hm1 : res1.1.size = s1) (hm2 : res1.1.size = s2)
            (hb1 : r.toUSize.toNat + nb.toNat * 8 ≤ s1) (hb2 : r.toUSize.toNat + nb.toNat * 8 ≤ s2),
            (encodeLimbsLEAux s1 h1 nb.toNat res1.1 hm1 r.toUSize
              (aVal - aVal / bVal * bVal) hb1).1 =
            (encodeLimbsLEAux s2 h2 nb.toNat res1.1 hm2 r.toUSize
              (aVal - aVal / bVal * bVal) hb2).1 := by
          intro _ _ hsEq; subst hsEq; intros; rfl
        exact hcongr mem.size res1.1.size res1.2.symm hsz (by rw [res1.2]; exact hsz)
          res1.2 rfl hrLt (by rw [res1.2]; exact hrLt)
      have hqLimbs1 : baLimbs res1.1 q.toNat na.toNat = natToLimbs (aVal / bVal) na.toNat := by
        rw [hres1_eq, ← hqU]
        exact baLimbs_encodeLimbsLE_self mem q.toUSize na.toNat (aVal / bVal) hqLt hsz
      have hqLimbs2 : baLimbs res2.1 q.toNat na.toNat = natToLimbs (aVal / bVal) na.toNat := by
        rw [hres2_eq]
        have hd := baLimbs_encodeLimbsLE_disjoint res1.1 r.toUSize nb.toNat
          (aVal - aVal / bVal * bVal) (by rw [res1.2]; exact hrLt) (by rw [res1.2]; exact hsz)
          q.toNat na.toNat (by rw [res1.2]; exact hqFit) (by rw [hrU]; exact Or.symm hdQR)
        rw [hd, hqLimbs1]
      have hrLimbs2 : baLimbs res2.1 r.toNat nb.toNat = natToLimbs (aVal % bVal) nb.toNat := by
        rw [hres2_eq, hrValEq, ← hrU]
        exact baLimbs_encodeLimbsLE_self res1.1 r.toUSize nb.toNat (aVal % bVal)
          (by rw [res1.2]; exact hrLt) (by rw [res1.2]; exact hsz)
      have haPow : aVal < 2 ^ (64 * na.toNat) := decodeLimbsLE_lt mem a.toUSize na.toNat haLt hsz
      have hbPow : bVal < 2 ^ (64 * nb.toNat) := decodeLimbsLE_lt mem b.toUSize nb.toNat hbLt hsz
      have hqValLt : aVal / bVal < 2 ^ (64 * na.toNat) :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haPow
      have hrValLt : aVal % bVal < 2 ^ (64 * nb.toNat) :=
        Nat.lt_trans (Nat.mod_lt _ (hbEq ▸ hbPos)) hbPow
      have hqLimbs2' : baLimbs res2.1 q.toNat na.toNat =
          natToLimbs (limbsVal (baLimbs mem a.toNat na.toNat) /
            limbsVal (baLimbs mem b.toNat nb.toNat)) na.toNat := by
        simpa [haEq, hbEq] using hqLimbs2
      have hrLimbs2' : baLimbs res2.1 r.toNat nb.toNat =
          natToLimbs (limbsVal (baLimbs mem a.toNat na.toNat) %
            limbsVal (baLimbs mem b.toNat nb.toNat)) nb.toNat := by
        simpa [haEq, hbEq] using hrLimbs2
      refine ⟨res2.2, hcore0, hbPos, hqLimbs2', hrLimbs2', ?_, ?_, ?_⟩
      · rw [hqLimbs2', limbsVal_natToLimbs, ← haEq, ← hbEq, Nat.mod_eq_of_lt hqValLt]
      · rw [hrLimbs2', limbsVal_natToLimbs, ← haEq, ← hbEq, Nat.mod_eq_of_lt hrValLt]
      · intro j hj hnq hnr
        have hbaCongr : ∀ (b1 b2 : ByteArray) (heq : b1 = b2) (h1 : j < b1.size) (h2 : j < b2.size),
            b1[j]'h1 = b2[j]'h2 := by intro _ _ heq; subst heq; intros; rfl
        have hj2 : j < (encodeLimbsLE res1.1 r.toUSize nb.toNat (aVal - aVal / bVal * bVal)
            (by rw [res1.2]; exact hrLt) (by rw [res1.2]; exact hsz)).size := by
          rw [← hres2_eq]; exact hj
        rw [hbaCongr _ _ hres2_eq hj hj2, getElem_encodeLimbsLE]
        have hnr' : ¬(r.toUSize.toNat ≤ j ∧ j < r.toUSize.toNat + nb.toNat * 8) := by
          rw [hrU]; exact hnr
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnr')]
        have hj1 : j < (encodeLimbsLE mem q.toUSize na.toNat (aVal / bVal) hqLt hsz).size := by
          rw [size_encodeLimbsLE]; rw [res2.2] at hj; exact hj
        rw [hbaCongr _ _ hres1_eq _ hj1, getElem_encodeLimbsLE]
        have hnq' : ¬(q.toUSize.toNat ≤ j ∧ j < q.toUSize.toNat + na.toNat * 8) := by
          rw [hqU]; exact hnq
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnq')]
    · cases h
  · cases h

private theorem bytes64_getElem_congr {xs ys : List (BitVec 64)} {k : Nat}
    (heq : xs = ys) (h1 : k < (bytes64 xs).length) (h2 : k < (bytes64 ys).length) :
    (bytes64 xs)[k]'h1 = (bytes64 ys)[k]'h2 := by
  subst heq; rfl

/-- **Exact `ByteArray` equality against `bnDivModSpec`**:
If `natDivModMemFast` succeeds with `memFast`, and `memVM` has the same size and refines any
`Mem 64` post-state `m'` satisfying `bnDivModSpec`'s postcondition from the canonical full-memory
split of `mem.data.toList.At 0#64`, then **`memFast = memVM`** bit-for-bit! -/
public theorem natDivModMemFast_eq_of_bnDivModPost {mem memFast memVM : ByteArray}
    (hsz : mem.size < USize.size) {a na b nb q r : UInt64}
    (hfast : natDivModMemFast mem hsz a na b nb q r = some memFast)
    {mRest m' : Mem 64} {qXs' rXs' : List (BitVec 64)}
    (hRest : ∀ (j : Nat) (hj : j < mem.size),
      ¬(a.toNat ≤ j ∧ j < a.toNat + na.toNat * 8) →
      ¬(b.toNat ≤ j ∧ j < b.toNat + nb.toNat * 8) →
      ¬(q.toNat ≤ j ∧ j < q.toNat + na.toNat * 8) →
      ¬(r.toNat ≤ j ∧ j < r.toNat + nb.toNat * 8) →
      mRest.get? (BitVec.ofNat 64 j) = some (mem[j]'hj))
    (hqLen : qXs'.length = na.toNat) (hrLen : rXs'.length = nb.toNat)
    (hqVal : limbsVal qXs' =
      limbsVal (baLimbs mem a.toNat na.toNat) / limbsVal (baLimbs mem b.toNat nb.toNat))
    (hrVal : limbsVal rXs' =
      limbsVal (baLimbs mem a.toNat na.toNat) % limbsVal (baLimbs mem b.toNat nb.toNat))
    (hm' : (array64 a.toBitVec (baLimbs mem a.toNat na.toNat) ⋆
            array64 b.toBitVec (baLimbs mem b.toNat nb.toNat) ⋆
            array64 q.toBitVec qXs' ⋆
            array64 r.toBitVec rXs' ⋆
            Eq mRest) m')
    (hvmSz : memVM.size = mem.size) (href : MemRefines memVM m') :
    memFast = memVM := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  obtain ⟨hfastSz, hcore, hbPos, hqFast, hrFast, _, _, hFrame⟩ :=
    natDivModMemFast_spec hsz hfast
  have hrg := natDivModRangesOk_unpack hsz hcore
  have haFit := hrg.aFit; have hbFit := hrg.bFit
  have hqFit := hrg.qFit; have hrFit := hrg.rFit
  -- Uniqueness of `qXs'` and `rXs'` via `limbsVal_inj`!
  let aVal := limbsVal (baLimbs mem a.toNat na.toNat)
  let bVal := limbsVal (baLimbs mem b.toNat nb.toNat)
  have haPow : aVal < 2 ^ (64 * na.toNat) := by
    simpa [baLimbs_length] using limbsVal_lt_pow (baLimbs mem a.toNat na.toNat)
  have hbPow : bVal < 2 ^ (64 * nb.toNat) := by
    simpa [baLimbs_length] using limbsVal_lt_pow (baLimbs mem b.toNat nb.toNat)
  have hqXsEq : qXs' = natToLimbs (aVal / bVal) na.toNat := by
    apply limbsVal_inj (by rw [hqLen, natToLimbs_length])
    rw [hqVal, limbsVal_natToLimbs,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haPow)]
  have hrXsEq : rXs' = natToLimbs (aVal % bVal) nb.toNat := by
    apply limbsVal_inj (by rw [hrLen, natToLimbs_length])
    rw [hrVal, limbsVal_natToLimbs, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hbPos) hbPow)]
  -- Unpack `hm'` into concrete left-associated union of the 5 disjoint maps
  rw [array64_eq_bytes64_At (by rw [baLimbs_length]; omega),
      array64_eq_bytes64_At (by rw [baLimbs_length]; omega),
      array64_eq_bytes64_At (by rw [hqLen]; omega),
      array64_eq_bytes64_At (by rw [hrLen]; omega)] at hm'
  rcases sep_iff.mp hm' with ⟨mABQR, mRest', huRest, hdRest, hABQR, hmRest⟩
  rcases sep_iff.mp hABQR with ⟨mABQ, mR, huR, hdR, hABQ, hmR⟩
  rcases sep_iff.mp hABQ with ⟨mAB, mQ, huQ, hdQ, hAB, hmQ⟩
  rcases sep_iff.mp hAB with ⟨mA, mB, huB, hdB, hmA, hmB⟩
  have hmRest' : mRest' = mRest := hmRest.symm
  subst mRest'
  have hm'Eq : m' = (((mA.union mB).union mQ).union mR).union mRest := by
    rw [← huRest, ← huR, ← huQ, ← huB]
  rw [← huR, ← huQ, ← huB] at hdRest
  rw [← huQ, ← huB] at hdR
  rw [← huB] at hdQ
  have haTN : a.toBitVec.toNat = a.toNat := rfl
  have hbTN : b.toBitVec.toNat = b.toNat := rfl
  have hqTN : q.toBitVec.toNat = q.toNat := rfl
  have hrTN : r.toBitVec.toNat = r.toNat := rfl
  have hrefByte : ∀ (j : Nat) (hj : j < mem.size) (b0 : UInt8),
      m'.get? (BitVec.ofNat 64 j) = some b0 → memVM[j]'(by omega) = b0 := by
    intro j hj b0 hget
    obtain ⟨hlt, heq⟩ := href (BitVec.ofNat 64 j) b0 hget
    have hto : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [hto] using heq
  apply ByteArray.ext_getElem (hfastSz.trans hvmSz.symm)
  intro j hj1 hj2
  have hj : j < mem.size := by omega
  by_cases hQ : q.toNat ≤ j ∧ j < q.toNat + na.toNat * 8
  · have hgetQ : mQ.get? (BitVec.ofNat 64 j) =
        some ((bytes64 qXs')[j - q.toNat]'(by rw [bytes64_length, hqLen]; omega)) := by
      rw [← hmQ]
      simpa [hqTN] using array64_At_get? (p := q.toBitVec) (xs := qXs')
        (by rw [hqLen, hqTN]; omega) (by rw [hqTN]; exact hQ.1) (by rw [hqLen, hqTN]; omega)
    have hgetM' : m'.get? (BitVec.ofNat 64 j) =
        some ((bytes64 qXs')[j - q.toNat]'(by rw [bytes64_length, hqLen]; omega)) := by
      rw [hm'Eq]
      exact sep_union_get?_left hdRest (sep_union_get?_left hdR (sep_union_get?_right hgetQ))
    rw [hrefByte j hj _ hgetM',
      ← bytes64_baLimbs_getElem memFast q.toNat na.toNat j (by omega) hQ.1 hQ.2]
    exact bytes64_getElem_congr (hqFast.trans hqXsEq.symm) _ _
  · by_cases hR : r.toNat ≤ j ∧ j < r.toNat + nb.toNat * 8
    · have hgetR : mR.get? (BitVec.ofNat 64 j) =
          some ((bytes64 rXs')[j - r.toNat]'(by rw [bytes64_length, hrLen]; omega)) := by
        rw [← hmR]
        simpa [hrTN] using array64_At_get? (p := r.toBitVec) (xs := rXs')
          (by rw [hrLen, hrTN]; omega) (by rw [hrTN]; exact hR.1) (by rw [hrLen, hrTN]; omega)
      have hgetM' : m'.get? (BitVec.ofNat 64 j) =
          some ((bytes64 rXs')[j - r.toNat]'(by rw [bytes64_length, hrLen]; omega)) := by
        rw [hm'Eq]
        exact sep_union_get?_left hdRest (sep_union_get?_right hgetR)
      rw [hrefByte j hj _ hgetM',
        ← bytes64_baLimbs_getElem memFast r.toNat nb.toNat j (by omega) hR.1 hR.2]
      exact bytes64_getElem_congr (hrFast.trans hrXsEq.symm) _ _
    · rw [hFrame j hj1 hQ hR]
      by_cases hA : a.toNat ≤ j ∧ j < a.toNat + na.toNat * 8
      · have hgetA : mA.get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
          rw [← hmA, array64_At_get? (p := a.toBitVec) (xs := baLimbs mem a.toNat na.toNat)
            (by rw [baLimbs_length, haTN]; omega) (by rw [haTN]; exact hA.1)
            (by rw [baLimbs_length, haTN]; omega)]
          exact congrArg some (bytes64_baLimbs_getElem mem a.toNat na.toNat j haFit hA.1 hA.2)
        have hgetM' : m'.get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
          rw [hm'Eq]
          exact sep_union_get?_left hdRest
            (sep_union_get?_left hdR (sep_union_get?_left hdQ (sep_union_get?_left hdB hgetA)))
        exact (hrefByte j hj _ hgetM').symm
      · by_cases hB : b.toNat ≤ j ∧ j < b.toNat + nb.toNat * 8
        · have hgetB : mB.get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
            rw [← hmB, array64_At_get? (p := b.toBitVec) (xs := baLimbs mem b.toNat nb.toNat)
              (by rw [baLimbs_length, hbTN]; omega) (by rw [hbTN]; exact hB.1)
              (by rw [baLimbs_length, hbTN]; omega)]
            exact congrArg some (bytes64_baLimbs_getElem mem b.toNat nb.toNat j hbFit hB.1 hB.2)
          have hgetM' : m'.get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
            rw [hm'Eq]
            exact sep_union_get?_left hdRest
              (sep_union_get?_left hdR (sep_union_get?_left hdQ (sep_union_get?_right hgetB)))
          exact (hrefByte j hj _ hgetM').symm
        · have hgetM' : m'.get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
            rw [hm'Eq]
            exact sep_union_get?_right (hRest j hj hA hB hQ hR)
          exact (hrefByte j hj _ hgetM').symm


/-! ## 2b. `USize` Fast-Path Equivalence Theorems (`NatDivKernel`) -/

private theorem usize_toNat_1 : (1 : USize).toNat = 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  change (USize.ofNat 1).toNat = 1; rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem usize_toNat_64 : (64 : USize).toNat = 64 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  change (USize.ofNat 64).toNat = 64; rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem zeroLimbsLEAux_congrN {mem : ByteArray} {off : USize} {n1 n2 : Nat}
    (hn : n1 = n2) (h1 : off.toNat + n1 * 8 ≤ mem.size)
    (h2 : off.toNat + n2 * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (zeroLimbsLEAux mem off n1 h1 hsz).1 = (zeroLimbsLEAux mem off n2 h2 hsz).1 := by
  subst hn; rfl

private theorem encodeLimbsIterAux_congrN {mem : ByteArray} {off : USize} {n1 n2 v : Nat}
    (hn : n1 = n2) (h1 : off.toNat + n1 * 8 ≤ mem.size)
    (h2 : off.toNat + n2 * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (encodeLimbsIterAux mem off n1 v h1 hsz).1 = (encodeLimbsIterAux mem off n2 v h2 hsz).1 := by
  subst hn; rfl

private theorem decodeLimbsLE_congr {mem : ByteArray} {o1 o2 : USize} {n1 n2 : Nat}
    (ho : o1 = o2) (hn : n1 = n2) (h1 : o1.toNat + n1 * 8 ≤ mem.size)
    (h2 : o2.toNat + n2 * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    decodeLimbsLE mem o1 n1 h1 hsz = decodeLimbsLE mem o2 n2 h2 hsz := by
  subst ho; subst hn; rfl

private theorem encodeLimbsLEAux_congr {sz : Nat} {hsz : sz < USize.size} {n1 n2 : Nat}
    {m1 m2 : ByteArray} {hm1 : m1.size = sz} {hm2 : m2.size = sz} {o1 o2 : USize} {v1 v2 : Nat}
    (hn : n1 = n2) (hm : m1 = m2) (ho : o1 = o2) (hv : v1 = v2)
    (h1 : o1.toNat + n1 * 8 ≤ sz) (h2 : o2.toNat + n2 * 8 ≤ sz) :
    (encodeLimbsLEAux sz hsz n1 m1 hm1 o1 v1 h1).1 =
      (encodeLimbsLEAux sz hsz n2 m2 hm2 o2 v2 h2).1 := by
  subst hn; subst hm; subst ho; subst hv; rfl

private theorem zeroLimbsLEAux_succ (mem : ByteArray) (off : USize) (k : Nat)
    (h : off.toNat + k.succ * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (zeroLimbsLEAux mem off k.succ h hsz).1 =
      (zeroLimbsLEAux (mem.usetUInt64LE off 0 (by omega)) (off + 8) k
        (by rw [ByteArray.size_usetUInt64LE, natDiv_usize_add8_toNat h hsz]; omega)
        (by rw [ByteArray.size_usetUInt64LE]; exact hsz)).1 := by
  cases k with
  | zero => unfold zeroLimbsLEAux; rfl
  | succ k' => unfold zeroLimbsLEAux; rfl

private theorem encodeLimbsIterAux_succ (mem : ByteArray) (off : USize) (k v : Nat)
    (h : off.toNat + k.succ * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (encodeLimbsIterAux mem off k.succ v h hsz).1 =
      if v == 0 then (zeroLimbsLEAux mem off k.succ h hsz).1
      else
        (encodeLimbsIterAux (mem.usetUInt64LE off (UInt64.ofNat v) (by omega)) (off + 8) k
          (v >>> 64)
          (by rw [ByteArray.size_usetUInt64LE, natDiv_usize_add8_toNat h hsz]; omega)
          (by rw [ByteArray.size_usetUInt64LE]; exact hsz)).1 := by
  cases k with
  | zero => unfold encodeLimbsIterAux; split <;> rfl
  | succ k' => unfold encodeLimbsIterAux; split <;> rfl

public theorem zeroLimbsLEAuxUSize_eq (mem : ByteArray) (off n : USize)
    (h : off.toNat + n.toNat * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (zeroLimbsLEAuxUSize mem off n h hsz).1 = (zeroLimbsLEAux mem off n.toNat h hsz).1 := by
  unfold zeroLimbsLEAuxUSize
  by_cases h0 : (n == 0) = true
  · have hn0 : n.toNat = 0 := by have := beq_iff_eq.mp h0; subst this; simp
    simp only [h0, ↓reduceDIte, hn0, zeroLimbsLEAux]
  · have hu := natDiv_usize_add8_toNatU h0 h hsz
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.toNat ≠ 0)
    have hfitK : off.toNat + k.succ * 8 ≤ mem.size := by rw [← hk]; exact h
    let m1 := mem.usetUInt64LE off 0 (by omega)
    have hm1Sz : m1.size = mem.size := ByteArray.size_usetUInt64LE mem off 0 (by omega)
    have hih := zeroLimbsLEAuxUSize_eq m1 (off + 8) (n - 1)
      (by rw [hm1Sz, hu.1, hu.2.2]; omega) (by rw [hm1Sz]; exact hsz)
    rw [dite_eq_right_of_eq_false (eq_false h0)]
    dsimp only
    rw [hih]
    have h1 := zeroLimbsLEAux_congrN (mem := m1) (n1 := (n - 1).toNat) (n2 := k)
      (by rw [hu.2.2, hk]; omega)
      (by rw [hm1Sz, hu.1, hu.2.2]; omega)
      (by rw [hm1Sz, natDiv_usize_add8_toNat hfitK hsz]; omega)
      (by rw [hm1Sz]; exact hsz)
    exact h1.trans ((zeroLimbsLEAux_succ mem off k hfitK hsz).symm.trans
      (zeroLimbsLEAux_congrN (mem := mem) (n1 := k.succ) (n2 := n.toNat) hk.symm hfitK h hsz))
termination_by n.toNat
decreasing_by
  have hu := natDiv_usize_add8_toNatU h0 h hsz
  rw [hu.2.2]; omega

public theorem encodeLimbsIterAuxUSize_eq (mem : ByteArray) (off n : USize) (v : Nat)
    (h : off.toNat + n.toNat * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (encodeLimbsIterAuxUSize mem off n v h hsz).1 =
      (encodeLimbsIterAux mem off n.toNat v h hsz).1 := by
  unfold encodeLimbsIterAuxUSize
  by_cases h0 : (n == 0) = true
  · have hn0 : n.toNat = 0 := by have := beq_iff_eq.mp h0; subst this; simp
    simp only [h0, ↓reduceDIte, hn0, encodeLimbsIterAux]
  · have hu := natDiv_usize_add8_toNatU h0 h hsz
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.toNat ≠ 0)
    have hfitK : off.toNat + k.succ * 8 ≤ mem.size := by rw [← hk]; exact h
    rw [dite_eq_right_of_eq_false (eq_false h0)]
    by_cases hv : (v == 0) = true
    · simp only [hv, ↓reduceIte]
      have hz := zeroLimbsLEAuxUSize_eq mem off n h hsz
      have hL := zeroLimbsLEAux_congrN (mem := mem) (n1 := n.toNat) (n2 := k.succ) hk h hfitK hsz
      have hR : (encodeLimbsIterAux mem off k.succ v hfitK hsz).1 =
          (zeroLimbsLEAux mem off k.succ hfitK hsz).1 := by
        rw [encodeLimbsIterAux_succ]; simp only [hv, ↓reduceIte]
      exact hz.trans (hL.trans (hR.symm.trans
        (encodeLimbsIterAux_congrN (mem := mem) (n1 := k.succ) (n2 := n.toNat)
          hk.symm hfitK h hsz)))
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      let m1 := mem.usetUInt64LE off (UInt64.ofNat v) (by omega)
      have hm1Sz : m1.size = mem.size :=
        ByteArray.size_usetUInt64LE mem off (UInt64.ofNat v) (by omega)
      have hih := encodeLimbsIterAuxUSize_eq m1 (off + 8) (n - 1) (v >>> 64)
        (by rw [hm1Sz, hu.1, hu.2.2]; omega) (by rw [hm1Sz]; exact hsz)
      rw [hih]
      have h1 := encodeLimbsIterAux_congrN (mem := m1) (n1 := (n - 1).toNat) (n2 := k)
        (v := v >>> 64)
        (by rw [hu.2.2, hk]; omega)
        (by rw [hm1Sz, hu.1, hu.2.2]; omega)
        (by rw [hm1Sz, natDiv_usize_add8_toNat hfitK hsz]; omega)
        (by rw [hm1Sz]; exact hsz)
      have hR :
          (encodeLimbsIterAux mem off k.succ v hfitK hsz).1 =
            (encodeLimbsIterAux m1 (off + 8) k (v >>> 64)
              (by rw [hm1Sz, natDiv_usize_add8_toNat hfitK hsz]; omega)
              (by rw [hm1Sz]; exact hsz)).1 := by
        rw [encodeLimbsIterAux_succ]; simp only [hv, Bool.false_eq_true, ↓reduceIte]; rfl
      exact h1.trans (hR.symm.trans
        (encodeLimbsIterAux_congrN (mem := mem) (n1 := k.succ) (n2 := n.toNat) (v := v)
          hk.symm hfitK h hsz))
termination_by n.toNat
decreasing_by
  have hu := natDiv_usize_add8_toNatU h0 h hsz
  rw [hu.2.2]; omega

private theorem usize_ne_0_of_gt64 {n : USize} (h64 : ¬ n ≤ 64) : ¬ (n == 0) = true := by
  intro heq; have := beq_iff_eq.mp heq; subst this
  exact h64 (USize.le_iff_toNat_le.mpr (by rw [usize_toNat_64]; decide))

private theorem usize_ne_1_of_gt64 {n : USize} (h64 : ¬ n ≤ 64) : ¬ (n == 1) = true := by
  intro heq; have := beq_iff_eq.mp heq; subst this
  exact h64 (USize.le_iff_toNat_le.mpr (by rw [usize_toNat_64, usize_toNat_1]; omega))

public theorem encodeLimbsLEAuxUSize_eq (sz : Nat) (hsz : sz < USize.size) (n : USize)
    (mem : ByteArray) (hm : mem.size = sz) (off : USize) (v : Nat)
    (h : off.toNat + n.toNat * 8 ≤ sz) :
    (encodeLimbsLEAuxUSize sz hsz n mem hm off v h).1 =
      (encodeLimbsLEAux sz hsz n.toNat mem hm off v h).1 := by
  unfold encodeLimbsLEAuxUSize
  by_cases hv : (v == 0) = true
  · simp only [hv, ↓reduceIte, zeroLimbsLEAuxUSize_eq]
    symm; unfold encodeLimbsLEAux; simp only [hv, ↓reduceIte]
  · by_cases h64 : n ≤ 64
    · have h64n : n.toNat ≤ 64 := by
        have := USize.le_iff_toNat_le.mp h64; rwa [usize_toNat_64] at this
      simp only [hv, Bool.false_eq_true, ↓reduceIte, h64, ↓reduceDIte, encodeLimbsIterAuxUSize_eq]
      symm; unfold encodeLimbsLEAux
      simp only [hv, Bool.false_eq_true, ↓reduceIte, h64n, ↓reduceDIte]
    · have h64n : ¬ n.toNat ≤ 64 := fun hn =>
        h64 (USize.le_iff_toNat_le.mpr (by rw [usize_toNat_64]; exact hn))
      have hmP := natDiv_usize_mid_props (usize_ne_0_of_gt64 h64) (usize_ne_1_of_gt64 h64)
      have hmul := natDiv_usize_add_mid_mul8 h hsz (Nat.le_of_lt hmP.2.2.1)
      have hhiOff : off + ((n >>> 1) <<< 3) = off + USize.ofNat (n.toNat / 2 * 8) := by
        apply USize.toNat.inj
        rw [hmul.2, natDiv_usize_add_mul8_toNat (Nat.div_le_self n.toNat 2) h hsz, hmP.1]
      simp only [eq_false hv, ↓reduceIte]
      rw [dite_eq_right_of_eq_false (eq_false h64)]
      have hloV : v - (v >>> ((n >>> 1).toNat * 64)) <<< ((n >>> 1).toNat * 64) =
          v - (v >>> (n.toNat / 2 * 64)) <<< (n.toNat / 2 * 64) := by rw [hmP.1]
      have hhiV : v >>> ((n >>> 1).toNat * 64) = v >>> (n.toNat / 2 * 64) := by rw [hmP.1]
      have hdiff : (n - (n >>> 1)).toNat = n.toNat - n.toNat / 2 :=
        hmP.2.2.2.1.trans (by rw [hmP.1])
      have hr1 : (encodeLimbsLEAuxUSize sz hsz (n >>> 1) mem hm off
          (v - (v >>> ((n >>> 1).toNat * 64)) <<< ((n >>> 1).toNat * 64)) (by omega)).1 =
          (encodeLimbsLEAux sz hsz (n.toNat / 2) mem hm off
            (v - (v >>> (n.toNat / 2 * 64)) <<< (n.toNat / 2 * 64)) (by omega)).1 :=
        (encodeLimbsLEAuxUSize_eq sz hsz (n >>> 1) mem hm off _ _).trans
          (encodeLimbsLEAux_congr hmP.1 rfl rfl hloV _ _)
      have hres1Sz : (encodeLimbsLEAuxUSize sz hsz (n >>> 1) mem hm off
          (v - (v >>> ((n >>> 1).toNat * 64)) <<< ((n >>> 1).toNat * 64))
          (by omega)).1.size = sz :=
        (encodeLimbsLEAuxUSize sz hsz (n >>> 1) mem hm off _ _).2
      have hres1'Sz : (encodeLimbsLEAux sz hsz (n.toNat / 2) mem hm off
          (v - (v >>> (n.toNat / 2 * 64)) <<< (n.toNat / 2 * 64)) (by omega)).1.size = sz :=
        (encodeLimbsLEAux sz hsz (n.toNat / 2) mem hm off _ _).2
      have hr2 : (encodeLimbsLEAuxUSize sz hsz (n - (n >>> 1))
          (encodeLimbsLEAuxUSize sz hsz (n >>> 1) mem hm off
            (v - (v >>> ((n >>> 1).toNat * 64)) <<< ((n >>> 1).toNat * 64)) (by omega)).1
          hres1Sz (off + ((n >>> 1) <<< 3)) (v >>> ((n >>> 1).toNat * 64))
          (by rw [hmul.2]; omega)).1 =
          (encodeLimbsLEAux sz hsz (n.toNat - n.toNat / 2)
            (encodeLimbsLEAux sz hsz (n.toNat / 2) mem hm off
              (v - (v >>> (n.toNat / 2 * 64)) <<< (n.toNat / 2 * 64)) (by omega)).1
            hres1'Sz (off + USize.ofNat (n.toNat / 2 * 8)) (v >>> (n.toNat / 2 * 64))
            (by rw [natDiv_usize_add_mul8_toNat (Nat.div_le_self n.toNat 2) h hsz]; omega)).1 :=
        (encodeLimbsLEAuxUSize_eq sz hsz (n - (n >>> 1)) _ hres1Sz
          (off + ((n >>> 1) <<< 3)) (v >>> ((n >>> 1).toNat * 64)) _).trans
          (encodeLimbsLEAux_congr hdiff hr1 hhiOff hhiV _ _)
      refine hr2.trans ?_
      symm; rw [encodeLimbsLEAux]
      simp only [hv, Bool.false_eq_true, ↓reduceIte, h64n, ↓reduceDIte]
termination_by n.toNat
decreasing_by
  · exact (natDiv_usize_mid_props (usize_ne_0_of_gt64 h64) (usize_ne_1_of_gt64 h64)).2.2.1
  · exact (natDiv_usize_mid_props (usize_ne_0_of_gt64 h64) (usize_ne_1_of_gt64 h64)).2.2.2.2

public theorem decodeLimbsLEUSize_eq (mem : ByteArray) (off n : USize)
    (h : off.toNat + n.toNat * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    decodeLimbsLEUSize mem off n h hsz = decodeLimbsLE mem off n.toNat h hsz := by
  unfold decodeLimbsLEUSize
  by_cases h0 : (n == 0) = true
  · have hn0 : n.toNat = 0 := by have := beq_iff_eq.mp h0; subst this; simp
    simp only [h0, ↓reduceDIte, hn0, decodeLimbsLE]
  · have hn0 : n.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (USize.toNat.inj (by simpa using hz)))
    by_cases h1 : (n == 1) = true
    · have hn1 : n.toNat = 1 := by
        have := beq_iff_eq.mp h1; subst this; exact usize_toNat_1
      simp only [h0, h1, ↓reduceDIte]
      symm; unfold decodeLimbsLE; simp [hn1]
    · have hn1 : n.toNat ≠ 1 := fun ho =>
        h1 (beq_iff_eq.mpr (USize.toNat.inj (by rw [ho, usize_toNat_1])))
      have hm := natDiv_usize_mid_props h0 h1
      have hmul := natDiv_usize_add_mid_mul8 h hsz (Nat.le_of_lt hm.2.2.1)
      have hhiOff : off + ((n >>> 1) <<< 3) = off + USize.ofNat (n.toNat / 2 * 8) := by
        apply USize.toNat.inj
        rw [hmul.2, natDiv_usize_add_mul8_toNat (Nat.div_le_self n.toNat 2) h hsz, hm.1]
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1)]
      dsimp only
      have hlo : decodeLimbsLEUSize mem off (n >>> 1) (by omega) hsz =
          decodeLimbsLE mem off (n.toNat / 2) (by omega) hsz :=
        (decodeLimbsLEUSize_eq mem off (n >>> 1) (by omega) hsz).trans
          (decodeLimbsLE_congr rfl hm.1 _ _ hsz)
      have hdiff : (n - (n >>> 1)).toNat = n.toNat - n.toNat / 2 :=
        hm.2.2.2.1.trans (by rw [hm.1])
      have hhi : decodeLimbsLEUSize mem (off + ((n >>> 1) <<< 3)) (n - (n >>> 1))
          (by rw [hmul.2]; omega) hsz =
          decodeLimbsLE mem (off + USize.ofNat (n.toNat / 2 * 8)) (n.toNat - n.toNat / 2)
            (by rw [natDiv_usize_add_mul8_toNat (Nat.div_le_self n.toNat 2) h hsz]; omega)
            hsz :=
        (decodeLimbsLEUSize_eq mem (off + ((n >>> 1) <<< 3)) (n - (n >>> 1))
          (by rw [hmul.2]; omega) hsz).trans
          (decodeLimbsLE_congr hhiOff hdiff _ _ hsz)
      symm; unfold decodeLimbsLE
      rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1)]
      dsimp only; rw [hlo, hhi, hm.1]
termination_by n.toNat
decreasing_by
  · exact (natDiv_usize_mid_props h0 h1).2.2.1
  · exact (natDiv_usize_mid_props h0 h1).2.2.2.2

public theorem natDivModMemFastUSize_eq (mem : ByteArray) (hsz : mem.size < USize.size)
    (a na b nb q r : UInt64) :
    natDivModMemFastUSize mem hsz a na b nb q r = natDivModMemFast mem hsz a na b nb q r := by
  unfold natDivModMemFastUSize natDivModMemFast
  by_cases hcu : natDivModRangesOk (natDivU64Size mem) a na b nb q r = true
  · have hcore : natDivModRangesOk mem.size.toUInt64 a na b nb q r = true :=
      natDivU64Size_eq hsz ▸ hcu
    simp only [hcu, hcore, ↓reduceDIte]
    split
    · have hr : (na < natDivModMaxLimbs) ∧ (nb < natDivModMaxLimbs) := by
        unfold natDivModRangesOk at hcore
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcore
        exact ⟨hcore.1.1.1.1.1.1.1.1.1.1.1.1.2, hcore.1.1.1.1.1.1.1.1.1.1.2⟩
      have haU := natDiv_u64_toUSize_of_lt_maxLimbs hr.1
      have hbU := natDiv_u64_toUSize_of_lt_maxLimbs hr.2
      have haDec : decodeLimbsLEUSize mem a.toUSize na.toUSize
          (by rw [haU]; exact natDivMod_a_lt hsz hcore) hsz =
          decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz :=
        (decodeLimbsLEUSize_eq ..).trans (decodeLimbsLE_congr rfl haU _ _ hsz)
      have hbDec : decodeLimbsLEUSize mem b.toUSize nb.toUSize
          (by rw [hbU]; exact natDivMod_b_lt hsz hcore) hsz =
          decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz :=
        (decodeLimbsLEUSize_eq ..).trans (decodeLimbsLE_congr rfl hbU _ _ hsz)
      let qU := decodeLimbsLEUSize mem a.toUSize na.toUSize
          (by rw [haU]; exact natDivMod_a_lt hsz hcore) hsz /
        decodeLimbsLEUSize mem b.toUSize nb.toUSize
          (by rw [hbU]; exact natDivMod_b_lt hsz hcore) hsz
      let qN := decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz /
        decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz
      have hqEq : qU = qN := by dsimp only [qU, qN]; rw [haDec, hbDec]
      let rU := decodeLimbsLEUSize mem a.toUSize na.toUSize
          (by rw [haU]; exact natDivMod_a_lt hsz hcore) hsz -
        qU * decodeLimbsLEUSize mem b.toUSize nb.toUSize
          (by rw [hbU]; exact natDivMod_b_lt hsz hcore) hsz
      let rN := decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz -
        qN * decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz
      have hrEq : rU = rN := by dsimp only [rU, rN]; rw [haDec, hbDec, hqEq]
      have hr1 : (encodeLimbsLEAuxUSize mem.size hsz na.toUSize mem rfl q.toUSize qU
          (by rw [haU]; exact natDivMod_q_lt hsz hcore)).1 =
          (encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qN
            (natDivMod_q_lt hsz hcore)).1 :=
        (encodeLimbsLEAuxUSize_eq ..).trans (encodeLimbsLEAux_congr haU rfl rfl hqEq _ _)
      have haq : (encodeLimbsLEAuxUSize mem.size hsz na.toUSize mem rfl q.toUSize qU
          (by rw [haU]; exact natDivMod_q_lt hsz hcore)).1.size = mem.size :=
        (encodeLimbsLEAuxUSize mem.size hsz na.toUSize mem rfl q.toUSize qU _).2
      have haq' : (encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qN
          (natDivMod_q_lt hsz hcore)).1.size = mem.size :=
        (encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qN _).2
      have hr2 : (encodeLimbsLEAuxUSize mem.size hsz nb.toUSize
          (encodeLimbsLEAuxUSize mem.size hsz na.toUSize mem rfl q.toUSize qU
            (by rw [haU]; exact natDivMod_q_lt hsz hcore)).1 haq r.toUSize rU
          (by rw [hbU]; exact natDivMod_r_lt hsz hcore)).1 =
          (encodeLimbsLEAux mem.size hsz nb.toNat
            (encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qN
              (natDivMod_q_lt hsz hcore)).1 haq' r.toUSize rN
            (natDivMod_r_lt hsz hcore)).1 :=
        (encodeLimbsLEAuxUSize_eq ..).trans (encodeLimbsLEAux_congr hbU hr1 rfl hrEq _ _)
      exact congrArg some hr2
    · rfl
  · have hcore : ¬ natDivModRangesOk mem.size.toUInt64 a na b nb q r = true :=
      fun h => hcu (natDivU64Size_eq hsz ▸ h)
    rw [dite_eq_right_of_eq_false (eq_false hcu), dite_eq_right_of_eq_false (eq_false hcore)]

end LeanQbe.T.FastInterp
