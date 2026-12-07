/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# `NatDivKernel` Proofs Part 1: Codec (`baLimbs`, `decodeLimbsLE`, `encodeLimbsLE`)
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 1. Pure `ByteArray` ↔ `List (BitVec 64)` ↔ `Nat` Codec Lemmas -/

/-- Read `n` little-endian `BitVec 64` limbs from `mem` starting at byte offset `off`. -/
@[expose] public def baLimbs (mem : ByteArray) (off : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 => BitVec.ofNat 64 (readBytesNatIn mem off 8) :: baLimbs mem (off + 8) k

/-- Encode `v : Nat` into `n` little-endian `BitVec 64` limbs (truncating mod `2^(64 * n)`). -/
@[expose] public def natToLimbs (v : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 => BitVec.ofNat 64 v :: natToLimbs (v >>> 64) k

public theorem baLimbs_length (mem : ByteArray) (off n : Nat) :
    (baLimbs mem off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [baLimbs, ih]

public theorem natToLimbs_length (v n : Nat) : (natToLimbs v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih => simp [natToLimbs, ih]

public theorem baLimbs_add (mem : ByteArray) (off m k : Nat) :
    baLimbs mem off (m + k) = baLimbs mem off m ++ baLimbs mem (off + m * 8) k := by
  induction m generalizing off with
  | zero => simp [baLimbs]
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [baLimbs, List.cons_append]
    congr 1
    rw [ih (off + 8), show off + 8 + m * 8 = off + (m + 1) * 8 by omega]

public theorem baLimbs_getElem (mem : ByteArray) (off n i : Nat) (hi : i < n) :
    (baLimbs mem off n)[i]'(by rw [baLimbs_length]; exact hi) =
      BitVec.ofNat 64 (readBytesNatIn mem (off + i * 8) 8) := by
  induction n generalizing off i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [baLimbs]
    | succ j =>
      simp only [baLimbs, List.getElem_cons_succ]
      rw [ih (off + 8) j (by omega), show off + 8 + j * 8 = off + (j + 1) * 8 by omega]

public theorem limbsVal_natToLimbs (v n : Nat) :
    limbsVal (natToLimbs v n) = v % 2 ^ (64 * n) := by
  induction n generalizing v with
  | zero => simp [natToLimbs, limbsVal_nil, Nat.mod_one]
  | succ k ih =>
    simp only [natToLimbs, limbsVal_cons, BitVec.toNat_ofNat, ih, Nat.shiftRight_eq_div_pow]
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    have hdm := Nat.div_add_mod (v % (2 ^ 64 * 2 ^ (64 * k))) (2 ^ 64)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at hdm
    omega

/-- Injectivity of `limbsVal` on equal-length `BitVec 64` limb lists. -/
public theorem limbsVal_inj :
    ∀ {xs ys : List (BitVec 64)},
      xs.length = ys.length → limbsVal xs = limbsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [limbsVal_cons] at hval
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hy : y.toNat < 2 ^ 64 := y.isLt
    have hmod := congrArg (· % 2 ^ 64) hval
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    have hxy : x = y := BitVec.eq_of_toNat_eq hmod
    subst hxy
    have hdiv := congrArg (· / 2 ^ 64) hval
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt hx, Nat.zero_add] at hdiv
    exact congrArg (x :: ·) (limbsVal_inj hlen hdiv)

public theorem ugetUInt64LE_eq_ofNat_readBytesNatIn (mem : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    mem.ugetUInt64LE off h = UInt64.ofNat (readBytesNatIn mem off.toNat 8) :=
  ld8_eq_spec mem off (by omega) hsz

public theorem ugetUInt64LE_toBitVec (mem : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (mem.ugetUInt64LE off h).toBitVec = BitVec.ofNat 64 (readBytesNatIn mem off.toNat 8) := by
  rw [ugetUInt64LE_eq_ofNat_readBytesNatIn mem off h hsz]
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toNat_ofNat']

public theorem ugetUInt64LE_toNat (mem : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (mem.ugetUInt64LE off h).toNat = (BitVec.ofNat 64 (readBytesNatIn mem off.toNat 8)).toNat := by
  have := congrArg BitVec.toNat (ugetUInt64LE_toBitVec mem off h hsz)
  simpa using this

/-- Balanced shift-and-or `decodeLimbsLE` equals `limbsVal (baLimbs mem off.toNat n)`. -/
public theorem decodeLimbsLE_eq_limbsVal (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    decodeLimbsLE mem off n h hsz = limbsVal (baLimbs mem off.toNat n) := by
  induction n using Nat.strongRecOn generalizing off with
  | ind n ih =>
    unfold decodeLimbsLE
    split
    · next h0 => subst h0; rfl
    · split
      · next h1 =>
        subst h1
        simp only [baLimbs, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
        exact ugetUInt64LE_toNat mem off (by omega) hsz
      · next h1 =>
        dsimp only
        let mid := n / 2
        have hmid_lt : mid < n := Nat.div_lt_self (by omega) (by decide)
        have hrem_lt : n - mid < n := by omega
        have hlo := ih mid hmid_lt off (by omega)
        have hhiOff : (off + USize.ofNat (mid * 8)).toNat = off.toNat + mid * 8 :=
          natDiv_usize_add_mul8_toNat (by omega) h hsz
        have hhi := ih (n - mid) hrem_lt (off + USize.ofNat (mid * 8)) (by omega)
        rw [hlo, hhi, hhiOff]
        have hsplit : baLimbs mem off.toNat n =
            baLimbs mem off.toNat mid ++ baLimbs mem (off.toNat + mid * 8) (n - mid) := by
          have := baLimbs_add mem off.toNat mid (n - mid)
          rwa [show mid + (n - mid) = n by omega] at this
        rw [hsplit, limbsVal_append, baLimbs_length]
        let loV := limbsVal (baLimbs mem off.toNat mid)
        let hiV := limbsVal (baLimbs mem (off.toNat + mid * 8) (n - mid))
        have hloLt : loV < 2 ^ (mid * 64) := by
          simpa [loV, baLimbs_length, Nat.mul_comm] using
            limbsVal_lt_pow (baLimbs mem off.toNat mid)
        by_cases hhi0 : hiV = 0
        · simp [hiV, hhi0]
        · have hbeq : (hiV == 0) = false := beq_false_of_ne hhi0
          change (if (hiV == 0) = true then loV else loV ||| (hiV <<< (mid * 64))) =
            loV + 2 ^ (64 * mid) * hiV
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (a := hiV) hloLt,
            Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm hiV (2 ^ (mid * 64)),
            Nat.mul_comm 64 mid]

/-- Upper bound: `decodeLimbsLE` is strictly less than `2 ^ (64 * n)`. -/
public theorem decodeLimbsLE_lt (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    decodeLimbsLE mem off n h hsz < 2 ^ (64 * n) := by
  rw [decodeLimbsLE_eq_limbsVal]
  simpa [baLimbs_length] using limbsVal_lt_pow (baLimbs mem off.toNat n)

/-! ## 2. Exact Byte-Level & Limb-Level Specs for `zeroLimbsLE` / `encodeLimbsLE` -/

private theorem u64_ofNat_shr_toUInt8 (v d : Nat) (hd : d < 8) :
    (UInt64.ofNat v >>> UInt64.ofNat (d * 8)).toUInt8 =
      UInt8.ofNat ((v >>> (8 * d)) % 256) := by
  apply UInt8.toNat.inj
  have hd64 : (UInt64.ofNat (d * 8)).toNat % 64 = d * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', hd64,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 8 * d = d * 8 by omega]
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [show 2 ^ 64 = 2 ^ (d * 8) * 2 ^ (64 - d * 8) by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]]
  rw [Nat.mod_mul_right_div_self]
  have hpow : 2 ^ 8 ∣ 2 ^ (64 - d * 8) := Nat.pow_dvd_pow 2 (by omega)
  rw [h256, Nat.mod_mod_of_dvd _ hpow]
  simp

public theorem size_zeroLimbsLE (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (zeroLimbsLE mem off n h hsz).size = mem.size :=
  (zeroLimbsLEAux mem off n h hsz).2

public theorem getElem_zeroLimbsLE (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < (zeroLimbsLE mem off n h hsz).size) :
    (zeroLimbsLE mem off n h hsz)[j]'hj =
      if off.toNat ≤ j ∧ j < off.toNat + n * 8 then 0
      else mem[j]'(by rw [← size_zeroLimbsLE mem off n h hsz]; exact hj) := by
  induction n generalizing mem off with
  | zero =>
    have hfalse : ¬ (off.toNat ≤ j ∧ j < off.toNat + 0 * 8) := by omega
    simp only [zeroLimbsLE, zeroLimbsLEAux, hfalse, ↓reduceIte]
  | succ k ih =>
    unfold zeroLimbsLE zeroLimbsLEAux at hj ⊢
    dsimp only at hj ⊢
    have hsz1 : (mem.usetUInt64LE off 0 (by omega)).size = mem.size :=
      ByteArray.size_usetUInt64LE mem off 0 (by omega)
    have hoff1 : (off + 8).toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
    have hih := ih (mem.usetUInt64LE off 0 (by omega)) (off + 8) (by omega)
      (by rw [hsz1]; exact hsz) hj
    simp only [zeroLimbsLE, hoff1] at hih
    rw [hih]
    by_cases hin1 : off.toNat + 8 ≤ j ∧ j < off.toNat + 8 + k * 8
    · have hin : off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8 := by omega
      simp [hin1, hin]
    · simp only [hin1, ↓reduceIte]
      rw [ByteArray.getElem_usetUInt64LE]
      by_cases hin0 : off.toNat ≤ j ∧ j < off.toNat + 8
      · have hin : off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8 := by omega
        simp only [hin0, hin]
        apply UInt8.toNat.inj; simp
      · have hout : ¬ (off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8) := by omega
        simp [hin0, hout]

public theorem getElem_encodeLimbsIterAux (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < (encodeLimbsIterAux mem off n v h hsz).1.size) :
    (encodeLimbsIterAux mem off n v h hsz).1[j]'hj =
      if off.toNat ≤ j ∧ j < off.toNat + n * 8 then
        UInt8.ofNat ((v >>> (8 * (j - off.toNat))) % 256)
      else
        mem[j]'(by rw [← (encodeLimbsIterAux mem off n v h hsz).2]; exact hj) := by
  induction n generalizing mem off v with
  | zero =>
    have hfalse : ¬ (off.toNat ≤ j ∧ j < off.toNat + 0 * 8) := by omega
    simp only [encodeLimbsIterAux, hfalse, ↓reduceIte]
  | succ k ih =>
    unfold encodeLimbsIterAux at hj ⊢
    by_cases hv0 : v = 0
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢
      have hz := getElem_zeroLimbsLE mem off (k + 1) h hsz j hj
      simp only [zeroLimbsLE] at hz
      rw [hz]
      split <;> simp
    · have hbeq : (v == 0) = false := beq_false_of_ne hv0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      have hsz1 : (mem.usetUInt64LE off (UInt64.ofNat v) (by omega)).size = mem.size :=
        ByteArray.size_usetUInt64LE mem off (UInt64.ofNat v) (by omega)
      have hoff1 : (off + 8).toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
      have hih := ih (mem.usetUInt64LE off (UInt64.ofNat v) (by omega)) (off + 8) (v >>> 64)
        (by omega) (by rw [hsz1]; exact hsz) hj
      simp only [hoff1] at hih
      rw [hih]
      by_cases hin1 : off.toNat + 8 ≤ j ∧ j < off.toNat + 8 + k * 8
      · have hin : off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hin1 h),
          ite_eq_left_iff.mpr (fun h => absurd hin h), ← Nat.shiftRight_add]
        have heq : 64 + 8 * (j - (off.toNat + 8)) = 8 * (j - off.toNat) := by omega
        rw [heq]
      · simp only [hin1, ↓reduceIte]
        rw [ByteArray.getElem_usetUInt64LE]
        by_cases hin0 : off.toNat ≤ j ∧ j < off.toNat + 8
        · have hin : off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8 := by omega
          simp only [hin0, hin]
          exact u64_ofNat_shr_toUInt8 v (j - off.toNat) (by omega)
        · have hout : ¬ (off.toNat ≤ j ∧ j < off.toNat + (k + 1) * 8) := by omega
          simp [hin0, hout]

/-- `encodeLimbsLE` preserves `ByteArray.size`. -/
public theorem size_encodeLimbsLE (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    (encodeLimbsLE mem off n v h hsz).size = mem.size :=
  (encodeLimbsLEAux mem.size hsz n mem rfl off v h).2

private theorem getElem_encodeLimbsLEAux (sz : Nat) (hsz : sz < USize.size) (n : Nat) :
    ∀ (mem : ByteArray) (hm : mem.size = sz) (off : USize) (v : Nat)
      (h : off.toNat + n * 8 ≤ sz)
      (j : Nat) (hj : j < (encodeLimbsLEAux sz hsz n mem hm off v h).1.size),
      (encodeLimbsLEAux sz hsz n mem hm off v h).1[j]'hj =
        if off.toNat ≤ j ∧ j < off.toNat + n * 8 then
          UInt8.ofNat ((v >>> (8 * (j - off.toNat))) % 256)
        else
          mem[j]'(by rw [hm, ← (encodeLimbsLEAux sz hsz n mem hm off v h).2]; exact hj) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mem hm off v h j hj
    unfold encodeLimbsLEAux at hj ⊢
    by_cases hv0 : v = 0
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢
      have hz := getElem_zeroLimbsLE mem off n (by omega) (by omega) j hj
      simp only [zeroLimbsLE] at hz
      rw [hz]
      split <;> simp
    · have hbeq : (v == 0) = false := beq_false_of_ne hv0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      by_cases h64 : n ≤ 64
      · simp only [h64, ↓reduceDIte] at hj ⊢
        exact getElem_encodeLimbsIterAux mem off n v (by omega) (by omega) j hj
      · simp only [h64, ↓reduceDIte] at hj ⊢
        let mid := n / 2
        let sh := mid * 64
        let hi := v >>> sh
        let lo := v - (hi <<< sh)
        have hmid_lt : mid < n := Nat.div_lt_self (by omega) (by decide)
        have hrem_lt : n - mid < n := by omega
        have hhiOff : (off + USize.ofNat (mid * 8)).toNat = off.toNat + mid * 8 :=
          natDiv_usize_add_mul8_toNat (by omega) h hsz
        let res1 := encodeLimbsLEAux sz hsz mid mem hm off lo (by omega)
        have hih2 := ih (n - mid) hrem_lt res1.1 res1.2 (off + USize.ofNat (mid * 8)) hi
          (by omega) j hj
        simp only [hhiOff] at hih2
        rw [hih2]
        have hlo_eq : lo = v % 2 ^ sh := by
          dsimp only [lo, hi]
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
          have hdm := Nat.div_add_mod v (2 ^ sh)
          omega
        by_cases hin2 : off.toNat + mid * 8 ≤ j ∧ j < off.toNat + mid * 8 + (n - mid) * 8
        · have hin : off.toNat ≤ j ∧ j < off.toNat + n * 8 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hin2 h),
            ite_eq_left_iff.mpr (fun h => absurd hin h)]
          dsimp only [hi]
          rw [← Nat.shiftRight_add, show sh + 8 * (j - (off.toNat + mid * 8)) =
            8 * (j - off.toNat) by dsimp only [sh]; omega]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hin2)]
          have hj1 : j < res1.1.size := by
            rw [res1.2, ← (encodeLimbsLEAux sz hsz (n - mid) res1.1 res1.2 _ hi _).2]; exact hj
          have hih1 := ih mid hmid_lt mem hm off lo (by omega) j hj1
          rw [hih1]
          by_cases hin1 : off.toNat ≤ j ∧ j < off.toNat + mid * 8
          · have hin : off.toNat ≤ j ∧ j < off.toNat + n * 8 := by omega
            rw [ite_eq_left_iff.mpr (fun h => absurd hin1 h),
              ite_eq_left_iff.mpr (fun h => absurd hin h),
              hlo_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hle_sh : 8 * (j - off.toNat) + 8 ≤ sh := by dsimp only [sh]; omega
            have hfac : 2 ^ sh = 2 ^ (8 * (j - off.toNat)) * 2 ^ (sh - 8 * (j - off.toNat)) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hfac, Nat.mod_mul_right_div_self]
            have hdvd : 2 ^ 8 ∣ 2 ^ (sh - 8 * (j - off.toNat)) :=
              Nat.pow_dvd_pow 2 (by omega)
            rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.mod_mod_of_dvd _ hdvd]
          · have hout : ¬ (off.toNat ≤ j ∧ j < off.toNat + n * 8) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hin1),
              ite_eq_right_iff.mpr (fun h => absurd h hout)]

/-- Exact byte-by-byte specification of `encodeLimbsLE`: writes little-endian bytes of
`v % 2^(64 * n)` inside `[off, off + 8 * n)` and leaves every other byte unchanged. -/
public theorem getElem_encodeLimbsLE (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < (encodeLimbsLE mem off n v h hsz).size) :
    (encodeLimbsLE mem off n v h hsz)[j]'hj =
      if off.toNat ≤ j ∧ j < off.toNat + n * 8 then
        UInt8.ofNat ((v >>> (8 * (j - off.toNat))) % 256)
      else
        mem[j]'(by rw [← size_encodeLimbsLE mem off n v h hsz]; exact hj) :=
  getElem_encodeLimbsLEAux mem.size hsz n mem rfl off v h j hj

private theorem readBytesNatIn_8_eq_nat (mem : ByteArray) (off : Nat)
    (h : off + 8 ≤ mem.size) (v : Nat)
    (hbytes : ∀ k (hk : k < 8),
      mem[off + k]'(by omega) = UInt8.ofNat ((v >>> (8 * k)) % 256)) :
    BitVec.ofNat 64 (readBytesNatIn mem off 8) = BitVec.ofNat 64 v := by
  have h1 : readBytesNatIn mem off 8 = Nat.ofBytes (baSlice mem off 8) :=
    readBytesNatIn_eq mem off 8
  rw [h1]
  have hsl : baSlice mem off 8 = Nat.toBytes 8 v := by
    have hb : ∀ k (hk : k < 8),
        mem.get! (off + k) = UInt8.ofNat ((v >>> (8 * k)) % 256) := fun k hk => by
      rw [ba_get!_eq mem (off + k) (by omega)]; exact hbytes k hk
    simp only [baSlice, Nat.toBytes, Nat.take]
    have hstep : ∀ (k : Nat), UInt8.ofNat ((v >>> (8 * k)) % 256) =
        UInt8.ofNat ((v / 256 ^ k) % 256) := fun k => by
      rw [Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ k = 2 ^ (8 * k) by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
    have hdiv : ∀ (k : Nat), v / 256 ^ (k + 1) = (v / 256 ^ k) / 256 := fun k => by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have e0 := (hb 0 (by omega)).trans (hstep 0)
    have e1 := (hb 1 (by omega)).trans (hstep 1)
    have e2 := (hb 2 (by omega)).trans (hstep 2)
    have e3 := (hb 3 (by omega)).trans (hstep 3)
    have e4 := (hb 4 (by omega)).trans (hstep 4)
    have e5 := (hb 5 (by omega)).trans (hstep 5)
    have e6 := (hb 6 (by omega)).trans (hstep 6)
    have e7 := (hb 7 (by omega)).trans (hstep 7)
    simp only [Nat.add_zero] at e0
    simp only [Nat.pow_zero, Nat.div_one] at e0
    simp only [hdiv, Nat.pow_zero, Nat.div_one] at e1 e2 e3 e4 e5 e6 e7
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  rw [hsl, Nat.ofBytes_toBytes]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- Reading back `[off, off + 8 * n)` after `encodeLimbsLE` yields `natToLimbs v n`. -/
public theorem baLimbs_encodeLimbsLE_self (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    baLimbs (encodeLimbsLE mem off n v h hsz) off.toNat n = natToLimbs v n := by
  have houtSz := size_encodeLimbsLE mem off n v h hsz
  apply List.ext_getElem (by rw [baLimbs_length, natToLimbs_length])
  intro i hi1 hi2
  have hi : i < n := by rwa [baLimbs_length] at hi1
  rw [baLimbs_getElem _ _ _ _ hi]
  have hnt : ∀ (k m w : Nat) (hk : k < m),
      (natToLimbs w m)[k]'(by rw [natToLimbs_length]; exact hk) =
        BitVec.ofNat 64 (w >>> (64 * k)) := by
    intro k m
    induction m generalizing k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro w hk
      cases k with
      | zero => simp [natToLimbs]
      | succ j =>
        simp only [natToLimbs, List.getElem_cons_succ]
        rw [ih j (w >>> 64) (by omega), ← Nat.shiftRight_add,
          show 64 + 64 * j = 64 * (j + 1) by omega]
  rw [hnt i n v hi]
  refine readBytesNatIn_8_eq_nat _ _ (by rw [houtSz]; omega) (v >>> (64 * i)) fun k hk => ?_
  rw [getElem_encodeLimbsLE]
  have hin : off.toNat ≤ off.toNat + i * 8 + k ∧ off.toNat + i * 8 + k < off.toNat + n * 8 := by
    omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hin h), ← Nat.shiftRight_add]
  have hidx : 8 * (off.toNat + i * 8 + k - off.toNat) = 64 * i + 8 * k := by omega
  rw [hidx]

/-- `encodeLimbsLE` preserves `baLimbs` on any disjoint byte range `[p, p + 8 * k)`. -/
public theorem baLimbs_encodeLimbsLE_disjoint (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (p k : Nat) (hp : p + k * 8 ≤ mem.size)
    (hdisj : off.toNat + n * 8 ≤ p ∨ p + k * 8 ≤ off.toNat) :
    baLimbs (encodeLimbsLE mem off n v h hsz) p k = baLimbs mem p k := by
  have houtSz := size_encodeLimbsLE mem off n v h hsz
  apply List.ext_getElem (by rw [baLimbs_length, baLimbs_length])
  intro i hi1 _
  have hi : i < k := by rwa [baLimbs_length] at hi1
  rw [baLimbs_getElem _ _ _ _ hi, baLimbs_getElem _ _ _ _ hi]
  refine congrArg (BitVec.ofNat 64) ?_
  rw [readBytesNatIn_eq, readBytesNatIn_eq]
  refine congrArg Nat.ofBytes ?_
  have hbyte : ∀ j, j < 8 →
      (encodeLimbsLE mem off n v h hsz).get! (p + i * 8 + j) = mem.get! (p + i * 8 + j) := by
    intro j hj
    rw [ba_get!_eq _ _ (by rw [houtSz]; omega), ba_get!_eq _ _ (by omega), getElem_encodeLimbsLE]
    have hout : ¬ (off.toNat ≤ p + i * 8 + j ∧ p + i * 8 + j < off.toNat + n * 8) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]
  have hsl : ∀ (m1 m2 : ByteArray) (o : Nat),
      (∀ j, j < 8 → m1.get! (o + j) = m2.get! (o + j)) →
      baSlice m1 o 8 = baSlice m2 o 8 := by
    intro m1 m2 o hb
    have e0 := hb 0 (by omega); simp only [Nat.add_zero] at e0
    have e1 := hb 1 (by omega)
    have e2 := hb 2 (by omega)
    have e3 := hb 3 (by omega)
    have e4 := hb 4 (by omega)
    have e5 := hb 5 (by omega)
    have e6 := hb 6 (by omega)
    have e7 := hb 7 (by omega)
    simp only [baSlice, Nat.add_assoc]
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  exact hsl _ _ (p + i * 8) hbyte


end LeanQbe.T.FastInterp
