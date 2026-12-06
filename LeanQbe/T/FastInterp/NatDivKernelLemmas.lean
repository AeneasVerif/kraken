/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.LayoutLemmas
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.FuseLemmas
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.CompileSoundCall
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# Formal Refinement Proofs for `NatDivKernel` (`LeanQbe.T.FastInterp.NatDivKernelLemmas`)

Complete `<= std3` (`0` `sorry`, `0` warnings, `0` new `@[extern]`, `0` `unsafe`) verification of
the pure-Lean `Nat.div`/`Nat.mod` fast path for `bn_divmod` (`LeanQbe.T.FastInterp.NatDivKernel`):

1. **Codec correctness (`decodeLimbsLE`, `encodeLimbsLE`, `zeroLimbsLE`):**
   * `decodeLimbsLE_eq_limbsVal`, `decodeLimbsLE_lt`: balanced divide-and-conquer shift-and-or
     matches `limbsVal (baLimbs mem off.toNat n)` exactly.
   * `size_encodeLimbsLE`, `getElem_encodeLimbsLE`, `baLimbs_encodeLimbsLE_self`,
     `baLimbs_encodeLimbsLE_disjoint`: hybrid encoder writes exact little-endian bytes of
     `v % 2^(64 * n)` into `[off, off + 8 * n)` and preserves all bytes outside.
2. **Memory & `bnDivModSpec` exact equality (`natDivModMemFast`):**
   * `natDivModMemFast_size`, `natDivModMemFast_spec`: standalone memory postcondition.
   * `natDivModMemFast_eq_of_bnDivModPost`: bit-exact `ByteArray` equality (`memFast = memVM`)
     against any concrete memory refining a `bnDivModSpec` post-state over the canonical full
     `Mem 64` model `mem.data.toList.At 0#64` (via `limbsVal_inj` uniqueness).
3. **Whole-function `BnDivModAt P fnIdx` + compilation/pass transport + structural validator:**
   * `bnDivModAt_of_module`: lifts any `ModuleOk Γ M` with `Γ.Has "bn_divmod" bnDivModSpec`
     through `interpFn_terminates_of_wp` and `compile_sound` (reusing `bn_divmod_wp` with zero
     re-proof of restoring division).
   * `bnDivModAt_slotAlloc`, `bnDivModAt_fuse`: transport across `FastInterp.slotAlloc` and
     `FastInterp.fuse`.
   * `bnDivModAt_of_checkBnDivModSlice`: structural bytecode equality transfer for leaf
     `bn_divmod` slices (`sliceHasNoCalls = true`, e.g. `bignumFiOptMod` after `bignumFiPlan`).
4. **VM-level & `CallBank` / `PackStateRel` refinement (`natDivModStep_sound`,
   `natDivModBankStep_sound`, `natDivModBankStep_refines`):**
   * `VMStepRel`: `>= 1`-step `VM.stepSafe` transition relation preserving `VM.runSafe` exactly
     and descending strictly in `VM.SafeHaltsIn` step count.
   * `natDivModStep_sound` & `natDivModStep_runSafe_eq`: proves **exact** `VM.StepOut` equality
     (`VMStepRel P s0 out`) on `VM.State` for both top-level `.done [] mem'` and callee return
     `.next ⟨saved.pc, saved.hi, mem', rest, saved.retCount⟩`.
   * `natDivModBankStep_sound` & `natDivModBankStep_refines`: proves `PackStateRel`-preserving
     multi-step refinement on `BankCfg` / `CallBank` (both clean `dirtyOk = false` and dirty
     `dirtyOk = true` with `checkEntryArgsLive P fnIdx 6 = true`), matching
     `Pack64Lemmas.runPackedLoop_refines_runSafeSlow` directly so Wave 2 can dispatch `bn_divmod`
     as a standard BigNum library opcode in pure-bytecode `Pack64VM`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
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

private theorem mem_At_getElem_byte (mem : ByteArray) (hsz : mem.size < USize.size)
    (j : Nat) (hj : j < mem.size) :
    (mem.data.toList.At 0#64).get? (BitVec.ofNat 64 j) = some (mem[j]'hj) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  have h1 := get?_At_idx mem.data.toList 0#64 j (by omega) (by omega)
  simp only [BitVec.zero_add] at h1
  rw [h1, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem mem_At_mem_iff (mem : ByteArray) (hsz : mem.size < USize.size) (p : BitVec 64) :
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

private structure NatDivRanges (memSize : Nat) (a na b nb q r : UInt64) : Prop where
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

private theorem natDivModRangesOk_unpack {memSize : Nat} {a na b nb q r : UInt64}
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

private theorem mem_At_split_4_array64 (mem : ByteArray) (hsz : mem.size < USize.size)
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

private theorem natDivMod_topLimb_nz {mem : ByteArray} (hsz : mem.size < USize.size)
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

/-! ## 4. `BnDivModAt P fnIdx`, Pipeline Transport & Structural Bytecode Validator -/

/-- Semantic witness that function `fnIdx` (with descriptor `info`) in compiled bytecode `P`
implements `bnDivModSpec`. -/
public structure BnDivModAt (P : Prog) (fnIdx : Nat) (info : FnInfo) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  hname : ∃ nm, P.findFn nm = some fnIdx
  hinfo : P.fns[fnIdx]? = some info
  harity : info.arity = 6
  hret : info.retCount = 0
  hspec : ∀ (a na b nb q r : BitVec 64)
    (aXs bXs qXs rXs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
    0 < na.toNat → 0 < nb.toNat →
    na.toNat ≤ aXs.length → nb.toNat ≤ bXs.length →
    na.toNat ≤ qXs.length → nb.toNat ≤ rXs.length →
    bXs[nb.toNat - 1]! ≠ 0#64 →
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m →
    ∃ (steps : Nat) (qXs' rXs' : List (BitVec 64)) (m' : Mem 64),
      AVM.run P steps
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat
            [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
             UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r],
          retCount := 0,
          mem := m,
          stk := [] } = .done [] m' ∧
      qXs'.length = qXs.length ∧ rXs'.length = rXs.length ∧
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) ∧
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m'

/-- Build `BnDivModAt P fnIdx info` from any `ModuleOk Γ M` containing `bn_divmod` satisfying
`bnDivModSpec` (reusing `bn_divmod_wp` via `ModuleOk` + `interpFn_terminates_of_wp` +
`compile_sound`, with zero re-verification of restoring division). -/
public theorem bnDivModAt_of_module {Γ : Env} {M : Module} {P : Prog} {fn : Fn}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compile M = .ok P)
    (hfn : fn ∈ M.fns) (hname : fn.name = "bn_divmod")
    (has : fn.as = [i64, i64, i64, i64, i64, i64]) (hrs : fn.rs = [])
    (hdiv : Γ.Has "bn_divmod" bnDivModSpec) :
    ∃ idx info, P.findFn "bn_divmod" = some idx ∧
      P.fns[idx]? = some info ∧ BnDivModAt P idx info := by
  rcases compile_fn_info hc hfn with
    ⟨idx, info, _, hpfns, _, hfind, _, _, _, _, _, _, _, _, _, harEq, hrcEq, _, _, _⟩
  rw [hname] at hfind
  have har6 : info.arity = 6 := by
    apply UInt16.toNat.inj
    rw [harEq, has]; rfl
  have hrc0 : info.retCount = 0 := by
    apply UInt16.toNat.inj
    rw [hrcEq, hrs]; rfl
  refine ⟨idx, info, hfind, hpfns, ⟨compile_wf hc, compile_closed hc, ⟨"bn_divmod", hfind⟩, hpfns,
    har6, hrc0, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  let Post : Post [] := fun _ m' =>
    ∃ qXs' rXs', qXs'.length = qXs.length ∧ rXs'.length = rXs.length ∧
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) ∧
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m'
  let args : Tup Val [i64, i64, i64, i64, i64, i64] := (a, na, b, nb, q, r, ())
  have hspecΓ : Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] []
      args m Post (fun _ _ _ _ => False) :=
    hdiv args m Post (fun _ _ _ _ => False)
      ⟨aXs, bXs, qXs, rXs, R, hnaPos, hnbPos, hna, hnb, hnq, hnr, htop, hm,
        fun qXs' rXs' m' hql hrl hqv hrv hm' => ⟨qXs', rXs', hql, hrl, hqv, hrv, hm'⟩⟩
  have hwp : Func.wp (Env.ofModule M Γ) fn.body (has.symm ▸ args) m
      (fun r m' => Post (hrs ▸ r) m') (fun _ _ _ _ => False) := by
    refine hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), ?_⟩
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hname has hrs ⊢
      subst hname; subst has; subst hrs
      exact hspecΓ
  obtain ⟨fuel, res, m', hinterp, hpost⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  obtain ⟨steps, hrun⟩ := compile_sound hc hfn hinterp
  have hencArgs : encTup (has.symm ▸ args) =
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at has ⊢
      subst has
      have hbv : ∀ x : BitVec 64, UInt64.ofNat x.toNat = UInt64.ofBitVec x := fun x =>
        UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simp))
      simp [args, encTup, encVal, hbv]
  have hencRes : encTup res = [] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hrs ⊢
      subst hrs
      cases res; rfl
  rw [hname, hencArgs, hencRes] at hrun
  simp only [AVM.init, hfind, hpfns, hrc0] at hrun
  obtain ⟨qXs', rXs', hql, hrl, hqv, hrv, hm'⟩ := hpost
  exact ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩

/-- `FastInterp.slotAlloc` preserves `BnDivModAt`. -/
public theorem bnDivModAt_slotAlloc {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnDivModAt P idx info) :
    ∃ info', (slotAlloc P).fns[idx]? = some info' ∧ BnDivModAt (slotAlloc P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc'⟩ := slotAlloc_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨slotAlloc_wf P h.wf, slotAlloc_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩ :=
    h.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] m) = .done [] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; exact hrun
  obtain ⟨steps', hrun'⟩ := slotAlloc_avm_sim h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', qXs', rXs', m', hrun', hql, hrl, hqv, hrv, hm'⟩

/-- `FastInterp.fuse` preserves `BnDivModAt`. -/
public theorem bnDivModAt_fuse {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnDivModAt P idx info) :
    ∃ info', (fuse P).fns[idx]? = some info' ∧ BnDivModAt (fuse P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc', _⟩ := fuse_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨fuse_wf P h.wf, fuse_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩ :=
    h.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] m) = .done [] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; exact hrun
  obtain ⟨steps', hrun'⟩ := fuse_sound h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', qXs', rXs', m', hrun', hql, hrl, hqv, hrv, hm'⟩

private theorem checkCodeSegAtAux_sound (code : Array Instr) (base : Nat) (seg : Array Instr)
    (hle : base + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegAtAux code base seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) → code[base + i]'(by omega) = seg[i]'hi
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegAtAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegAtAux_sound code base seg hle (idx + 1) hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegAt_sound {code seg : Array Instr} {base : Nat}
    (h : checkCodeSegAt code base seg = true) :
    ∃ hle : base + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size), code[base + i]'(by omega) = seg[i]'hi := by
  unfold checkCodeSegAt at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi => checkCodeSegAtAux_sound code base seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

private theorem avm_dstep_irrel_nonCall {P1 P2 : Prog} {ins : Instr} {s : AVM.State}
    (hnc : instrNotCall ins = true) :
    AVM.dstep P1 ins.sem s = AVM.dstep P2 ins.sem s := by
  cases ins <;> first | rfl | (simp [instrNotCall] at hnc)

private theorem instr_nonCallRet_sem {ins : Instr} (hcr : isCallOrRet ins = false) :
    (∀ fnIdx ab rb, ins.sem ≠ .call fnIdx ab rb) ∧ (∀ rb, ins.sem ≠ .ret rb) := by
  cases ins <;>
    first
    | (simp [isCallOrRet] at hcr; done)
    | exact ⟨fun _ _ _ h => by simp [Instr.sem] at h, fun _ h => by simp [Instr.sem] at h⟩

private theorem dstep_nonCallRet_stk_append (P : Prog) (d : Descr) (s : AVM.State)
    (ext : List AVM.SavedFrame)
    (hnc : ∀ fnIdx ab rb, d ≠ .call fnIdx ab rb) (hnr : ∀ rb, d ≠ .ret rb) :
    match AVM.dstep P d s with
    | .next s1 =>
      AVM.dstep P d { s with stk := s.stk ++ ext } = .next { s1 with stk := s1.stk ++ ext } ∧
      s1.stk = s.stk
    | .done _ _ => False
    | .trap => True := by
  cases d with
  | call fnIdx ab rb => exact False.elim (hnc fnIdx ab rb rfl)
  | ret rb => exact False.elim (hnr rb rfl)
  | trap => trivial
  | const d v => exact ⟨rfl, rfl⟩
  | un f d a => exact ⟨rfl, rfl⟩
  | bin f d a b => exact ⟨rfl, rfl⟩
  | binI f d a imm => exact ⟨rfl, rfl⟩
  | tern f d a b c => exact ⟨rfl, rfl⟩
  | bin2 f d0 d1 a b => exact ⟨rfl, rfl⟩
  | tern2 f d0 d1 a b c => exact ⟨rfl, rfl⟩
  | brc p a b tgt => exact ⟨rfl, rfl⟩
  | brcI p a imm tgt => exact ⟨rfl, rfl⟩
  | incbr i lim tgt => exact ⟨rfl, rfl⟩
  | br cond tgt =>
    cases cond <;> exact ⟨rfl, rfl⟩
  | binTrap f d a b =>
    dsimp only [AVM.dstep]
    cases f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ld bytes isBool d a m =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes isBool (AVM.frameGet s.frame a) m <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | st bytes v a =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ldx bytes scale d b i disp mask =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp) mask <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | stx bytes scale v b i disp =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp)
        (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ldd bytes d b disp mask =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | std bytes v b disp =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | brv p b i tgt =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff <;>
      first | trivial | exact ⟨rfl, rfl⟩

private theorem avm_step_nonCall_in_range {P : Prog} {info : FnInfo} {s s1 : AVM.State}
    {ins : Instr} (hcl : P.closed = true) (hfn : info ∈ P.fns.toList)
    (hlen : 0 < info.codeLen.toNat)
    (hlo : info.entry.toNat ≤ s.pc) (hhi : s.pc < info.entry.toNat + info.codeLen.toNat)
    (hget : P.code[s.pc]? = some ins) (hwf : ins.wf P.fns info = true)
    (hnc : instrNotCall ins = true) (hstk : s.stk = [])
    (hstep : AVM.dstep P ins.sem s = .next s1) :
    info.entry.toNat ≤ s1.pc ∧ s1.pc < info.entry.toNat + info.codeLen.toNat ∧ s1.stk = [] := by
  have hfall : ins.isTerminator = false →
      info.entry.toNat ≤ s.pc + 1 ∧ s.pc + 1 < info.entry.toNat + info.codeLen.toNat := fun ht =>
    ⟨by omega, closed_next_in_range (prog_closed_fn hcl hfn) hlen hlo hhi hget ht⟩
  cases ins <;>
    first
    | (simp [instrNotCall] at hnc; done)
    | (simp [Instr.sem, AVM.dstep, hstk] at hstep; done)
    | (simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       exact ⟨hwf.1, hwf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       exact ⟨hf.1, hf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       split <;> exact ⟨by omega, by omega, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only; exact ⟨hf.1, hf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only
         simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
         split <;> exact ⟨by omega, by omega, hstk⟩)

private theorem avm_run_leaf_transfer {P0 P : Prog} {info0 : FnInfo}
    (hwf0 : Prog.wf P0 = true) (hcl0 : P0.closed = true) (hfn0 : info0 ∈ P0.fns.toList)
    (hnc : sliceHasNoCalls (extractSlice P0.code info0) = true)
    (hcodeEq : ∀ k, k < info0.codeLen.toNat →
      P.code[info0.entry.toNat + k]? = P0.code[info0.entry.toNat + k]?) :
    ∀ (steps : Nat) (s : AVM.State) {rs : List UInt64} {m' : Mem 64},
      info0.entry.toNat ≤ s.pc →
      s.pc < info0.entry.toNat + info0.codeLen.toNat →
      s.stk = [] →
      AVM.run P0 steps s = .done rs m' →
      AVM.run P steps s = .done rs m' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro s rs m' hlo hhi hstk hrun
    have ⟨_, hlen, hbound, _, hwfr⟩ := prog_wf_fn_props hwf0 hfn0
    have hpc0 : s.pc < P0.code.size := by omega
    have hget0 : P0.code[s.pc]? = some (P0.code[s.pc]'hpc0) := Array.getElem?_eq_getElem hpc0
    have hgetP : P.code[s.pc]? = some (P0.code[s.pc]'hpc0) := by
      have h1 := hcodeEq (s.pc - info0.entry.toNat) (by omega)
      rw [show info0.entry.toNat + (s.pc - info0.entry.toNat) = s.pc by omega] at h1
      exact h1.trans hget0
    have hsl : (extractSlice P0.code info0)[s.pc - info0.entry.toNat]'(by
        rw [extractSlice_size]; omega) = P0.code[s.pc]'hpc0 := by
      simp [extractSlice, show info0.entry.toNat + (s.pc - info0.entry.toNat) = s.pc by omega, hpc0]
    have hinsNc : instrNotCall (P0.code[s.pc]'hpc0) = true := by
      rw [← hsl]
      unfold sliceHasNoCalls at hnc
      exact Array.all_eq_true.mp hnc (s.pc - info0.entry.toNat) (by rw [extractSlice_size]; omega)
    have hstepEq : AVM.step P s = AVM.step P0 s := by
      unfold AVM.step
      rw [hgetP, hget0]
      exact avm_dstep_irrel_nonCall hinsNc
    unfold AVM.run at hrun ⊢
    rw [hstepEq]
    cases hs : AVM.step P0 s with
    | trap => rw [hs] at hrun; cases hrun
    | done rs1 m1 => rw [hs] at hrun; exact hrun
    | next s1 =>
      rw [hs] at hrun
      obtain ⟨ins', hget', hwfIns'⟩ := wfRange_getElem _ _ _ hwfr hlo hhi
      have hwfIns : (P0.code[s.pc]'hpc0).wf P0.fns info0 = true := by
        have heq := Option.some.inj (hget0.symm.trans hget')
        rwa [heq]
      have hdstep : AVM.dstep P0 (P0.code[s.pc]'hpc0).sem s = .next s1 := by
        unfold AVM.step at hs; rwa [hget0] at hs
      have hprops :=
        avm_step_nonCall_in_range hcl0 hfn0 hlen hlo hhi hget0 hwfIns hinsNc hstk hdstep
      exact ih s1 hprops.1 hprops.2.1 hprops.2.2 hrun

/-- **Structural bytecode-equality transfer (`checkBnDivModSlice`):**
If a verified reference program `P0` has a leaf `bn_divmod` slice (`sliceHasNoCalls = true`, as in
`bignumFiOptMod` after `bignumFiPlan`), then ANY well-formed closed program `P` whose function
`idx` passes `checkBnDivModSlice P idx (extractSlice P0.code info0)` with matching `entry` and
`numSlots` satisfies `BnDivModAt P idx info`. -/
public theorem bnDivModAt_of_checkBnDivModSlice {P0 P : Prog} {idx0 idx : Nat}
    {info0 info : FnInfo} {nm : String}
    (h0 : BnDivModAt P0 idx0 info0)
    (hnc : sliceHasNoCalls (extractSlice P0.code info0) = true)
    (hwf : Prog.wf P = true) (hcl : P.closed = true)
    (hfind : P.findFn nm = some idx)
    (hchk : checkBnDivModSlice P idx (extractSlice P0.code info0) = true)
    (hinfo : P.fns[idx]? = some info)
    (hentry : info.entry = info0.entry) (hslots : info.numSlots = info0.numSlots) :
    BnDivModAt P idx info := by
  unfold checkBnDivModSlice at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨har, hrc⟩, hlenEq⟩, hseg⟩ := hchk
  obtain ⟨hleP, hgetP⟩ := checkCodeSegAt_sound hseg
  have hfn0_mem : info0 ∈ P0.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp h0.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, hbound0, _, _⟩ := prog_wf_fn_props h0.wf hfn0_mem
  have hcodeEq : ∀ k, k < info0.codeLen.toNat →
      P.code[info0.entry.toNat + k]? = P0.code[info0.entry.toNat + k]? := by
    intro k hk
    have hk' : k < (extractSlice P0.code info0).size := by rw [extractSlice_size]; exact hk
    have hleP' : info0.entry.toNat + (extractSlice P0.code info0).size ≤ P.code.size := by
      rw [← hentry]; exact hleP
    have h1 : P.code[info0.entry.toNat + k]'(by omega) = (extractSlice P0.code info0)[k]'hk' := by
      have := hgetP k hk'
      simp only [← hentry]
      exact this
    have hP : P.code[info0.entry.toNat + k]? = some (P.code[info0.entry.toNat + k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have hP0 : P0.code[info0.entry.toNat + k]? = some (P0.code[info0.entry.toNat + k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    rw [hP, hP0, h1]
    simp [extractSlice, show info0.entry.toNat + k < P0.code.size by omega]
  refine ⟨hwf, hcl, ⟨nm, hfind⟩, hinfo, har, hrc, ?_⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun0, hql, hrl, hqv, hrv, hm'⟩ :=
    h0.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  rw [hentry, hslots]
  have hrunP := avm_run_leaf_transfer h0.wf h0.closed hfn0_mem hnc hcodeEq steps _
    (Nat.le_refl _) (Nat.lt_add_of_pos_right hlenPos) rfl hrun0
  exact ⟨steps, qXs', rXs', m', hrunP, hql, hrl, hqv, hrv, hm'⟩

/-! ## 5. `VMStepRel`, `natDivModStep_sound` & `natDivModBankStep_refines` -/

/-- Multi-step `VM.stepSafe` transition relation (`≥ 1` concrete VM steps) over pool-free
`VM.State` (`VM.runSafeSlow` / `VM.runSafe`). -/
public inductive VMStepRel (P : Prog) : VM.State → VM.StepOut → Prop where
  | one {s : VM.State} (hs : VM.SafeStep P s) (out : VM.StepOut) :
      VM.stepSafe P s hs = out → VMStepRel P s out
  | trans {s s1 : VM.State} (hs : VM.SafeStep P s)
      (h1 : VM.stepSafe P s hs = .next s1) (out : VM.StepOut) :
      VMStepRel P s1 out → VMStepRel P s out

/-- `VMStepRel` ending in `.done` determines `VM.runSafe` exactly. -/
public theorem VMStepRel.runSafe_done {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {rs : List UInt64} {mem' : ByteArray},
      out = .done rs mem' →
      ∀ (hs : VM.SafeHalts P s),
        VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs = (rs, mem') := by
  induction hrel with
  | one hstep _ hEq =>
    intro rs mem' hout hs
    have hd : VM.stepSafe P _ hs.safeStep = .done rs mem' := hEq.trans hout
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hd; rfl
    · next pc1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hd
  | trans hstep h1 _ _ ih =>
    intro rs mem' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next _ := h1
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next _ := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
      exact ih hout (hs.next heq)

/-- `VMStepRel` ending in `.next s'` preserves `VM.SafeHalts` and `VM.runSafe` exactly. -/
public theorem VMStepRel.runSafe_next {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {s' : VM.State}, out = .next s' →
      ∀ (hs : VM.SafeHalts P s),
        ∃ hs' : VM.SafeHalts P s',
          VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs =
          VM.runSafe P s'.pc s'.lo s'.hi s'.mem s'.stk s'.retCount hs' := by
  induction hrel with
  | one hstep _ hEq =>
    intro s' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next s' := hEq.trans hout
    refine ⟨hs.next hn, ?_⟩
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s' := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
  | trans hstep h1 _ _ ih =>
    intro s' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next _ := h1
    obtain ⟨hs', hrun⟩ := ih hout (hs.next hn)
    refine ⟨hs', ?_⟩
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next _ := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
      exact (runSafe_irrel _ _).trans hrun

/-- `VMStepRel` descends strictly in `SafeHaltsIn` step count (for `Pack64Lemmas` well-founded
termination). -/
public theorem VMStepRel.safeHaltsIn_pred {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {n : Nat}, VM.SafeHaltsIn P n s →
      ∀ {s' : VM.State}, out = .next s' →
        ∃ m, m < n ∧ VM.SafeHaltsIn P m s' := by
  induction hrel with
  | one hs _ hstep =>
    intro n hn s' hout
    obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs (hstep.trans hout)
    exact ⟨m, Nat.lt_succ_self m, hm⟩
  | trans hs h1 _ _ ih =>
    intro n hn s' hout
    obtain ⟨k, rfl, hk⟩ := safeHaltsIn_step_pred hn hs h1
    obtain ⟨m, hmk, hm⟩ := ih hk hout
    exact ⟨m, Nat.lt_trans hmk (Nat.lt_succ_self k), hm⟩

private theorem vmStepRel_of_avm_done {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State) {rs : List UInt64} {m' : Mem 64},
      StateRel P a c →
      AVM.run P steps a = .done rs m' →
      ∃ mem', mem'.size = c.mem.size ∧ MemRefines mem' m' ∧ VMStepRel P c (.done rs mem') := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro a c rs m' hrel hrun
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => rw [hstep] at hrun; cases hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => rw [hvm] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hvm] at hmatch
        have hsz := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz
        exact ⟨mem', hsz, hmatch.2, hmatch.1 ▸ VMStepRel.one hs _ hvm⟩
    | next a1 =>
      rw [hstep] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
      | next c1 =>
        rw [hvm] at hmatch
        have hsz1 := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz1
        obtain ⟨mem', hsz2, href', hrel'⟩ := ih a1 c1 hmatch hrun
        exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hs hvm _ hrel'⟩

private theorem frame_get_eq_of_frameRel {ns : UInt16} {af : List UInt64} {hi : ByteArray}
    (hfr : FrameRel ns af hi) {i : Slot} (hiLt : i.toNat < ns.toNat)
    (hok : Frame.SlotOk hi i) (hhi : hi.size < USize.size) :
    Frame.get hi i hok hhi = AVM.frameGet af i :=
  hfr.get hiLt hok hhi

private theorem initFrame_getElem_lt6 (ns : Nat) (a na b nb q r : UInt64) (hns : 6 ≤ ns) :
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 0 = a ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 1 = na ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 2 = b ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 3 = nb ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 4 = q ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 5 = r := by
  have hlen : ([a, na, b, nb, q, r] : List UInt64).length = 6 := rfl
  have hget : ∀ (k : Nat) (hk : k < 6),
      (AVM.initFrame ns [a, na, b, nb, q, r]).getD k 0 = [a, na, b, nb, q, r][k]'hk := by
    intro k hk
    unfold AVM.initFrame
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)]
    rfl
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
    hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)⟩

private theorem vmStepRel_reachIn_caller_fields {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State)
      (savedA : AVM.SavedFrame) (restA : List AVM.SavedFrame)
      (savedC : VM.SavedFrame) (restC : List VM.SavedFrame)
      (m' : Mem 64),
      0 < steps →
      StateRel P a c →
      (∃ s0 : AVM.State, a = { s0 with stk := s0.stk ++ (savedA :: restA) } ∧
        AVM.run P steps s0 = .done [] m') →
      (∃ prefC : List VM.SavedFrame, c.stk = prefC ++ (savedC :: restC) ∧
        prefC.length = (a.stk.length - (savedA :: restA).length)) →
      ∃ mem', mem'.size = c.mem.size ∧ MemRefines mem' m' ∧
        VMStepRel P c (.next ⟨savedC.pc, savedC.hi, mem', restC, savedC.retCount⟩) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro a c savedA restA savedC restC m' _ hrel ⟨s0, haEq, hrun0⟩ ⟨prefC, hcStk, hprefLen⟩
    unfold AVM.run at hrun0
    cases hcode : P.code[s0.pc]? with
    | none => simp [AVM.step, hcode] at hrun0
    | some ins =>
      have hpcEq : a.pc = s0.pc := by rw [haEq]
      have hstepS0 : AVM.step P s0 = AVM.dstep P ins.sem s0 := by simp [AVM.step, hcode]
      have hstepA : AVM.step P a = AVM.dstep P ins.sem a := by simp [AVM.step, hpcEq, hcode]
      rw [hstepS0] at hrun0
      by_cases hcr : isCallOrRet ins = false
      · have ⟨hnc, hnr⟩ := instr_nonCallRet_sem hcr
        have hm0 := dstep_nonCallRet_stk_append P ins.sem s0 (savedA :: restA) hnc hnr
        cases hd : AVM.dstep P ins.sem s0 with
        | trap => rw [hd] at hrun0; cases hrun0
        | done _ _ => rw [hd] at hm0; exact False.elim hm0
        | next s1 =>
          rw [hd] at hrun0 hm0
          have hStepA_val : AVM.step P a = .next { s1 with stk := s1.stk ++ savedA :: restA } := by
            rw [hstepA, haEq]; exact hm0.1
          obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
          rw [hStepA_val] at hmatch
          cases hvm : VM.stepSafe P c hsC with
          | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
          | next c1 =>
            rw [hvm] at hmatch
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = ins := by
              have h1 : P.code[c.pc.toNat]? = some ins := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hc1Stk : c1.stk = c.stk := by
              rw [stepSafe_at hcodeC] at hvm
              obtain ⟨_, _, _, h1, _⟩ := stepSafeAux_nonCallRet_next c.pc c.hi c.mem
                ⟨c.stk, [], c.retCount, 0⟩ ⟨[], [], 0, 0⟩ hsC.hmem hsC.hhi
                (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins hcr
                (hcodeC ▸ hsC.hins) (instrSafe_nonCallRet_irrel hcr (hcodeC ▸ hsC.hins))
              rw [h1] at hvm; cases hvm; rfl
            have hsz1 := VM.stepSafe_mem_size P c hsC
            rw [hvm] at hsz1
            obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
              (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
              hmatch ⟨s1, rfl, hrun0⟩
              ⟨prefC, hc1Stk.trans hcStk, by
                rw [haEq] at hprefLen; simp [hm0.2] at hprefLen ⊢; exact hprefLen⟩
            exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
      · cases ins with
        | ret resBase =>
          cases hs0Stk : s0.stk with
          | nil =>
            have hpref0 : prefC = [] := by
              have h1 : a.stk.length = (savedA :: restA).length := by rw [haEq, hs0Stk]; simp
              have h2 : prefC.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero h2
            subst hpref0
            simp only [List.nil_append] at hcStk
            dsimp only [Instr.sem, AVM.dstep] at hrun0
            rw [hs0Stk] at hrun0
            dsimp only at hrun0
            simp only [AVM.RunResult.done.injEq] at hrun0
            rcases hrun0 with ⟨hrs0, hm'Eq⟩
            have hrc0 : s0.retCount = 0 := by
              have hlenRS : ∀ (f : List UInt64) (b n : Nat), (AVM.readSlice f b n).length = n := by
                intro f b n
                induction n generalizing b with
                | zero => rfl
                | succ m ih => simp [AVM.readSlice, ih]
              have hl := congrArg List.length hrs0
              rw [hlenRS] at hl
              exact hl
            have hStepA_val : AVM.step P a = .next
                { pc := savedA.pc, frame := savedA.frame, retCount := savedA.retCount,
                  mem := s0.mem, stk := restA } := by
              rw [hstepA, haEq, hs0Stk]
              dsimp only [Instr.sem, AVM.dstep]
              simp only [List.nil_append]
              rw [hrs0]
              rfl
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
              have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hrcC0 : c.retCount = 0 := by
              apply UInt16.toNat.inj
              have := hrel.2.2.2.2.1
              rw [haEq, hrc0] at this
              change c.retCount.toNat = 0
              omega
            have hvmRet : VM.stepSafe P c hsC =
                .next ⟨savedC.pc, savedC.hi, c.mem, restC, savedC.retCount⟩ := by
              rw [stepSafe_at hcodeC]
              dsimp only [VM.stepSafeAux]
              unfold VM.execRet
              cases c with
              | mk cpc chi cmem cstk crc =>
                dsimp only at hcStk hrcC0 ⊢
                subst hcStk; subst hrcC0
                dsimp only [VM.LoopOut.toStepOut]
                rfl
            rw [hStepA_val, hvmRet] at hmatch
            exact ⟨c.mem, rfl, hm'Eq ▸ hmatch.2.2.2.1, VMStepRel.one hsC _ hvmRet⟩
          | cons svA srA =>
            have hprefPos : 0 < prefC.length := by
              rw [hprefLen, haEq, hs0Stk]; simp; omega
            cases prefC with
            | nil => simp at hprefPos
            | cons svC srC =>
              simp only [List.cons_append] at hcStk
              dsimp only [Instr.sem, AVM.dstep] at hrun0
              rw [hs0Stk] at hrun0
              have hStepA_val : AVM.step P a = .next
                  { pc := svA.pc,
                    frame := AVM.writeSlice svA.frame svA.retBase.toNat
                      (AVM.readSlice s0.frame resBase.toNat s0.retCount),
                    retCount := svA.retCount, mem := s0.mem,
                    stk := srA ++ savedA :: restA } := by
                rw [hstepA, haEq, hs0Stk]
                simp only [Instr.sem, AVM.dstep, List.cons_append]
              obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
              rw [hStepA_val] at hmatch
              cases hvm : VM.stepSafe P c hsC with
              | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
              | next c1 =>
                rw [hvm] at hmatch
                have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
                have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
                  have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
                  have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                    Array.getElem?_eq_getElem hsC.hpc
                  exact Option.some.inj (h2.symm.trans h1)
                have hc1Stk : c1.stk = srC ++ savedC :: restC := by
                  rw [stepSafe_at hcodeC] at hvm
                  dsimp only [VM.stepSafeAux] at hvm
                  unfold VM.execRet at hvm
                  cases c with
                  | mk cpc chi cmem cstk crc =>
                    dsimp only at hcStk hvm
                    subst hcStk
                    dsimp only [VM.LoopOut.toStepOut] at hvm
                    cases hvm; rfl
                have hsz1 := VM.stepSafe_mem_size P c hsC
                rw [hvm] at hsz1
                obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
                  (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                  hmatch ⟨_, rfl, hrun0⟩
                  ⟨srC, hc1Stk, by
                    rw [haEq, hs0Stk] at hprefLen; simp [List.length_append] at hprefLen ⊢; omega⟩
                exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | call fnIdx ab rb =>
          dsimp only [Instr.sem, AVM.dstep] at hrun0
          cases hf : P.fns[fnIdx.toNat]? with
          | none => rw [hf] at hrun0; cases hrun0
          | some callee =>
            rw [hf] at hrun0
            have hStepA_val : AVM.step P a = .next
                { pc := callee.entry.toNat,
                  frame := AVM.initFrame callee.numSlots.toNat
                    (AVM.readSlice s0.frame ab.toNat callee.arity.toNat),
                  retCount := callee.retCount.toNat, mem := s0.mem,
                  stk := ⟨s0.pc + 1, s0.frame, s0.retCount, rb⟩ ::
                    (s0.stk ++ savedA :: restA) } := by
              rw [hstepA, haEq]
              simp only [Instr.sem, AVM.dstep, hf]
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            rw [hStepA_val] at hmatch
            cases hvm : VM.stepSafe P c hsC with
            | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
            | next c1 =>
              rw [hvm] at hmatch
              have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
              have hcodeC : P.code.uget c.pc hsC.hpc = .call fnIdx ab rb := by
                have h1 : P.code[c.pc.toNat]? = some (.call fnIdx ab rb) := by
                  rw [hpcC]; exact hcode
                have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                  Array.getElem?_eq_getElem hsC.hpc
                exact Option.some.inj (h2.symm.trans h1)
              have hc1Stk : ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                rw [stepSafe_at hcodeC] at hvm
                dsimp only [VM.stepSafeAux] at hvm
                unfold VM.execCall at hvm
                dsimp only at hvm
                have hfin : ∀ (callee : FnInfo)
                    (harg : Frame.SliceOk c.hi ab callee.arity)
                    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
                    (res : Frame.AllocRes)
                    (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf),
                    (VM.finishAlloc callee c.pc c.hi c.mem c.stk ab rb c.retCount 0 hsC.hhi
                      harg har res hbp).toStepOut = .next c1 →
                    ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                  intro callee harg har res hbp hEq
                  cases res <;>
                    (simp only [VM.finishAlloc, VM.LoopOut.toStepOut, VM.StepOut.next.injEq] at hEq
                     rw [← hEq]
                     exact ⟨⟨c.pc + 1, c.hi, rb, c.retCount⟩, by dsimp only; rw [hcStk]⟩)
                exact hfin _ _ _ _ _ hvm
              obtain ⟨svNew, hstk1⟩ := hc1Stk
              have hsz1 := VM.stepSafe_mem_size P c hsC
              rw [hvm] at hsz1
              obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
                (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                hmatch ⟨_, rfl, hrun0⟩
                ⟨svNew :: prefC, hstk1, by rw [haEq] at hprefLen; simp at hprefLen ⊢; omega⟩
              exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | _ => simp [isCallOrRet] at hcr

/-- **Main `VM.State` Refinement Theorem (`natDivModStep_sound`):**
When `P` has verified `bn_divmod` at `fnIdx` (`BnDivModAt P fnIdx info`) and VM state `s0` is
at `bn_divmod`'s entry with valid initialized frame (`FrameRel` to `AVM.initFrame`) and valid call
stack (`StackRel P 0 aStk s0.stk`), any fast-path transition `natDivModStep s0 hhi hmem = some out`
is **bit-for-bit identical** to a multi-step `VM.stepSafe` execution (`VMStepRel P s0 out`) — for
both top-level calls (`.done [] mem'`) and callee returns (`.next ⟨saved.pc, saved.hi, mem', rest,
saved.retCount⟩`). -/
public theorem natDivModStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hhi : s0.hi.size < USize.size) (hmem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize)
    (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    {out : VM.StepOut}
    (hstep : natDivModStep s0 hhi hmem = some out) :
    VMStepRel P s0 out := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns6 : 6 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h48 : 48 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt6 info.numSlots.toNat a na b nb q r hns6
  unfold natDivModStep at hstep
  simp only [h48, ↓reduceDIte, hrc, beq_self_eq_true, ↓reduceIte] at hstep
  have fg := fun (i : Slot) (hi6 : i.toNat < 6) =>
    frame_get_eq_of_frameRel hfr (i := i) (by omega) (natDiv_slot_lt6_ok h48 i hi6) hhi
  rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
      fg 3 (by decide), fg 4 (by decide), fg 5 (by decide),
      hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
      hargs.2.2.2.2.1, hargs.2.2.2.2.2] at hstep
  cases hfast : natDivModMemFast s0.mem hmem a na b nb q r with
  | none => rw [hfast] at hstep; cases hstep
  | some memFast =>
    rw [hfast] at hstep
    obtain ⟨hfastSz, hcore, hbPos, _, _, _, _, _⟩ := natDivModMemFast_spec hmem hfast
    obtain ⟨mRest, hm0Split, hRestBytes⟩ :=
      mem_At_split_4_array64 s0.mem hmem a na b nb q r hcore
    have hrg := natDivModRangesOk_unpack hmem hcore
    have hnaGe := hrg.naGe; have hnbGe := hrg.nbGe
    have htopNz : (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]! ≠ 0#64 := by
      have hbang : (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]! =
          (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]'(by rw [baLimbs_length]; omega) :=
        getElem!_pos _ _ (by rw [baLimbs_length]; omega)
      rw [hbang]
      unfold natDivModMemFast at hfast
      simp only [hcore, ↓reduceDIte] at hfast
      split at hfast
      · next htop => exact natDivMod_topLimb_nz hmem hcore htop
      · cases hfast
    obtain ⟨steps, qXs', rXs', m', hrunAVM, hql', hrl', hqv, hrv, hm'⟩ :=
      hbn.hspec a.toBitVec na.toBitVec b.toBitVec nb.toBitVec q.toBitVec r.toBitVec
        (baLimbs s0.mem a.toNat na.toNat) (baLimbs s0.mem b.toNat nb.toNat)
        (baLimbs s0.mem q.toNat na.toNat) (baLimbs s0.mem r.toNat nb.toNat)
        (Eq mRest) (s0.mem.data.toList.At 0#64)
        (by change 0 < na.toNat; omega) (by change 0 < nb.toNat; omega)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        htopNz hm0Split
    have hql : qXs'.length = na.toNat := hql'.trans (baLimbs_length s0.mem q.toNat na.toNat)
    have hrl : rXs'.length = nb.toNat := hrl'.trans (baLimbs_length s0.mem r.toNat nb.toNat)
    have haT : (baLimbs s0.mem a.toNat na.toNat).take na.toBitVec.toNat =
        baLimbs s0.mem a.toNat na.toNat :=
      List.take_of_length_le (by rw [baLimbs_length]; exact Nat.le_refl _)
    have hbT : (baLimbs s0.mem b.toNat nb.toNat).take nb.toBitVec.toNat =
        baLimbs s0.mem b.toNat nb.toNat :=
      List.take_of_length_le (by rw [baLimbs_length]; exact Nat.le_refl _)
    have hqVal' : limbsVal qXs' = limbsVal (baLimbs s0.mem a.toNat na.toNat) /
        limbsVal (baLimbs s0.mem b.toNat nb.toNat) := by
      rwa [haT, hbT, List.take_of_length_le (by rw [hql]; exact Nat.le_refl _)] at hqv
    have hrVal' : limbsVal rXs' = limbsVal (baLimbs s0.mem a.toNat na.toNat) %
        limbsVal (baLimbs s0.mem b.toNat nb.toNat) := by
      rwa [haT, hbT, List.take_of_length_le (by rw [hrl]; exact Nat.le_refl _)] at hrv
    have href0 : MemRefines s0.mem (s0.mem.data.toList.At 0#64) := by
      intro p b0 hget
      have hmemP : p ∈ s0.mem.data.toList.At 0#64 := by
        rw [ExtHashMap.get?_eq_getElem?] at hget
        exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl)
      have hlt : p.toNat < s0.mem.size := (mem_At_mem_iff s0.mem hmem p).mp hmemP
      have hbyte := mem_At_getElem_byte s0.mem hmem p.toNat hlt
      have hpEq : BitVec.ofNat 64 p.toNat = p := BitVec.eq_of_toNat_eq (by simp)
      rw [hpEq] at hbyte
      exact ⟨hlt, Option.some.inj (hbyte.symm.trans hget)⟩
    have hstateRel : StateRel P
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r],
          retCount := 0,
          mem := s0.mem.data.toList.At 0#64,
          stk := aStk } s0 := by
      refine ⟨hbn.closed, ?_, hmem, href0, ?_, ?_, hstk⟩
      · rw [hpc, UInt32.toNat_toUSize]
      · rw [hrc]; rfl
      · exact ⟨info, hfn_mem, hfr, Nat.le_refl _, Nat.lt_add_of_pos_right hlenPos,
          by rw [hbn.hret]; rfl⟩
    cases hstkC : s0.stk with
    | nil =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | cons _ _ => cases hstk
      | nil =>
        cases hstep
        obtain ⟨memVM, hvmSz, hrefVM, hvmRel⟩ :=
          vmStepRel_of_avm_done hbn.wf steps _ s0 hstateRel hrunAVM
        have hmemEq := natDivModMemFast_eq_of_bnDivModPost hmem hfast hRestBytes
          hql hrl hqVal' hrVal' hm' hvmSz hrefVM
        rwa [hmemEq]
    | cons savedC restC =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | nil => cases hstk
      | cons savedA restA =>
        cases hstep
        have hstepsPos : 0 < steps := by
          cases steps with
          | zero => cases hrunAVM
          | succ _ => omega
        obtain ⟨memVM, hvmSz, hrefVM, hvmRel⟩ :=
          vmStepRel_reachIn_caller_fields hbn.wf steps _ s0 savedA restA savedC restC m'
            hstepsPos hstateRel
            ⟨{ pc := info.entry.toNat,
               frame := AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r],
               retCount := 0, mem := s0.mem.data.toList.At 0#64, stk := [] }, rfl, hrunAVM⟩
            ⟨[], by simp [hstkC], by simp⟩
        have hmemEq := natDivModMemFast_eq_of_bnDivModPost hmem hfast hRestBytes
          hql hrl hqVal' hrVal' hm' hvmSz hrefVM
        rwa [hmemEq]

/-- Direct `VM.runSafe` observational equality corollary for `natDivModStep`. -/
public theorem natDivModStep_runSafe_eq {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hhi : s0.hi.size < USize.size) (hmem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hs0 : VM.SafeHalts P s0)
    {out : VM.StepOut}
    (hstep : natDivModStep s0 hhi hmem = some out) :
    match out with
    | .done rs mem' =>
      VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs0 = (rs, mem')
    | .next s1 =>
      ∃ hs1 : VM.SafeHalts P s1,
        VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs0 =
        VM.runSafe P s1.pc s1.lo s1.hi s1.mem s1.stk s1.retCount hs1 := by
  have hrel := natDivModStep_sound hbn hhi hmem hpc hrc hfr hstk hstep
  cases out with
  | done rs mem' => exact hrel.runSafe_done rfl hs0
  | next s1 => exact hrel.runSafe_next rfl hs0

private theorem checkEntryArgsLive_unique {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true) :
    ∀ {j : Nat} (hj : j < P.fns.size),
      P.fns[j].entry.toNat ≤ info.entry.toNat →
      info.entry.toNat < P.fns[j].entry.toNat + P.fns[j].codeLen.toNat →
      j = fnIdx := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  have huniq := hchk.1
  unfold checkFnEntryUnique at huniq
  intro j hj hle hlt
  have hall := (rangeAll_iff 0 P.fns.size _).mp huniq j (Nat.zero_le _) (by omega)
  by_cases heq : j = fnIdx
  · exact heq
  · have hbeq : (j == fnIdx) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hj] at hall
    simp [hle, hlt] at hall

private theorem checkEntryArgsLive_get {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true)
    (hlt : arity ≤ info.numSlots.toNat)
    (hpos : 0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size) :
    ∀ u, u < arity → (fnLiveRow P fnIdx 0).getD u false = true := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  intro u hu
  have hall := (rangeAll_iff 0 arity _).mp hchk.2 u (Nat.zero_le _) (by omega)
  unfold fnLiveRow fnLiveTable
  rw [hinfo]
  dsimp only
  have hrow0 : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
      (bitsToRow info.numSlots.toNat)).getD 0 #[] =
      bitsToRow info.numSlots.toNat
        ((computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos) := by
    simp [Array.getD, hpos]
  rw [hrow0]
  unfold bitsToRow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega),
    Option.getD_some, Array.getElem_ofFn]
  have h0 : (computeLiveHintsBits P.fns info (extractSlice P.code info)).getD 0 #[] =
      (computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos := by
    simp [Array.getD, hpos]
  rwa [h0] at hall

/-- **Wave-2 `CallBank` / `PackStateRel` Refinement Theorem (`natDivModBankStep_sound`):**
When `P` has verified `bn_divmod` at `fnIdx` (`BnDivModAt P fnIdx info`), concrete `CallBank`
configuration `c0` refines entry state `s0` via `PackStateRel P s0 c0` (either clean
`dirtyOk = false` or dirty `dirtyOk = true` with `checkEntryArgsLive P fnIdx 6 = true`), any
fast-path transition `natDivModBankStep ... = some out` matches a multi-step `VM.stepSafe`
transition (`VMStepRel`) and preserves `PackStateRel` verbatim — with **zero** live-slot
weakening needed on `VM.State`! -/
public theorem natDivModBankStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {c0 : BankCfg} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 6 = true)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {out : BankOut}
    (hbstep : natDivModBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some out) :
    match out with
    | .done rs mem' => VMStepRel P s0 (.done rs mem')
    | .next pc' hi' mem' bank' =>
      ∃ s1, VMStepRel P s0 (.next s1) ∧ PackStateRel P s1 ⟨pc', hi', mem', bank'⟩ := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns6 : 6 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h48_s0 : 48 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt6 info.numSlots.toNat a na b nb q r hns6
  unfold natDivModBankStep at hbstep
  split at hbstep
  · next h48_c =>
    split at hbstep
    · next hrc_c =>
      have hslotsEq : ∀ (i : Slot) (hi6 : i.toNat < 6),
          Frame.get c0.hi i (natDiv_slot_lt6_ok h48_c i hi6) hc_hi =
          Frame.get s0.hi i (natDiv_slot_lt6_ok h48_s0 i hi6) hs0_hi := by
        intro i hi6
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr
          obtain ⟨hg, hlive⟩ := hpsr
          rcases hlive with ⟨_, _, _, _, _, idx', hidx', hge', hlt', _, hag⟩
          have hfn_lt : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hbn.hinfo).1
          have hfn_eq : P.fns[fnIdx]'hfn_lt = info :=
            Option.some.inj ((Array.getElem?_eq_getElem hfn_lt).symm.trans hbn.hinfo)
          have hpc_nat : s0.pc.toNat = info.entry.toNat := by
            rw [hpc, UInt32.toNat_toUSize]
          have hidxEq : idx' = fnIdx :=
            checkEntryArgsLive_unique hbn.hinfo (hliveArgs hdir) hidx'
              (hpc_nat ▸ hge') (hpc_nat ▸ hlt')
          subst idx'
          have hoff0 : s0.pc.toNat - P.fns[fnIdx].entry.toNat = 0 := by rw [hpc_nat, hfn_eq]; omega
          rw [hoff0] at hag
          have hposBits :
              0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size := by
            have hsz := hg.row_sz hfn_lt (by rw [hfn_eq]; exact hlenPos)
            unfold fnLiveRow fnLiveTable at hsz
            rw [hbn.hinfo] at hsz
            dsimp only at hsz
            cases hbits : (computeLiveHintsBits P.fns info (extractSlice P.code info)).size with
            | zero =>
              have hgetD : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
                  (bitsToRow info.numSlots.toNat)).getD 0 #[] = #[] := by
                simp [Array.getD, hbits]
              rw [hgetD, hfn_eq] at hsz
              simp at hsz; omega
            | succ _ => exact Nat.succ_pos _
          have hlive_i :=
            checkEntryArgsLive_get hbn.hinfo (hliveArgs hdir) hns6 hposBits i.toNat hi6
          exact hag.2.2.2.2.2 i (by rw [hfn_eq]; omega) hlive_i
            (natDiv_slot_lt6_ok h48_s0 i hi6) (natDiv_slot_lt6_ok h48_c i hi6) hs0_hi hc_hi
        · simp only [hdir] at hpsr
          exact hpsr.2.1.get_eq (natDiv_slot_lt6_ok h48_s0 i hi6) (natDiv_slot_lt6_ok h48_c i hi6)
            hs0_hi hc_hi
      have hmemEqC : c0.mem = s0.mem := by
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr; exact hpsr.2.2.1
        · simp only [hdir] at hpsr; exact hpsr.2.2.1
      have hgS := fun (i : Slot) (hi6 : i.toNat < 6) =>
        (hslotsEq i hi6).trans (frame_get_eq_of_frameRel hfr (by omega) _ hs0_hi)
      dsimp only at hbstep
      rw [hgS 0 (by decide), hgS 1 (by decide), hgS 2 (by decide),
          hgS 3 (by decide), hgS 4 (by decide), hgS 5 (by decide),
          hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
          hargs.2.2.2.2.1, hargs.2.2.2.2.2] at hbstep
      have hfastCongr : natDivModMemFast c0.mem hc_mem a na b nb q r =
          natDivModMemFast s0.mem hs0_mem a na b nb q r := by
        have hc : ∀ (m1 m2 : ByteArray) (heq : m1 = m2) (h1 : m1.size < USize.size)
            (h2 : m2.size < USize.size),
            natDivModMemFast m1 h1 a na b nb q r = natDivModMemFast m2 h2 a na b nb q r := by
          intro _ _ heq; subst heq; intros; rfl
        exact hc c0.mem s0.mem hmemEqC hc_mem hs0_mem
      rw [hfastCongr] at hbstep
      cases hfast : natDivModMemFast s0.mem hs0_mem a na b nb q r with
      | none => rw [hfast] at hbstep; cases hbstep
      | some memFast =>
        rw [hfast] at hbstep
        simp only [Option.some.injEq] at hbstep
        have hvmStep : natDivModStep s0 hs0_hi hs0_mem =
            some (match s0.stk with
              | [] => .done [] memFast
              | saved :: rest => .next ⟨saved.pc, saved.hi, memFast, rest, saved.retCount⟩) := by
          unfold natDivModStep
          simp only [h48_s0, ↓reduceDIte, hrc, beq_self_eq_true, ↓reduceIte]
          have fg := fun (i : Slot) (hi6 : i.toNat < 6) =>
            frame_get_eq_of_frameRel hfr (i := i) (by omega)
              (natDiv_slot_lt6_ok h48_s0 i hi6) hs0_hi
          rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
              fg 3 (by decide), fg 4 (by decide), fg 5 (by decide),
              hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
              hargs.2.2.2.2.1, hargs.2.2.2.2.2, hfast]
          cases s0.stk <;> rfl
        have hvmRel := natDivModStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk hvmStep
        have hres0 : Frame.SliceOk c0.hi 0 c0.bank.retCount := by
          rw [hrc_c]; exact ⟨by decide, fun i hi0 => by cases hi0⟩
        have hread0 : Frame.readSlice c0.hi 0 c0.bank.retCount hres0 hc_hi = [] := by
          have h0 : ∀ (rc : UInt16) (hr : rc = 0) (h1 : Frame.SliceOk c0.hi 0 rc),
              Frame.readSlice c0.hi 0 rc h1 hc_hi = [] := by
            intro rc hr _; subst hr
            unfold Frame.readSlice Frame.readSliceAux; simp
          exact h0 c0.bank.retCount hrc_c hres0
        have hcopySlice0 : ∀ (dstHi : ByteArray) (dstBase : Slot)
            (h2 : Frame.SliceOk dstHi dstBase c0.bank.retCount) (hdst : dstHi.size < USize.size),
            Frame.copySlice c0.hi 0 dstHi dstBase c0.bank.retCount hres0 h2 hc_hi hdst = dstHi := by
          intro dstHi dstBase h2 hdst
          have h0 : ∀ (rc : UInt16) (hr : rc = 0)
              (h1 : Frame.SliceOk c0.hi 0 rc) (h2' : Frame.SliceOk dstHi dstBase rc),
              Frame.copySlice c0.hi 0 dstHi dstBase rc h1 h2' hc_hi hdst = dstHi := by
            intro rc hr _ _; subst hr
            unfold Frame.copySlice Frame.copySliceAux; simp
          exact h0 c0.bank.retCount hrc_c hres0 h2
        -- Case-split on `c0.bank.dirtyOk` and `s0.stk` to discharge `CallBank.execRet`!
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr
          obtain ⟨hg, hlive⟩ := hpsr
          rcases hlive with ⟨_, _, _, _, hstkL, _, _, _, _, _, _⟩
          generalize hts : c0.bank.toStack = ts at hstkL
          generalize hss : s0.stk = ss at hstkL hvmRel
          cases hstkL with
          | nil =>
            have hretNil :=
              CallBank.execRet_nil c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
            rw [hretNil, hread0] at hbstep
            subst hbstep
            exact hvmRel
          | cons cidx hcidx ck hck1 hspc hspc_eq hsrb hsrc hcfn_rc hcrb_le hsag hcpost hrest =>
            rename_i sa sb ra rb
            obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
              CallBank.execRet_cons c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
            rw [hretCons, hcopySlice0 sb.hi sb.retBase (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
            subst hbstep
            refine ⟨⟨sa.pc, sa.hi, memFast, ra, sa.retCount⟩, hvmRel, ?_⟩
            unfold PackStateRel
            have hdir' : bank'.dirtyOk = true := hdk'.trans hdir
            simp only [hdir', ↓reduceIte]
            have hoff_c : sa.pc.toNat - P.fns[cidx].entry.toNat = ck + 1 := by omega
            refine ⟨hg, hspc.symm, rfl, hrc'.trans hsrc.symm, hok',
              hts'.symm ▸ (hcfn_rc.symm ▸ hrest), cidx, hcidx, by dsimp only; omega,
              by dsimp only; omega, hcfn_rc, ?_⟩
            dsimp only
            rw [hoff_c]
            refine ⟨hg.row_sz hcidx hck1, hsag.2.1, hsag.2.2.1, hsag.2.2.2.1, hsag.2.2.2.2.1,
              fun v hv hliveV hA hB => hsag.2.2.2.2.2 v hv (hcpost v.toNat hv hliveV (by
                rw [hrc]
                change ¬(sa.retBase.toNat ≤ v.toNat ∧ v.toNat < sa.retBase.toNat + 0)
                omega)) hA hB⟩
        · simp only [hdir] at hpsr
          rcases hpsr with ⟨_, _, _, hstkP, _, _⟩
          generalize hts : c0.bank.toStack = ts at hstkP
          cases hstk0 : s0.stk with
          | nil =>
            rw [hstk0] at hstkP hvmRel
            cases ts with
            | cons _ _ => cases hstkP
            | nil =>
              have hretNil :=
                CallBank.execRet_nil c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
              rw [hretNil, hread0] at hbstep
              subst hbstep
              exact hvmRel
          | cons sa ra =>
            rw [hstk0] at hstkP hvmRel
            cases ts with
            | nil => cases hstkP
            | cons sb rb =>
              cases hstkP with
              | cons hspc hsbp hsrb hsrc hrestP =>
                obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
                  CallBank.execRet_cons c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
                rw [hretCons, hcopySlice0 sb.hi sb.retBase
                  (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
                subst hbstep
                refine ⟨⟨sa.pc, sa.hi, memFast, ra, sa.retCount⟩, hvmRel, ?_⟩
                unfold PackStateRel
                have hdir' : ¬bank'.dirtyOk = true := by rw [hdk']; exact hdir
                simp only [hdir']
                exact ⟨hspc.symm, hsbp, rfl, hts'.symm ▸ hrestP, hrc'.trans hsrc.symm, hok',
                  Bool.eq_false_iff.mpr hdir'⟩
    · cases hbstep
  · cases hbstep

/-- **One-Stop Pure-Bytecode `Pack64VM` Loop Refinement Theorem (`natDivModBankStep_refines`):**
Matches the exact `packedStepRel_refines_done` + `packedStepRel_refines_next` contract of
`Pack64Lemmas.runPackedLoop_refines_runSafeSlow`:
* On `.done rs mem'`: `VM.runSafeSlow` from `s0` equals `(rs, mem')`.
* On `.next pc' hi' mem' bank'`: there exists `s'` with strictly smaller `VM.SafeHaltsIn` step
  count `m < n`, `PackStateRel P s' ⟨pc', hi', mem', bank'⟩`, `BankHalts P ⟨pc', hi', mem', bank'⟩`,
  and exact `VM.runSafeSlow` equality between `s0` and `s'`. -/
public theorem natDivModBankStep_refines {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {n : Nat} {s0 : VM.State} {c0 : BankCfg}
    {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 6 = true)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {out : BankOut}
    (hbstep : natDivModBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some out) :
    match out with
    | .done rs mem' =>
      ∀ (hsh : VM.SafeHalts P s0),
        VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = (rs, mem')
    | .next pc' hi' mem' bank' =>
      ∃ (m : Nat) (s' : VM.State),
        m < n ∧ VM.SafeHaltsIn P m s' ∧
        PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
        BankHalts P ⟨pc', hi', mem', bank'⟩ ∧
        ∀ (hsh : VM.SafeHalts P s0) (hsh' : VM.SafeHalts P s'),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh =
          VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount hsh' := by
  have hsound := natDivModBankStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk hpsr hliveArgs
    hc_hi hc_mem hc_bank hc_stk hbstep
  cases out with
  | done rs mem' =>
    intro hsh
    rw [← VM.runSafe_eq_slow (lo := ())]
    exact hsound.runSafe_done rfl hsh
  | next pc' hi' mem' bank' =>
    obtain ⟨s', hvmRel, hpsr'⟩ := hsound
    obtain ⟨m, hmn, hm⟩ := hvmRel.safeHaltsIn_pred hn rfl
    have hbh' : BankHalts P ⟨pc', hi', mem', bank'⟩ := by
      have hpsr0 := hpsr'
      unfold PackStateRel at hpsr0
      by_cases hdir : bank'.dirtyOk = true
      · simp only [hdir, ↓reduceIte] at hpsr0
        exact ⟨m, bankHaltsIn_of_safeHaltsIn_live hpsr0.1 hm hpsr0.2⟩
      · simp only [hdir] at hpsr0
        exact ⟨m, bankHaltsIn_of_safeHaltsIn_prefix P hm hpsr0⟩
    refine ⟨m, s', hmn, hm, hpsr', hbh', fun hsh hsh' => ?_⟩
    obtain ⟨hsh1, hrun⟩ := hvmRel.runSafe_next rfl hsh
    rw [← VM.runSafe_eq_slow (lo := ()), ← VM.runSafe_eq_slow (lo := ())]
    exact hrun.trans (runSafe_irrel hsh1 hsh')

end LeanQbe.T.FastInterp
