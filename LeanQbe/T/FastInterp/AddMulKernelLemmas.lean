/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.AddMulKernel
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.WordLemmas

/-!
# Soundness Proofs for `AddMulKernel` (`LeanQbe.T.FastInterp.AddMulKernelLemmas`)

Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `AddMulKernel` (`mul_1` and
`addmul_1`, `1x` and `4x` unrolled, with hoisted or in-loop `sZero` init and `jmp` or fallthrough
exits) against:
- Concrete bytecode VM (`checkAddMulAt_localSteps_sound` / `LocalSteps`,
  `checkAddMulAt_packedStepRel_sound` / `PackedStepRel`, `checkAddMulAt_vmStepSafe_sound` /
  `VMSafeSteps`, plus `checkAddMulSideTable_sound`).
- Abstract bytecode machine `AVM` (`checkAddMulAt_avm_sound` / `AVM.run`).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Pure Arithmetic & Carry-Splitting Algebra -/

private theorem nat_tot_assoc3 {K hi lo cA cB sum loA carry ov prod : Nat}
    (hp : hi * K + lo = prod)
    (ha : loA + cA * K = lo + carry)
    (hb : sum + cB * K = ov + loA) :
    (hi + cA + cB) * K + sum = prod + carry + ov := by
  calc (hi + cA + cB) * K + sum
      = hi * K + cA * K + (sum + cB * K) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, Nat.add_comm (cB * K) sum]
    _ = hi * K + cA * K + (ov + loA) := by rw [hb]
    _ = hi * K + (loA + cA * K) + ov := by
        exact (fun a b c d : Nat => by omega) (hi * K) (cA * K) ov loA
    _ = hi * K + (lo + carry) + ov := by rw [ha]
    _ = (hi * K + lo) + carry + ov := by rw [← Nat.add_assoc (hi * K) lo carry]
    _ = prod + carry + ov := by rw [hp]

private theorem nat_sum5_assoc {K r20 r21 r10 r11 lo ov hv ca cb carry : Nat}
    (h1 : r10 + r11 * K = lo + hv + ca)
    (h2 : r20 + r21 * K = ov + r10 + cb)
    (hc : carry = hv + ca + cb) :
    r20 + (r11 + r21) * K = lo + ov + carry := by
  calc r20 + (r11 + r21) * K
      = (r20 + r21 * K) + r11 * K := by
        rw [Nat.add_mul, Nat.add_comm (r11 * K), ← Nat.add_assoc]
    _ = (ov + r10 + cb) + r11 * K := by rw [h2]
    _ = ov + (r10 + r11 * K) + cb := by
        exact (fun a b c d : Nat => by omega) ov r10 cb (r11 * K)
    _ = ov + (lo + hv + ca) + cb := by rw [h1]
    _ = lo + ov + (hv + ca + cb) := by
        have : ∀ a b c d e : Nat, a + (b + c + d) + e = b + a + (c + d + e) := fun _ _ _ _ _ => by omega
        exact this ov lo hv ca cb
    _ = lo + ov + carry := by rw [← hc]

private theorem nat_sumM_assoc {K sum loA cA cB lo ov carry : Nat}
    (ha : loA + cA * K = lo + carry)
    (hb : sum + cB * K = ov + loA) :
    sum + (cA + cB) * K = lo + ov + carry := by
  calc sum + (cA + cB) * K
      = (sum + cB * K) + cA * K := by
        rw [Nat.add_mul, Nat.add_comm (cA * K), ← Nat.add_assoc]
    _ = ov + (loA + cA * K) := by rw [hb, Nat.add_assoc]
    _ = lo + ov + carry := by
        rw [ha, ← Nat.add_assoc, Nat.add_comm ov lo]

private theorem nat_split64_eq {a b c d : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (heq : a + b * 2 ^ 64 = c + d * 2 ^ 64) : a = c ∧ b = d := by
  have hb : b = d := by
    match Nat.lt_trichotomy b d with
    | .inl hlt =>
      have : (b + 1) * 2 ^ 64 ≤ d * 2 ^ 64 := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    | .inr (.inl h) => exact h
    | .inr (.inr hgt) =>
      have : (d + 1) * 2 ^ 64 ≤ b * 2 ^ 64 := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  subst hb
  exact ⟨by omega, rfl⟩

private theorem mulHi64_le_sub2 (a b : UInt64) : (mulHi64 a b).toNat ≤ 2 ^ 64 - 2 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hmul : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbound : (2 ^ 64 - 1) * (2 ^ 64 - 1) = (2 ^ 64 - 2) * 2 ^ 64 + 1 := by decide
  rw [mulHi64_toNat]
  omega

private theorem add_carry_nat (a b : UInt64) :
    (a + b).toNat + (if a + b < a then (1 : UInt64) else 0).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have h0Nat : (0 : UInt64).toNat = 0 := rfl
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hs : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  split
  · next h =>
    have hlt : (a + b).toNat < a.toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [h1Nat, Nat.one_mul, hs]; rw [hs] at hlt; omega
  · next h =>
    have hle : a.toNat ≤ (a + b).toNat :=
      Nat.le_of_not_lt fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    rw [h0Nat, Nat.zero_mul, Nat.add_zero, hs]; rw [hs] at hle; omega

private theorem evalAddc64_nat (va vb vc : UInt64) (hc : vc.toNat ≤ 1) :
    (evalAddc 64 0xffffffffffffffff va vb vc).1 = va + vb + vc ∧
    (evalAddc 64 0xffffffffffffffff va vb vc).2.toNat ≤ 1 ∧
    (evalAddc 64 0xffffffffffffffff va vb vc).1.toNat +
      (evalAddc 64 0xffffffffffffffff va vb vc).2.toNat * 2 ^ 64 =
      va.toNat + vb.toNat + vc.toNat := by
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have h0Nat : (0 : UInt64).toNat = 0 := rfl
  have hcin : (if (vc != 0) = true then (1 : UInt64) else 0) = vc := by
    by_cases hv : vc = 0
    · subst hv; rfl
    · have hnz : vc.toNat ≠ 0 := fun h => hv (UInt64.toNat.inj h)
      have hv1 : vc = 1 := UInt64.toNat.inj (by omega)
      subst hv1; decide
  have ha := va.toNat_lt
  have hb := vb.toNat_lt
  have hs1 : (va + vb).toNat = (va.toNat + vb.toNat) % 2 ^ 64 := UInt64.toNat_add va vb
  have hs2 : (va + vb + vc).toNat = (va.toNat + vb.toNat + vc.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hs1, Nat.mod_add_mod]
  refine ⟨?_, ?_, ?_⟩
  · unfold evalAddc; simp only [beq_self_eq_true, ↓reduceIte]; rw [hcin]
  · unfold evalAddc; simp only [beq_self_eq_true, ↓reduceIte]; rw [hcin]
    split <;> decide
  · unfold evalAddc; simp only [beq_self_eq_true, ↓reduceIte]; rw [hcin]
    split
    · next hov =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs1, hs2] at hov
      rw [h1Nat, Nat.one_mul, hs2]
      rcases hov with h1 | h2 <;> omega
    · next hnov =>
      have hn1 : ¬ va + vb < va :=
        fun h => hnov (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
      have hn2 : ¬ va + vb + vc < va + vb :=
        fun h => hnov (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      have h1 : va.toNat ≤ (va + vb).toNat :=
        Nat.le_of_not_lt fun h => hn1 (UInt64.lt_iff_toNat_lt.mpr h)
      have h2 : (va + vb).toNat ≤ (va + vb + vc).toNat :=
        Nat.le_of_not_lt fun h => hn2 (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hs1] at h1 h2; rw [hs2] at h2
      rw [h0Nat, Nat.zero_mul, Nat.add_zero, hs2]
      omega

private theorem evalAddc64_comm (va vb vc : UInt64) :
    evalAddc 64 0xffffffffffffffff va vb vc = evalAddc 64 0xffffffffffffffff vb va vc := by
  unfold evalAddc
  simp only [beq_self_eq_true, ↓reduceIte]
  have hab : va + vb = vb + va := UInt64.add_comm va vb
  rw [hab]
  congr 1
  have hs1b : (vb + va).toNat = (va.toNat + vb.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, Nat.add_comm]
  have hsum : (vb + va + (if (vc != 0) = true then (1 : UInt64) else 0)).toNat =
      (va.toNat + vb.toNat + (if (vc != 0) = true then (1 : UInt64) else 0).toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hs1b, Nat.mod_add_mod]
  have ha := va.toNat_lt
  have hb := vb.toNat_lt
  have hc := (if (vc != 0) = true then (1 : UInt64) else 0).toNat_lt
  have hbeq : (decide (vb + va < va) ||
        decide (vb + va + (if (vc != 0) = true then (1 : UInt64) else 0) < vb + va)) =
      (decide (vb + va < vb) ||
        decide (vb + va + (if (vc != 0) = true then (1 : UInt64) else 0) < vb + va)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs1b, hsum]
    omega
  rw [hbeq]

private theorem mul1Step_split {bv mul carry hv ca : UInt64}
    (hca : ca.toNat ≤ 1) (hcar : carry.toNat = hv.toNat + ca.toNat) :
    let lo := bv * mul
    let hi := mulHi64 bv mul
    let r := evalAddc 64 0xffffffffffffffff lo hv ca
    r.1 = (mul1Step bv mul carry).1 ∧
    r.2.toNat ≤ 1 ∧
    (mul1Step bv mul carry).2.toNat = hi.toNat + r.2.toNat := by
  intro lo hi r
  have hr := evalAddc64_nat lo hv ca hca
  have hrNat : r.1.toNat + r.2.toNat * 2 ^ 64 = lo.toNat + carry.toNat := by
    rw [hr.2.2, hcar, Nat.add_assoc]
  have hs0Nat := add_carry_nat lo carry
  have heq := nat_split64_eq r.1.toNat_lt (lo + carry).toNat_lt (hrNat.trans hs0Nat.symm)
  have hhiLe : (mulHi64 bv mul).toNat ≤ 2 ^ 64 - 2 := mulHi64_le_sub2 bv mul
  have hr2le : r.2.toNat ≤ 1 := hr.2.1
  have hltSum : (mulHi64 bv mul).toNat + r.2.toNat < 2 ^ 64 := by omega
  have hcStep : (mul1Step bv mul carry).2.toNat = hi.toNat + r.2.toNat := by
    unfold mul1Step
    dsimp only [addMulHi64_eq_mulHi64, hi]
    rw [UInt64.toNat_add, ← heq.2, Nat.mod_eq_of_lt hltSum]
  exact ⟨UInt64.toNat.inj heq.1, hr2le, hcStep⟩

private theorem addMul1Step_carry_sum_lt (bv ov mul carry : UInt64) :
    let lo := bv * mul
    let hi := mulHi64 bv mul
    let loA := lo + carry
    let cA : UInt64 := if loA < lo then 1 else 0
    let sum := ov + loA
    let cB : UInt64 := if sum < ov then 1 else 0
    hi.toNat + cA.toNat + cB.toNat < 2 ^ 64 := by
  intro lo hi loA cA sum cB
  have hhiN : hi.toNat = bv.toNat * mul.toNat / 2 ^ 64 := mulHi64_toNat bv mul
  have hloN : lo.toNat = bv.toNat * mul.toNat % 2 ^ 64 := UInt64.toNat_mul bv mul
  have hdiv : hi.toNat * 2 ^ 64 + lo.toNat = bv.toNat * mul.toNat := by
    rw [hhiN, hloN, Nat.mul_comm, Nat.div_add_mod]
  have hcA : loA.toNat + cA.toNat * 2 ^ 64 = lo.toNat + carry.toNat := add_carry_nat lo carry
  have hcB : sum.toNat + cB.toNat * 2 ^ 64 = ov.toNat + loA.toNat := add_carry_nat ov loA
  have htot : (hi.toNat + cA.toNat + cB.toNat) * 2 ^ 64 + sum.toNat =
      bv.toNat * mul.toNat + carry.toNat + ov.toNat :=
    nat_tot_assoc3 hdiv hcA hcB
  have ha := bv.toNat_lt; have hb := mul.toNat_lt; have hc := carry.toNat_lt; have ho := ov.toNat_lt
  have hprodLe : bv.toNat * mul.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
      2 ^ 64 * 2 ^ 64 - 1 := by decide
  have hlt128 : (hi.toNat + cA.toNat + cB.toNat) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt128

private theorem addMul1Step_split {bv ov mul carry hv ca cb : UInt64}
    (hca : ca.toNat ≤ 1) (hcb : cb.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat + cb.toNat) :
    let lo := bv * mul
    let hi := mulHi64 bv mul
    let r1 := evalAddc 64 0xffffffffffffffff lo hv ca
    let r2 := evalAddc 64 0xffffffffffffffff ov r1.1 cb
    r2.1 = (addMul1Step bv ov mul carry).1 ∧
    r1.2.toNat ≤ 1 ∧
    r2.2.toNat ≤ 1 ∧
    (addMul1Step bv ov mul carry).2.toNat = hi.toNat + r1.2.toNat + r2.2.toNat := by
  intro lo hi r1 r2
  have hr1 := evalAddc64_nat lo hv ca hca
  have hr2 := evalAddc64_nat ov r1.1 cb hcb
  have hsumR : r2.1.toNat + (r1.2.toNat + r2.2.toNat) * 2 ^ 64 =
      lo.toNat + ov.toNat + carry.toNat :=
    nat_sum5_assoc hr1.2.2 hr2.2.2 hcar
  let loA := lo + carry
  let cA : UInt64 := if loA < lo then 1 else 0
  let sum := ov + loA
  let cB : UInt64 := if sum < ov then 1 else 0
  have hcANat : loA.toNat + cA.toNat * 2 ^ 64 = lo.toNat + carry.toNat := add_carry_nat lo carry
  have hcBNat : sum.toNat + cB.toNat * 2 ^ 64 = ov.toNat + loA.toNat := add_carry_nat ov loA
  have hsumM : sum.toNat + (cA.toNat + cB.toNat) * 2 ^ 64 = lo.toNat + ov.toNat + carry.toNat :=
    nat_sumM_assoc hcANat hcBNat
  have heq := nat_split64_eq r2.1.toNat_lt sum.toNat_lt (hsumR.trans hsumM.symm)
  have hcarryLt : hi.toNat + cA.toNat + cB.toNat < 2 ^ 64 :=
    addMul1Step_carry_sum_lt bv ov mul carry
  have hr12le : r1.2.toNat ≤ 1 := hr1.2.1
  have hr22le : r2.2.toNat ≤ 1 := hr2.2.1
  have hcEqNat : cA.toNat + cB.toNat = r1.2.toNat + r2.2.toNat := heq.2.symm
  have hcStep : (addMul1Step bv ov mul carry).2.toNat = hi.toNat + r1.2.toNat + r2.2.toNat := by
    unfold addMul1Step
    dsimp only [addMulHi64_eq_mulHi64, hi]
    change ((mulHi64 bv mul + cA) + cB).toNat = (mulHi64 bv mul).toNat + r1.2.toNat + r2.2.toNat
    have hcarryLt' : (mulHi64 bv mul).toNat + cA.toNat + cB.toNat < 2 ^ 64 := hcarryLt
    have hcA_lt : (mulHi64 bv mul).toNat + cA.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcarryLt'
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt hcA_lt, Nat.mod_eq_of_lt hcarryLt',
      Nat.add_assoc, hcEqNat, ← Nat.add_assoc]
  exact ⟨UInt64.toNat.inj heq.1, hr12le, hr22le, hcStep⟩

private theorem fold1_exact {hv ca carry : UInt64} (hca : ca.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat) :
    (evalAddc 64 0xffffffffffffffff hv 0 ca).1 = carry := by
  have hr := evalAddc64_nat hv 0 ca hca
  rw [hr.1]
  apply UInt64.toNat.inj
  have hc := carry.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_add, show (0 : UInt64).toNat = 0 by rfl, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hcar.symm

private theorem fold2_exact {hv ca cb carry : UInt64} (hca : ca.toNat ≤ 1) (hcb : cb.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat + cb.toNat) :
    let r1 := evalAddc 64 0xffffffffffffffff hv 0 ca
    (evalAddc 64 0xffffffffffffffff r1.1 0 cb).1 = carry := by
  intro r1
  have hr1 := evalAddc64_nat hv 0 ca hca
  have hr2 := evalAddc64_nat r1.1 0 cb hcb
  have hcarry := carry.toNat_lt
  have hr1Nat : r1.1.toNat = hv.toNat + ca.toNat := by
    rw [hr1.1, UInt64.toNat_add, UInt64.toNat_add, show (0 : UInt64).toNat = 0 by rfl,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hr2.1]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_add, UInt64.toNat_add, show (0 : UInt64).toNat = 0 by rfl, Nat.add_zero,
    hr1Nat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hcar.symm

/-! ## 2. Concrete VM Single-Instruction & Iteration Specs -/

private theorem u64_add_0_left (x : UInt64) : 0 + x = x := UInt64.zero_add x

private def vmAddc64 (va vb vc : UInt64) : UInt64 × UInt64 :=
  let cin := (!decide (vc = 0)).toUInt64
  let s1 := va + vb
  let s2 := s1 + cin
  let cout := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
  (s2, cout)

private theorem vmAddc64_eq_evalAddc (va vb vc : UInt64) :
    vmAddc64 va vb vc = evalAddc 64 0xffffffffffffffff va vb vc := by
  unfold vmAddc64 evalAddc
  simp only [beq_self_eq_true, ↓reduceIte]
  have hc : (if (vc != 0) = true then (1 : UInt64) else 0) = (!decide (vc = 0)).toUInt64 := by
    by_cases hv : vc = 0 <;> simp [hv] <;> decide
  rw [hc]
  congr 1
  by_cases h1 : va + vb < va <;> by_cases h2 : va + vb + (!decide (vc = 0)).toUInt64 < va + vb <;>
    simp [h1, h2] <;> decide

private theorem ls_one_code {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} (ins : Instr) {pc : USize}
    {hi mem : ByteArray}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hcr : isCallOrRet ins = false)
    {pc' : USize} {hi' mem' : ByteArray} (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hstep : vmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    LocalSteps P pc hi mem pc' hi' mem' := by
  have hprops := extractSlice_code_props hbound hslice
  have hkLt : k < slice.size := Nat.lt_of_not_ge fun h => by
    simp [Array.getElem?_eq_none h] at hk
  have hpcLt : pc.toNat < P.code.size := by rw [hpc]; exact (hprops k hkLt).1
  obtain ⟨_, hcode⟩ := code_at_pc hprops hpc hk
  exact .one hpcLt hmem hhi hcode hcr hins hstep

private theorem ls_pc_add1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  have hprops := extractSlice_code_props hbound hslice
  have hpcLt : pc.toNat + 1 < P.code.size := by have := (hprops (k + 1) hk1).1; omega
  rw [pc_add1_toNat hwf hpcLt, hpc]; omega

private theorem ls_addI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d a : Slot} {imm : UInt64}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.addI d a imm 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s = if s = d then getSlotD hi a + imm else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha
  refine ⟨Frame.set hi d (getSlotD hi a + imm) hOkD hhi,
    ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.addI d a imm 0xffffffffffffffff) hpc hk hmem hhi rfl
      ⟨hOkD, hOkA⟩ ?_, Frame.set_size .., fun s => getSlotD_set hOkD hhi⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq hOkA hhi, u64_and_all1]

private theorem ls_shlI3 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d a : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.shlI d a 3 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s = if s = d then getSlotD hi a <<< 3 else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha
  refine ⟨Frame.set hi d (getSlotD hi a <<< 3) hOkD hhi,
    ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.shlI d a 3 0xffffffffffffffff) hpc hk hmem hhi rfl
      ⟨hOkD, hOkA⟩ ?_, Frame.set_size .., fun s => getSlotD_set hOkD hhi⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq hOkA hhi, u64_and_all1]; rfl

private theorem ls_addM {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d a b : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.addM d a b 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s =
        if s = d then getSlotD hi a + getSlotD hi b else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha
  have hOkB := slotOk_of_lt hns hb
  refine ⟨Frame.set hi d (getSlotD hi a + getSlotD hi b) hOkD hhi,
    ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.addM d a b 0xffffffffffffffff) hpc hk hmem hhi rfl
      ⟨hOkD, hOkA, hOkB⟩ ?_, Frame.set_size .., fun s => getSlotD_set hOkD hhi⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi, u64_and_all1]

private theorem ls_movI0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some (.movI d 0))
    (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hd : d.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s = if s = d then 0 else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  refine ⟨Frame.set hi d 0 hOkD hhi,
    ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.movI d 0) hpc hk hmem hhi rfl hOkD rfl,
    Frame.set_size .., fun s => getSlotD_set hOkD hhi⟩

private theorem ls_ld8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d a : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.ld8 d a 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat)
    (hfit : (getSlotD hi a).toUSize.toNat + 7 < mem.size) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s =
        if s = d then ld8 mem (getSlotD hi a).toUSize hfit hmem else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha
  have haEq : (Frame.get hi a hOkA hhi).toUSize = (getSlotD hi a).toUSize := by
    rw [getSlotD_eq hOkA hhi]
  have hfit' : (getSlotD hi a).toUSize.toNat + MemWidth.w8.bytes ≤ mem.size := by
    change (getSlotD hi a).toUSize.toNat + 8 ≤ mem.size; omega
  obtain ⟨hins, hst⟩ := ldPtr_vm (w := .w8) hOkD hOkA hmem hhi haEq hfit' (P := P) (pc := pc)
    (mask := 0xffffffffffffffff)
  have hldEq : loadWidthBA .w8 mem (getSlotD hi a).toUSize hfit' hmem &&& 0xffffffffffffffff =
      ld8 mem (getSlotD hi a).toUSize hfit hmem := by
    rw [u64_and_all1]; rfl
  rw [hldEq] at hst
  refine ⟨_, ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.ld8 d a 0xffffffffffffffff) hpc hk hmem hhi rfl hins hst,
    Frame.set_size .., fun s => ?_⟩
  rw [getSlotD_set]

private theorem ls_st8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {v a : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some (.st8 v a))
    (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hv : v.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat)
    (hfit : (getSlotD hi a).toUSize.toNat + 7 < mem.size) :
    let mem' := st8 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit hmem
    (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi mem' ∧ mem'.size = mem.size := by
  have hOkV := slotOk_of_lt hns hv
  have hOkA := slotOk_of_lt hns ha
  have haEq : (Frame.get hi a hOkA hhi).toUSize = (getSlotD hi a).toUSize := by
    rw [getSlotD_eq hOkA hhi]
  have hfit' : (getSlotD hi a).toUSize.toNat + MemWidth.w8.bytes ≤ mem.size := by
    change (getSlotD hi a).toUSize.toNat + 8 ≤ mem.size; omega
  obtain ⟨hins, hst⟩ := stPtr_vm (w := .w8) hOkV hOkA hmem hhi haEq hfit' (P := P) (pc := pc)
  have hstEq : storeWidthBA .w8 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit' hmem =
      st8 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit hmem := rfl
  rw [hstEq] at hst
  exact ⟨ls_pc_add1 hwf hbound hslice hpc hk1,
    ls_one_code hbound hslice (.st8 v a) hpc hk hmem hhi rfl hins hst,
    ByteArray.size_usetUInt64LE mem (getSlotD hi a).toUSize (getSlotD hi v) hfit⟩

private theorem ls_umulw64 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d0 d1 a b : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s =
        if s = d1 then mulHi64 (getSlotD hi a) (getSlotD hi b)
        else if s = d0 then getSlotD hi a * getSlotD hi b
        else getSlotD hi s := by
  have hOk0 := slotOk_of_lt hns hd0
  have hOk1 := slotOk_of_lt hns hd1
  have hOkA := slotOk_of_lt hns ha
  have hOkB := slotOk_of_lt hns hb
  let hi1 := Frame.set hi d0 (getSlotD hi a * getSlotD hi b) hOk0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hOk1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hOk1
  have hstep : LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi1 d1 (mulHi64 (getSlotD hi a) (getSlotD hi b)) hOk1' hhi1) mem := by
    refine ls_one_code hbound hslice (.umulw d0 d1 a b 64 0xffffffffffffffff) hpc hk hmem hhi rfl
      ⟨hOk0, hOk1, hOkA, hOkB⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux, hi1]
    simp [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi, VM.vmMulHi64_eq_mulHi64]
  refine ⟨_, ls_pc_add1 hwf hbound hslice hpc hk1, hstep, by rw [Frame.set_size, hsz1], fun s => ?_⟩
  rw [getSlotD_set, getSlotD_set]

private theorem frameSet2_congr {hi : ByteArray} {d0 d1 : Slot} {v0 v0' v1 v1' : UInt64}
    (hv0 : v0 = v0') (hv1 : v1 = v1')
    (h0 : Frame.SlotOk hi d0) (h0' : Frame.SlotOk hi d0)
    (hsz0 : hi.size < USize.size)
    (h1 : Frame.SlotOk (Frame.set hi d0 v0 h0 hsz0) d1)
    (h1' : Frame.SlotOk (Frame.set hi d0 v0' h0' hsz0) d1)
    (hsz1 : (Frame.set hi d0 v0 h0 hsz0).size < USize.size)
    (hsz1' : (Frame.set hi d0 v0' h0' hsz0).size < USize.size) :
    Frame.set (Frame.set hi d0 v0 h0 hsz0) d1 v1 h1 hsz1 =
      Frame.set (Frame.set hi d0 v0' h0' hsz0) d1 v1' h1' hsz1' := by
  subst hv0 hv1; rfl

private theorem ls_addc64 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {d0 d1 a b c : Slot}
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hk : slice[k]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff)) (hk1 : k + 1 < slice.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hc : c.toNat < fn.numSlots.toNat) :
    ∃ hi', (pc + 1).toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      let r := evalAddc 64 0xffffffffffffffff (getSlotD hi a) (getSlotD hi b) (getSlotD hi c)
      ∀ s : Slot, getSlotD hi' s =
        if s = d1 then r.2 else if s = d0 then r.1 else getSlotD hi s := by
  have hOk0 := slotOk_of_lt hns hd0
  have hOk1 := slotOk_of_lt hns hd1
  have hOkA := slotOk_of_lt hns ha
  have hOkB := slotOk_of_lt hns hb
  have hOkC := slotOk_of_lt hns hc
  let r := evalAddc 64 0xffffffffffffffff (getSlotD hi a) (getSlotD hi b) (getSlotD hi c)
  let hi1 := Frame.set hi d0 r.1 hOk0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hOk1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hOk1
  have hstep : LocalSteps P pc hi mem (pc + 1) (Frame.set hi1 d1 r.2 hOk1' hhi1) mem := by
    have hrEq : evalAddc 64 0xffffffffffffffff (Frame.get hi a hOkA hhi)
        (Frame.get hi b hOkB hhi) (Frame.get hi c hOkC hhi) = r := by
      dsimp only [r]; rw [getSlotD_eq hOkA hhi, getSlotD_eq hOkB hhi, getSlotD_eq hOkC hhi]
    have hstep0 : vmStep0 P pc hi mem hmem hhi (.addc d0 d1 a b c 64 0xffffffffffffffff)
        ⟨hOk0, hOk1, hOkA, hOkB, hOkC⟩ =
        .next (pc + 1) (Frame.set hi1 d1 r.2 hOk1' hhi1) mem ⟨[], [], 0, 0⟩ := by
      have hvm : vmStep0 P pc hi mem hmem hhi (.addc d0 d1 a b c 64 0xffffffffffffffff)
          ⟨hOk0, hOk1, hOkA, hOkB, hOkC⟩ =
          .next (pc + 1)
            (let ra := evalAddc 64 0xffffffffffffffff (Frame.get hi a hOkA hhi)
              (Frame.get hi b hOkB hhi) (Frame.get hi c hOkC hhi)
             let ha1 := Frame.set hi d0 ra.1 hOk0 hhi
             have hszA : ha1.size < USize.size := (Frame.set_size ..).symm ▸ hhi
             have hd1A : Frame.SlotOk ha1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hOk1
             Frame.set ha1 d1 ra.2 hd1A hszA) mem ⟨[], [], 0, 0⟩ := by
        rw [← vmAddc64_eq_evalAddc]
        unfold vmStep0 VM.stepSafeAux VM.stepCold vmAddc64
        simp
      rw [hvm]
      congr 1
      exact frameSet2_congr (congrArg Prod.fst hrEq) (congrArg Prod.snd hrEq)
        _ _ _ _ _ _ _
    exact ls_one_code hbound hslice (.addc d0 d1 a b c 64 0xffffffffffffffff) hpc hk hmem hhi rfl
      ⟨hOk0, hOk1, hOkA, hOkB, hOkC⟩ hstep0
  refine ⟨_, ls_pc_add1 hwf hbound hslice hpc hk1, hstep, by rw [Frame.set_size, hsz1], fun s => ?_⟩
  rw [getSlotD_set, getSlotD_set]

/-! ## 3. Pure Spec Iteration (`limbStepBA`, `iterAddMulBA`) & Equivalence with Core -/

/-- Pure 1-limb memory & carry transition used by both `mul1Core`/`addMul1Core` and proofs. -/
private def limbStepBA (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) : ByteArray × UInt64 :=
  let bOff := (bPtr + (j <<< 3)).toUSize
  let oOff := (oPtr + (j <<< 3)).toUSize
  let bv := ld8 mem bOff hb hsz
  if isAddMul then
    let ov := ld8 mem oOff ho hsz
    let p := addMul1Step bv ov mul carry
    (st8 mem oOff p.1 ho hsz, p.2)
  else
    let p := mul1Step bv mul carry
    (st8 mem oOff p.1 ho hsz, p.2)

private theorem addmul_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (hfit : off.toNat + 7 < mem.size) (hmem : mem.size < USize.size) :
    (st8 mem off v hfit hmem).size = mem.size :=
  ByteArray.size_usetUInt64LE mem off v hfit

private theorem limbStepBA_size (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) :
    (limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hb ho).1.size = mem.size := by
  by_cases h : isAddMul = true <;>
    simp only [limbStepBA, h, ↓reduceIte, Bool.false_eq_true, addmul_st8_size]

private theorem ptr_off_eq (ptr j : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (hfb : ptr.toNat + (j.toNat + 1) * 8 ≤ sz) :
    (j <<< 3).toNat = j.toNat * 8 ∧
    (ptr + (j <<< 3)).toUSize.toNat = ptr.toNat + j.toNat * 8 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlt64 : ptr.toNat + j.toNat * 8 < 2 ^ 64 := by omega
  have hltSz : ptr.toNat + j.toNat * 8 < USize.size := by omega
  have hj8 : j.toNat * 8 < 2 ^ 64 := by omega
  have hshl : (j <<< 3).toNat = j.toNat * 8 := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 by decide,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hj8]
  have hadd : (ptr + (j <<< 3)).toNat = ptr.toNat + j.toNat * 8 := by
    rw [UInt64.toNat_add, hshl, Nat.mod_eq_of_lt hlt64]
  have huszEq : (ptr + (j <<< 3)).toUSize.toNat = ptr.toNat + j.toNat * 8 := by
    rw [UInt64.toNat_toUSize, hadd, Nat.mod_eq_of_lt hltSz]
  exact ⟨hshl, huszEq⟩

private theorem ptr_add8_next (ptr j : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (hfb : ptr.toNat + (j.toNat + 2) * 8 ≤ sz) :
    (ptr + (j <<< 3)).toUSize + (8 : USize) = (ptr + ((j + 1) <<< 3)).toUSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hj1lt : j.toNat + 1 < 2 ^ 64 := by omega
  have hj1 : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt hj1lt]
  have ⟨_, hp0⟩ := ptr_off_eq ptr j sz hsz (by omega)
  have ⟨hsh1, _⟩ := ptr_off_eq ptr (j + 1) sz hsz (by rw [hj1]; exact hfb)
  apply USize.toNat.inj
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8_lt : 8 < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le (by decide) h32
  have h8U : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8; rw [Nat.mod_eq_of_lt (by simpa [USize.size] using h8_lt)]
  have hlt1_64 : ptr.toNat + (j.toNat + 1) * 8 < 2 ^ 64 := by omega
  have hlt1_sz : ptr.toNat + (j.toNat + 1) * 8 < USize.size := by omega
  have hadd1 : (ptr + ((j + 1) <<< 3)).toNat = ptr.toNat + (j.toNat + 1) * 8 := by
    rw [UInt64.toNat_add, hsh1, hj1, Nat.mod_eq_of_lt hlt1_64]
  rw [USize.toNat_add, hp0, h8U, UInt64.toNat_toUSize, hadd1]
  have h1_lt : ptr.toNat + j.toNat * 8 + 8 < USize.size := by omega
  have h2_lt : ptr.toNat + (j.toNat + 1) * 8 < USize.size := by omega
  change (ptr.toNat + j.toNat * 8 + 8) % USize.size = (ptr.toNat + (j.toNat + 1) * 8) % USize.size
  rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt]
  omega

private def iterAddMulBA (isAddMul : Bool) (bPtr oPtr mul : UInt64) :
    ∀ (n : Nat) (j : UInt64), UInt64 → ∀ (mem : ByteArray), mem.size < USize.size →
      (bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) →
      (oPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) →
      ByteArray × UInt64
  | 0, _, carry, mem, _, _, _ => (mem, carry)
  | n + 1, j, carry, mem, hsz, hfb, hfo =>
    have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
    have hbUsz := (ptr_off_eq bPtr j mem.size hsz (by omega)).2
    have hoUsz := (ptr_off_eq oPtr j mem.size hsz (by omega)).2
    have hbFit : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by rw [hbUsz]; omega
    have hoFit : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by rw [hoUsz]; omega
    let step := limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbFit hoFit
    have hmsz : step.1.size = mem.size := limbStepBA_size ..
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    iterAddMulBA isAddMul bPtr oPtr mul n (j + 1) step.2 step.1 (hmsz ▸ hsz)
      (by rw [hj1, hmsz]; omega) (by rw [hj1, hmsz]; omega)

private theorem iterAddMulBA_congr {isAddMul : Bool} {bPtr oPtr mul : UInt64}
    {n1 n2 : Nat} {j1 j2 carry1 carry2 : UInt64} {mem1 mem2 : ByteArray}
    (hn : n1 = n2) (hj : j1 = j2) (hc : carry1 = carry2) (hm : mem1 = mem2)
    {hz1 hz2 hfb1 hfb2 hfo1 hfo2} :
    iterAddMulBA isAddMul bPtr oPtr mul n1 j1 carry1 mem1 hz1 hfb1 hfo1 =
      iterAddMulBA isAddMul bPtr oPtr mul n2 j2 carry2 mem2 hz2 hfb2 hfo2 := by
  subst hn hj hc hm; rfl

private theorem iterAddMulBA_size (isAddMul : Bool) (bPtr oPtr mul : UInt64)
    (n : Nat) (j carry : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfb : bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) :
    (iterAddMulBA isAddMul bPtr oPtr mul n j carry mem hsz hfb hfo).1.size = mem.size := by
  induction n generalizing j carry mem with
  | zero => rfl
  | succ n ih =>
    unfold iterAddMulBA
    exact (ih _ _ _ _ _ _).trans (limbStepBA_size ..)

private theorem iterAddMulBA_add (isAddMul : Bool) (bPtr oPtr mul : UInt64)
    (a b : Nat) (j carry : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfb : bPtr.toNat + (j.toNat + (a + b)) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + (a + b)) * 8 ≤ mem.size) :
    have hfb1 : bPtr.toNat + (j.toNat + a) * 8 ≤ mem.size := by omega
    have hfo1 : oPtr.toNat + (j.toNat + a) * 8 ≤ mem.size := by omega
    let r1 := iterAddMulBA isAddMul bPtr oPtr mul a j carry mem hsz hfb1 hfo1
    have hmsz : r1.1.size = mem.size := iterAddMulBA_size ..
    have hja : (j + UInt64.ofNat a).toNat = j.toNat + a := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    iterAddMulBA isAddMul bPtr oPtr mul (a + b) j carry mem hsz hfb hfo =
      iterAddMulBA isAddMul bPtr oPtr mul b (j + UInt64.ofNat a) r1.2 r1.1 (hmsz ▸ hsz)
        (by rw [hja, hmsz]; omega) (by rw [hja, hmsz]; omega) := by
  induction a generalizing j carry mem with
  | zero =>
    have hj0 : j + UInt64.ofNat 0 = j := by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    exact iterAddMulBA_congr (Nat.zero_add b) hj0.symm rfl rfl
  | succ a ih =>
    intro hfb1 hfo1 r1 hmsz hja
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hcomm : (a + 1) + b = (a + b) + 1 := by omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    have hjAdd : j + 1 + UInt64.ofNat a = j + UInt64.ofNat (a + 1) := by
      apply UInt64.toNat.inj
      have ha1N : (UInt64.ofNat (a + 1)).toNat = a + 1 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : a + 1 < 2 ^ 64)]
      have h1N : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, ha1N, h1N,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j.toNat + 1 + a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j.toNat + (a + 1) < 2 ^ 64)]
      omega
    have hsplit : iterAddMulBA isAddMul bPtr oPtr mul (a + 1 + b) j carry mem hsz hfb hfo =
        iterAddMulBA isAddMul bPtr oPtr mul ((a + b) + 1) j carry mem hsz
          (by omega) (by omega) :=
      iterAddMulBA_congr hcomm rfl rfl rfl
    rw [hsplit]
    conv => lhs; unfold iterAddMulBA
    dsimp only
    have hbF : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq bPtr j mem.size hsz (by omega)).2]; omega
    have hoF : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq oPtr j mem.size hsz (by omega)).2]; omega
    have ihEq := ih (j + 1) (limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbF hoF).2
      (limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbF hoF).1
      (by rw [limbStepBA_size]; exact hsz)
      (by rw [hj1, limbStepBA_size]; omega) (by rw [hj1, limbStepBA_size]; omega)
    dsimp only at ihEq
    rw [ihEq]
    exact iterAddMulBA_congr rfl hjAdd rfl rfl

private theorem mul1Core_eq_iter (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size)
    (bPtr oPtr j mul carry : UInt64) (cnt : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfb : bPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    {bOff oOff : USize} (hbOff : bOff = (bPtr + (j <<< 3)).toUSize)
    (hoOff : oOff = (oPtr + (j <<< 3)).toUSize)
    (hbFit : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hoFit : oOff.toNat + cnt.toNat * 8 ≤ mem.size) :
    mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff oOff cnt mul carry mem
        hsz hbFit hoFit =
      let res := iterAddMulBA false bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo
      some (finishAddMulHi hi sCarry sZero hasZeroInit res.2 okCarry okZero hhi, res.1) := by
  have hn : ∃ n : Nat, cnt.toNat = n := ⟨cnt.toNat, rfl⟩
  obtain ⟨n, hcntN⟩ := hn
  induction n generalizing cnt bOff oOff j carry mem with
  | zero =>
    have hc0 : cnt = 0 := USize.toNat.inj hcntN
    subst hc0
    unfold mul1Core
    simp only [beq_self_eq_true, ↓reduceDIte]
    have heq : iterAddMulBA false bPtr oPtr mul (0 : USize).toNat j carry mem hsz hfb hfo =
        iterAddMulBA false bPtr oPtr mul 0 j carry mem hsz (by omega) (by omega) :=
      iterAddMulBA_congr (by rfl) rfl rfl rfl
    rw [heq]
    rfl
  | succ n ih =>
    have hpos : 1 ≤ cnt.toNat := by omega
    have hne0 : (cnt == 0) = false := beq_false_of_ne fun h => by simp [h] at hcntN
    unfold mul1Core
    simp only [hne0, Bool.false_eq_true, ↓reduceDIte]
    have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    have hsub : (cnt - 1).toNat = n := by rw [usize_sub1_toNat hpos, hcntN]; rfl
    have hstSz : (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz).size =
        mem.size := addmul_st8_size mem oOff _ _ hsz
    have hbStep : (bOff + 8).toNat + (cnt - 1).toNat * 8 ≤
        (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz).size := by
      rw [usize_add8_toNat hpos hsz hbFit, usize_sub1_toNat hpos, hstSz]; omega
    have hoStep : (oOff + 8).toNat + (cnt - 1).toNat * 8 ≤
        (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz).size := by
      rw [usize_add8_toNat hpos hsz hoFit, usize_sub1_toNat hpos, hstSz]; omega
    have hstepEq :
        limbStepBA false bPtr oPtr mul j carry mem hsz
          (by rw [← hbOff]; omega) (by rw [← hoOff]; omega) =
        (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz,
          (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).2) := by
      subst hbOff hoOff; rfl
    have hiterUnc : iterAddMulBA false bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo =
        iterAddMulBA false bPtr oPtr mul (n + 1) j carry mem hsz
          (by rw [← hcntN]; exact hfb) (by rw [← hcntN]; exact hfo) :=
      iterAddMulBA_congr hcntN rfl rfl rfl
    rw [hiterUnc]
    unfold iterAddMulBA
    dsimp only
    cases n with
    | zero =>
      have hsub0 : cnt - 1 = 0 := USize.toNat.inj hsub
      unfold mul1Core
      simp only [hsub0, beq_self_eq_true, ↓reduceDIte]
      have hzero : ∀ (j' c' : UInt64) (m' : ByteArray) h1 h2 h3,
          iterAddMulBA false bPtr oPtr mul 0 j' c' m' h1 h2 h3 = (m', c') := fun _ _ _ _ _ _ => rfl
      rw [hzero]
      have hpair :
          (limbStepBA false bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).1 =
            st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz ∧
          (limbStepBA false bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).2 =
            (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).2 :=
        ⟨congrArg Prod.fst hstepEq, congrArg Prod.snd hstepEq⟩
      rw [hpair.1, hpair.2]
    | succ m =>
      have hge2 : 2 ≤ cnt.toNat := by omega
      have hbOff1 := hbOff ▸ ptr_add8_next bPtr j mem.size hsz (by omega)
      have hoOff1 := hoOff ▸ ptr_add8_next oPtr j mem.size hsz (by omega)
      have hih := ih (j + 1)
        (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).2
        (cnt - 1)
        (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz)
        (by rw [hstSz]; exact hsz)
        (by rw [hj1, hstSz]; omega) (by rw [hj1, hstSz]; omega)
        hbOff1 hoOff1 hbStep hoStep hsub
      have hiterCong :
          iterAddMulBA false bPtr oPtr mul (cnt - 1).toNat (j + 1)
            (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).2
            (st8 mem oOff (mul1Step (ld8 mem bOff (by omega) hsz) mul carry).1 (by omega) hsz)
            (by rw [hstSz]; exact hsz)
            (by rw [hj1, hstSz]; omega)
            (by rw [hj1, hstSz]; omega) =
          iterAddMulBA false bPtr oPtr mul (m + 1) (j + 1)
            (limbStepBA false bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).2
            (limbStepBA false bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).1
            (by rw [limbStepBA_size]; exact hsz)
            (by rw [hj1, limbStepBA_size]; omega)
            (by rw [hj1, limbStepBA_size]; omega) :=
        iterAddMulBA_congr hsub rfl (congrArg Prod.snd hstepEq).symm (congrArg Prod.fst hstepEq).symm
      dsimp only at hih
      rw [hih, hiterCong]

private theorem addMul1Core_eq_iter (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size)
    (bPtr oPtr j mul carry : UInt64) (cnt : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfb : bPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    {bOff oOff : USize} (hbOff : bOff = (bPtr + (j <<< 3)).toUSize)
    (hoOff : oOff = (oPtr + (j <<< 3)).toUSize)
    (hbFit : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hoFit : oOff.toNat + cnt.toNat * 8 ≤ mem.size) :
    addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff oOff cnt mul carry mem
        hsz hbFit hoFit =
      let res := iterAddMulBA true bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo
      some (finishAddMulHi hi sCarry sZero hasZeroInit res.2 okCarry okZero hhi, res.1) := by
  have hn : ∃ n : Nat, cnt.toNat = n := ⟨cnt.toNat, rfl⟩
  obtain ⟨n, hcntN⟩ := hn
  induction n generalizing cnt bOff oOff j carry mem with
  | zero =>
    have hc0 : cnt = 0 := USize.toNat.inj hcntN
    subst hc0
    unfold addMul1Core
    simp only [beq_self_eq_true, ↓reduceDIte]
    have heq : iterAddMulBA true bPtr oPtr mul (0 : USize).toNat j carry mem hsz hfb hfo =
        iterAddMulBA true bPtr oPtr mul 0 j carry mem hsz (by omega) (by omega) :=
      iterAddMulBA_congr (by rfl) rfl rfl rfl
    rw [heq]
    rfl
  | succ n ih =>
    have hpos : 1 ≤ cnt.toNat := by omega
    have hne0 : (cnt == 0) = false := beq_false_of_ne fun h => by simp [h] at hcntN
    unfold addMul1Core
    simp only [hne0, Bool.false_eq_true, ↓reduceDIte]
    have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    have hsub : (cnt - 1).toNat = n := by rw [usize_sub1_toNat hpos, hcntN]; rfl
    have hstSz : (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz)
        (ld8 mem oOff (by omega) hsz) mul carry).1 (by omega) hsz).size = mem.size :=
      addmul_st8_size mem oOff _ _ hsz
    have hbStep : (bOff + 8).toNat + (cnt - 1).toNat * 8 ≤
        (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
          mul carry).1 (by omega) hsz).size := by
      rw [usize_add8_toNat hpos hsz hbFit, usize_sub1_toNat hpos, hstSz]; omega
    have hoStep : (oOff + 8).toNat + (cnt - 1).toNat * 8 ≤
        (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
          mul carry).1 (by omega) hsz).size := by
      rw [usize_add8_toNat hpos hsz hoFit, usize_sub1_toNat hpos, hstSz]; omega
    have hstepEq :
        limbStepBA true bPtr oPtr mul j carry mem hsz
          (by rw [← hbOff]; omega) (by rw [← hoOff]; omega) =
        (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
          mul carry).1 (by omega) hsz,
          (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
          mul carry).2) := by
      subst hbOff hoOff; rfl
    have hiterUnc : iterAddMulBA true bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo =
        iterAddMulBA true bPtr oPtr mul (n + 1) j carry mem hsz
          (by rw [← hcntN]; exact hfb) (by rw [← hcntN]; exact hfo) :=
      iterAddMulBA_congr hcntN rfl rfl rfl
    rw [hiterUnc]
    unfold iterAddMulBA
    dsimp only
    cases n with
    | zero =>
      have hsub0 : cnt - 1 = 0 := USize.toNat.inj hsub
      unfold addMul1Core
      simp only [hsub0, beq_self_eq_true, ↓reduceDIte]
      have hzero : ∀ (j' c' : UInt64) (m' : ByteArray) h1 h2 h3,
          iterAddMulBA true bPtr oPtr mul 0 j' c' m' h1 h2 h3 = (m', c') := fun _ _ _ _ _ _ => rfl
      rw [hzero]
      have hpair :
          (limbStepBA true bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).1 =
            st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz)
              (ld8 mem oOff (by omega) hsz) mul carry).1 (by omega) hsz ∧
          (limbStepBA true bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).2 =
            (addMul1Step (ld8 mem bOff (by omega) hsz)
              (ld8 mem oOff (by omega) hsz) mul carry).2 :=
        ⟨congrArg Prod.fst hstepEq, congrArg Prod.snd hstepEq⟩
      rw [hpair.1, hpair.2]
    | succ m =>
      have hge2 : 2 ≤ cnt.toNat := by omega
      have hbOff1 := hbOff ▸ ptr_add8_next bPtr j mem.size hsz (by omega)
      have hoOff1 := hoOff ▸ ptr_add8_next oPtr j mem.size hsz (by omega)
      have hih := ih (j + 1)
        (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz) mul carry).2
        (cnt - 1)
        (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
          mul carry).1 (by omega) hsz)
        (by rw [hstSz]; exact hsz)
        (by rw [hj1, hstSz]; omega) (by rw [hj1, hstSz]; omega)
        hbOff1 hoOff1 hbStep hoStep hsub
      have hiterCong :
          iterAddMulBA true bPtr oPtr mul (cnt - 1).toNat (j + 1)
            (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz) mul carry).2
            (st8 mem oOff (addMul1Step (ld8 mem bOff (by omega) hsz) (ld8 mem oOff (by omega) hsz)
              mul carry).1 (by omega) hsz)
            (by rw [hstSz]; exact hsz)
            (by rw [hj1, hstSz]; omega)
            (by rw [hj1, hstSz]; omega) =
          iterAddMulBA true bPtr oPtr mul (m + 1) (j + 1)
            (limbStepBA true bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).2
            (limbStepBA true bPtr oPtr mul j carry mem hsz
              (by rw [← hbOff]; omega) (by rw [← hoOff]; omega)).1
            (by rw [limbStepBA_size]; exact hsz)
            (by rw [hj1, limbStepBA_size]; omega)
            (by rw [hj1, limbStepBA_size]; omega) :=
        iterAddMulBA_congr hsub rfl (congrArg Prod.snd hstepEq).symm (congrArg Prod.fst hstepEq).symm
      dsimp only at hih
      rw [hih, hiterCong]

/-! ## 3b. Branch Specs, Recognizer Unpackers & Concrete Loop Body Execution -/

private theorem mulHi64_comm (a b : UInt64) : mulHi64 a b = mulHi64 b a :=
  UInt64.toNat.inj (by rw [mulHi64_toNat, mulHi64_toNat, Nat.mul_comm])

private theorem u64_add_comm_ite (b : Bool) (x y : UInt64) :
    (if b then y else x) + (if b then x else y) = x + y := by
  cases b <;> simp [UInt64.add_comm]

private theorem u64_mul_comm_ite (b : Bool) (x y : UInt64) :
    (if b then y else x) * (if b then x else y) = x * y := by
  cases b <;> simp [UInt64.mul_comm]

private theorem mulHi64_comm_ite (b : Bool) (x y : UInt64) :
    mulHi64 (if b then y else x) (if b then x else y) = mulHi64 x y := by
  cases b <;> simp [mulHi64_comm]

private theorem evalAddc64_comm_ite (b : Bool) (x y z : UInt64) :
    evalAddc 64 0xffffffffffffffff (if b then y else x) (if b then x else y) z =
      evalAddc 64 0xffffffffffffffff x y z := by
  cases b <;> simp [evalAddc64_comm]

private theorem ls_jult {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {a b : Slot} {tgt : UInt32}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some (.jult a b tgt))
    (hk1 : k + 1 < slice.size) (htgt : fn.entry.toNat ≤ tgt.toNat)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat) :
    ∃ pc', pc'.toNat = fn.entry.toNat +
        (if getSlotD hi a < getSlotD hi b then tgt.toNat - fn.entry.toNat else k + 1) ∧
      LocalSteps P pc hi mem pc' hi mem := by
  have hOkA := slotOk_of_lt hns ha
  have hOkB := slotOk_of_lt hns hb
  have hstep := ls_one_code hbound hslice (.jult a b tgt) hpc hk hmem hhi rfl ⟨hOkA, hOkB⟩ rfl
  rw [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi] at hstep
  refine ⟨if getSlotD hi a < getSlotD hi b then tgt.toUSize else pc + 1, ?_, hstep⟩
  by_cases hlt : getSlotD hi a < getSlotD hi b
  · simp [hlt, UInt32.toNat_toUSize]; omega
  · simp [hlt, ls_pc_add1 hwf hbound hslice hpc hk1]

private theorem ls_incjlt {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {i lim : Slot} {tgt : UInt32}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some (.incjlt i lim tgt))
    (hk1 : k + 1 < slice.size) (htgt : fn.entry.toNat ≤ tgt.toNat)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hiLt : i.toNat < fn.numSlots.toNat)
    (hlimLt : lim.toNat < fn.numSlots.toNat) (hne : i ≠ lim) :
    let vi := getSlotD hi i + 1
    ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if vi < getSlotD hi lim then tgt.toNat - fn.entry.toNat else k + 1) ∧
      LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, getSlotD hi' s = if s = i then vi else getSlotD hi s := by
  intro vi
  have hOkI := slotOk_of_lt hns hiLt
  have hOkL := slotOk_of_lt hns hlimLt
  let hi' := Frame.set hi i vi hOkI hhi
  have hsz' : hi'.size = hi.size := Frame.set_size ..
  have hhi' : hi'.size < USize.size := hsz' ▸ hhi
  have hOkL' : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact hOkL
  have hlimEq : Frame.get hi' lim hOkL' hhi' = getSlotD hi lim := by
    rw [← getSlotD_eq hOkL' hhi', getSlotD_set_ne hOkI hhi hne.symm]
  have hstep : LocalSteps P pc hi mem
      (if vi < getSlotD hi lim then tgt.toUSize else pc + 1) hi' mem := by
    refine ls_one_code hbound hslice (.incjlt i lim tgt) hpc hk hmem hhi rfl ⟨hOkI, hOkL⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]
    simp only [(getSlotD_eq hOkI hhi).symm, hi', vi, (getSlotD_eq hOkL' hhi').symm]
    simp only [getSlotD_set_ne hOkI hhi hne.symm]
  refine ⟨_, hi', ?_, hstep, hsz', fun s => getSlotD_set hOkI hhi⟩
  by_cases hlt : vi < getSlotD hi lim
  · simp [hlt, UInt32.toNat_toUSize]; omega
  · simp [hlt, ls_pc_add1 hwf hbound hslice hpc hk1]

private theorem ls_jmp {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {pc : USize}
    {hi mem : ByteArray} {tgt : UInt32}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some (.jmp tgt))
    (htgt : fn.entry.toNat ≤ tgt.toNat)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    ∃ pc', pc'.toNat = fn.entry.toNat + (tgt.toNat - fn.entry.toNat) ∧
      LocalSteps P pc hi mem pc' hi mem := by
  have hstep := ls_one_code hbound hslice (.jmp tgt) hpc hk hmem hhi rfl trivial rfl
  refine ⟨tgt.toUSize, ?_, hstep⟩
  rw [UInt32.toNat_toUSize]; omega

/-! ### Recognizer Unpackers -/

private theorem matchAddM2?_spec {ins : Instr} {base exp dst : Slot} {comm : Bool}
    (hm : matchAddM2? ins base exp = some (dst, comm)) :
    ins = .addM dst (if comm then exp else base) (if comm then base else exp)
      0xffffffffffffffff := by
  unfold matchAddM2? at hm
  split at hm
  · next d a b =>
    by_cases h1 : a == base && b == exp
    · simp [h1] at hm; obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1, h1.2]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · next h2 =>
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h2.1, h2.2]; rfl
      · cases hm
  · cases hm

private theorem matchAddc2?_spec {ins : Instr} {x0 y0 c0 d0 d1 : Slot} {comm : Bool}
    (hm : matchAddc2? ins x0 y0 c0 = some (d0, d1, comm)) :
    ins = .addc d0 d1 (if comm then y0 else x0) (if comm then x0 else y0) c0
      64 0xffffffffffffffff := by
  unfold matchAddc2? at hm
  split at hm
  · next a0 a1 a b c =>
    split at hm
    · cases hm
    · next hceq =>
      have hcrw : c = c0 := by simpa using hceq
      by_cases h1 : a == x0 && b == y0
      · simp [h1] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1, h1.2, hcrw]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · next h2 =>
          simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h2.1, h2.2, hcrw]; rfl
        · cases hm
  · cases hm

private theorem matchAddcFromOpt?_spec {slice : Array Instr} {off : Nat} {sZero : Slot}
    {cinW? : Option Slot} {lo cInBit loA cA sCarryOrHi : Slot} {comm : Bool}
    (hm : matchAddcFromOpt? slice off sZero cinW? lo cInBit = some (loA, cA, sCarryOrHi, comm)) :
    (∀ w, cinW? = some w → sCarryOrHi = w) ∧
    slice[off]? = some (.addc loA cA
      (if comm then sCarryOrHi else lo) (if comm then lo else sCarryOrHi)
      (if cinW?.isSome then cInBit else sZero) 64 0xffffffffffffffff) := by
  unfold matchAddcFromOpt? at hm
  cases hcw : cinW? with
  | none =>
    rw [hcw] at hm
    split at hm
    · next h1 h2 => cases h1
    · next d0 d1 a b c h1 hs =>
      split at hm; · cases hm
      next hcz =>
      have hceq : c = sZero := by simpa using hcz
      by_cases h1 : a == lo && b != lo
      · simp [h1] at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨(fun _ h => by cases h), by simp [hs, h1.1, hceq]⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · next h2 =>
          simp at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨(fun _ h => by cases h), by simp [hs, h2.1, hceq]⟩
        · cases hm
    · cases hm
  | some cinW =>
    rw [hcw] at hm
    split at hm
    · next cinW' d0 d1 a b c h1 hs =>
      obtain rfl := Option.some.inj h1
      split at hm; · cases hm
      next hcb =>
      have hceq : c = cInBit := by simpa using hcb
      by_cases h1 : a == lo && b == cinW
      · simp [h1] at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨(fun _ h => Option.some.inj h ▸ rfl), by simp [hs, h1.1, h1.2, hceq]⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · next h2 =>
          simp at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨(fun _ h => Option.some.inj h ▸ rfl), by simp [hs, h2.1, h2.2, hceq]⟩
        · cases hm
    · next h1 h2 => cases h1
    · cases hm

private structure LimbCodeSpec (slice : Array Instr) (sIdx sB sO sMul sZero sCarry : Slot)
    (isAddMul : Bool) (off nextOff : Nat) (l : AddMulLimbLay)
    (cinW? : Option Slot) (cinA cinB : Slot) : Prop where
  m_hdr :
    let off0 := if l.m == 0 then off else off + 1
    if l.m == 0 then l.jSlot = sIdx
    else slice[off]? = some (.addI l.jSlot sIdx (UInt64.ofNat l.m) 0xffffffffffffffff) ∧
      off0 = off + 1
  shl_eq :
    let off0 := if l.m == 0 then off else off + 1
    slice[off0]? = some (.shlI l.tmpIdx l.jSlot 3 0xffffffffffffffff)
  addB_eq :
    let off0 := if l.m == 0 then off else off + 1
    slice[off0 + 1]? = some (.addM l.bAddr
      (if l.addBComm then l.tmpIdx else sB) (if l.addBComm then sB else l.tmpIdx) 0xffffffffffffffff)
  ldB_eq :
    let off0 := if l.m == 0 then off else off + 1
    slice[off0 + 2]? = some (.ld8 l.bVal l.bAddr 0xffffffffffffffff)
  umul_eq :
    let off0 := if l.m == 0 then off else off + 1
    slice[off0 + 3]? = some (.umulw l.lo l.hi
      (if l.mulComm then sMul else l.bVal) (if l.mulComm then l.bVal else sMul)
      64 0xffffffffffffffff)
  zero_eq :
    let off0 := if l.m == 0 then off else off + 1
    if l.zeroInitHere then l.m = 0 ∧ slice[off0 + 4]? = some (.movI sZero 0) else True
  addcA_eq :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    let cinWord := match cinW? with | none => sCarry | some w => w
    slice[off1]? = some (.addc l.loA l.cA
      (if l.addcAComm then cinWord else l.lo) (if l.addcAComm then l.lo else cinWord)
      cinA 64 0xffffffffffffffff)
  addO_eq :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    slice[off1 + 1]? = some (.addM l.dstAddr
      (if l.addOComm then l.tmpIdx else sO) (if l.addOComm then sO else l.tmpIdx) 0xffffffffffffffff)
  store_eq :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    if !isAddMul then
      slice[off1 + 2]? = some (.st8 l.loA l.dstAddr) ∧ nextOff = off1 + 3 ∧ l.cB = l.cA
    else
      slice[off1 + 2]? = some (.ld8 l.ov l.dstAddr 0xffffffffffffffff) ∧
      slice[off1 + 3]? = some (.addc l.sum l.cB
        (if l.addcBComm then l.loA else l.ov) (if l.addcBComm then l.ov else l.loA)
        cinB 64 0xffffffffffffffff) ∧
      slice[off1 + 4]? = some (.st8 l.sum l.dstAddr) ∧ nextOff = off1 + 5
  end_le : nextOff ≤ slice.size

private theorem matchLimbHdr?_spec {slice : Array Instr} {off m : Nat}
    {arch? : Option AddMulMatchArch} {jSlot : Slot} {off0 : Nat}
    (hmZero : (m == 0) = arch?.isNone)
    (hm : matchLimbHdr? slice off m arch? = some (jSlot, off0)) :
    off0 = (if m == 0 then off else off + 1) ∧
    (if m == 0 then
        arch? = none ∧ ∃ x, slice[off]? = some (.shlI x jSlot 3 0xffffffffffffffff)
     else
        ∃ a, arch? = some a ∧
          slice[off]? = some (.addI jSlot a.sIdx (UInt64.ofNat m) 0xffffffffffffffff)) := by
  unfold matchLimbHdr? at hm
  by_cases hm0 : m == 0
  · have hnone : arch? = none := by cases h : arch? <;> simp [h, hm0] at hmZero ⊢
    simp only [hm0, ↓reduceIte] at hm ⊢
    split at hm
    · next x sIdx heq => simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, hnone, x, heq⟩
    · cases hm
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    cases harch : arch? with
    | none => simp [harch] at hm
    | some a =>
      rw [harch] at hm; dsimp only at hm
      split at hm
      · next d sa imm heq =>
        split at hm
        · next hc =>
          simp at hm; obtain ⟨rfl, rfl⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨rfl, a, rfl, by simpa [hc.1, hc.2] using heq⟩
        · cases hm
      · cases hm

private theorem matchAddMOpt?_spec {ins : Instr} {tmpIdx dst src : Slot}
    {arch? : Option AddMulMatchArch} {getSlot : AddMulMatchArch → Slot} {comm : Bool}
    (hm : matchAddMOpt? ins tmpIdx arch? getSlot = some (dst, src, comm)) :
    (∀ a, arch? = some a → src = getSlot a) ∧
    ins = .addM dst (if comm then tmpIdx else src) (if comm then src else tmpIdx)
      0xffffffffffffffff := by
  unfold matchAddMOpt? at hm
  cases harch : arch? with
  | none =>
    rw [harch] at hm; dsimp only at hm
    split at hm
    · next d a b =>
      by_cases h1 : a == tmpIdx && b != tmpIdx
      · simp [h1] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨(fun _ h => by cases h), by simp [h1.1]⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · next h2 =>
          simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨(fun _ h => by cases h), by simp [h2.1]⟩
        · cases hm
    · cases hm
  | some a =>
    rw [harch] at hm; dsimp only at hm
    cases hm2 : matchAddM2? ins (getSlot a) tmpIdx with
    | none => simp [hm2] at hm
    | some p =>
      rw [hm2] at hm; simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨(fun _ h => Option.some.inj h ▸ rfl), matchAddM2?_spec hm2⟩

private theorem matchMulOp?_spec {mx my bVal sMul : Slot} {arch? : Option AddMulMatchArch}
    {mulComm : Bool}
    (hm : matchMulOp? mx my bVal arch? = some (sMul, mulComm)) :
    (∀ a, arch? = some a → sMul = a.sMul) ∧
    (if mulComm then sMul else bVal) = mx ∧ (if mulComm then bVal else sMul) = my := by
  unfold matchMulOp? at hm
  cases harch : arch? with
  | none =>
    rw [harch] at hm; dsimp only at hm
    by_cases h1 : mx == bVal && my != bVal
    · simp [h1] at hm; obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨(fun _ h => by cases h), h1.1.symm, rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · next h2 =>
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨(fun _ h => by cases h), rfl, h2.1.symm⟩
      · cases hm
  | some a =>
    rw [harch] at hm; dsimp only at hm
    by_cases h1 : mx == bVal && my == a.sMul
    · simp [h1] at hm; obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨(fun _ h => Option.some.inj h ▸ rfl), h1.1.symm, h1.2.symm⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · next h2 =>
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨(fun _ h => Option.some.inj h ▸ rfl), h2.2.symm, h2.1.symm⟩
      · cases hm

private theorem matchZAndSZero?_spec {slice : Array Instr} {off0 m : Nat}
    {arch? : Option AddMulMatchArch} {zInitHere : Bool} {off1 : Nat} {sZero : Slot}
    (hmZero : (m == 0) = arch?.isNone)
    (hm : matchZAndSZero? slice off0 m arch? = some (zInitHere, off1, sZero)) :
    off1 = (if zInitHere then off0 + 5 else off0 + 4) ∧
    (zInitHere = true → m = 0 ∧ slice[off0 + 4]? = some (.movI sZero 0)) ∧
    (m ≠ 0 → zInitHere = false) ∧
    (∀ a, arch? = some a → sZero = a.sZero) := by
  unfold matchZAndSZero? at hm
  by_cases hm0 : m == 0
  · have hmEq : m = 0 := by simpa using hm0
    have haNone : arch? = none := by cases hc : arch? <;> simp [hc, hm0] at hmZero ⊢
    rw [haNone] at hm
    simp only [hm0, ↓reduceIte] at hm
    split at hm
    · next _ _ _ _ c h1 =>
      split at hm
      · next sZ h4 =>
        split at hm; rotate_left; cases hm
        next hc =>
        simp only [Option.all_some, beq_iff_eq] at hc
        have hmc := Option.some.inj hm
        have hz : zInitHere = true := (Prod.mk.inj hmc).1.symm
        have ho : off1 = off0 + 5 := (Prod.mk.inj (Prod.mk.inj hmc).2).1.symm
        have hs : sZero = c := (Prod.mk.inj (Prod.mk.inj hmc).2).2.symm
        subst hz; subst ho; subst hs
        exact ⟨rfl, (fun _ => ⟨hmEq, hc ▸ h4⟩), (fun h => absurd hmEq h),
          (fun _ h => by rw [haNone] at h; cases h)⟩
      · simp only [Option.all_none, ↓reduceIte] at hm
        have hmc := Option.some.inj hm
        have hz : zInitHere = false := (Prod.mk.inj hmc).1.symm
        have ho : off1 = off0 + 4 := (Prod.mk.inj (Prod.mk.inj hmc).2).1.symm
        subst hz; subst ho
        exact ⟨rfl, (fun h => by cases h), (fun h => absurd hmEq h),
          (fun _ h => by rw [haNone] at h; cases h)⟩
    · cases hm
  · have haSome : ∃ a, arch? = some a := by
      cases hc : arch? <;> simp [hc, hm0] at hmZero ⊢
    obtain ⟨a, haEq⟩ := haSome
    rw [haEq] at hm
    simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hm
    simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, (fun h => by cases h), (fun _ => rfl),
      (fun _ h => Option.some.inj (haEq.symm.trans h) ▸ rfl)⟩

private theorem matchLimbOAndStore?_spec {slice : Array Instr} {off1 m : Nat}
    {jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi : Slot}
    {addBComm mulComm addcAComm zInitHere : Bool}
    {arch? : Option AddMulMatchArch}
    {lay : AddMulLimbLay} {nextOff : Nat} {archOut : AddMulMatchArch}
    (hm : matchLimbOAndStore? slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA
      sB sMul sZero sCarryOrHi addBComm mulComm addcAComm zInitHere arch? =
      some (lay, nextOff, archOut)) :
    lay.m = m ∧ lay.jSlot = jSlot ∧ lay.tmpIdx = tmpIdx ∧ lay.bAddr = bAddr ∧
    lay.bVal = bVal ∧ lay.lo = lo ∧ lay.hi = hi ∧ lay.loA = loA ∧ lay.cA = cA ∧
    lay.addBComm = addBComm ∧ lay.mulComm = mulComm ∧ lay.addcAComm = addcAComm ∧
    lay.zeroInitHere = zInitHere ∧
    archOut.sIdx = arch?.elim jSlot (·.sIdx) ∧
    archOut.sB = arch?.elim sB (·.sB) ∧
    archOut.sMul = arch?.elim sMul (·.sMul) ∧
    archOut.sZero = arch?.elim sZero (·.sZero) ∧
    archOut.hasZeroInit = arch?.elim zInitHere (·.hasZeroInit) ∧
    archOut.sCarry = arch?.elim sCarryOrHi (·.sCarry) ∧
    archOut.hiPrev = hi ∧ archOut.cAPrev = cA ∧
    (arch?.all (fun a => a.isAddMul == archOut.isAddMul) = true) ∧
    (arch?.all (fun a => a.sO == archOut.sO) = true) ∧
    slice[off1 + 1]? = some (.addM lay.dstAddr
      (if lay.addOComm then tmpIdx else archOut.sO)
      (if lay.addOComm then archOut.sO else tmpIdx) 0xffffffffffffffff) ∧
    (if !archOut.isAddMul then
        slice[off1 + 2]? = some (.st8 loA lay.dstAddr) ∧ nextOff = off1 + 3 ∧
        lay.cB = cA ∧ archOut.cBPrev = cA
      else
        let cinB := arch?.elim sZero (·.cBPrev)
        slice[off1 + 2]? = some (.ld8 lay.ov lay.dstAddr 0xffffffffffffffff) ∧
        slice[off1 + 3]? = some (.addc lay.sum lay.cB
          (if lay.addcBComm then loA else lay.ov)
          (if lay.addcBComm then lay.ov else loA) cinB 64 0xffffffffffffffff) ∧
        slice[off1 + 4]? = some (.st8 lay.sum lay.dstAddr) ∧ nextOff = off1 + 5 ∧
        archOut.cBPrev = lay.cB) := by
  unfold matchLimbOAndStore? at hm
  dsimp only at hm
  cases h1 : slice[off1 + 1]? with
  | none => simp [h1] at hm
  | some insO =>
    rw [h1] at hm; dsimp only at hm
    cases ho : matchAddMOpt? insO tmpIdx arch? (·.sO) with
    | none => simp [ho] at hm
    | some po =>
      obtain ⟨dstAddr, sO, addOComm⟩ := po
      rw [ho] at hm; dsimp only at hm
      obtain ⟨hsOEq, hinsOEq⟩ := matchAddMOpt?_spec ho
      cases h2 : slice[off1 + 2]? with
      | none => simp [h2] at hm
      | some ins2 =>
        rw [h2] at hm
        cases ins2 with
        | st8 sum' dstAddr' =>
          dsimp only at hm
          split at hm; rotate_left; cases hm
          next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hAll, hsum⟩, hdst⟩ := hcond
          cases ha : arch? <;> rw [ha] at hm hAll hsOEq
          · simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
            · rw [hinsOEq]
            · simp [hsum, hdst]
          · rename_i a
            simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
            have hasO : sO = a.sO := hsOEq a rfl
            have haddF : a.isAddMul = false := by simpa using hAll
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · simp [haddF]
            · simp
            · rw [hinsOEq, hasO]
            · simp [haddF, hsum, hdst]
        | ld8 ov dstAddr' mask2 =>
          by_cases hmask : mask2 = 0xffffffffffffffff
          · subst hmask
            split at hm
            · next _ _ h => cases h
            · next _ _ he =>
              cases he
              split at hm; rotate_left; cases hm
              next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨hAll, hdst⟩ := hcond
              cases h3 : slice[off1 + 3]? with
              | none => simp [h3] at hm
              | some insAddcB =>
                cases h4 : slice[off1 + 4]? with
                | none => simp [h3, h4] at hm
                | some ins4 =>
                  cases ins4 with
                  | st8 sum' dstAddr'' =>
                    rw [h3, h4] at hm; dsimp only at hm
                    cases ha : arch? with
                    | none =>
                      rw [ha] at hm hAll hsOEq; dsimp only at hm
                      cases hc2 : matchAddc2? insAddcB ov loA sZero with
                      | none => simp [hc2] at hm
                      | some p2 =>
                        obtain ⟨sum, cB, addcBComm⟩ := p2
                        rw [hc2] at hm; dsimp only at hm
                        split at hm; rotate_left; cases hm
                        next heq2 =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq2
                        simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
                        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                        · rw [hinsOEq]
                        · refine ⟨by rw [hdst], by simp [matchAddc2?_spec hc2],
                            by rw [heq2.1, heq2.2], rfl, rfl⟩
                    | some a =>
                      rw [ha] at hm hAll hsOEq; dsimp only at hm
                      cases hc2 : matchAddc2? insAddcB ov loA a.cBPrev with
                      | none => simp [hc2] at hm
                      | some p2 =>
                        obtain ⟨sum, cB, addcBComm⟩ := p2
                        rw [hc2] at hm; dsimp only at hm
                        split at hm; rotate_left; cases hm
                        next heq2 =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq2
                        simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
                        have hasO : sO = a.sO := hsOEq a rfl
                        have haddT : a.isAddMul = true := by simpa using hAll
                        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
                        · simp [haddT]
                        · simp
                        · rw [hinsOEq, hasO]
                        · simp only [haddT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨by rw [hdst], by simp [matchAddc2?_spec hc2],
                            by rw [heq2.1, heq2.2], trivial, trivial⟩
                  | _ => simp [h3, h4] at hm
            · cases hm
          · split at hm
            · next _ _ h => cases h
            · next _ _ he => cases he; exact absurd rfl hmask
            · cases hm
        | _ => simp at hm

private theorem matchLimb?_spec {slice : Array Instr} {off m : Nat}
    {arch? : Option AddMulMatchArch} {lay : AddMulLimbLay} {nextOff : Nat}
    {archOut : AddMulMatchArch}
    (hmZero : (m == 0) = arch?.isNone)
    (hm : matchLimb? slice off m arch? = some (lay, nextOff, archOut)) :
    lay.m = m ∧
    (arch?.all (fun a => a.sIdx == archOut.sIdx && a.sB == archOut.sB && a.sO == archOut.sO &&
      a.sMul == archOut.sMul && a.sZero == archOut.sZero &&
      a.isAddMul == archOut.isAddMul && a.hasZeroInit == archOut.hasZeroInit &&
      a.sCarry == archOut.sCarry) = true) ∧
    (m = 0 → archOut.hasZeroInit = lay.zeroInitHere) ∧
    (m ≠ 0 → lay.zeroInitHere = false) ∧
    archOut.hiPrev = lay.hi ∧ archOut.cAPrev = lay.cA ∧
    archOut.cBPrev = (if archOut.isAddMul then lay.cB else lay.cA) ∧
    LimbCodeSpec slice archOut.sIdx archOut.sB archOut.sO archOut.sMul archOut.sZero
      archOut.sCarry archOut.isAddMul off nextOff lay (arch?.map (·.hiPrev))
      (arch?.elim archOut.sZero (·.cAPrev))
      (arch?.elim archOut.sZero (·.cBPrev)) := by
  unfold matchLimb? at hm
  cases hhdr : matchLimbHdr? slice off m arch? with
  | none => simp [hhdr] at hm
  | some ph =>
    obtain ⟨jSlot, off0⟩ := ph
    rw [hhdr] at hm; dsimp only at hm
    obtain ⟨hoff0Eq, hhdrProp⟩ := matchLimbHdr?_spec hmZero hhdr
    split at hm; rotate_left; cases hm
    next tmpIdx jSlot' insAddB bVal bAddr' lo hi mx my hS hB hL hU =>
    split at hm; · cases hm
    next hjNe =>
    have hjEq : jSlot' = jSlot := by simpa using hjNe
    rw [hjEq] at hS
    cases hbm : matchAddMOpt? insAddB tmpIdx arch? (·.sB) with
    | none => simp [hbm] at hm
    | some pb =>
      obtain ⟨bAddr, sB, addBComm⟩ := pb
      rw [hbm] at hm; dsimp only at hm
      obtain ⟨hsBEq, hinsBEq⟩ := matchAddMOpt?_spec hbm
      split at hm; · cases hm
      next hbNe =>
      have hbEq : bAddr' = bAddr := by simpa using hbNe
      rw [hbEq] at hL
      cases hmm : matchMulOp? mx my bVal arch? with
      | none => simp [hmm] at hm
      | some pm =>
        obtain ⟨sMul, mulComm⟩ := pm
        rw [hmm] at hm; dsimp only at hm
        obtain ⟨hsMulEq, hmx, hmy⟩ := matchMulOp?_spec hmm
        cases hzm : matchZAndSZero? slice off0 m arch? with
        | none => simp [hzm] at hm
        | some pz =>
          obtain ⟨zInitHere, off1, sZero⟩ := pz
          rw [hzm] at hm; dsimp only at hm
          have hm_norm : (match matchAddcFromOpt? slice off1 sZero (arch?.map (·.hiPrev)) lo
              (arch?.elim sZero (·.cAPrev)) with
              | none => none
              | some (loA, cA, sCarryOrHi, addcAComm) =>
                matchLimbOAndStore? slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA
                  sB sMul sZero sCarryOrHi addBComm mulComm addcAComm zInitHere arch?) =
              some (lay, nextOff, archOut) := by
            cases arch? <;> exact hm
          obtain ⟨hoff1Eq, hzT, hmNz, hsZeroEq⟩ := matchZAndSZero?_spec hmZero hzm
          cases ham : matchAddcFromOpt? slice off1 sZero (arch?.map (·.hiPrev)) lo
              (arch?.elim sZero (·.cAPrev)) with
          | none => simp [ham] at hm_norm
          | some pa =>
            obtain ⟨loA, cA, sCarryOrHi, addcAComm⟩ := pa
            have hm' : matchLimbOAndStore? slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA
                sB sMul sZero sCarryOrHi addBComm mulComm addcAComm zInitHere arch? =
                some (lay, nextOff, archOut) := by
              simpa [ham] using hm_norm
            obtain ⟨hcinWEq, haddcEq⟩ := matchAddcFromOpt?_spec ham
            have host := matchLimbOAndStore?_spec hm'
            obtain ⟨hlm, hlj, hlt, hlb, hbv, hll, hlh, hloa, hlca, hlbc, hlmc, hlac, hlz,
              hoIdx, hoB, hoMul, hoZ, hoHz, hoC, hoHi, hoCA, hoAddAll, hoOAll, hAddOEq, hStore⟩ := host
            have harchAll : arch?.all (fun a => a.sIdx == archOut.sIdx && a.sB == archOut.sB &&
                a.sO == archOut.sO && a.sMul == archOut.sMul && a.sZero == archOut.sZero &&
                a.isAddMul == archOut.isAddMul && a.hasZeroInit == archOut.hasZeroInit &&
                a.sCarry == archOut.sCarry) = true := by
              cases ha : arch? with
              | none => rfl
              | some a =>
                rw [ha] at hoAddAll hoOAll
                simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hoAddAll hoOAll ⊢
                refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hoOAll⟩, ?_⟩, ?_⟩, hoAddAll⟩, ?_⟩, ?_⟩
                · simp [hoIdx, ha]
                · simp [hoB, ha]
                · simp [hoMul, ha]
                · simp [hoZ, ha]
                · simp [hoHz, ha]
                · simp [hoC, ha]
            have hcinWEq' : (arch?.map (·.hiPrev)).elim archOut.sCarry id = sCarryOrHi := by
              cases ha : arch? with
              | none => simp [ha] at hoC ⊢; exact hoC
              | some a =>
                simp only [Option.map_some, Option.elim_some, id_eq]
                exact (hcinWEq _ (by simp [ha])).symm
            have hsZOut : sZero = archOut.sZero := by
              cases ha : arch? with
              | none => rw [ha] at hoZ; exact hoZ.symm
              | some a => rw [ha] at hoZ; simp [hoZ, hsZeroEq _ ha]
            have hhend : nextOff ≤ slice.size := by
              by_cases hadd : archOut.isAddMul = true
              · simp [hadd] at hStore
                rw [hStore.2.2.2.1]
                exact Nat.lt_of_not_ge fun hle => by
                  have := hStore.2.2.1; simp [Array.getElem?_eq_none hle] at this
              · simp [hadd] at hStore
                rw [hStore.2.1]
                exact Nat.lt_of_not_ge fun hle => by
                  have := hStore.1; simp [Array.getElem?_eq_none hle] at this
            refine ⟨hlm, harchAll, ?_, ?_, hoHi.trans hlh.symm, hoCA.trans hlca.symm, ?_, ?_⟩
            · intro hm0
              have haN : arch? = none := by cases h : arch? <;> simp [h, hm0] at hmZero ⊢
              rw [hoHz, haN, hlz]; rfl
            · intro hmNe; rw [hlz]; exact hmNz hmNe
            · by_cases hadd : archOut.isAddMul = true <;> simp [hadd] at hStore ⊢
              · exact hStore.2.2.2.2
              · exact hStore.2.2.2.trans hlca.symm
            · refine
                { m_hdr := ?_
                  shl_eq := by dsimp only; rw [hlm, ← hoff0Eq, hlt, hlj, hS]
                  addB_eq := by
                    dsimp only; rw [hlm, ← hoff0Eq, hlb, hlt, hlbc]
                    have hsB' : archOut.sB = sB := by
                      cases ha : arch? <;> rw [ha] at hoB
                      · simpa using hoB
                      · simpa [hsBEq _ ha] using hoB
                    rw [hsB', hB, hinsBEq]
                  ldB_eq := by dsimp only; rw [hlm, ← hoff0Eq, hbv, hlb, hL]
                  umul_eq := by
                    dsimp only; rw [hlm, ← hoff0Eq, hll, hlh, hlmc]
                    have hsM' : archOut.sMul = sMul := by
                      cases ha : arch? <;> rw [ha] at hoMul
                      · simpa using hoMul
                      · simpa [hsMulEq _ ha] using hoMul
                    rw [hsM', hbv, hmx, hmy, hU]
                  zero_eq := by
                    dsimp only; rw [hlm, ← hoff0Eq, hlz]
                    by_cases hzh : zInitHere = true
                    · simp only [hzh, ↓reduceIte]; exact ⟨(hzT hzh).1, hsZOut ▸ (hzT hzh).2⟩
                    · simp [hzh]
                  addcA_eq := by
                    have hcinZero : (if (arch?.map (·.hiPrev)).isSome = true
                        then arch?.elim sZero (·.cAPrev)
                        else archOut.sZero) = arch?.elim archOut.sZero (·.cAPrev) := by
                      cases arch? <;> rfl
                    have heqC : (match Option.map (fun x => x.hiPrev) arch? with
                        | none => archOut.sCarry | some w => w) = sCarryOrHi := by
                      cases ha : arch? with
                      | none => simp [ha] at hoC ⊢; exact hoC
                      | some a => exact (hcinWEq _ (by simp [ha])).symm
                    dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq, hloa, hlca, hlac, hll]
                    rw [heqC]
                    have hcinMatch : (if (Option.map (fun x => x.hiPrev) arch?).isSome = true
                        then Option.elim arch? sZero (fun x => x.cAPrev)
                        else archOut.sZero) =
                        Option.elim arch? archOut.sZero (fun x => x.cAPrev) := hcinZero
                    rw [← hcinMatch]
                    simpa [hsZOut] using haddcEq
                  addO_eq := by
                    dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq, hlt]; exact hAddOEq
                  store_eq := by
                    dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq]
                    by_cases hadd : archOut.isAddMul = true <;> simp [hadd] at hStore ⊢
                    · have hcBMatch : Option.elim arch? archOut.sZero (·.cBPrev) =
                          arch?.elim sZero (·.cBPrev) := by cases arch? <;> simp [hsZOut]
                      rw [hloa, hcBMatch]
                      exact ⟨hStore.1, hStore.2.1, hStore.2.2.1, hStore.2.2.2.1⟩
                    · rw [hloa, hlca]; exact ⟨hStore.1, hStore.2.1, hStore.2.2.1⟩
                  end_le := hhend }
              · dsimp only
                by_cases hm0 : m == 0
                · simp only [hlm, hm0, ↓reduceIte]
                  simp only [hm0, ↓reduceIte] at hhdrProp
                  rw [hlj, hoIdx, hhdrProp.1]; rfl
                · simp only [hlm, hm0, Bool.false_eq_true, ↓reduceIte]
                  simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hhdrProp
                  obtain ⟨a, haEq, hs0⟩ := hhdrProp
                  rw [hlj, hoIdx, haEq]; exact ⟨hs0, trivial⟩

private theorem LimbCodeSpec.nextOff_eq {slice : Array Instr}
    {sIdx sB sO sMul sZero sCarry : Slot} {isAddMul : Bool} {off nextOff : Nat}
    {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    (h : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off nextOff l
      cinW? cinA cinB) :
    nextOff = (if l.m == 0 then off else off + 1) +
      (if l.zeroInitHere then 5 else 4) + (if !isAddMul then 3 else 5) := by
  have hs := h.store_eq
  by_cases hm : l.m == 0 <;> by_cases hz : l.zeroInitHere = true <;>
    by_cases ha : (!isAddMul) = true <;>
    simp only [hm, hz, ha, ↓reduceIte, Bool.false_eq_true] at hs ⊢
  · exact hs.2.1
  · exact hs.2.2.2
  · exact hs.2.1
  · exact hs.2.2.2
  · exact hs.2.1
  · exact hs.2.2.2
  · exact hs.2.1
  · exact hs.2.2.2

private theorem LimbCodeSpec.off_le {slice : Array Instr}
    {sIdx sB sO sMul sZero sCarry : Slot} {isAddMul : Bool} {off nextOff : Nat}
    {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    (h : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off nextOff l
      cinW? cinA cinB) :
    off + 7 ≤ nextOff := by
  have hne := h.nextOff_eq
  split at hne <;> split at hne <;> split at hne <;> omega

private theorem lt_size_of_getElem?_some {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_ge fun hge => by simp [Array.getElem?_eq_none hge] at h

private structure FoldLatchSpec (fnEntry : Nat) (slice : Array Instr)
    (hdr foldOff : Nat) (arch : AddMulMatchArch) (unroll4 : Bool)
    (sLim tFold deadC1 deadC2 : Slot) (foldCarrySwap fold1Comm fold2Comm : Bool)
    (bodyLen exitOff : Nat) (hasJmp : Bool) : Prop where
  fold_eq :
    if !arch.isAddMul then
      foldOff + 1 ≤ slice.size ∧
      slice[foldOff]? = some (.addc arch.sCarry deadC1
        (if fold1Comm then arch.sZero else arch.hiPrev)
        (if fold1Comm then arch.hiPrev else arch.sZero)
        arch.cAPrev 64 0xffffffffffffffff)
    else
      let c1 := if foldCarrySwap then arch.cBPrev else arch.cAPrev
      let c2 := if foldCarrySwap then arch.cAPrev else arch.cBPrev
      foldOff + 2 ≤ slice.size ∧
      slice[foldOff]? = some (.addc tFold deadC1
        (if fold1Comm then arch.sZero else arch.hiPrev)
        (if fold1Comm then arch.hiPrev else arch.sZero) c1 64 0xffffffffffffffff) ∧
      slice[foldOff + 1]? = some (.addc arch.sCarry deadC2
        (if fold2Comm then arch.sZero else tFold)
        (if fold2Comm then tFold else arch.sZero) c2 64 0xffffffffffffffff)
  latch_eq :
    let latchOff := if !arch.isAddMul then foldOff + 1 else foldOff + 2
    if !unroll4 then
      latchOff + 1 ≤ slice.size ∧ bodyLen = latchOff + 1 - hdr ∧
      ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
        slice[latchOff]? = some (.incjlt arch.sIdx sLim backPc)
    else
      latchOff + 2 ≤ slice.size ∧ bodyLen = latchOff + 2 - hdr ∧
      slice[latchOff]? = some (.addI arch.sIdx arch.sIdx 4 0xffffffffffffffff) ∧
      ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
        slice[latchOff + 1]? = some (.jult arch.sIdx sLim backPc)
  exit_eq :
    let afterOff := hdr + bodyLen
    afterOff ≤ slice.size ∧
    if hasJmp then
      ∃ exitPc : UInt32, fnEntry ≤ exitPc.toNat ∧ exitPc.toNat - fnEntry = exitOff ∧
        exitOff < slice.size ∧ slice[afterOff]? = some (.jmp exitPc)
    else
      afterOff < slice.size ∧ exitOff = afterOff

private theorem tryOrder_spec {slice : Array Instr} {foldOff : Nat}
    {hiPrev sZero cFirst cSecond sCarry tFold deadC1 deadC2 : Slot}
    {inSwap outSwap comm1 comm2 : Bool} {latchOff : Nat} {insF1 insF2 : Instr}
    (hf1 : slice[foldOff]? = some insF1) (hf2 : slice[foldOff + 1]? = some insF2)
    (ht : (match matchAddc2? insF1 hiPrev sZero cFirst with
        | some (tF, d1, cm1) =>
          match matchAddc2? insF2 tF sZero cSecond with
          | some (sC, d2, cm2) =>
            if sC == sCarry then some (tF, d1, d2, inSwap, cm1, cm2, foldOff + 2) else none
          | none => none
        | none => none) = some (tFold, deadC1, deadC2, outSwap, comm1, comm2, latchOff)) :
    outSwap = inSwap ∧ latchOff = foldOff + 2 ∧ foldOff + 2 ≤ slice.size ∧
    slice[foldOff]? = some (.addc tFold deadC1
      (if comm1 then sZero else hiPrev) (if comm1 then hiPrev else sZero)
      cFirst 64 0xffffffffffffffff) ∧
    slice[foldOff + 1]? = some (.addc sCarry deadC2
      (if comm2 then sZero else tFold) (if comm2 then tFold else sZero)
      cSecond 64 0xffffffffffffffff) := by
  cases hm1 : matchAddc2? insF1 hiPrev sZero cFirst with
  | none => simp [hm1] at ht
  | some p1 =>
    obtain ⟨tF, d1, cm1⟩ := p1
    rw [hm1] at ht; dsimp only at ht
    cases hm2 : matchAddc2? insF2 tF sZero cSecond with
    | none => simp [hm2] at ht
    | some p2 =>
      obtain ⟨sC, d2, cm2⟩ := p2
      rw [hm2] at ht; dsimp only at ht
      split at ht; rotate_left; cases ht
      next hsc =>
      simp at ht; obtain ⟨rfl, rfl, rfl, hsw, rfl, rfl, rfl⟩ := ht
      have hscEq : sC = sCarry := by simpa using hsc
      refine ⟨hsw.symm, rfl, lt_size_of_getElem?_some hf2, ?_, ?_⟩
      · rw [hf1, matchAddc2?_spec hm1]
      · rw [hf2, matchAddc2?_spec hm2, hscEq]

private theorem matchFoldAndLatch?_spec {fnEntry : Nat} {slice : Array Instr}
    {hdr foldOff : Nat} {arch : AddMulMatchArch} {unroll4 : Bool}
    {sLim tFold deadC1 deadC2 : Slot} {foldCarrySwap fold1Comm fold2Comm : Bool}
    {bodyLen exitOff : Nat} {hasJmp : Bool}
    (hm : matchFoldAndLatch? fnEntry slice hdr foldOff arch unroll4 =
      some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
        bodyLen, exitOff, hasJmp)) :
    FoldLatchSpec fnEntry slice hdr foldOff arch unroll4
      sLim tFold deadC1 deadC2 foldCarrySwap fold1Comm fold2Comm bodyLen exitOff hasJmp := by
  unfold matchFoldAndLatch? at hm
  dsimp only at hm
  split at hm; · cases hm
  next tFold' deadC1' deadC2' fSwap f1C f2C latchOff hfold =>
  have hfoldProp :
      latchOff = (if !arch.isAddMul then foldOff + 1 else foldOff + 2) ∧
      (if !arch.isAddMul then
          foldOff + 1 ≤ slice.size ∧
          slice[foldOff]? = some (.addc arch.sCarry deadC1'
            (if f1C then arch.sZero else arch.hiPrev)
            (if f1C then arch.hiPrev else arch.sZero)
            arch.cAPrev 64 0xffffffffffffffff)
       else
          let c1 := if fSwap then arch.cBPrev else arch.cAPrev
          let c2 := if fSwap then arch.cAPrev else arch.cBPrev
          foldOff + 2 ≤ slice.size ∧
          slice[foldOff]? = some (.addc tFold' deadC1'
            (if f1C then arch.sZero else arch.hiPrev)
            (if f1C then arch.hiPrev else arch.sZero) c1 64 0xffffffffffffffff) ∧
          slice[foldOff + 1]? = some (.addc arch.sCarry deadC2'
            (if f2C then arch.sZero else tFold')
            (if f2C then tFold' else arch.sZero) c2 64 0xffffffffffffffff)) := by
    by_cases ha : arch.isAddMul = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
      cases hf1 : slice[foldOff]? with
      | none => simp [hf1] at hfold
      | some insF1 =>
        cases hf2 : slice[foldOff + 1]? with
        | none => simp [hf1, hf2] at hfold
        | some insF2 =>
          rw [hf1, hf2] at hfold; dsimp only at hfold
          split at hfold
          · next r hr =>
            cases hfold
            obtain ⟨hfSw, hl, hsz, h1, h2⟩ := tryOrder_spec (inSwap := false) hf1 hf2 hr
            subst hfSw
            simp only [hf1, hf2] at h1 h2
            exact ⟨hl, hsz, h1, h2⟩
          · next hr =>
            have hswap : fSwap = true := by
              cases hm1 : matchAddc2? insF1 arch.hiPrev arch.sZero arch.cBPrev with
              | none => simp [hm1] at hfold
              | some p1 =>
                rw [hm1] at hfold; dsimp only at hfold
                cases hm2 : matchAddc2? insF2 p1.1 arch.sZero arch.cAPrev with
                | none => simp [hm2] at hfold
                | some p2 =>
                  rw [hm2] at hfold; dsimp only at hfold
                  split at hfold; · simp at hfold; exact hfold.2.2.2.1
                  · cases hfold
            subst hswap
            obtain ⟨_, hl, hsz, h1, h2⟩ := tryOrder_spec (inSwap := true) hf1 hf2 hfold
            simp only [hf1, hf2] at h1 h2
            exact ⟨hl, hsz, h1, h2⟩
    · have haf : arch.isAddMul = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.not_false, ↓reduceIte] at hfold ⊢
      cases hf1 : slice[foldOff]? with
      | none => simp [hf1] at hfold
      | some insF1 =>
        rw [hf1] at hfold; dsimp only at hfold
        cases hm1 : matchAddc2? insF1 arch.hiPrev arch.sZero arch.cAPrev with
        | none => simp [hm1] at hfold
        | some p1 =>
          obtain ⟨sC, d1, cm1⟩ := p1
          rw [hm1] at hfold; dsimp only at hfold
          split at hfold; rotate_left; cases hfold
          next hsc =>
          simp at hfold; obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl⟩ := hfold
          have hscEq : sC = arch.sCarry := by simpa using hsc
          exact ⟨rfl, lt_size_of_getElem?_some hf1, by rw [matchAddc2?_spec hm1, hscEq]⟩
  split at hm; · cases hm
  next sLim' bodyLen' hlatch =>
  have hlatchProp :
      if !unroll4 then
        latchOff + 1 ≤ slice.size ∧ bodyLen' = latchOff + 1 - hdr ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff]? = some (.incjlt arch.sIdx sLim' backPc)
      else
        latchOff + 2 ≤ slice.size ∧ bodyLen' = latchOff + 2 - hdr ∧
        slice[latchOff]? = some (.addI arch.sIdx arch.sIdx 4 0xffffffffffffffff) ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff + 1]? = some (.jult arch.sIdx sLim' backPc) := by
    by_cases hu : unroll4 = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlatch ⊢
      split at hlatch; rotate_left; cases hlatch
      next sI0 sI1 sI2 backPc hi1 hi2 =>
      split at hlatch; rotate_left; cases hlatch
      next hcond =>
      simp at hlatch; obtain ⟨rfl, rfl⟩ := hlatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨h0, h1⟩, h2⟩, hle⟩, hbk⟩
      refine ⟨lt_size_of_getElem?_some hi2, rfl, ?_, backPc, hle, hbk, ?_⟩
      · simpa [h0, h1] using hi1
      · simpa [h2] using hi2
    · have huf : unroll4 = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.not_false, ↓reduceIte] at hlatch ⊢
      split at hlatch; rotate_left; cases hlatch
      next sI backPc hi1 =>
      split at hlatch; rotate_left; cases hlatch
      next hcond =>
      simp at hlatch; obtain ⟨rfl, rfl⟩ := hlatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨h0, hle⟩, hbk⟩
      exact ⟨lt_size_of_getElem?_some hi1, rfl, backPc, hle, hbk, by simpa [h0] using hi1⟩
  split at hm; rotate_left; cases hm
  next hafter =>
  have hexitProp :
      let afterOff := hdr + bodyLen
      afterOff ≤ slice.size ∧
      if hasJmp then
        ∃ exitPc : UInt32, fnEntry ≤ exitPc.toNat ∧ exitPc.toNat - fnEntry = exitOff ∧
          exitOff < slice.size ∧ slice[afterOff]? = some (.jmp exitPc)
      else
        afterOff < slice.size ∧ exitOff = afterOff := by
    split at hm
    · next exitPc he =>
      split at hm
      · next hc =>
        simp at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hafter, exitPc, hc.1, rfl, hc.2, he⟩
      · split at hm; rotate_left; cases hm
        next hlt =>
        simp at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        exact ⟨hafter, hlt, rfl⟩
    · split at hm; rotate_left; cases hm
      next hlt =>
      simp at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨hafter, hlt, rfl⟩
  have heqVars : sLim' = sLim ∧ tFold' = tFold ∧ deadC1' = deadC1 ∧ deadC2' = deadC2 ∧
      fSwap = foldCarrySwap ∧ f1C = fold1Comm ∧ f2C = fold2Comm ∧ bodyLen' = bodyLen := by
    split at hm
    · split at hm
      · simp at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
      · split at hm; · simp at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
            hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
        · cases hm
    · split at hm; · simp at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
          hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
      · cases hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heqVars
  refine ⟨hfoldProp.2, ?_, hexitProp⟩
  rw [← hfoldProp.1]
  exact hlatchProp

private structure LimbValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (prevCarries : List Slot) (l : AddMulLimbLay) : Prop where
  wr_ok : ∀ s ∈ limbWrittenSlots d.isAddMul l,
    s.toNat < ns ∧
    s ≠ d.sIdx ∧ s ≠ d.sLim ∧ s ≠ d.sB ∧ s ≠ d.sO ∧ s ≠ d.sMul ∧ s ≠ d.sZero ∧
    (s = d.sCarry ∨ exitLive.getD s.toNat false = false)
  j_ok : l.m ≠ 0 → l.jSlot ∉ prevCarries
  tmp_ne : l.tmpIdx ∉ prevCarries
  bAddr_ne : l.bAddr ∉ prevCarries ∧ l.bAddr ≠ l.tmpIdx
  bVal_ne : l.bVal ∉ prevCarries ∧ l.bVal ≠ l.tmpIdx
  lo_hi_ne : l.lo ≠ l.hi ∧ l.lo ∉ prevCarries ∧ l.hi ∉ prevCarries ∧
    l.lo ≠ l.tmpIdx ∧ l.hi ≠ l.tmpIdx
  z_ne : l.zeroInitHere = true →
    d.sZero ∉ prevCarries ∧ d.sZero ≠ l.tmpIdx ∧ d.sZero ≠ l.lo ∧ d.sZero ≠ l.hi
  addcA_ne : l.loA ≠ l.cA ∧ l.loA ≠ l.tmpIdx ∧ l.cA ≠ l.tmpIdx ∧
    l.loA ≠ l.hi ∧ l.cA ≠ l.hi ∧
    (d.isAddMul = true → l.m ≠ 0 →
      l.loA ≠ prevCarries.getD 2 d.sCarry ∧ l.cA ≠ prevCarries.getD 2 d.sCarry)
  dst_ne : l.dstAddr ≠ l.loA ∧ l.dstAddr ≠ l.hi ∧ l.dstAddr ≠ l.cA ∧
    (d.isAddMul = true → l.m ≠ 0 → l.dstAddr ≠ prevCarries.getD 2 d.sCarry)
  addmul_ne : d.isAddMul = true →
    l.ov ≠ l.dstAddr ∧ l.ov ≠ l.loA ∧ l.ov ≠ l.hi ∧ l.ov ≠ l.cA ∧
    (l.m ≠ 0 → l.ov ≠ prevCarries.getD 2 d.sCarry) ∧
    l.sum ≠ l.cB ∧ l.sum ≠ l.dstAddr ∧ l.cB ≠ l.dstAddr ∧
    l.sum ≠ l.hi ∧ l.cB ≠ l.hi ∧ l.sum ≠ l.cA ∧ l.cB ≠ l.cA

private theorem validateLimb_spec {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {prevCarries cNext : List Slot} {l : AddMulLimbLay}
    (hv : validateLimb ns d exitLive prevCarries l = some cNext) :
    LimbValid ns d exitLive prevCarries l ∧
    cNext = (if d.isAddMul then [l.hi, l.cA, l.cB] else [l.hi, l.cA]) := by
  unfold validateLimb at hv
  have hif : ∀ {α : Type} (b : Bool) (x y : α),
      (if b = true then some x else none) = some y → b = true ∧ x = y := by
    intro α b x y h; cases b <;> simp_all
  obtain ⟨hcond, hret⟩ := hif _ _ _ hv
  subst hret
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨hBnd, hInv⟩, hExit⟩, hJok⟩, hIntra⟩
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hBnd hInv hExit hJok hIntra
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro s hs
    have hb := hBnd s hs
    have hi := hInv s hs
    have he := hExit s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hi (.inl h)
    · intro h; exact hi (.inr (.inl h))
    · intro h; exact hi (.inr (.inr (.inl h)))
    · intro h; exact hi (.inr (.inr (.inr (.inl h))))
    · intro h; exact hi (.inr (.inr (.inr (.inr (.inl h)))))
    · intro h; exact hi (.inr (.inr (.inr (.inr (.inr h)))))
    · rcases he with h | h
      · exact .inl h
      · exact .inr h
  · intro hm; rcases hJok with h0 | hn
    · exact absurd h0 hm
    · exact hn
  · exact hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact ⟨hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · intro hz
    have hzp := hIntra.1.1.1.1.1.1.1.1.1.1.1.1.2
    rcases hzp with hf | hok
    · rw [hz] at hf; cases hf
    · exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
  · refine ⟨hIntra.1.1.1.1.1.1.1.1.1.1.1.2, hIntra.1.1.1.1.1.1.1.1.1.1.2,
      hIntra.1.1.1.1.1.1.1.1.1.2, hIntra.1.1.1.1.1.1.1.1.2, hIntra.1.1.1.1.1.1.1.2, ?_⟩
    intro had hm
    have ha := hIntra.1.1.1.1.1.1.2
    have hb := hIntra.1.1.1.1.1.2
    simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
      List.mem_singleton] at ha hb
    exact ⟨ha, hb⟩
  · refine ⟨hIntra.1.1.1.1.2, hIntra.1.1.1.2, hIntra.1.1.2, ?_⟩
    intro had hm
    have hc := hIntra.1.2
    simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
      List.mem_singleton] at hc
    exact hc
  · intro had
    have ham := hIntra.2
    rcases ham with hf | h
    · rw [had] at hf; cases hf
    · refine ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.1.1.2, ?_, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
        h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      intro hm
      have hcb := h.1.1.1.1.1.1.1.2
      simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
        List.mem_singleton] at hcb
      exact hcb

private def slotNotInv (d : AddMulDesc) (s : Slot) : Prop :=
  s ≠ d.sIdx ∧ s ≠ d.sLim ∧ s ≠ d.sB ∧ s ≠ d.sO ∧ s ≠ d.sMul ∧ s ≠ d.sZero

private theorem slotNotInv_iff_not_contains {d : AddMulDesc} {s : Slot} :
    !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains s) = true ↔ slotNotInv d s := by
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, slotNotInv]
  simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
      fun e => h (Or.inr (Or.inr (Or.inl e))),
      fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e)))),
      fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))),
      fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))⟩
  · intro h hc
    rcases hc with e | e | e | e | e | e
    · exact h.1 e
    · exact h.2.1 e
    · exact h.2.2.1 e
    · exact h.2.2.2.1 e
    · exact h.2.2.2.2.1 e
    · exact h.2.2.2.2.2 e

private structure FoldValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (cLast : List Slot) (lay : AddMulLayout) : Prop where
  ok :
    if !d.isAddMul then
      lay.deadC1.toNat < ns ∧ lay.deadC1 ≠ d.sCarry ∧ slotNotInv d lay.deadC1 ∧
      exitLive.getD lay.deadC1.toNat false = false
    else
      let secondC := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
      lay.tFold.toNat < ns ∧ lay.deadC1.toNat < ns ∧ lay.deadC2.toNat < ns ∧
      lay.deadC1 ≠ lay.tFold ∧ lay.tFold ≠ secondC ∧ lay.deadC1 ≠ secondC ∧
      slotNotInv d lay.tFold ∧ slotNotInv d lay.deadC1 ∧
      lay.deadC2 ≠ d.sCarry ∧ slotNotInv d lay.deadC2 ∧
      (lay.tFold = d.sCarry ∨ exitLive.getD lay.tFold.toNat false = false) ∧
      exitLive.getD lay.deadC1.toNat false = false ∧
      exitLive.getD lay.deadC2.toNat false = false

private theorem validateAddMul_spec {ns : Nat} {liveIn : Array (Array Bool)}
    {d : AddMulDesc} {lay : AddMulLayout}
    (hv : validateAddMul ns liveIn d lay = true) :
    d.sIdx.toNat < ns ∧ d.sLim.toNat < ns ∧ d.sB.toNat < ns ∧ d.sO.toNat < ns ∧
    d.sMul.toNat < ns ∧ d.sCarry.toNat < ns ∧ d.sZero.toNat < ns ∧
    d.sIdx ≠ d.sLim ∧ d.sIdx ≠ d.sB ∧ d.sIdx ≠ d.sO ∧
    d.sIdx ≠ d.sMul ∧ d.sIdx ≠ d.sCarry ∧ d.sIdx ≠ d.sZero ∧
    (d.hasZeroInit = true → d.sZero ≠ d.sLim ∧ d.sZero ≠ d.sB ∧
      d.sZero ≠ d.sO ∧ d.sZero ≠ d.sMul) ∧
    slotNotInv d d.sCarry ∧
    (liveIn.getD d.headerOff #[]).size = ns ∧
    (liveIn.getD d.exitOff #[]).size = ns ∧
    addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d = true ∧
    ∃ cLast : List Slot,
      (match lay.tail3? with
       | none => LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
           cLast = (if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA])
       | some (l1, l2, l3) =>
           let c0 := if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA]
           let c1 := if d.isAddMul then [l1.hi, l1.cA, l1.cB] else [l1.hi, l1.cA]
           let c2 := if d.isAddMul then [l2.hi, l2.cA, l2.cB] else [l2.hi, l2.cA]
           LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
           LimbValid ns d (liveIn.getD d.exitOff #[]) c0 l1 ∧
           LimbValid ns d (liveIn.getD d.exitOff #[]) c1 l2 ∧
           LimbValid ns d (liveIn.getD d.exitOff #[]) c2 l3 ∧
           cLast = (if d.isAddMul then [l3.hi, l3.cA, l3.cB] else [l3.hi, l3.cA])) ∧
      FoldValid ns d (liveIn.getD d.exitOff #[]) cLast lay := by
  have ⟨cLast, ha, hl, hc, hFvBool⟩ :
      ∃ cLast : List Slot,
        (d.sIdx.toNat < ns ∧ d.sLim.toNat < ns ∧ d.sB.toNat < ns ∧ d.sO.toNat < ns ∧
         d.sMul.toNat < ns ∧ d.sCarry.toNat < ns ∧ d.sZero.toNat < ns ∧
         d.sIdx ≠ d.sLim ∧ d.sIdx ≠ d.sB ∧ d.sIdx ≠ d.sO ∧
         d.sIdx ≠ d.sMul ∧ d.sIdx ≠ d.sCarry ∧ d.sIdx ≠ d.sZero ∧
         (!d.hasZeroInit || (d.sZero != d.sLim && d.sZero != d.sB &&
           d.sZero != d.sO && d.sZero != d.sMul)) = true ∧
         !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains d.sCarry) = true) ∧
        ((liveIn.getD d.headerOff #[]).size = ns ∧ (liveIn.getD d.exitOff #[]).size = ns ∧
         addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d = true) ∧
        (match lay.tail3? with
         | none => validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0
         | some (l1, l2, l3) =>
           match validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
           | none => none
           | some c0 =>
             match validateLimb ns d (liveIn.getD d.exitOff #[]) c0 l1 with
             | none => none
             | some c1 =>
               match validateLimb ns d (liveIn.getD d.exitOff #[]) c1 l2 with
               | none => none
               | some c2 => validateLimb ns d (liveIn.getD d.exitOff #[]) c2 l3) = some cLast ∧
        (if !d.isAddMul then
          lay.deadC1.toNat < ns && lay.deadC1 != d.sCarry &&
          !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC1) &&
          !((liveIn.getD d.exitOff #[]).getD lay.deadC1.toNat false)
         else
          let secondC := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
          lay.tFold.toNat < ns && lay.deadC1.toNat < ns && lay.deadC2.toNat < ns &&
          lay.deadC1 != lay.tFold && lay.tFold != secondC && lay.deadC1 != secondC &&
          !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.tFold) &&
          !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC1) &&
          lay.deadC2 != d.sCarry &&
          !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC2) &&
          (lay.tFold == d.sCarry || !((liveIn.getD d.exitOff #[]).getD lay.tFold.toNat false)) &&
          !((liveIn.getD d.exitOff #[]).getD lay.deadC1.toNat false) &&
          !((liveIn.getD d.exitOff #[]).getD lay.deadC2.toNat false)) = true := by
    unfold validateAddMul at hv
    split at hv
    · next hnot =>
      simp only [] at hv
      split at hv
      · next cLast ha hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ha
        rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
          h10⟩, h11⟩, h12⟩, h13⟩, hz⟩, hcar⟩, hl⟩
        refine ⟨cLast, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hz, hcar⟩,
          ⟨hl.1.1, hl.1.2, hl.2⟩, ?_, ?_⟩
        · cases ht : lay.tail3? with
          | none =>
            rw [ht] at hc
            cases h0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
            | none => rw [h0] at hc; cases hc
            | some c0 => rw [h0] at hc; exact hc
          | some p =>
            rcases p with ⟨l1, l2, l3⟩
            rw [ht] at hc; dsimp only at hc ⊢
            cases h0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
            | none => rw [h0] at hc; cases hc
            | some c0 => rw [h0] at hc; exact hc
        · simp only [hnot, ↓reduceIte]; exact hv
      · cases hv
    · next hmul =>
      have hmulF : (!d.isAddMul) = false := Bool.eq_false_iff.mpr hmul
      simp only [] at hv
      split at hv
      · next cLast ha hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ha
        rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
          h10⟩, h11⟩, h12⟩, h13⟩, hz⟩, hcar⟩, hl⟩
        refine ⟨cLast, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hz, hcar⟩,
          ⟨hl.1.1, hl.1.2, hl.2⟩, ?_, ?_⟩
        · cases ht : lay.tail3? with
          | none =>
            rw [ht] at hc
            cases h0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
            | none => rw [h0] at hc; cases hc
            | some c0 => rw [h0] at hc; exact hc
          | some p =>
            rcases p with ⟨l1, l2, l3⟩
            rw [ht] at hc; dsimp only at hc ⊢
            cases h0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
            | none => rw [h0] at hc; cases hc
            | some c0 => rw [h0] at hc; exact hc
        · simp only [hmulF, Bool.false_eq_true, ↓reduceIte]; exact hv
      · cases hv
  have hCarry : slotNotInv d d.sCarry :=
    slotNotInv_iff_not_contains.mp ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hzSpec : d.hasZeroInit = true → d.sZero ≠ d.sLim ∧ d.sZero ≠ d.sB ∧
      d.sZero ≠ d.sO ∧ d.sZero ≠ d.sMul := fun hz => by
    have hh := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [hz, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hh
    exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩
  have hCar :
      match lay.tail3? with
      | none => LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
          cLast = (if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA])
      | some (l1, l2, l3) =>
          let c0 := if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA]
          let c1 := if d.isAddMul then [l1.hi, l1.cA, l1.cB] else [l1.hi, l1.cA]
          let c2 := if d.isAddMul then [l2.hi, l2.cA, l2.cB] else [l2.hi, l2.cA]
          LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
          LimbValid ns d (liveIn.getD d.exitOff #[]) c0 l1 ∧
          LimbValid ns d (liveIn.getD d.exitOff #[]) c1 l2 ∧
          LimbValid ns d (liveIn.getD d.exitOff #[]) c2 l3 ∧
          cLast = (if d.isAddMul then [l3.hi, l3.cA, l3.cB] else [l3.hi, l3.cA]) := by
    cases ht : lay.tail3? with
    | none =>
      rw [ht] at hc
      obtain ⟨hlv0, hc0Eq⟩ := validateLimb_spec hc
      exact ⟨hlv0, hc0Eq⟩
    | some p =>
      rcases p with ⟨l1, l2, l3⟩
      rw [ht] at hc; dsimp only at hc
      cases hc0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
      | none => rw [hc0] at hc; cases hc
      | some v0 =>
        rw [hc0] at hc; dsimp only at hc
        cases hc1 : validateLimb ns d (liveIn.getD d.exitOff #[]) v0 l1 with
        | none => rw [hc1] at hc; cases hc
        | some v1 =>
          rw [hc1] at hc; dsimp only at hc
          cases hc2 : validateLimb ns d (liveIn.getD d.exitOff #[]) v1 l2 with
          | none => rw [hc2] at hc; cases hc
          | some v2 =>
            rw [hc2] at hc; dsimp only at hc
            obtain ⟨hlv0, hc0Eq⟩ := validateLimb_spec hc0
            obtain ⟨hlv1, hc1Eq⟩ := validateLimb_spec hc1
            obtain ⟨hlv2, hc2Eq⟩ := validateLimb_spec hc2
            obtain ⟨hlv3, hc3Eq⟩ := validateLimb_spec hc
            rw [hc0Eq] at hlv1; rw [hc1Eq] at hlv2; rw [hc2Eq] at hlv3
            exact ⟨hlv0, hlv1, hlv2, hlv3, hc3Eq⟩
  have hFv : FoldValid ns d (liveIn.getD d.exitOff #[]) cLast lay := by
    refine ⟨?_⟩
    by_cases had : d.isAddMul = true
    · simp only [had, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hFvBool ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true,
        beq_iff_eq] at hFvBool
      rcases hFvBool with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩,
        f10⟩, f11⟩, f12⟩, f13⟩
      simp only [Bool.not_eq_true'] at f11 f12 f13
      exact ⟨f1, f2, f3, f4, f5, f6, slotNotInv_iff_not_contains.mp f7,
        slotNotInv_iff_not_contains.mp f8, f9, slotNotInv_iff_not_contains.mp f10,
        f11, f12, f13⟩
    · have haf : d.isAddMul = false := Bool.eq_false_iff.mpr had
      simp only [haf, Bool.not_false, ↓reduceIte] at hFvBool ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hFvBool
      have hdc := hFvBool.2
      simp only [Bool.not_eq_true'] at hdc
      exact ⟨hFvBool.1.1.1, hFvBool.1.1.2,
        slotNotInv_iff_not_contains.mp hFvBool.1.2, hdc⟩
  rcases ha with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hzSpec, hCarry,
    hl.1, hl.2.1, hl.2.2, cLast, hCar, hFv⟩

private structure AddMulContract (ns fnEntry : Nat) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (d : AddMulDesc) (lay : AddMulLayout)
    (off1 foldOff : Nat) (arch0 archF : AddMulMatchArch) (cLast : List Slot) : Prop where
  ns_pos : 0 < ns
  ns_le : ns ≤ 65536
  live_sz : liveIn.size = slice.size
  sIdx_lt : d.sIdx.toNat < ns
  sLim_lt : d.sLim.toNat < ns
  sB_lt : d.sB.toNat < ns
  sO_lt : d.sO.toNat < ns
  sMul_lt : d.sMul.toNat < ns
  sCarry_lt : d.sCarry.toNat < ns
  sZero_lt : d.sZero.toNat < ns
  sIdx_ne : d.sIdx ≠ d.sLim ∧ d.sIdx ≠ d.sB ∧ d.sIdx ≠ d.sO ∧
    d.sIdx ≠ d.sMul ∧ d.sIdx ≠ d.sCarry ∧ d.sIdx ≠ d.sZero
  sZero_ne : d.hasZeroInit = true →
    d.sZero ≠ d.sLim ∧ d.sZero ≠ d.sB ∧ d.sZero ≠ d.sO ∧ d.sZero ≠ d.sMul
  sCarry_ne : slotNotInv d d.sCarry
  hdr_lt : d.headerOff < slice.size
  exit_lt : d.exitOff < slice.size
  hdr_live_sz : (liveIn.getD d.headerOff #[]).size = ns
  exit_live_sz : (liveIn.getD d.exitOff #[]).size = ns
  hdr_live : addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d = true
  hdr_lt_fold : d.headerOff < foldOff
  arch0_eq : arch0.sIdx = d.sIdx ∧ arch0.sB = d.sB ∧ arch0.sO = d.sO ∧
    arch0.sMul = d.sMul ∧ arch0.sCarry = d.sCarry ∧ arch0.sZero = d.sZero ∧
    arch0.isAddMul = d.isAddMul ∧ arch0.hasZeroInit = d.hasZeroInit ∧
    arch0.hasZeroInit = lay.l0.zeroInitHere ∧ arch0.hiPrev = lay.l0.hi ∧
    arch0.cAPrev = lay.l0.cA ∧
    arch0.cBPrev = (if d.isAddMul then lay.l0.cB else lay.l0.cA)
  archF_eq : archF.sIdx = d.sIdx ∧ archF.sB = d.sB ∧ archF.sO = d.sO ∧
    archF.sMul = d.sMul ∧ archF.sCarry = d.sCarry ∧ archF.sZero = d.sZero ∧
    archF.isAddMul = d.isAddMul ∧ archF.hasZeroInit = d.hasZeroInit
  l0_m : lay.l0.m = 0
  l0_code : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
    d.headerOff off1 lay.l0 none d.sZero d.sZero
  l0_valid : LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0
  tail_spec :
    if !d.unroll4 then
      lay.tail3? = none ∧ foldOff = off1 ∧ archF = arch0 ∧
      cLast = (if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA])
    else
      ∃ (l1 l2 l3 : AddMulLimbLay) (off2 off3 : Nat) (arch1 arch2 : AddMulMatchArch),
        let c0 := if d.isAddMul then [lay.l0.hi, lay.l0.cA, lay.l0.cB] else [lay.l0.hi, lay.l0.cA]
        let c1 := if d.isAddMul then [l1.hi, l1.cA, l1.cB] else [l1.hi, l1.cA]
        let c2 := if d.isAddMul then [l2.hi, l2.cA, l2.cB] else [l2.hi, l2.cA]
        lay.tail3? = some (l1, l2, l3) ∧
        l1.m = 1 ∧ l1.zeroInitHere = false ∧
        l2.m = 2 ∧ l2.zeroInitHere = false ∧
        l3.m = 3 ∧ l3.zeroInitHere = false ∧
        LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
          off1 off2 l1 (some lay.l0.hi) arch0.cAPrev arch0.cBPrev ∧
        LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
          off2 off3 l2 (some l1.hi) arch1.cAPrev arch1.cBPrev ∧
        LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
          off3 foldOff l3 (some l2.hi) arch2.cAPrev arch2.cBPrev ∧
        arch1.hiPrev = l1.hi ∧ arch1.cAPrev = l1.cA ∧
        arch1.cBPrev = (if d.isAddMul then l1.cB else l1.cA) ∧
        arch2.hiPrev = l2.hi ∧ arch2.cAPrev = l2.cA ∧
        arch2.cBPrev = (if d.isAddMul then l2.cB else l2.cA) ∧
        archF.hiPrev = l3.hi ∧ archF.cAPrev = l3.cA ∧
        archF.cBPrev = (if d.isAddMul then l3.cB else l3.cA) ∧
        LimbValid ns d (liveIn.getD d.exitOff #[]) c0 l1 ∧
        LimbValid ns d (liveIn.getD d.exitOff #[]) c1 l2 ∧
        LimbValid ns d (liveIn.getD d.exitOff #[]) c2 l3 ∧
        cLast = (if d.isAddMul then [l3.hi, l3.cA, l3.cB] else [l3.hi, l3.cA])
  fold_latch_spec : FoldLatchSpec fnEntry slice d.headerOff foldOff archF d.unroll4
    d.sLim lay.tFold lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm
    lay.loopBodyLen d.exitOff lay.hasJmp
  fold_valid : FoldValid ns d (liveIn.getD d.exitOff #[]) cLast lay

private theorem matchAddMulAt_tryKind_contract {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat}
    {l0 : AddMulLimbLay} {off1 : Nat} {arch0 : AddMulMatchArch}
    {unroll4 : Bool} {d : AddMulDesc} {lay : AddMulLayout}
    (hnsPos : 0 < fn.numSlots.toNat) (hnsLe : fn.numSlots.toNat ≤ 65536)
    (hlvSz : liveIn.size = slice.size)
    (hl0 : matchLimb? slice hdr 0 none = some (l0, off1, arch0))
    (htry :
      (let tailRes? :=
        if !unroll4 then some (none, off1, arch0)
        else
          match matchLimb? slice off1 1 (some arch0) with
          | none => none
          | some (l1, off2, arch1) =>
            match matchLimb? slice off2 2 (some arch1) with
            | none => none
            | some (l2, off3, arch2) =>
              match matchLimb? slice off3 3 (some arch2) with
              | none => none
              | some (l3, off4, arch3) => some (some (l1, l2, l3), off4, arch3)
       match tailRes? with
       | none => none
       | some (tail3?, foldOff, archF) =>
         match matchFoldAndLatch? fn.entry.toNat slice hdr foldOff archF unroll4 with
         | none => none
         | some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
             loopBodyLen, exitOff, hasJmp) =>
           let d' : AddMulDesc :=
             { sIdx := archF.sIdx, sLim, sB := archF.sB, sO := archF.sO,
               sMul := archF.sMul, sCarry := archF.sCarry, sZero := archF.sZero,
               isAddMul := archF.isAddMul, unroll4, hasZeroInit := archF.hasZeroInit,
               headerOff := hdr, exitOff }
           let lay' : AddMulLayout :=
             { l0, tail3?, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
               loopBodyLen, hasJmp }
           if validateAddMul fn.numSlots.toNat liveIn d' lay' then some (d', lay') else none) =
      some (d, lay)) :
    ∃ (foldOff : Nat) (archF : AddMulMatchArch) (cLast : List Slot),
      AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff arch0 archF cLast := by
  dsimp only at htry
  obtain ⟨hl0m, _, hl0Z, _, hl0Hi, hl0CA, hl0CB, hl0Spec⟩ :=
    matchLimb?_spec (by rfl) hl0
  simp only [Option.map_none, Option.elim_none] at hl0Spec
  have h0lt : hdr < off1 := by
    have hst := hl0Spec.store_eq; dsimp only at hst
    cases ha : arch0.isAddMul <;> cases hz : l0.zeroInitHere <;> cases hm0 : (l0.m == 0) <;>
      simp only [ha, hz, hm0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hst <;>
      omega
  have hhdrLt : hdr < slice.size := Nat.lt_of_lt_of_le h0lt hl0Spec.end_le
  cases htail : (if !unroll4 then some (none, off1, arch0)
      else match matchLimb? slice off1 1 (some arch0) with
        | none => none
        | some (l1, off2, arch1) =>
          match matchLimb? slice off2 2 (some arch1) with
          | none => none
          | some (l2, off3, arch2) =>
            match matchLimb? slice off3 3 (some arch2) with
            | none => none
            | some (l3, off4, arch3) => some (some (l1, l2, l3), off4, arch3)) with
  | none => rw [htail] at htry; cases htry
  | some tr =>
    obtain ⟨tail3?, foldOff, archF⟩ := tr
    rw [htail] at htry; dsimp only at htry
    cases hfl : matchFoldAndLatch? fn.entry.toNat slice hdr foldOff archF unroll4 with
    | none => simp [hfl] at htry
    | some fl =>
      rcases fl with ⟨sLim, tFold, deadC1, deadC2, fSwap, f1C, f2C, bLen, exOff, hJmp⟩
      rw [hfl] at htry; dsimp only at htry
      split at htry; rotate_left; cases htry
      next hv =>
      simp at htry; obtain ⟨rfl, rfl⟩ := htry
      have hflSpec := matchFoldAndLatch?_spec hfl
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hzSp, hCarNe,
        hHdrSz, hExSz, hHdrLv, cLast, hCar, hFv⟩ := validateAddMul_spec hv
      have hexLt : exOff < slice.size := by
        have hx := hflSpec.exit_eq; dsimp only at hx
        by_cases hj : hJmp = true
        · simp only [hj, ↓reduceIte] at hx; exact hx.2.choose_spec.2.2.1
        · have hjf : hJmp = false := Bool.eq_false_iff.mpr hj
          simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hx
          rw [hx.2.2]; exact hx.2.1
      by_cases hu : unroll4 = true
      · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
        cases hm1 : matchLimb? slice off1 1 (some arch0) with
        | none => simp [hm1] at htail
        | some p1 =>
          rcases p1 with ⟨l1, off2, arch1⟩
          rw [hm1] at htail; dsimp only at htail
          cases hm2 : matchLimb? slice off2 2 (some arch1) with
          | none => simp [hm2] at htail
          | some p2 =>
            rcases p2 with ⟨l2, off3, arch2⟩
            rw [hm2] at htail; dsimp only at htail
            cases hm3 : matchLimb? slice off3 3 (some arch2) with
            | none => simp [hm3] at htail
            | some p3 =>
              rcases p3 with ⟨l3, off4, arch3⟩
              rw [hm3] at htail; simp only at htail; obtain ⟨rfl, rfl, rfl⟩ := htail
              obtain ⟨hl1m, ha1, _, hl1Nz, hl1Hi, hl1CA, hl1CB, hl1Spec⟩ :=
                matchLimb?_spec (by rfl) hm1
              obtain ⟨hl2m, ha2, _, hl2Nz, hl2Hi, hl2CA, hl2CB, hl2Spec⟩ :=
                matchLimb?_spec (by rfl) hm2
              obtain ⟨hl3m, ha3, _, hl3Nz, hl3Hi, hl3CA, hl3CB, hl3Spec⟩ :=
                matchLimb?_spec (by rfl) hm3
              simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq,
                Option.map_some, Option.elim_some] at ha1 ha2 ha3 hl1Spec hl2Spec hl3Spec
              rcases ha1 with ⟨⟨⟨⟨⟨⟨⟨ha10, ha11⟩, ha12⟩, ha13⟩, ha14⟩, ha15⟩, ha16⟩, ha17⟩
              rcases ha2 with ⟨⟨⟨⟨⟨⟨⟨ha20, ha21⟩, ha22⟩, ha23⟩, ha24⟩, ha25⟩, ha26⟩, ha27⟩
              rcases ha3 with ⟨⟨⟨⟨⟨⟨⟨ha30, ha31⟩, ha32⟩, ha33⟩, ha34⟩, ha35⟩, ha36⟩, ha37⟩
              have haEq : archF.sIdx = arch0.sIdx ∧ archF.sB = arch0.sB ∧
                  archF.sO = arch0.sO ∧ archF.sMul = arch0.sMul ∧
                  archF.sCarry = arch0.sCarry ∧ archF.sZero = arch0.sZero ∧
                  archF.isAddMul = arch0.isAddMul ∧
                  archF.hasZeroInit = arch0.hasZeroInit :=
                ⟨(ha10.trans (ha20.trans ha30)).symm, (ha11.trans (ha21.trans ha31)).symm,
                 (ha12.trans (ha22.trans ha32)).symm, (ha13.trans (ha23.trans ha33)).symm,
                 (ha17.trans (ha27.trans ha37)).symm, (ha14.trans (ha24.trans ha34)).symm,
                 (ha15.trans (ha25.trans ha35)).symm, (ha16.trans (ha26.trans ha36)).symm⟩
              have ha0c : arch0.sIdx = archF.sIdx ∧ arch0.sB = archF.sB ∧
                  arch0.sO = archF.sO ∧ arch0.sMul = archF.sMul ∧
                  arch0.sCarry = archF.sCarry ∧ arch0.sZero = archF.sZero ∧
                  arch0.isAddMul = archF.isAddMul ∧ arch0.hasZeroInit = archF.hasZeroInit ∧
                  arch0.hasZeroInit = l0.zeroInitHere ∧ arch0.hiPrev = l0.hi ∧
                  arch0.cAPrev = l0.cA ∧
                  arch0.cBPrev = (if archF.isAddMul then l0.cB else l0.cA) :=
                ⟨haEq.1.symm, haEq.2.1.symm, haEq.2.2.1.symm, haEq.2.2.2.1.symm,
                 haEq.2.2.2.2.1.symm, haEq.2.2.2.2.2.1.symm, haEq.2.2.2.2.2.2.1.symm,
                 haEq.2.2.2.2.2.2.2.symm, hl0Z rfl, hl0Hi, hl0CA,
                 by rw [hl0CB, haEq.2.2.2.2.2.2.1]⟩
              dsimp only at hCar
              refine ⟨foldOff, archF, cLast, hnsPos, hnsLe, hlvSz, h1, h2, h3, h4, h5, h6, h7,
                ⟨h8, h9, h10, h11, h12, h13⟩, hzSp, hCarNe, hhdrLt, hexLt, hHdrSz, hExSz, hHdrLv,
                Nat.lt_of_lt_of_le h0lt
                  (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 7) hl1Spec.off_le)
                    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 7) hl2Spec.off_le)
                      (Nat.le_trans (Nat.le_add_right _ 7) hl3Spec.off_le))),
                ha0c, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, ?_, hCar.1, ?_, hflSpec, hFv⟩
              · dsimp only
                rw [haEq.1, haEq.2.1, haEq.2.2.1, haEq.2.2.2.1,
                  haEq.2.2.2.2.2.1, haEq.2.2.2.2.1, haEq.2.2.2.2.2.2.1]
                exact hl0Spec
              · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [hu] at hCar
                refine ⟨l1, l2, l3, off2, off3, arch1, arch2, rfl, hl1m, hl1Nz (by decide),
                  hl2m, hl2Nz (by decide), hl3m, hl3Nz (by decide), ?_, ?_, ?_,
                  hl1Hi, hl1CA, ?_, hl2Hi, hl2CA, ?_, hl3Hi, hl3CA, hl3CB,
                  hCar.2.1, hCar.2.2.1, hCar.2.2.2.1, hCar.2.2.2.2⟩
                · rw [← ha30, ← ha31, ← ha32, ← ha33, ← ha34, ← ha37, ← ha35,
                    ← ha20, ← ha21, ← ha22, ← ha23, ← ha24, ← ha27, ← ha25, ← hl0Hi]
                  exact hl1Spec
                · rw [← ha30, ← ha31, ← ha32, ← ha33, ← ha34, ← ha37, ← ha35, ← hl1Hi]
                  exact hl2Spec
                · rw [← hl2Hi]
                  exact hl3Spec
                · rw [hl1CB, ha25, ha35]
                · rw [hl2CB, ha35]
      · have huf : unroll4 = false := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.not_false, ↓reduceIte] at htail
        obtain ⟨rfl, rfl, rfl⟩ := htail
        dsimp only at hCar
        refine ⟨off1, arch0, cLast, hnsPos, hnsLe, hlvSz, h1, h2, h3, h4, h5, h6, h7,
          ⟨h8, h9, h10, h11, h12, h13⟩, hzSp, hCarNe, hhdrLt, hexLt, hHdrSz, hExSz, hHdrLv,
          h0lt, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl0Z rfl, hl0Hi, hl0CA, hl0CB⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, hl0Spec, hCar.1, ?_, hflSpec, hFv⟩
        simp only [huf, Bool.not_false, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, hCar.2⟩

private theorem matchAddMulAt_contract {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat}
    {d : AddMulDesc} {lay : AddMulLayout}
    (hm : matchAddMulAt fns fn slice liveIn hdr = some (d, lay)) :
    ∃ (off1 foldOff : Nat) (arch0 archF : AddMulMatchArch) (cLast : List Slot),
      AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff arch0 archF cLast := by
  unfold matchAddMulAt at hm; dsimp only at hm
  split at hm; · cases hm
  next hchk =>
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hchk
  have hnsPos : 0 < fn.numSlots.toNat := Nat.pos_of_ne_zero fun h => hchk (.inl (.inl h))
  have hnsLe : fn.numSlots.toNat ≤ 65536 := Nat.not_lt.mp fun h => hchk (.inl (.inr h))
  have hlvSz : liveIn.size = slice.size := Classical.not_not.mp fun h => hchk (.inr h)
  cases hl0 : matchLimb? slice hdr 0 none with
  | none => simp [hl0] at hm
  | some p0 =>
    rcases p0 with ⟨l0, off1, arch0⟩
    rw [hl0] at hm; dsimp only at hm
    split at hm
    · next res hr =>
      cases hm
      obtain ⟨foldOff, archF, cLast, hcon⟩ :=
        matchAddMulAt_tryKind_contract (unroll4 := true) hnsPos hnsLe hlvSz hl0 hr
      exact ⟨off1, foldOff, arch0, archF, cLast, hcon⟩
    · obtain ⟨foldOff, archF, cLast, hcon⟩ :=
        matchAddMulAt_tryKind_contract (unroll4 := false) hnsPos hnsLe hlvSz hl0 hm
      exact ⟨off1, foldOff, arch0, archF, cLast, hcon⟩

/-! ## 3c. Wave-5 Concrete VM Loop Simulation & Side-Table Soundness -/

private theorem frameLiveAgree_of_eq {ns : UInt16} {exitLive : Array Bool}
    {hiE hi' : ByteArray}
    (hszL : exitLive.size = ns.toNat)
    (hnsE : ns.toNat * 8 ≤ hiE.size) (hhiE : hiE.size < USize.size)
    (hns' : ns.toNat * 8 ≤ hi'.size) (hhi' : hi'.size < USize.size)
    (hagree : ∀ s : Slot, s.toNat < ns.toNat → exitLive.getD s.toNat false = true →
      getSlotD hiE s = getSlotD hi' s) :
    FrameLiveAgree ns exitLive hiE hi' := by
  refine ⟨hszL, hnsE, hhiE, hns', hhi', fun s hs hlv ha hb hza hzb => ?_⟩
  rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]
  exact (hagree s hs hlv).symm

private theorem limb_no_write {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {prevCarries : List Slot} {l : AddMulLimbLay}
    (hv : LimbValid ns d exitLive prevCarries l) {u : Slot}
    (hu : u = d.sIdx ∨ u = d.sLim ∨ u = d.sB ∨ u = d.sO ∨ u = d.sMul ∨
      (u ≠ d.sCarry ∧ exitLive.getD u.toNat false = true ∧ u ≠ d.sZero)) :
    ∀ s ∈ limbWrittenSlots d.isAddMul l, s ≠ u := by
  intro s hs hsu
  have hw := hv.wr_ok s hs
  subst hsu
  rcases hu with rfl | rfl | rfl | rfl | rfl | ⟨hc, hl, hz⟩
  · exact hw.2.1 rfl
  · exact hw.2.2.1 rfl
  · exact hw.2.2.2.1 rfl
  · exact hw.2.2.2.2.1 rfl
  · exact hw.2.2.2.2.2.1 rfl
  · rcases hw.2.2.2.2.2.2.2 with h1 | h2
    · exact hc h1
    · simp [h2] at hl

private theorem limbWrittenSlots_mem (isAddMul : Bool) (l : AddMulLimbLay) :
    (l.m ≠ 0 → l.jSlot ∈ limbWrittenSlots isAddMul l) ∧
    l.tmpIdx ∈ limbWrittenSlots isAddMul l ∧
    l.bAddr ∈ limbWrittenSlots isAddMul l ∧
    l.bVal ∈ limbWrittenSlots isAddMul l ∧
    l.lo ∈ limbWrittenSlots isAddMul l ∧
    l.hi ∈ limbWrittenSlots isAddMul l ∧
    l.loA ∈ limbWrittenSlots isAddMul l ∧
    l.cA ∈ limbWrittenSlots isAddMul l ∧
    l.dstAddr ∈ limbWrittenSlots isAddMul l ∧
    (isAddMul = true →
      l.ov ∈ limbWrittenSlots isAddMul l ∧
      l.sum ∈ limbWrittenSlots isAddMul l ∧
      l.cB ∈ limbWrittenSlots isAddMul l) := by
  unfold limbWrittenSlots
  refine ⟨fun hm => by simp [beq_false_of_ne hm],
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    fun had => by simp [had]⟩

private theorem limbStepBA_congr {isAddMul : Bool} {bPtr oPtr mul carry : UInt64}
    {j1 j2 : UInt64} {mem : ByteArray} {hsz : mem.size < USize.size} {hb1 hb2 ho1 ho2}
    (hj : j1 = j2) :
    limbStepBA isAddMul bPtr oPtr mul j1 carry mem hsz hb1 ho1 =
      limbStepBA isAddMul bPtr oPtr mul j2 carry mem hsz hb2 ho2 := by
  subst hj; rfl

private theorem limbCodeSpec_off_lt {slice : Array Instr}
    {sIdx sB sO sMul sZero sCarry : Slot} {isAddMul : Bool} {off nextOff : Nat}
    {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    (hc : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off nextOff l cinW? cinA cinB) :
    off < nextOff := by
  have hst := hc.store_eq
  by_cases hm : (!isAddMul) = true
  · simp only [hm, ↓reduceIte] at hst
    rcases hst with ⟨_, hnext, _⟩
    rw [hnext]; cases (l.m == 0) <;> cases l.zeroInitHere <;> simp <;> omega
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hst
    rcases hst with ⟨_, _, _, hnext⟩
    rw [hnext]; cases (l.m == 0) <;> cases l.zeroInitHere <;> simp <;> omega

private theorem limbStepBA_step_congr {isAddMul : Bool} {bPtr oPtr mul : UInt64}
    {j1 j2 c1 c2 : UInt64} {m1 m2 : ByteArray} {hz1 hz2 hb1 hb2 ho1 ho2}
    (hj : j1 = j2) (hc : c1 = c2) (hm : m1 = m2) :
    limbStepBA isAddMul bPtr oPtr mul j1 c1 m1 hz1 hb1 ho1 =
      limbStepBA isAddMul bPtr oPtr mul j2 c2 m2 hz2 hb2 ho2 := by
  subst hj hc hm; rfl

private theorem limbStepBA_fit (ptr j : UInt64) (m sz : Nat) (hsz : sz < USize.size)
    (hjm : j.toNat + m < 2 ^ 64) (hlim : ptr.toNat + (j.toNat + m + 1) * 8 ≤ sz) :
    (ptr + ((j + UInt64.ofNat m) <<< 3)).toUSize.toNat + 7 < sz := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hjN := u64_add_ofNat_toNat hjm
  rw [(ptr_off_eq ptr (j + UInt64.ofNat m) sz hsz (by rw [hjN]; omega)).2, hjN]
  omega

private theorem slotOkFast_eq_true {hi : ByteArray} (hhi : hi.size < USize.size) {s : Slot}
    (hok : Frame.SlotOk hi s) : slotOkFast hi hhi s = true := by
  unfold slotOkFast
  rw [decide_eq_true_eq, USize.lt_iff_toNat_lt]
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hszPow : USize.size = 2 ^ System.Platform.numBits := rfl
  have hsN : s.toNat * 8 + 7 < hi.size := hok
  have hltSz7 : 7 < USize.size := by rw [hszPow]; exact Nat.lt_of_lt_of_le (by decide) h32
  have hltSz8 : 8 < USize.size := by rw [hszPow]; exact Nat.lt_of_lt_of_le (by decide) h32
  have hltSzM : s.toNat * 8 < USize.size := by omega
  have h7 : (7 : USize).toNat = 7 := by
    change (USize.ofNat 7).toNat = 7
    rw [USize.toNat_ofNat', ← hszPow, Nat.mod_eq_of_lt hltSz7]
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat', ← hszPow, Nat.mod_eq_of_lt hltSz8]
  have hsUsz : s.toUSize.toNat = s.toNat := UInt16.toNat_toUSize s
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, hsUsz, h8, ← hszPow, Nat.mod_eq_of_lt hltSzM]
  have hszUsz : hi.usize.toNat = hi.size := by
    change (USize.ofNat hi.size).toNat = hi.size
    rw [USize.toNat_ofNat', ← hszPow, Nat.mod_eq_of_lt hhi]
  rw [USize.toNat_add, hmul, h7, ← hszPow, Nat.mod_eq_of_lt (by omega), hszUsz]
  exact hsN

/-! ## 3c. Machine-Generic Verified AddMul Loop Simulation -/

private structure AddMulMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (S M : Type) where
  pc : S → Nat
  mem : S → M
  get : S → Slot → UInt64
  inv : S → Prop
  metaEq : S → S → Prop
  meta_refl : ∀ s, metaEq s s
  meta_trans : ∀ {s0 s1 s2}, metaEq s0 s1 → metaEq s1 s2 → metaEq s0 s2
  Steps : S → S → Prop
  steps_trans : ∀ {s0 s1 s2}, Steps s0 s1 → Steps s1 s2 → Steps s0 s2
  rd8 : M → UInt64 → UInt64 → Prop
  wr8 : M → UInt64 → UInt64 → M → Prop
  step_addI : ∀ {k : Nat} {s : S} {d r : Slot} {imm : UInt64},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.addI d r imm 0xffffffffffffffff) →
    k + 1 < slice.size → d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d then get s r + imm else get s u
  step_shlI3 : ∀ {k : Nat} {s : S} {d r : Slot},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.shlI d r 3 0xffffffffffffffff) →
    k + 1 < slice.size → d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d then get s r <<< 3 else get s u
  step_addM : ∀ {k : Nat} {s : S} {d a b : Slot},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.addM d a b 0xffffffffffffffff) →
    k + 1 < slice.size → d.toNat < fn.numSlots.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d then get s a + get s b else get s u
  step_movI0 : ∀ {k : Nat} {s : S} {d : Slot},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.movI d 0) →
    k + 1 < slice.size → d.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d then 0 else get s u
  step_umulw : ∀ {k : Nat} {s : S} {d0 d1 a b : Slot},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff) →
    k + 1 < slice.size → d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u =
        if u = d1 then mulHi64 (get s a) (get s b)
        else if u = d0 then get s a * get s b
        else get s u
  step_addc : ∀ {k : Nat} {s : S} {d0 d1 a b c : Slot},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff) →
    k + 1 < slice.size → d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat → c.toNat < fn.numSlots.toNat →
    let p := evalAddc 64 0xffffffffffffffff (get s a) (get s b) (get s c)
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d1 then p.2 else if u = d0 then p.1 else get s u
  step_ld8 : ∀ {k : Nat} {s : S} {d a : Slot} {v : UInt64},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.ld8 d a 0xffffffffffffffff) →
    k + 1 < slice.size → d.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    rd8 (mem s) (get s a) v →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = d then v else get s u
  step_st8 : ∀ {k : Nat} {s : S} {v a : Slot} {m' : M},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.st8 v a) →
    k + 1 < slice.size → v.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    wr8 (mem s) (get s a) (get s v) m' →
    ∃ s', pc s' = fn.entry.toNat + (k + 1) ∧ Steps s s' ∧ mem s' = m' ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = get s u
  step_jult : ∀ {k : Nat} {s : S} {a b : Slot} {tgt : UInt32},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.jult a b tgt) →
    k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat →
    ∃ s', pc s' = fn.entry.toNat + (if get s a < get s b then tgt.toNat - fn.entry.toNat else k + 1) ∧
      Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧ ∀ u, get s' u = get s u
  step_incjlt : ∀ {k : Nat} {s : S} {i lim : Slot} {tgt : UInt32},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.incjlt i lim tgt) →
    k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    i.toNat < fn.numSlots.toNat → lim.toNat < fn.numSlots.toNat → i ≠ lim →
    ∃ s', pc s' = fn.entry.toNat + (if get s i + 1 < get s lim then tgt.toNat - fn.entry.toNat else k + 1) ∧
      Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧
      ∀ u, get s' u = if u = i then get s i + 1 else get s u
  step_jmp : ∀ {k : Nat} {s : S} {tgt : UInt32},
    inv s → pc s = fn.entry.toNat + k → slice[k]? = some (.jmp tgt) →
    fn.entry.toNat ≤ tgt.toNat →
    ∃ s', pc s' = fn.entry.toNat + (tgt.toNat - fn.entry.toNat) ∧
      Steps s s' ∧ mem s' = mem s ∧ inv s' ∧ metaEq s s' ∧ ∀ u, get s' u = get s u

private def MachStepMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool)
    (bPtr oPtr mul : UInt64) (m : M) (j carry : UInt64) (m' : M) (carry' : UInt64) : Prop :=
  ∃ bv : UInt64, rd8 m (bPtr + (j <<< 3)) bv ∧
    if isAddMul then
      ∃ ov : UInt64, rd8 m (oPtr + (j <<< 3)) ov ∧
        let st := addMul1Step bv ov mul carry
        wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2
    else
      let st := mul1Step bv mul carry
      wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2

private def MachRunMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool)
    (bPtr oPtr mul : UInt64) (m : M) : Nat → UInt64 → UInt64 → M → UInt64 → Prop
  | 0, _, carry, m', carry' => m' = m ∧ carry' = carry
  | n + 1, j, carry, m', carry' =>
    ∃ m1 c1, MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j carry m1 c1 ∧
      MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 n (j + 1) c1 m' carry'

private theorem machRunMem_1 {M : Type} {rd8 : M → UInt64 → UInt64 → Prop}
    {wr8 : M → UInt64 → UInt64 → M → Prop} {isAddMul : Bool}
    {bPtr oPtr mul : UInt64} {m m' : M} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m 1 j carry m' c') :
    MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j carry m' c' := by
  rcases h with ⟨m1, c1, hs, rfl, rfl⟩; exact hs

private theorem machRunMem_add {M : Type} {rd8 : M → UInt64 → UInt64 → Prop}
    {wr8 : M → UInt64 → UInt64 → M → Prop} {isAddMul : Bool}
    {bPtr oPtr mul : UInt64} {m m' : M} {k1 k2 : Nat} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m (k1 + k2) j carry m' c') :
    ∃ m1 c1, MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m k1 j carry m1 c1 ∧
      MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 k2 (j + UInt64.ofNat k1) c1 m' c' := by
  induction k1 generalizing m j carry with
  | zero => exact ⟨m, carry, ⟨rfl, rfl⟩, by simpa [UInt64.add_zero] using h⟩
  | succ k ih =>
    rw [show k + 1 + k2 = (k + k2) + 1 by omega] at h
    rcases h with ⟨m1, c1, hs1, hrem⟩
    obtain ⟨m2, c2, hrun1, hrun2⟩ := ih hrem
    have hadd : j + UInt64.ofNat (k + 1) = (j + 1) + UInt64.ofNat k := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat.inj
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      unfold UInt64.toNat UInt64.ofNat; dsimp only
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.add_comm 1 k]
    rw [hadd]
    exact ⟨m2, c2, ⟨m1, c1, hs1, hrun1⟩, hrun2⟩

private def LimbInvPres {S : Type} (get : S → Slot → UInt64) (d : AddMulDesc)
    (exitLive : Array Bool) (s0 s1 : S) (j lim bPtr oPtr mul : UInt64) : Prop :=
  get s1 d.sIdx = j ∧ get s1 d.sLim = lim ∧ get s1 d.sB = bPtr ∧
  get s1 d.sO = oPtr ∧ get s1 d.sMul = mul ∧
  (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true → u ≠ d.sZero →
    get s1 u = get s0 u)

private theorem invPres_upd1 {S : Type} {get : S → Slot → UInt64} {ns : Nat} {d : AddMulDesc}
    {exitLive : Array Bool} {prev : List Slot} {l : AddMulLimbLay} {s0 s1 s2 : S}
    {d' : Slot} {v j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l) (hm : d' ∈ limbWrittenSlots d.isAddMul l)
    (hget : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul := by
  have hok := hval.wr_ok d' hm
  refine ⟨?_, ?_, ?_, ?_, ?_, fun u huC hlv huZ => ?_⟩
  · rw [hget, if_neg' hok.2.1.symm, hp.1]
  · rw [hget, if_neg' hok.2.2.1.symm, hp.2.1]
  · rw [hget, if_neg' hok.2.2.2.1.symm, hp.2.2.1]
  · rw [hget, if_neg' hok.2.2.2.2.1.symm, hp.2.2.2.1]
  · rw [hget, if_neg' hok.2.2.2.2.2.1.symm, hp.2.2.2.2.1]
  · have hne : u ≠ d' := fun h => by
      rcases hok.2.2.2.2.2.2.2 with h1 | h2
      · exact huC (h.trans h1)
      · rw [h, h2] at hlv; cases hlv
    rw [hget, if_neg' hne, hp.2.2.2.2.2 u huC hlv huZ]
where
  if_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (hn : ¬p) :
      (if p then a else b) = b := by cases ‹Decidable p› <;> simp_all

private theorem invPres_upd2 {S : Type} {get : S → Slot → UInt64} {ns : Nat} {d : AddMulDesc}
    {exitLive : Array Bool} {prev : List Slot} {l : AddMulLimbLay} {s0 s1 s2 : S}
    {d0 d1 : Slot} {v0 v1 j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l)
    (hm0 : d0 ∈ limbWrittenSlots d.isAddMul l) (hm1 : d1 ∈ limbWrittenSlots d.isAddMul l)
    (hget : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul := by
  have h0 := hval.wr_ok d0 hm0
  have h1 := hval.wr_ok d1 hm1
  have hne2 : ∀ u, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
      ∀ s' ∈ limbWrittenSlots d.isAddMul l, u ≠ s' := fun u huC hlv s' hs' he => by
    rcases (hval.wr_ok s' hs').2.2.2.2.2.2.2 with hc | hd
    · exact huC (he.trans hc)
    · rw [he, hd] at hlv; cases hlv
  refine ⟨?_, ?_, ?_, ?_, ?_, fun u huC hlv huZ => ?_⟩
  · simp only [hget, h1.2.1.symm, h0.2.1.symm, ↓reduceIte, hp.1]
  · simp only [hget, h1.2.2.1.symm, h0.2.2.1.symm, ↓reduceIte, hp.2.1]
  · simp only [hget, h1.2.2.2.1.symm, h0.2.2.2.1.symm, ↓reduceIte, hp.2.2.1]
  · simp only [hget, h1.2.2.2.2.1.symm, h0.2.2.2.2.1.symm, ↓reduceIte, hp.2.2.2.1]
  · simp only [hget, h1.2.2.2.2.2.1.symm, h0.2.2.2.2.2.1.symm, ↓reduceIte, hp.2.2.2.2.1]
  · simp only [hget, hne2 u huC hlv d1 hm1, hne2 u huC hlv d0 hm0, ↓reduceIte,
      hp.2.2.2.2.2 u huC hlv huZ]

private theorem upd1_not_mem {S : Type} {get : S → Slot → UInt64} {prev : List Slot}
    {s0 s1 s2 : S} {d' : Slot} {v : UInt64}
    (hd : d' ∉ prev) (hget : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u := fun u hu => by
  have hne : u ≠ d' := fun h => hd (h ▸ hu)
  simp only [hget, hne, ↓reduceIte, hp u hu]

private theorem upd2_not_mem {S : Type} {get : S → Slot → UInt64} {prev : List Slot}
    {s0 s1 s2 : S} {d0 d1 : Slot} {v0 v1 : UInt64}
    (hd0 : d0 ∉ prev) (hd1 : d1 ∉ prev)
    (hget : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u := fun u hu => by
  have hn0 : u ≠ d0 := fun h => hd0 (h ▸ hu)
  have hn1 : u ≠ d1 := fun h => hd1 (h ▸ hu)
  simp only [hget, hn0, hn1, ↓reduceIte, hp u hu]

private theorem limb_mach_steps {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {exitLive : Array Bool} {prevCarries : List Slot} {d : AddMulDesc}
    {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    {s : S} {j lim bPtr oPtr mul carry hvPrev caPrev cbPrev carryNext : UInt64} {mNext : M}
    (hsIdx : d.sIdx.toNat < fn.numSlots.toNat) (hsB : d.sB.toNat < fn.numSlots.toNat)
    (hsO : d.sO.toNat < fn.numSlots.toNat) (hsMul : d.sMul.toNat < fn.numSlots.toNat)
    (hsZero : d.sZero.toNat < fn.numSlots.toNat) (hsCarry : d.sCarry.toNat < fn.numSlots.toNat)
    (hIdxNe : d.sIdx ≠ d.sLim ∧ d.sIdx ≠ d.sB ∧ d.sIdx ≠ d.sO ∧
      d.sIdx ≠ d.sMul ∧ d.sIdx ≠ d.sCarry ∧ d.sIdx ≠ d.sZero)
    (hZeroNe : d.hasZeroInit = true →
      d.sZero ≠ d.sLim ∧ d.sZero ≠ d.sB ∧ d.sZero ≠ d.sO ∧ d.sZero ≠ d.sMul)
    (hCarryNe : d.sCarry ≠ d.sIdx ∧ d.sCarry ≠ d.sLim ∧ d.sCarry ≠ d.sB ∧
      d.sCarry ≠ d.sO ∧ d.sCarry ≠ d.sMul ∧ d.sCarry ≠ d.sZero)
    (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
      off nextOff l cinW? cinA cinB)
    (hvalid : LimbValid fn.numSlots.toNat d exitLive prevCarries l)
    (hzimpl : l.zeroInitHere = true → d.hasZeroInit = true)
    (hmcond :
      if l.m == 0 then
        cinW? = none ∧ cinA = d.sZero ∧ cinB = d.sZero ∧ prevCarries = [d.sCarry] ∧
        hvPrev = mach.get s d.sCarry ∧ caPrev = 0 ∧ cbPrev = 0 ∧
        (l.zeroInitHere = true ∨ mach.get s d.sZero = 0)
      else
        ∃ wPrev, cinW? = some wPrev ∧ wPrev ∈ prevCarries ∧ cinA ∈ prevCarries ∧
          (d.isAddMul = true → cinB ∈ prevCarries) ∧
          (d.isAddMul = true → cinB = prevCarries.getD 2 d.sCarry) ∧
          wPrev.toNat < fn.numSlots.toNat ∧ cinA.toNat < fn.numSlots.toNat ∧
          (d.isAddMul = true → cinB.toNat < fn.numSlots.toNat) ∧
          hvPrev = mach.get s wPrev ∧ caPrev = mach.get s cinA ∧
          cbPrev = (if d.isAddMul then mach.get s cinB else 0) ∧
          l.zeroInitHere = false ∧ mach.get s d.sZero = 0)
    (hcaBnd : caPrev.toNat ≤ 1)
    (hcbBnd : d.isAddMul = true → cbPrev.toNat ≤ 1)
    (hcar : carry.toNat = hvPrev.toNat + caPrev.toNat + (if d.isAddMul then cbPrev.toNat else 0))
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + off) (hendLt : nextOff < slice.size)
    (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim)
    (hb : mach.get s d.sB = bPtr) (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
      (j + UInt64.ofNat l.m) carry mNext carryNext) :
    ∃ sE : S,
      mach.pc sE = fn.entry.toNat + nextOff ∧ mach.Steps s sE ∧
      mach.mem sE = mNext ∧ mach.inv sE ∧ mach.metaEq s sE ∧
      LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧
      mach.get sE d.sZero = 0 ∧
      (mach.get sE l.cA).toNat ≤ 1 ∧
      (d.isAddMul = true → (mach.get sE l.cB).toNat ≤ 1) ∧
      carryNext.toNat = (mach.get sE l.hi).toNat + (mach.get sE l.cA).toNat +
        (if d.isAddMul then (mach.get sE l.cB).toNat else 0) := by
  have hnextEq := hcode.nextOff_eq
  have hwrM := limbWrittenSlots_mem d.isAddMul l
  have htmpOk := hvalid.wr_ok _ hwrM.2.1
  have hbAddrOk := hvalid.wr_ok _ hwrM.2.2.1
  have hbValOk := hvalid.wr_ok _ hwrM.2.2.2.1
  have hloOk := hvalid.wr_ok _ hwrM.2.2.2.2.1
  have hhiOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.1
  have hloAOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.1
  have hcAOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.2.1
  have hdstOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.2.2.1
  let jCur := j + UInt64.ofNat l.m
  let off0 := if l.m == 0 then off else off + 1
  let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
  have hoffBnd : off0 + 1 < slice.size ∧ off0 + 2 < slice.size ∧ off0 + 3 < slice.size ∧
      off0 + 4 < slice.size ∧ off1 + 1 < slice.size ∧ off1 + 2 < slice.size ∧
      off1 + 3 < slice.size ∧ (d.isAddMul = true → off1 + 4 < slice.size ∧ off1 + 5 < slice.size) := by
    have hnx := hnextEq
    cases hm : (l.m == 0) <;> cases hz : l.zeroInitHere <;> cases ha : d.isAddMul <;>
      simp only [off0, off1, hm, hz, ha, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
        Bool.not_false] at hnx ⊢
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun h => False.elim h⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun h => False.elim h⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun h => False.elim h⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun h => False.elim h⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩⟩
  have hpres0 : LimbInvPres mach.get d exitLive s s j lim bPtr oPtr mul :=
    ⟨hj, hlim, hb, ho, hmul, fun _ _ _ _ => rfl⟩
  -- Step 1: jSlot / shlI
  have hstep1 : ∃ sA : S,
      mach.pc sA = fn.entry.toNat + (off0 + 1) ∧ mach.Steps s sA ∧
      mach.mem sA = mach.mem s ∧ mach.inv sA ∧ mach.metaEq s sA ∧
      mach.get sA l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sA j lim bPtr oPtr mul ∧
      mach.get sA d.sZero = mach.get s d.sZero ∧
      (∀ u ∈ prevCarries, mach.get sA u = mach.get s u) := by
    have hhdr := hcode.m_hdr; have hshl := hcode.shl_eq; dsimp only at hhdr hshl
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hhdr hshl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ :=
        mach.step_shlI3 hinv hpc (hhdr ▸ hshl) (by simp only [off0, hm0b, ↓reduceIte] at hoffBnd; exact hoffBnd.1) htmpOk.1 hsIdx
      have hpA := invPres_upd1 hvalid hwrM.2.1 hgA hpres0
      refine ⟨sA, by simp only [off0, hm0b, ↓reduceIte]; exact hpcA, hstA, hmA, hiA, hmtA, ?_, hpA, ?_,
        upd1_not_mem hvalid.tmp_ne hgA (fun _ _ => rfl)⟩
      · simp only [hgA, ↓reduceIte, hj, jCur, hm0]
        rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero]
      · simp only [hgA, htmpOk.2.2.2.2.2.2.1.symm, ↓reduceIte]
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hhdr hshl
      have hjOk := hvalid.wr_ok _ (hwrM.1 hm0)
      obtain ⟨s0, hpc0, hst0, hm0e, hi0, hmt0, hg0⟩ :=
        mach.step_addI hinv hpc hhdr.1 (by simp only [off0, hm0b, Bool.false_eq_true, ↓reduceIte] at hoffBnd; omega)
          hjOk.1 hsIdx
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ :=
        mach.step_shlI3 hi0 hpc0 hshl (by simp only [off0, hm0b, Bool.false_eq_true, ↓reduceIte] at hoffBnd; exact hoffBnd.1)
          htmpOk.1 hjOk.1
      have hpA := invPres_upd1 hvalid hwrM.2.1 hgA (invPres_upd1 hvalid (hwrM.1 hm0) hg0 hpres0)
      refine ⟨sA, by simp only [off0, hm0b, Bool.false_eq_true, ↓reduceIte]; exact hpcA,
        mach.steps_trans hst0 hstA, hmA.trans hm0e, hiA, mach.meta_trans hmt0 hmtA, ?_, hpA, ?_,
        upd1_not_mem hvalid.tmp_ne hgA (upd1_not_mem (hvalid.j_ok hm0) hg0 (fun _ _ => rfl))⟩
      · simp only [hgA, hg0, ↓reduceIte, hj, jCur]
      · simp only [hgA, hg0, htmpOk.2.2.2.2.2.2.1.symm, hjOk.2.2.2.2.2.2.1.symm, ↓reduceIte]
  obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hAtmp, hpA, hAz, hApc⟩ := hstep1
  rcases hstepM with ⟨bv, hbvRd, hstepM'⟩
  -- Step 2-4: addB -> ldB -> umulw
  have haddB := hcode.addB_eq; have hldB_c := hcode.ldB_eq; have humul_c := hcode.umul_eq
  dsimp only at haddB hldB_c humul_c
  obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ :=
    mach.step_addM hiA hpcA haddB hoffBnd.2.1 hbAddrOk.1
      (by cases l.addBComm <;> simp [htmpOk.1, hsB]) (by cases l.addBComm <;> simp [htmpOk.1, hsB])
  have hBbAddr : mach.get sB l.bAddr = bPtr + (jCur <<< 3) := by
    simp only [hgB, ↓reduceIte]
    cases l.addBComm
    · simp only [Bool.false_eq_true, ↓reduceIte, hpA.2.2.1, hAtmp]
    · simp only [↓reduceIte, hAtmp, hpA.2.2.1, UInt64.add_comm]
  obtain ⟨sC, hpcC, hstC, hmC, hiC, hmtC, hgC⟩ :=
    mach.step_ld8 hiB hpcB hldB_c hoffBnd.2.2.1 hbValOk.1 hbAddrOk.1
      (by rw [hmB, hmA, hBbAddr]; exact hbvRd)
  have hpC := invPres_upd1 hvalid hwrM.2.2.2.1 hgC (invPres_upd1 hvalid hwrM.2.2.1 hgB hpA)
  obtain ⟨sD, hpcD, hstD, hmD, hiD, hmtD, hgD⟩ :=
    mach.step_umulw hiC hpcC humul_c hoffBnd.2.2.2.1 hloOk.1 hhiOk.1
      (by cases l.mulComm <;> simp [hbValOk.1, hsMul]) (by cases l.mulComm <;> simp [hbValOk.1, hsMul])
  have hpD := invPres_upd2 hvalid hwrM.2.2.2.2.1 hwrM.2.2.2.2.2.1 hgD hpC
  have hCbVal : mach.get sC l.bVal = bv := by simp only [hgC, ↓reduceIte]
  have hCmul : mach.get sC d.sMul = mul := hpC.2.2.2.2.1
  let lo := bv * mul
  let hi := mulHi64 bv mul
  have hDlo : mach.get sD l.lo = lo := by
    simp only [hgD, hvalid.lo_hi_ne.1, ↓reduceIte]
    cases l.mulComm
    · simp only [Bool.false_eq_true, ↓reduceIte, hCbVal, hCmul, lo]
    · simp only [↓reduceIte, hCbVal, hCmul, lo, UInt64.mul_comm]
  have hDhi : mach.get sD l.hi = hi := by
    simp only [hgD, ↓reduceIte]
    cases l.mulComm
    · simp only [Bool.false_eq_true, ↓reduceIte, hCbVal, hCmul, hi]
    · simp only [↓reduceIte, hCbVal, hCmul, hi, mulHi64_comm]
  have hDtmp : mach.get sD l.tmpIdx = jCur <<< 3 := by
    simp only [hgD, hvalid.lo_hi_ne.2.2.2.2.symm, hvalid.lo_hi_ne.2.2.2.1.symm,
      hgC, hvalid.bVal_ne.2.symm, hgB, hvalid.bAddr_ne.2.symm, ↓reduceIte, hAtmp]
  have hDz : mach.get sD d.sZero = mach.get s d.sZero := by
    simp only [hgD, hhiOk.2.2.2.2.2.2.1.symm, hloOk.2.2.2.2.2.2.1.symm,
      hgC, hbValOk.2.2.2.2.2.2.1.symm, hgB, hbAddrOk.2.2.2.2.2.2.1.symm, ↓reduceIte, hAz]
  have hDpc := upd2_not_mem hvalid.lo_hi_ne.2.1 hvalid.lo_hi_ne.2.2.1 hgD
    (upd1_not_mem hvalid.bVal_ne.1 hgC (upd1_not_mem hvalid.bAddr_ne.1 hgB hApc))
  have hstAD := mach.steps_trans hstA (mach.steps_trans hstB (mach.steps_trans hstC hstD))
  have hmAD : mach.mem sD = mach.mem s := hmD.trans (hmC.trans (hmB.trans hmA))
  have hmtAD := mach.meta_trans hmtA (mach.meta_trans hmtB (mach.meta_trans hmtC hmtD))
  -- Step 5: optional zeroInit -> sE at off1
  have hstepZ : ∃ sE : S,
      mach.pc sE = fn.entry.toNat + off1 ∧ mach.Steps s sE ∧
      mach.mem sE = mach.mem s ∧ mach.inv sE ∧ mach.metaEq s sE ∧
      mach.get sE l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧
      mach.get sE d.sZero = 0 ∧ mach.get sE l.lo = lo ∧ mach.get sE l.hi = hi ∧
      mach.get sE (cinW?.getD d.sCarry) = hvPrev ∧ mach.get sE cinA = caPrev ∧
      (d.isAddMul = true → mach.get sE cinB = cbPrev) := by
    have hzc := hcode.zero_eq; dsimp only at hzc
    by_cases hzh : l.zeroInitHere = true
    · simp only [hzh, ↓reduceIte] at hzc
      have hm0b : (l.m == 0) = true := decide_eq_true hzc.1
      simp only [hm0b, ↓reduceIte] at hmcond
      rcases hmcond with ⟨rfl, rfl, rfl, rfl, rhv, rca, rcb, -⟩
      have hzn := hZeroNe (hzimpl hzh); have hzV := hvalid.z_ne hzh
      obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hgE⟩ :=
        mach.step_movI0 hiD hpcD (show slice[off0 + 4]? = some _ from hzc.2)
          (by dsimp only [off1] at hoffBnd; simp only [hzh, ↓reduceIte] at hoffBnd; omega) hsZero
      have hpE : LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul :=
        ⟨by simp [hgE, hIdxNe.2.2.2.2.2, hpD.1], by simp [hgE, hzn.1.symm, hpD.2.1],
         by simp [hgE, hzn.2.1.symm, hpD.2.2.1], by simp [hgE, hzn.2.2.1.symm, hpD.2.2.2.1],
         by simp [hgE, hzn.2.2.2.symm, hpD.2.2.2.2.1],
         fun u huC hlv huZ => by simp [hgE, huZ, hpD.2.2.2.2.2 u huC hlv huZ]⟩
      refine ⟨sE, by dsimp only [off1]; simp [hzh]; exact hpcE,
        mach.steps_trans hstAD hstE, hmE.trans hmAD, hiE, mach.meta_trans hmtAD hmtE,
        by simp [hgE, hzV.2.1.symm, hDtmp], hpE, by simp [hgE],
        by simp [hgE, hzV.2.2.1.symm, hDlo], by simp [hgE, hzV.2.2.2.symm, hDhi],
        by simp [Option.getD, hgE, hCarryNe.2.2.2.2.2, hDpc d.sCarry (by simp), rhv],
        by simp [hgE, rca], fun _ => by simp [hgE, rcb]⟩
    · have hzhF : l.zeroInitHere = false := Bool.eq_false_iff.mpr hzh
      have hpcE : mach.pc sD = fn.entry.toNat + off1 := by dsimp only [off1]; simp [hzhF, hpcD]
      by_cases hm0 : l.m = 0
      · have hm0b : (l.m == 0) = true := decide_eq_true hm0
        simp only [hm0b, ↓reduceIte] at hmcond
        rcases hmcond with ⟨rfl, rfl, rfl, rfl, rhv, rca, rcb, hzOr⟩
        rcases hzOr with hbad | hzEq
        · rw [hbad] at hzhF; cases hzhF
        · exact ⟨sD, hpcE, hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, by rw [hDz, hzEq], hDlo, hDhi,
            by simp [Option.getD, hDpc d.sCarry (by simp), rhv], by rw [rca, hDz, hzEq],
            fun _ => by rw [rcb, hDz, hzEq]⟩
      · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
        simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hmcond
        rcases hmcond with ⟨wPrev, rcW, hwIn, haIn, hbIn, _, _, _, _, rhv, rca, rcb, _, hzEq⟩
        exact ⟨sD, hpcE, hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, by rw [hDz, hzEq], hDlo, hDhi,
          by simp [rcW, Option.getD, hDpc wPrev hwIn, rhv], (hDpc cinA haIn).trans rca.symm,
          fun hT => by rw [hDpc cinB (hbIn hT), rcb]; simp [hT]⟩
  obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hEtmp, hpE, hEz, hElo, hEhi, hEw, hEa, hEbPrev⟩ := hstepZ
  have hcwDef : ∀ o : Option Slot,
      (match o with | none => d.sCarry | some w => w) = o.getD d.sCarry := fun o => by cases o <;> rfl
  have hcwIn : (cinW?.getD d.sCarry).toNat < fn.numSlots.toNat := by
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hmcond
      rcases hmcond with ⟨rfl, _⟩; exact hsCarry
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, rfl, _, _, _, _, hwLt, _⟩; exact hwLt
  have hcaIn : cinA.toNat < fn.numSlots.toNat := by
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, rfl, _⟩; exact hsZero
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, _, _, _, _, _, _, haLt, _⟩; exact haLt
  have hcbIn : d.isAddMul = true → cinB.toNat < fn.numSlots.toNat := by
    intro haddT
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, _, rfl, _⟩; exact hsZero
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, _, _, _, _, _, _, _, hbLt, _⟩; exact hbLt haddT
  have hcbNe : d.isAddMul = true → ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠ cinB := by
    intro haddT
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, _, rfl, _⟩
      exact fun s' hs' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · exact hloAOk.2.2.2.2.2.2.1
        · exact hcAOk.2.2.2.2.2.2.1
        · exact hdstOk.2.2.2.2.2.2.1
        · exact (hvalid.wr_ok _ (hwrM.2.2.2.2.2.2.2.2.2 haddT).1).2.2.2.2.2.2.1
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨_, _, _, _, _, hcBeq, _⟩
      have haNe := hvalid.addcA_ne.2.2.2.2.2 haddT hm0
      have hdNe := hvalid.dst_ne.2.2.2 haddT hm0
      have hoNe := (hvalid.addmul_ne haddT).2.2.2.2.1 hm0
      rw [← hcBeq haddT] at haNe hdNe hoNe
      intro s' hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact haNe.1
      · exact haNe.2
      · exact hdNe
      · exact hoNe
  -- Step 6: addcA -> sF at off1 + 1
  have haddcA_c := hcode.addcA_eq; dsimp only at haddcA_c
  rw [hcwDef cinW?] at haddcA_c
  let pA := evalAddc 64 0xffffffffffffffff lo hvPrev caPrev
  obtain ⟨sF, hpcF, hstF, hmF, hiF, hmtF, hgF⟩ :=
    mach.step_addc hiE hpcE haddcA_c hoffBnd.2.2.2.2.1 hloAOk.1 hcAOk.1
      (by cases l.addcAComm <;> simp [hloOk.1, hcwIn])
      (by cases l.addcAComm <;> simp [hloOk.1, hcwIn]) hcaIn
  have hpF := invPres_upd2 hvalid hwrM.2.2.2.2.2.2.1 hwrM.2.2.2.2.2.2.2.1 hgF hpE
  have hpAEq : evalAddc 64 0xffffffffffffffff
      (mach.get sE (if l.addcAComm then cinW?.getD d.sCarry else l.lo))
      (mach.get sE (if l.addcAComm then l.lo else cinW?.getD d.sCarry))
      (mach.get sE cinA) = pA := by
    dsimp only [pA]; rw [hEa]
    cases l.addcAComm
    · simp only [Bool.false_eq_true, ↓reduceIte, hElo, hEw]
    · simp only [↓reduceIte, hElo, hEw]; exact evalAddc64_comm hvPrev lo caPrev
  have hFloA : mach.get sF l.loA = pA.1 := by
    simp only [hgF, hvalid.addcA_ne.1, ↓reduceIte, hpAEq]
  have hFcA : mach.get sF l.cA = pA.2 := by simp only [hgF, ↓reduceIte, hpAEq]
  have hFhi : mach.get sF l.hi = hi := by
    simp only [hgF, hvalid.addcA_ne.2.2.2.2.1.symm, hvalid.addcA_ne.2.2.2.1.symm, ↓reduceIte, hEhi]
  have hFtmp : mach.get sF l.tmpIdx = jCur <<< 3 := by
    simp only [hgF, hvalid.addcA_ne.2.2.1.symm, hvalid.addcA_ne.2.1.symm, ↓reduceIte, hEtmp]
  have hFz : mach.get sF d.sZero = 0 := by
    simp only [hgF, hcAOk.2.2.2.2.2.2.1.symm, hloAOk.2.2.2.2.2.2.1.symm, ↓reduceIte, hEz]
  have hFbPrevF : d.isAddMul = true → mach.get sF cinB = cbPrev := fun hT => by
    have hne := hcbNe hT
    have h1 : cinB ≠ l.cA := (hne l.cA (by simp)).symm
    have h2 : cinB ≠ l.loA := (hne l.loA (by simp)).symm
    simp only [hgF, h1, h2, ↓reduceIte, hEbPrev hT]
  -- Step 7: addO -> sG at off1 + 2
  have haddO_c := hcode.addO_eq; dsimp only at haddO_c
  obtain ⟨sG, hpcG, hstG, hmG, hiG, hmtG, hgG⟩ :=
    mach.step_addM hiF hpcF haddO_c hoffBnd.2.2.2.2.2.1 hdstOk.1
      (by cases l.addOComm <;> simp [htmpOk.1, hsO])
      (by cases l.addOComm <;> simp [htmpOk.1, hsO])
  have hpG := invPres_upd1 hvalid hwrM.2.2.2.2.2.2.2.2.1 hgG hpF
  have hGdst : mach.get sG l.dstAddr = oPtr + (jCur <<< 3) := by
    simp only [hgG, ↓reduceIte]
    cases l.addOComm
    · simp only [Bool.false_eq_true, ↓reduceIte, hpF.2.2.2.1, hFtmp]
    · simp only [↓reduceIte, hFtmp, hpF.2.2.2.1, UInt64.add_comm]
  have hGloA : mach.get sG l.loA = pA.1 := by
    simp only [hgG, hvalid.dst_ne.1.symm, ↓reduceIte, hFloA]
  have hGcA : mach.get sG l.cA = pA.2 := by
    simp only [hgG, hvalid.dst_ne.2.2.1.symm, ↓reduceIte, hFcA]
  have hGhi : mach.get sG l.hi = hi := by
    simp only [hgG, hvalid.dst_ne.2.1.symm, ↓reduceIte, hFhi]
  have hGz : mach.get sG d.sZero = 0 := by
    simp only [hgG, hdstOk.2.2.2.2.2.2.1.symm, ↓reduceIte, hFz]
  have hstEG := mach.steps_trans hstE (mach.steps_trans hstF hstG)
  have hmEG : mach.mem sG = mach.mem s := hmG.trans (hmF.trans hmE)
  have hmtEG := mach.meta_trans hmtE (mach.meta_trans hmtF hmtG)
  -- Step 8: store / addmul path
  have hstore := hcode.store_eq; dsimp only at hstore
  by_cases hadd : d.isAddMul = true
  · simp only [hadd, ↓reduceIte] at hstepM'
    simp only [hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstore
    rcases hstepM' with ⟨ov, hovRd, hwrO, hcarN⟩
    rcases hstore with ⟨hldO_c, haddcB_c, hstO_c, hnx⟩
    have hbn := hoffBnd.2.2.2.2.2.2.2 hadd
    have hwrAm := hwrM.2.2.2.2.2.2.2.2.2 hadd
    have hovOk := hvalid.wr_ok _ hwrAm.1
    have hsumOk := hvalid.wr_ok _ hwrAm.2.1
    have hcBOk := hvalid.wr_ok _ hwrAm.2.2
    have hamNe := hvalid.addmul_ne hadd
    have hcbBndT := hcbBnd hadd
    have hFbPrevG : mach.get sG cinB = cbPrev := by
      have hne := (hcbNe hadd l.dstAddr (by simp)).symm
      simp only [hgG, hne, ↓reduceIte, hFbPrevF hadd]
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ :=
      mach.step_ld8 hiG hpcG hldO_c hoffBnd.2.2.2.2.2.2.1 hovOk.1 hdstOk.1
        (by rw [hmEG, hGdst]; exact hovRd)
    have hpH := invPres_upd1 hvalid hwrAm.1 hgH hpG
    have hHdst : mach.get sH l.dstAddr = oPtr + (jCur <<< 3) := by
      simp only [hgH, hamNe.1.symm, ↓reduceIte, hGdst]
    have hHloA : mach.get sH l.loA = pA.1 := by
      simp only [hgH, hamNe.2.1.symm, ↓reduceIte, hGloA]
    have hHhi : mach.get sH l.hi = hi := by
      simp only [hgH, hamNe.2.2.1.symm, ↓reduceIte, hGhi]
    have hHcA : mach.get sH l.cA = pA.2 := by
      simp only [hgH, hamNe.2.2.2.1.symm, ↓reduceIte, hGcA]
    have hHz : mach.get sH d.sZero = 0 := by
      simp only [hgH, hovOk.2.2.2.2.2.2.1.symm, ↓reduceIte, hGz]
    have hHov : mach.get sH l.ov = ov := by simp only [hgH, ↓reduceIte]
    have hHbPrev : mach.get sH cinB = cbPrev := by
      have hne := (hcbNe hadd l.ov (by simp)).symm
      simp only [hgH, hne, ↓reduceIte, hFbPrevG]
    let pB := evalAddc 64 0xffffffffffffffff ov pA.1 cbPrev
    obtain ⟨sI, hpcI, hstI, hmI, hiI, hmtI, hgI⟩ :=
      mach.step_addc hiH hpcH haddcB_c hbn.1 hsumOk.1 hcBOk.1
        (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1])
        (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1]) (hcbIn hadd)
    have hpI := invPres_upd2 hvalid hwrAm.2.1 hwrAm.2.2 hgI hpH
    have hpBEq : evalAddc 64 0xffffffffffffffff
        (mach.get sH (if l.addcBComm then l.loA else l.ov))
        (mach.get sH (if l.addcBComm then l.ov else l.loA))
        (mach.get sH cinB) = pB := by
      dsimp only [pB]; rw [hHbPrev]
      cases l.addcBComm
      · simp only [Bool.false_eq_true, ↓reduceIte, hHov, hHloA]
      · simp only [↓reduceIte, hHov, hHloA]; exact evalAddc64_comm pA.1 ov cbPrev
    have hIsum : mach.get sI l.sum = pB.1 := by
      simp only [hgI, hamNe.2.2.2.2.2.1, ↓reduceIte, hpBEq]
    have hIcB : mach.get sI l.cB = pB.2 := by simp only [hgI, ↓reduceIte, hpBEq]
    have hIdst : mach.get sI l.dstAddr = oPtr + (jCur <<< 3) := by
      simp only [hgI, hamNe.2.2.2.2.2.2.2.1.symm, hamNe.2.2.2.2.2.2.1.symm, ↓reduceIte, hHdst]
    have hIhi : mach.get sI l.hi = hi := by
      simp only [hgI, hamNe.2.2.2.2.2.2.2.2.2.1.symm, hamNe.2.2.2.2.2.2.2.2.1.symm, ↓reduceIte, hHhi]
    have hIcA : mach.get sI l.cA = pA.2 := by
      simp only [hgI, hamNe.2.2.2.2.2.2.2.2.2.2.2.symm, hamNe.2.2.2.2.2.2.2.2.2.2.1.symm,
        ↓reduceIte, hHcA]
    have hIz : mach.get sI d.sZero = 0 := by
      simp only [hgI, hcBOk.2.2.2.2.2.2.1.symm, hsumOk.2.2.2.2.2.2.1.symm, ↓reduceIte, hHz]
    have hsplit := addMul1Step_split hcaBnd hcbBndT (bv := bv) (ov := ov) (mul := mul)
      (by simpa [hadd] using hcar)
    have hstE_I := mach.steps_trans hstEG (mach.steps_trans hstH hstI)
    have hmEI : mach.mem sI = mach.mem s := hmI.trans (hmH.trans hmEG)
    have hmtEI := mach.meta_trans hmtEG (mach.meta_trans hmtH hmtI)
    obtain ⟨sJ, hpcJ, hstJ, hmJ, hiJ, hmtJ, hgJ⟩ :=
      mach.step_st8 hiI hpcI hstO_c hbn.2 hsumOk.1 hdstOk.1
        (by rw [hmEI, hIdst, hIsum, hsplit.1]; exact hwrO)
    have hpcJ' : mach.pc sJ = fn.entry.toNat + nextOff := by rw [hnx]; exact hpcJ
    have hpJ : LimbInvPres mach.get d exitLive s sJ j lim bPtr oPtr mul :=
      ⟨by rw [hgJ]; exact hpI.1,
       by rw [hgJ]; exact hpI.2.1, by rw [hgJ]; exact hpI.2.2.1,
       by rw [hgJ]; exact hpI.2.2.2.1, by rw [hgJ]; exact hpI.2.2.2.2.1,
       fun u huC hlv huZ => by rw [hgJ]; exact hpI.2.2.2.2.2 u huC hlv huZ⟩
    refine ⟨sJ, hpcJ', mach.steps_trans hstE_I hstJ, hmJ, hiJ, mach.meta_trans hmtEI hmtJ,
      hpJ, by rw [hgJ]; exact hIz,
      by rw [hgJ, hIcA]; exact hsplit.2.1,
      fun _ => by rw [hgJ, hIcB]; exact hsplit.2.2.1,
      by have hJhi : mach.get sJ l.hi = hi := by rw [hgJ, hIhi]
         have hJcA : mach.get sJ l.cA = pA.2 := by rw [hgJ, hIcA]
         have hJcB : mach.get sJ l.cB = pB.2 := by rw [hgJ, hIcB]
         rw [hcarN, hJhi, hJcA, hJcB, hadd]; simp [hsplit.2.2.2]; rfl⟩
  · have haddF : d.isAddMul = false := Bool.eq_false_iff.mpr hadd
    simp only [haddF, Bool.false_eq_true, ↓reduceIte] at hstepM'
    simp only [haddF, Bool.not_false, ↓reduceIte] at hstore
    rcases hstepM' with ⟨hwrO, hcarN⟩
    rcases hstore with ⟨hstO_c, hnx, hcBeq⟩
    have hsplit := mul1Step_split hcaBnd (bv := bv) (mul := mul) (by simpa [haddF] using hcar)
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ :=
      mach.step_st8 hiG hpcG hstO_c hoffBnd.2.2.2.2.2.2.1 hloAOk.1 hdstOk.1
        (by rw [hmEG, hGdst, hGloA, hsplit.1]; exact hwrO)
    have hpcH' : mach.pc sH = fn.entry.toNat + nextOff := by rw [hnx]; exact hpcH
    have hpH : LimbInvPres mach.get d exitLive s sH j lim bPtr oPtr mul :=
      ⟨by rw [hgH]; exact hpG.1, by rw [hgH]; exact hpG.2.1, by rw [hgH]; exact hpG.2.2.1,
       by rw [hgH]; exact hpG.2.2.2.1, by rw [hgH]; exact hpG.2.2.2.2.1,
       fun u huC hlv huZ => by rw [hgH]; exact hpG.2.2.2.2.2 u huC hlv huZ⟩
    refine ⟨sH, hpcH', mach.steps_trans hstEG hstH, hmH, hiH, mach.meta_trans hmtEG hmtH,
      hpH, by rw [hgH]; exact hGz,
      by rw [hgH, hGcA]; exact hsplit.2.1,
      fun h => absurd h hadd,
      by have hHhi : mach.get sH l.hi = hi := by rw [hgH, hGhi]
         have hHcA : mach.get sH l.cA = pA.2 := by rw [hgH, hGcA]
         rw [hcarN, hHhi, hHcA, haddF]; simp [hsplit.2.2]; rfl⟩


private theorem fold_lt_slice {fnEntry hdr foldOff : Nat} {slice : Array Instr}
    {arch : AddMulMatchArch} {unroll4 : Bool} {sLim tFold deadC1 deadC2 : Slot}
    {foldCarrySwap fold1Comm fold2Comm : Bool} {bodyLen exitOff : Nat} {hasJmp : Bool}
    (hhl : hdr < foldOff) (haddF : arch.isAddMul = arch.isAddMul)
    (hfl : FoldLatchSpec fnEntry slice hdr foldOff arch unroll4 sLim tFold deadC1 deadC2
      foldCarrySwap fold1Comm fold2Comm bodyLen exitOff hasJmp) :
    foldOff + (if arch.isAddMul then 2 else 1) < slice.size ∧
    (foldOff + (if arch.isAddMul then 2 else 1)) + (if unroll4 then 2 else 1) < slice.size := by
  have _ := haddF
  have hl := hfl.latch_eq
  have he := hfl.exit_eq
  dsimp only at hl he
  have haLt : hdr + bodyLen < slice.size := by
    by_cases hj : hasJmp = true
    · simp only [hj, ↓reduceIte] at he
      exact lt_size_of_getElem?_some he.2.choose_spec.2.2.2
    · have hjf : hasJmp = false := Bool.eq_false_iff.mpr hj
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at he
      exact he.2.1
  by_cases ha : arch.isAddMul = true <;> by_cases hu : unroll4 = true <;>
    simp only [ha, hu, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;>
    omega

private theorem fold_mach_steps {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
    {hdr foldOff : Nat} {archF : AddMulMatchArch} {cLast : List Slot} {s : S} {carryOut : UInt64}
    (harch : archF.sIdx = d.sIdx ∧ archF.sB = d.sB ∧ archF.sO = d.sO ∧
      archF.sMul = d.sMul ∧ archF.sCarry = d.sCarry ∧ archF.sZero = d.sZero ∧
      archF.isAddMul = d.isAddMul ∧ archF.hasZeroInit = d.hasZeroInit)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim
      lay.tFold lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm
      lay.loopBodyLen d.exitOff lay.hasJmp)
    (hFv : FoldValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) cLast lay)
    (hsCarryLt : d.sCarry.toNat < fn.numSlots.toNat)
    (hsZeroLt : d.sZero.toNat < fn.numSlots.toNat)
    (hsCarryNotInv : slotNotInv d d.sCarry)
    (hhiLt : archF.hiPrev.toNat < fn.numSlots.toNat)
    (hcALt : archF.cAPrev.toNat < fn.numSlots.toNat)
    (hcBLt : d.isAddMul = true → archF.cBPrev.toNat < fn.numSlots.toNat)
    (hc2Eq : d.isAddMul = true →
      (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev))
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + foldOff)
    (hfBnd : foldOff + (if d.isAddMul then 2 else 1) < slice.size)
    (hsz0 : mach.get s d.sZero = 0)
    (hcaBnd : (mach.get s archF.cAPrev).toNat ≤ 1)
    (hcbBnd : d.isAddMul = true → (mach.get s archF.cBPrev).toNat ≤ 1)
    (hcar : carryOut.toNat = (mach.get s archF.hiPrev).toNat + (mach.get s archF.cAPrev).toNat +
      (if d.isAddMul then (mach.get s archF.cBPrev).toNat else 0)) :
    ∃ s' : S,
      mach.pc s' = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1) ∧
      mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.get s' d.sCarry = carryOut ∧ mach.get s' d.sZero = 0 ∧
      mach.get s' d.sIdx = mach.get s d.sIdx ∧ mach.get s' d.sLim = mach.get s d.sLim ∧
      mach.get s' d.sB = mach.get s d.sB ∧ mach.get s' d.sO = mach.get s d.sO ∧
      mach.get s' d.sMul = mach.get s d.sMul ∧
      (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
        u ≠ d.sZero → mach.get s' u = mach.get s u) := by
  have hfe := hfl.fold_eq; have hok := hFv.ok; dsimp only at hfe hok
  rw [harch.2.2.2.2.1, harch.2.2.2.2.2.1, harch.2.2.2.2.2.2.1] at hfe
  by_cases had : d.isAddMul = true
  · simp only [had, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨htLt, hd1Lt, hd2Lt, hd1Nt, htNc2, hd1Nc2, htNinv, hd1Ninv, hd2Nc, hd2Ninv,
      _, hd1Dead, hd2Dead⟩
    have hc2s := hc2Eq had
    rw [hc2s] at htNc2 hd1Nc2
    have hc1Lt : (if lay.foldCarrySwap then archF.cBPrev else archF.cAPrev).toNat < fn.numSlots.toNat := by
      cases lay.foldCarrySwap <;> simp [hcALt, hcBLt had]
    have hc2Lt : (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev).toNat < fn.numSlots.toNat := by
      cases lay.foldCarrySwap <;> simp [hcALt, hcBLt had]
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ :=
      mach.step_addc hinv hpc hfe.2.1 (by omega) htLt hd1Lt
        (by cases lay.fold1Comm <;> simp [hhiLt, hsZeroLt])
        (by cases lay.fold1Comm <;> simp [hhiLt, hsZeroLt]) hc1Lt
    have hs1z : mach.get s1 d.sZero = 0 := by
      simp only [hg1, hd1Ninv.2.2.2.2.2.symm, htNinv.2.2.2.2.2.symm, ↓reduceIte, hsz0]
    have hs1c2 : mach.get s1 (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) =
        mach.get s (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) := by
      simp only [hg1, hd1Nc2.symm, htNc2.symm, ↓reduceIte]
    let c1 := mach.get s (if lay.foldCarrySwap then archF.cBPrev else archF.cAPrev)
    let c2 := mach.get s (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)
    have htf1 : mach.get s1 lay.tFold =
        (evalAddc 64 0xffffffffffffffff (mach.get s archF.hiPrev) 0 c1).1 := by
      simp only [hg1, hd1Nt.symm, ↓reduceIte]
      cases lay.fold1Comm
      · simp only [Bool.false_eq_true, ↓reduceIte, hsz0]; rfl
      · simp only [↓reduceIte, hsz0]; exact congrArg Prod.fst (evalAddc64_comm 0 _ c1)
    obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ :=
      mach.step_addc hi1 hpc1 hfe.2.2 hfBnd hsCarryLt hd2Lt
        (by cases lay.fold2Comm <;> simp [htLt, hsZeroLt])
        (by cases lay.fold2Comm <;> simp [htLt, hsZeroLt]) hc2Lt
    have hc1Bnd : c1.toNat ≤ 1 := by
      cases hsw : lay.foldCarrySwap
      · simp only [c1, hsw, Bool.false_eq_true, ↓reduceIte]; exact hcaBnd
      · simp only [c1, hsw, ↓reduceIte]; exact hcbBnd had
    have hc2Bnd : c2.toNat ≤ 1 := by
      cases hsw : lay.foldCarrySwap
      · simp only [c2, hsw, Bool.false_eq_true, ↓reduceIte]; exact hcbBnd had
      · simp only [c2, hsw, ↓reduceIte]; exact hcaBnd
    have hcarSwap : carryOut.toNat = (mach.get s archF.hiPrev).toNat + c1.toNat + c2.toNat := by
      cases hsw : lay.foldCarrySwap <;> simp only [c1, c2, hsw, ↓reduceIte, Bool.false_eq_true] <;>
        (rw [hcar]; simp [had]; try omega)
    have hs2c : mach.get s2 d.sCarry = carryOut := by
      simp only [hg2, hd2Nc.symm, ↓reduceIte]
      have hf2eq : (evalAddc 64 0xffffffffffffffff
          (mach.get s1 (if lay.fold2Comm then d.sZero else lay.tFold))
          (mach.get s1 (if lay.fold2Comm then lay.tFold else d.sZero))
          (mach.get s1 (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev))).1 =
          (evalAddc 64 0xffffffffffffffff (mach.get s1 lay.tFold) 0 c2).1 := by
        rw [hs1c2]
        cases lay.fold2Comm
        · simp only [Bool.false_eq_true, ↓reduceIte, hs1z]; rfl
        · simp only [↓reduceIte, hs1z]; exact congrArg Prod.fst (evalAddc64_comm 0 _ c2)
      rw [hf2eq, htf1]
      exact fold2_exact hc1Bnd hc2Bnd hcarSwap
    refine ⟨s2, by simpa [had] using hpc2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2,
      mach.meta_trans hmt1 hmt2, hs2c,
      by simp [hg2, hd2Ninv.2.2.2.2.2.symm, hsCarryNotInv.2.2.2.2.2.symm, hs1z],
      by simp [hg2, hd2Ninv.1.symm, hsCarryNotInv.1.symm, hg1, hd1Ninv.1.symm, htNinv.1.symm],
      by simp [hg2, hd2Ninv.2.1.symm, hsCarryNotInv.2.1.symm, hg1, hd1Ninv.2.1.symm, htNinv.2.1.symm],
      by simp [hg2, hd2Ninv.2.2.1.symm, hsCarryNotInv.2.2.1.symm, hg1, hd1Ninv.2.2.1.symm, htNinv.2.2.1.symm],
      by simp [hg2, hd2Ninv.2.2.2.1.symm, hsCarryNotInv.2.2.2.1.symm, hg1, hd1Ninv.2.2.2.1.symm, htNinv.2.2.2.1.symm],
      by simp [hg2, hd2Ninv.2.2.2.2.1.symm, hsCarryNotInv.2.2.2.2.1.symm, hg1, hd1Ninv.2.2.2.2.1.symm, htNinv.2.2.2.2.1.symm],
      fun u huC hlv _ => ?_⟩
    have hu2 : u ≠ lay.deadC2 := fun h => by rw [h, hd2Dead] at hlv; cases hlv
    have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
    have hut : u ≠ lay.tFold := fun h => by
      rcases ‹lay.tFold = d.sCarry ∨ (liveIn.getD d.exitOff #[]).getD lay.tFold.toNat false = false› with htf | htd
      · exact huC (h.trans htf)
      · rw [h, htd] at hlv; cases hlv
    simp only [hg2, hu2, huC, ↓reduceIte, hg1, hu1, hut]
  · have hadf : d.isAddMul = false := Bool.eq_false_iff.mpr had
    simp only [hadf, Bool.not_false, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨hd1Lt, hd1Nc, hd1Ninv, hd1Dead⟩
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ :=
      mach.step_addc hinv hpc hfe.2 hfBnd hsCarryLt hd1Lt
        (by cases lay.fold1Comm <;> simp [hhiLt, hsZeroLt])
        (by cases lay.fold1Comm <;> simp [hhiLt, hsZeroLt]) hcALt
    have hs1c : mach.get s1 d.sCarry = carryOut := by
      simp only [hg1, hd1Nc.symm, ↓reduceIte]
      have hf1eq : (evalAddc 64 0xffffffffffffffff
          (mach.get s (if lay.fold1Comm then d.sZero else archF.hiPrev))
          (mach.get s (if lay.fold1Comm then archF.hiPrev else d.sZero))
          (mach.get s archF.cAPrev)).1 =
          (evalAddc 64 0xffffffffffffffff (mach.get s archF.hiPrev) 0 (mach.get s archF.cAPrev)).1 := by
        cases lay.fold1Comm
        · simp only [Bool.false_eq_true, ↓reduceIte, hsz0]
        · simp only [↓reduceIte, hsz0]; exact congrArg Prod.fst (evalAddc64_comm 0 _ _)
      rw [hf1eq]
      exact fold1_exact hcaBnd (by rw [hcar, hadf]; simp)
    refine ⟨s1, by simpa [hadf] using hpc1, hst1, hm1, hi1, hmt1, hs1c,
      by simp [hg1, hd1Ninv.2.2.2.2.2.symm, hsCarryNotInv.2.2.2.2.2.symm, hsz0],
      by simp [hg1, hd1Ninv.1.symm, hsCarryNotInv.1.symm],
      by simp [hg1, hd1Ninv.2.1.symm, hsCarryNotInv.2.1.symm],
      by simp [hg1, hd1Ninv.2.2.1.symm, hsCarryNotInv.2.2.1.symm],
      by simp [hg1, hd1Ninv.2.2.2.1.symm, hsCarryNotInv.2.2.2.1.symm],
      by simp [hg1, hd1Ninv.2.2.2.2.1.symm, hsCarryNotInv.2.2.2.2.1.symm],
      fun u huC hlv _ => by
        have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
        simp only [hg1, hu1, huC, ↓reduceIte]⟩

private theorem latch_mach_step {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {d : AddMulDesc} {lay : AddMulLayout} {hdr foldOff : Nat} {archF : AddMulMatchArch} {s : S}
    (harch : archF.sIdx = d.sIdx ∧ archF.isAddMul = d.isAddMul)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim
      lay.tFold lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm
      lay.loopBodyLen d.exitOff lay.hasJmp)
    (hsIdxLt : d.sIdx.toNat < fn.numSlots.toNat)
    (hsLimLt : d.sLim.toNat < fn.numSlots.toNat)
    (hsIdxNeLim : d.sIdx ≠ d.sLim)
    (hhdrLtFold : hdr < foldOff)
    (hinv : mach.inv s)
    (hpc : mach.pc s = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1))
    (hlBnd : (foldOff + if d.isAddMul then 2 else 1) + (if d.unroll4 then 2 else 1) < slice.size) :
    let jNext := mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1)
    ∃ s' : S,
      mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.pc s' = fn.entry.toNat + (if jNext < mach.get s d.sLim then hdr else d.exitOff) ∧
      (∀ u : Slot, mach.get s' u = if u = d.sIdx then jNext else mach.get s u) := by
  dsimp only
  let latchOff := if !archF.isAddMul then foldOff + 1 else foldOff + 2
  let afterOff := latchOff + if d.unroll4 then 2 else 1
  have hfoldPlus : foldOff + (if d.isAddMul then 2 else 1) = latchOff := by
    dsimp only [latchOff]; rw [harch.2]; cases d.isAddMul <;> rfl
  rw [hfoldPlus] at hpc hlBnd
  have hl := hfl.latch_eq; have he := hfl.exit_eq; dsimp only at hl he
  rw [harch.1] at hl
  have hlatGe : hdr ≤ latchOff := by
    dsimp only [latchOff]
    cases archF.isAddMul <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  have heqAfter : hdr + lay.loopBodyLen = afterOff := by
    dsimp only [latchOff] at hlatGe
    dsimp only [latchOff, afterOff]
    cases ha : archF.isAddMul <;>
      simp only [ha, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;>
      (by_cases hu : d.unroll4 = true
       · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl ⊢
         rw [hl.2.1]; omega
       · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
         simp only [huf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢
         rw [hl.2.1]; omega)
  rw [heqAfter] at he
  have hafterStep : ∃ s1 : S,
      mach.Steps s s1 ∧ mach.mem s1 = mach.mem s ∧ mach.inv s1 ∧ mach.metaEq s s1 ∧
      mach.pc s1 = fn.entry.toNat +
        (if mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
         then hdr else afterOff) ∧
      (∀ u : Slot, mach.get s1 u =
        if u = d.sIdx then mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1)
        else mach.get s u) := by
    by_cases hu : d.unroll4 = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, haddI, backPc, hbGe, hbDiff, hjult⟩ := hl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ :=
        mach.step_addI hinv hpc haddI (by omega) hsIdxLt hsIdxLt
      obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ :=
        mach.step_jult hiA hpcA hjult hlBnd hbGe hsIdxLt hsLimLt
      have hidxB : mach.get sA d.sIdx = mach.get s d.sIdx + 4 := by simp [hgA]
      have hlimB : mach.get sA d.sLim = mach.get s d.sLim := by
        simp [hgA, hsIdxNeLim.symm]
      refine ⟨sB, mach.steps_trans hstA hstB, hmB.trans hmA, hiB, mach.meta_trans hmtA hmtB, ?_,
        fun u => by simp [hgB, hgA]⟩
      rw [hpcB, hidxB, hlimB, hbDiff]
      change fn.entry.toNat + (if mach.get s d.sIdx + 4 < mach.get s d.sLim then hdr else (latchOff + 1) + 1) =
        fn.entry.toNat + (if mach.get s d.sIdx + 4 < mach.get s d.sLim then hdr else afterOff)
      split
      · rfl
      · congr 1; dsimp only [afterOff]; simp [hu]
    · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.not_false, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, backPc, hbGe, hbDiff, hinc⟩ := hl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ :=
        mach.step_incjlt hinv hpc hinc hlBnd hbGe hsIdxLt hsLimLt hsIdxNeLim
      refine ⟨sA, hstA, hmA, hiA, hmtA, ?_, fun u => by simp [hgA]⟩
      rw [hpcA, hbDiff]
      change fn.entry.toNat + (if mach.get s d.sIdx + 1 < mach.get s d.sLim then hdr else latchOff + 1) =
        fn.entry.toNat + (if mach.get s d.sIdx + 1 < mach.get s d.sLim then hdr else afterOff)
      split
      · rfl
      · congr 1; dsimp only [afterOff]; simp [huf]
  obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩ := hafterStep
  by_cases hcont :
      mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
  · simp only [hcont, ↓reduceIte] at hpc1 ⊢
    exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩
  · simp only [hcont, ↓reduceIte] at hpc1 ⊢
    by_cases hj : lay.hasJmp = true
    · simp only [hj, ↓reduceIte] at he
      obtain ⟨exitPc, hexGe, hexDiff, _, hjmp⟩ := he.2
      obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ := mach.step_jmp hi1 hpc1 hjmp hexGe
      exact ⟨s2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2, mach.meta_trans hmt1 hmt2,
        by rw [hpc2, hexDiff], fun u => by rw [hg2, hg1]⟩
    · have hjf : lay.hasJmp = false := Bool.eq_false_iff.mpr hj
      simp only [hjf, Bool.false_eq_true, ↓reduceIte] at he
      exact ⟨s1, hst1, hm1, hi1, hmt1, by rw [hpc1, he.2.2], hg1⟩

private def LoopStateInv {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M) (d : AddMulDesc) (exitLive : Array Bool)
    (s0 s : S) (j lim bPtr oPtr mul carry : UInt64) : Prop :=
  mach.inv s ∧ mach.pc s = fn.entry.toNat + d.headerOff ∧ mach.metaEq s0 s ∧
  mach.get s d.sIdx = j ∧ mach.get s d.sLim = lim ∧ mach.get s d.sB = bPtr ∧
  mach.get s d.sO = oPtr ∧ mach.get s d.sMul = mul ∧ mach.get s d.sCarry = carry ∧
  (d.hasZeroInit = true ∨ mach.get s d.sZero = 0) ∧
  (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
    (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s u = mach.get s0 u)

private theorem iter1_mach_steps {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
    {off1 foldOff : Nat} {arch0 archF : AddMulMatchArch} {cLast : List Slot}
    (hcon : AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff
      arch0 archF cLast)
    (hu : d.unroll4 = false)
    {s0 s : S} {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
      j carry mNext carryNext) :
    ∃ s' : S,
      mach.Steps s s' ∧ mach.mem s' = mNext ∧ mach.inv s' ∧ mach.metaEq s0 s' ∧
      mach.pc s' = fn.entry.toNat + (if j + 1 < lim then d.headerOff else d.exitOff) ∧
      mach.get s' d.sIdx = j + 1 ∧ mach.get s' d.sLim = lim ∧ mach.get s' d.sB = bPtr ∧
      mach.get s' d.sO = oPtr ∧ mach.get s' d.sMul = mul ∧ mach.get s' d.sCarry = carryNext ∧
      mach.get s' d.sZero = 0 ∧
      (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
        (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s' u = mach.get s0 u) := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec
  simp only [hu, Bool.not_false, ↓reduceIte] at htail
  rcases htail with ⟨_, rfl, rfl, hcLastEq⟩
  have harchF := hcon.archF_eq
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold (harchF.2.2.2.2.2.2.1 ▸ rfl) hcon.fold_latch_spec
  have h1 := harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.1
  have h2 := harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.2
  have hoffLt : foldOff < slice.size := by omega
  have ha0 := hcon.arch0_eq
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ :=
    limb_mach_steps mach hcon.sIdx_lt hcon.sB_lt hcon.sO_lt hcon.sMul_lt hcon.sZero_lt
      hcon.sCarry_lt hcon.sIdx_ne hcon.sZero_ne hcon.sCarry_ne hcon.l0_code hcon.l0_valid
      (hvPrev := carry) (caPrev := 0) (cbPrev := 0) (carryNext := carryNext)
      (fun hz => by rw [← ha0.2.2.2.2.2.2.2.1, ha0.2.2.2.2.2.2.2.2.1, hz])
      (by
        simp only [hcon.l0_m, beq_self_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, trivial, trivial, hcarS.symm, trivial, trivial, ?_⟩
        rcases hzOr with hzT | hz0
        · exact .inl (by rw [← ha0.2.2.2.2.2.2.2.2.1, ha0.2.2.2.2.2.2.2.1, hzT])
        · exact .inr hz0)
      (by decide) (fun _ => by decide)
      (by simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]; split <;> rfl)
      hinv hpc hoffLt hj hlim hb ho hmul
      (by simpa [hcon.l0_m] using hstepM)
  have hl0wr := limbWrittenSlots_mem d.isAddMul lay.l0
  have haHi : archF.hiPrev = lay.l0.hi := ha0.2.2.2.2.2.2.2.2.2.1
  have haCA : archF.cAPrev = lay.l0.cA := ha0.2.2.2.2.2.2.2.2.2.2.1
  have haCB : d.isAddMul = true → archF.cBPrev = lay.l0.cB := fun had => by
    rw [ha0.2.2.2.2.2.2.2.2.2.2.2, had]; simp
  have hhiLt : archF.hiPrev.toNat < fn.numSlots.toNat := by
    rw [haHi]; exact (hcon.l0_valid.wr_ok _ hl0wr.2.2.2.2.2.1).1
  have hcaLt : archF.cAPrev.toNat < fn.numSlots.toNat := by
    rw [haCA]; exact (hcon.l0_valid.wr_ok _ hl0wr.2.2.2.2.2.2.2.1).1
  have hcbLt : d.isAddMul = true → archF.cBPrev.toNat < fn.numSlots.toNat := fun had => by
    rw [haCB had]
    exact (hcon.l0_valid.wr_ok _ (hl0wr.2.2.2.2.2.2.2.2.2 had).2.2).1
  have hcbEq : d.isAddMul = true →
      (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) := fun had => by
    rw [hcLastEq, haCA, haCB had, had]
    cases lay.foldCarrySwap <;> simp
  obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hcar2, hsz2, hidx2, hlim2, hb2, ho2, hmul2, hagr2⟩ :=
    fold_mach_steps mach harchF hcon.fold_latch_spec hcon.fold_valid hcon.sCarry_lt hcon.sZero_lt
      hcon.sCarry_ne hhiLt hcaLt hcbLt hcbEq hi1 hpc1 h1 hsz1 (carryOut := carryNext)
      (by rw [haCA]; exact hca1) (fun had => by rw [haCB had]; exact hcb1 had)
      (by by_cases had : d.isAddMul = true <;> simp [had, haHi, haCA, haCB, hcar1])
  obtain ⟨s3, hst3, hm3, hi3, hmt3, hpc3, hg3⟩ :=
    latch_mach_step mach ⟨harchF.1, harchF.2.2.2.2.2.2.1⟩ hcon.fold_latch_spec
      hcon.sIdx_lt hcon.sLim_lt hcon.sIdx_ne.1 hcon.hdr_lt_fold hi2 hpc2 h2
  have hjN : mach.get s2 d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) = j + 1 := by
    rw [hidx2, hp1.1, hu]; rfl
  refine ⟨s3, mach.steps_trans hst1 (mach.steps_trans hst2 hst3), hm3.trans (hm2.trans hm1),
    hi3, mach.meta_trans hmt0 (mach.meta_trans hmt1 (mach.meta_trans hmt2 hmt3)), ?_,
    by simp [hg3, hjN],
    by simp [hg3, hcon.sIdx_ne.1.symm, hlim2, hp1.2.1],
    by simp [hg3, hcon.sIdx_ne.2.1.symm, hb2, hp1.2.2.1],
    by simp [hg3, hcon.sIdx_ne.2.2.1.symm, ho2, hp1.2.2.2.1],
    by simp [hg3, hcon.sIdx_ne.2.2.2.1.symm, hmul2, hp1.2.2.2.2.1],
    by simp [hg3, hcon.sIdx_ne.2.2.2.2.1.symm, hcar2],
    by simp [hg3, hcon.sIdx_ne.2.2.2.2.2.symm, hsz2],
    fun u huC hlv huZ huI => ?_⟩
  · simpa [hjN, hlim2, hp1.2.1] using hpc3
  · simp only [hg3, huI, ↓reduceIte]
    by_cases hu0 : u = d.sZero
    · subst hu0
      have hhzF : d.hasZeroInit = false := Bool.eq_false_iff.mpr fun ht => absurd rfl (huZ ht)
      rcases hzOr with hbad | hz0
      · rw [hbad] at hhzF; cases hhzF
      · rw [hsz2, hz0.symm.trans (hagr d.sZero huC hlv huZ huI)]
    · rw [hagr2 u huC hlv hu0, hp1.2.2.2.2.2 u huC hlv hu0, hagr u huC hlv huZ huI]

private theorem iter4_mach_steps {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
    {off1 foldOff : Nat} {arch0 archF : AddMulMatchArch} {cLast : List Slot}
    (hcon : AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff
      arch0 archF cLast)
    (hu : d.unroll4 = true)
    {s0 s : S} {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s) 4
      j carry mNext carryNext) :
    ∃ s' : S,
      mach.Steps s s' ∧ mach.mem s' = mNext ∧ mach.inv s' ∧ mach.metaEq s0 s' ∧
      mach.pc s' = fn.entry.toNat + (if j + 4 < lim then d.headerOff else d.exitOff) ∧
      mach.get s' d.sIdx = j + 4 ∧ mach.get s' d.sLim = lim ∧ mach.get s' d.sB = bPtr ∧
      mach.get s' d.sO = oPtr ∧ mach.get s' d.sMul = mul ∧ mach.get s' d.sCarry = carryNext ∧
      mach.get s' d.sZero = 0 ∧
      (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
        (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s' u = mach.get s0 u) := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec
  simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
  rcases htail with ⟨l1, l2, l3, off2, off3, arch1, arch2, _, hl1m, hl1z, hl2m, hl2z, hl3m, hl3z,
    hl1Code, hl2Code, hl3Code, ha1Hi, ha1CA, ha1CB, ha2Hi, ha2CA, ha2CB, ha3Hi, ha3CA, ha3CB,
    hl1Val, hl2Val, hl3Val, hcLastEq⟩
  have harchF := hcon.archF_eq
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold (harchF.2.2.2.2.2.2.1 ▸ rfl) hcon.fold_latch_spec
  have h1 := harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.1
  have h2 := harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.2
  have hoff3Lt : off3 < slice.size := Nat.lt_of_lt_of_le (limbCodeSpec_off_lt hl3Code) (by omega)
  have hoff2Lt : off2 < slice.size := Nat.lt_of_lt_of_le (limbCodeSpec_off_lt hl2Code) (by omega)
  have hoff1Lt : off1 < slice.size := Nat.lt_of_lt_of_le (limbCodeSpec_off_lt hl1Code) (by omega)
  rcases hstepM with ⟨m1, c1, hsM0, m2, c2, hsM1, m3, c3, hsM2, hrest3⟩
  have hsM3 := machRunMem_1 hrest3
  have ha0 := hcon.arch0_eq
  have hl0wr := limbWrittenSlots_mem d.isAddMul lay.l0
  have hl1wr := limbWrittenSlots_mem d.isAddMul l1
  have hl2wr := limbWrittenSlots_mem d.isAddMul l2
  have hl3wr := limbWrittenSlots_mem d.isAddMul l3
  -- Limb 0
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ :=
    limb_mach_steps mach hcon.sIdx_lt hcon.sB_lt hcon.sO_lt hcon.sMul_lt hcon.sZero_lt
      hcon.sCarry_lt hcon.sIdx_ne hcon.sZero_ne hcon.sCarry_ne hcon.l0_code hcon.l0_valid
      (hvPrev := carry) (caPrev := 0) (cbPrev := 0) (carryNext := c1)
      (fun hz => by rw [← ha0.2.2.2.2.2.2.2.1, ha0.2.2.2.2.2.2.2.2.1, hz])
      (by
        simp only [hcon.l0_m, beq_self_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, trivial, trivial, hcarS.symm, trivial, trivial, ?_⟩
        rcases hzOr with hzT | hz0
        · exact .inl (by rw [← ha0.2.2.2.2.2.2.2.2.1, ha0.2.2.2.2.2.2.2.1, hzT])
        · exact .inr hz0)
      (by decide) (fun _ => by decide)
      (by simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]; split <;> rfl)
      hinv hpc hoff1Lt hj hlim hb ho hmul
      (by simpa [hcon.l0_m] using hsM0)
  have hl0wr := limbWrittenSlots_mem d.isAddMul lay.l0
  have hl1wr := limbWrittenSlots_mem d.isAddMul l1
  have hl2wr := limbWrittenSlots_mem d.isAddMul l2
  have hl3wr := limbWrittenSlots_mem d.isAddMul l3
  have ha0CA : arch0.cAPrev = lay.l0.cA := ha0.2.2.2.2.2.2.2.2.2.2.1
  have ha0CB : arch0.cBPrev = if d.isAddMul = true then lay.l0.cB else lay.l0.cA :=
    ha0.2.2.2.2.2.2.2.2.2.2.2
  have hl0cALt : arch0.cAPrev.toNat < fn.numSlots.toNat := by
    rw [ha0CA]; exact (hcon.l0_valid.wr_ok _ hl0wr.2.2.2.2.2.2.2.1).1
  have hl0cBLt : d.isAddMul = true → arch0.cBPrev.toNat < fn.numSlots.toNat := fun h => by
    rw [ha0CB, h]
    exact (hcon.l0_valid.wr_ok _ (hl0wr.2.2.2.2.2.2.2.2.2 h).2.2).1
  have hl1cALt : arch1.cAPrev.toNat < fn.numSlots.toNat := by
    rw [ha1CA]; exact (hl1Val.wr_ok _ hl1wr.2.2.2.2.2.2.2.1).1
  have hl1cBLt : d.isAddMul = true → arch1.cBPrev.toNat < fn.numSlots.toNat := fun h => by
    rw [ha1CB, h]; exact (hl1Val.wr_ok _ (hl1wr.2.2.2.2.2.2.2.2.2 h).2.2).1
  have hl2cALt : arch2.cAPrev.toNat < fn.numSlots.toNat := by
    rw [ha2CA]; exact (hl2Val.wr_ok _ hl2wr.2.2.2.2.2.2.2.1).1
  have hl2cBLt : d.isAddMul = true → arch2.cBPrev.toNat < fn.numSlots.toNat := fun h => by
    rw [ha2CB, h]; exact (hl2Val.wr_ok _ (hl2wr.2.2.2.2.2.2.2.2.2 h).2.2).1
  have hl3HiLt : l3.hi.toNat < fn.numSlots.toNat := (hl3Val.wr_ok _ hl3wr.2.2.2.2.2.1).1
  have hl3cALt : l3.cA.toNat < fn.numSlots.toNat := (hl3Val.wr_ok _ hl3wr.2.2.2.2.2.2.2.1).1
  have hl3cBLt : d.isAddMul = true → l3.cB.toNat < fn.numSlots.toNat := fun h =>
    (hl3Val.wr_ok _ (hl3wr.2.2.2.2.2.2.2.2.2 h).2.2).1
  -- Limb 1
  obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hp2, hsz2, hca2, hcb2, hcar2⟩ :=
    limb_mach_steps mach hcon.sIdx_lt hcon.sB_lt hcon.sO_lt hcon.sMul_lt hcon.sZero_lt
      hcon.sCarry_lt hcon.sIdx_ne hcon.sZero_ne hcon.sCarry_ne hl1Code hl1Val
      (hvPrev := mach.get s1 lay.l0.hi) (caPrev := mach.get s1 lay.l0.cA)
      (cbPrev := if d.isAddMul then mach.get s1 lay.l0.cB else 0) (carryNext := c2)
      (fun hz => by rw [hl1z] at hz; cases hz)
      (by
        simp only [hl1m, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        refine ⟨lay.l0.hi, rfl, by cases d.isAddMul <;> simp,
          by rw [ha0CA]; cases d.isAddMul <;> simp,
          fun h => by rw [ha0CB, h]; simp,
          fun h => by rw [ha0CB, h]; simp,
          (hcon.l0_valid.wr_ok _ hl0wr.2.2.2.2.2.1).1, hl0cALt, fun h => hl0cBLt h,
          rfl, by rw [ha0CA], ?_, hl1z, hsz1⟩
        by_cases ha : d.isAddMul = true
        · simp [ha, ha0CB]
        · have haf : d.isAddMul = false := Bool.eq_false_iff.mpr ha
          simp [haf])
      hca1 (fun h => by simp only [h, ↓reduceIte]; exact hcb1 h)
      (by rw [hcar1]; cases d.isAddMul <;> simp)
      hi1 hpc1 hoff2Lt hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1
      (by rw [hm1, hl1m]; exact hsM1)
  have hj2 : (j + 1) + UInt64.ofNat 1 = j + UInt64.ofNat 2 := by
    apply UInt64.toNat.inj
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h01 : (UInt64.ofNat 1).toNat = 1 := rfl
    have h2 : (UInt64.ofNat 2).toNat = 2 := rfl
    simp only [UInt64.toNat_add, h1, h01, h2, Nat.mod_add_mod, Nat.add_assoc]
  -- Limb 2
  obtain ⟨s3, hpc3, hst3, hm3, hi3, hmt3, hp3, hsz3, hca3, hcb3, hcar3⟩ :=
    limb_mach_steps mach hcon.sIdx_lt hcon.sB_lt hcon.sO_lt hcon.sMul_lt hcon.sZero_lt
      hcon.sCarry_lt hcon.sIdx_ne hcon.sZero_ne hcon.sCarry_ne hl2Code hl2Val
      (hvPrev := mach.get s2 l1.hi) (caPrev := mach.get s2 l1.cA)
      (cbPrev := if d.isAddMul then mach.get s2 l1.cB else 0) (carryNext := c3)
      (fun hz => by rw [hl2z] at hz; cases hz)
      (by
        simp only [hl2m, show ((2 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        refine ⟨l1.hi, rfl, by cases d.isAddMul <;> simp,
          by rw [ha1CA]; cases d.isAddMul <;> simp,
          fun h => by rw [ha1CB, h]; simp, fun h => by rw [ha1CB, h]; simp,
          (hl1Val.wr_ok _ hl1wr.2.2.2.2.2.1).1, hl1cALt, fun h => hl1cBLt h,
          rfl, by rw [ha1CA], ?_, hl2z, hsz2⟩
        by_cases ha : d.isAddMul = true
        · simp [ha, ha1CB]
        · have haf : d.isAddMul = false := Bool.eq_false_iff.mpr ha
          simp [haf])
      hca2 (fun h => by simp only [h, ↓reduceIte]; exact hcb2 h)
      (by rw [hcar2]; cases d.isAddMul <;> simp)
      hi2 hpc2 hoff3Lt hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2.1
      (by rw [hm2, hl2m, ← hj2]; exact hsM2)
  have hj3 : ((j + 1) + 1) + UInt64.ofNat 1 = j + UInt64.ofNat 3 := by
    apply UInt64.toNat.inj
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h01 : (UInt64.ofNat 1).toNat = 1 := rfl
    have h3 : (UInt64.ofNat 3).toNat = 3 := rfl
    simp only [UInt64.toNat_add, h1, h01, h3, Nat.mod_add_mod, Nat.add_assoc]
  -- Limb 3
  obtain ⟨s4, hpc4, hst4, hm4, hi4, hmt4, hp4, hsz4, hca4, hcb4, hcar4⟩ :=
    limb_mach_steps mach hcon.sIdx_lt hcon.sB_lt hcon.sO_lt hcon.sMul_lt hcon.sZero_lt
      hcon.sCarry_lt hcon.sIdx_ne hcon.sZero_ne hcon.sCarry_ne hl3Code hl3Val
      (hvPrev := mach.get s3 l2.hi) (caPrev := mach.get s3 l2.cA)
      (cbPrev := if d.isAddMul then mach.get s3 l2.cB else 0) (carryNext := carryNext)
      (fun hz => by rw [hl3z] at hz; cases hz)
      (by
        simp only [hl3m, show ((3 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        refine ⟨l2.hi, rfl, by cases d.isAddMul <;> simp,
          by rw [ha2CA]; cases d.isAddMul <;> simp,
          fun h => by rw [ha2CB, h]; simp, fun h => by rw [ha2CB, h]; simp,
          (hl2Val.wr_ok _ hl2wr.2.2.2.2.2.1).1, hl2cALt, fun h => hl2cBLt h,
          rfl, by rw [ha2CA], ?_, hl3z, hsz3⟩
        by_cases ha : d.isAddMul = true
        · simp [ha, ha2CB]
        · have haf : d.isAddMul = false := Bool.eq_false_iff.mpr ha
          simp [haf])
      hca3 (fun h => by simp only [h, ↓reduceIte]; exact hcb3 h)
      (by rw [hcar3]; cases d.isAddMul <;> simp)
      hi3 hpc3 (by omega) hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 hp3.2.2.2.2.1
      (by rw [hm3, hl3m, ← hj3]; exact hsM3)
  have hcLast3 : d.isAddMul = true →
      (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) := fun had => by
    rw [hcLastEq, ha3CA, ha3CB, had]; cases lay.foldCarrySwap <;> simp
  obtain ⟨s5, hpc5, hst5, hm5, hi5, hmt5, hcar5, hsz5, hidx5, hlim5, hb5, ho5, hmul5, hagr5⟩ :=
    fold_mach_steps mach harchF hcon.fold_latch_spec hcon.fold_valid hcon.sCarry_lt hcon.sZero_lt
      hcon.sCarry_ne (ha3Hi ▸ hl3HiLt) (ha3CA ▸ hl3cALt) (fun h => by rw [ha3CB, h]; exact hl3cBLt h)
      hcLast3 hi4 hpc4 h1 hsz4 (carryOut := carryNext) (by rw [ha3CA]; exact hca4)
      (fun had => by rw [ha3CB, had]; exact hcb4 had)
      (by by_cases had : d.isAddMul = true <;> simp [had, ha3Hi, ha3CA, ha3CB, hcar4])
  obtain ⟨s6, hst6, hm6, hi6, hmt6, hpc6, hg6⟩ :=
    latch_mach_step mach ⟨harchF.1, harchF.2.2.2.2.2.2.1⟩ hcon.fold_latch_spec
      hcon.sIdx_lt hcon.sLim_lt hcon.sIdx_ne.1 hcon.hdr_lt_fold hi5 hpc5 h2
  have hjN : mach.get s5 d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) = j + 4 := by
    rw [hidx5, hp4.1, hu]; rfl
  refine ⟨s6,
    mach.steps_trans hst1 (mach.steps_trans hst2 (mach.steps_trans hst3
      (mach.steps_trans hst4 (mach.steps_trans hst5 hst6)))),
    hm6.trans (hm5.trans hm4), hi6,
    mach.meta_trans hmt0 (mach.meta_trans hmt1 (mach.meta_trans hmt2
      (mach.meta_trans hmt3 (mach.meta_trans hmt4 (mach.meta_trans hmt5 hmt6))))),
    ?_, by simp [hg6, hjN],
    by simp [hg6, hcon.sIdx_ne.1.symm, hlim5, hp4.2.1],
    by simp [hg6, hcon.sIdx_ne.2.1.symm, hb5, hp4.2.2.1],
    by simp [hg6, hcon.sIdx_ne.2.2.1.symm, ho5, hp4.2.2.2.1],
    by simp [hg6, hcon.sIdx_ne.2.2.2.1.symm, hmul5, hp4.2.2.2.2.1],
    by simp [hg6, hcon.sIdx_ne.2.2.2.2.1.symm, hcar5],
    by simp [hg6, hcon.sIdx_ne.2.2.2.2.2.symm, hsz5],
    fun u huC hlv huZ huI => ?_⟩
  · simpa [hjN, hlim5, hp4.2.1] using hpc6
  · simp only [hg6, huI, ↓reduceIte]
    by_cases hu0 : u = d.sZero
    · subst hu0
      have hhzF : d.hasZeroInit = false := Bool.eq_false_iff.mpr fun ht => absurd rfl (huZ ht)
      rcases hzOr with hbad | hz0
      · rw [hbad] at hhzF; cases hhzF
      · rw [hsz5, hz0.symm.trans (hagr d.sZero huC hlv huZ huI)]
    · rw [hagr5 u huC hlv hu0, hp4.2.2.2.2.2 u huC hlv hu0, hp3.2.2.2.2.2 u huC hlv hu0,
        hp2.2.2.2.2.2 u huC hlv hu0, hp1.2.2.2.2.2 u huC hlv hu0, hagr u huC hlv huZ huI]

private theorem loop_mach_steps {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
    (mach : AddMulMach P fn slice S M)
    {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
    {off1 foldOff : Nat} {arch0 archF : AddMulMatchArch} {cLast : List Slot}
    (hcon : AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff
      arch0 archF cLast) :
    ∀ (q : Nat) {s0 s : S} {j lim bPtr oPtr mul carry carryF : UInt64} {mF : M},
      0 < q →
      j.toNat + q * (if d.unroll4 then 4 else 1) = lim.toNat →
      lim.toNat < 2 ^ 64 →
      LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry →
      MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
        (q * (if d.unroll4 then 4 else 1)) j carry mF carryF →
      ∃ sEnd : S,
        mach.Steps s sEnd ∧ mach.mem sEnd = mF ∧ mach.inv sEnd ∧ mach.metaEq s0 sEnd ∧
        mach.pc sEnd = fn.entry.toNat + d.exitOff ∧
        mach.get sEnd d.sIdx = lim ∧ mach.get sEnd d.sCarry = carryF ∧
        (d.hasZeroInit = true → mach.get sEnd d.sZero = 0) ∧
        (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get sEnd u = mach.get s0 u) := by
  intro q
  induction q with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hq; exact absurd hq (Nat.lt_irrefl 0)
  | succ q' ih =>
    intro s0 s j lim bPtr oPtr mul carry carryF mF _ hjq hlimB hlv hrun
    let step := if d.unroll4 then 4 else 1
    change j.toNat + (q' + 1) * step = lim.toNat at hjq
    have hstepPos : 0 < step := by cases hu : d.unroll4 <;> simp [step, hu]
    have hqAdd : (q' + 1) * step = step + q' * step := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hjStepLt : j.toNat + step ≤ lim.toNat := by
      have h0 : step ≤ (q' + 1) * step := by rw [hqAdd]; exact Nat.le_add_right _ _
      omega
    rw [hqAdd] at hrun
    obtain ⟨m1, c1, hrun1, hrun2⟩ := machRunMem_add hrun
    have hjN : (j + UInt64.ofNat step).toNat = j.toNat + step :=
      u64_add_ofNat_toNat (by omega)
    have hstepExec : ∃ s1 : S,
        mach.Steps s s1 ∧ mach.mem s1 = m1 ∧ mach.inv s1 ∧ mach.metaEq s0 s1 ∧
        mach.pc s1 = fn.entry.toNat + (if j + UInt64.ofNat step < lim then d.headerOff else d.exitOff) ∧
        mach.get s1 d.sIdx = j + UInt64.ofNat step ∧ mach.get s1 d.sLim = lim ∧
        mach.get s1 d.sB = bPtr ∧ mach.get s1 d.sO = oPtr ∧ mach.get s1 d.sMul = mul ∧
        mach.get s1 d.sCarry = c1 ∧ mach.get s1 d.sZero = 0 ∧
        (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s1 u = mach.get s0 u) := by
      by_cases hu : d.unroll4 = true
      · simp only [step, hu, ↓reduceIte] at hrun1 ⊢
        exact iter4_mach_steps mach hcon hu hlv hrun1
      · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
        simp only [step, huf, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
        exact iter1_mach_steps mach hcon huf hlv (machRunMem_1 hrun1)
    obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1, hlim1, hb1, ho1, hmul1, hcar1, hsz1, hagr1⟩ := hstepExec
    cases q' with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at hjq hrun2
      rcases hrun2 with ⟨rfl, rfl⟩
      have hjEq : j + UInt64.ofNat step = lim := UInt64.toNat.inj (hjN.trans hjq)
      have hnlt : ¬ (j + UInt64.ofNat step < lim) := by
        rw [hjEq]; exact UInt64.lt_irrefl lim
      simp only [hnlt, ↓reduceIte] at hpc1
      exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1.trans hjEq, hcar1, fun _ => hsz1, hagr1⟩
    | succ q'' =>
      have hq2Mul : (q'' + 1 + 1) * step = step + (q'' + 1) * step := by
        rw [Nat.add_mul (q'' + 1) 1 step, Nat.one_mul, Nat.add_comm]
      rw [hq2Mul] at hjq
      have hremLt : j.toNat + step < lim.toNat := by
        have hstepGe : step ≤ (q'' + 1) * step := by
          rw [Nat.succ_mul]; exact Nat.le_add_left _ _
        omega
      have hltLim : j + UInt64.ofNat step < lim := by
        rw [UInt64.lt_iff_toNat_lt, hjN]; exact hremLt
      simp only [hltLim, ↓reduceIte] at hpc1
      have hlv1 : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s1
          (j + UInt64.ofNat step) lim bPtr oPtr mul c1 :=
        ⟨hi1, hpc1, hmt1, hj1, hlim1, hb1, ho1, hmul1, hcar1, .inr hsz1, hagr1⟩
      have hjq' : (j + UInt64.ofNat step).toNat + (q'' + 1) * step = lim.toNat := by
        rw [hjN]; omega
      obtain ⟨sEnd, hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩ :=
        ih (Nat.succ_pos q'') hjq' hlimB hlv1 (hm1.symm ▸ hrun2)
      exact ⟨sEnd, mach.steps_trans hst1 hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩

/-! ## 4a. Concrete Bytecode VM (`LocalSteps`, `PackedStepRel`, `VMSafeSteps`, Side-Table) -/

private structure LocalSt where
  pc : USize
  hi : ByteArray
  mem : ByteArray

private def localMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (hwf : Prog.wf P = true)
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) :
    AddMulMach P fn slice LocalSt ByteArray where
  pc s := s.pc.toNat
  mem s := s.mem
  get s u := getSlotD s.hi u
  inv s := s.mem.size < USize.size ∧ s.hi.size < USize.size ∧ fn.numSlots.toNat * 8 ≤ s.hi.size
  metaEq s0 s1 := s1.hi.size = s0.hi.size
  meta_refl _ := rfl
  meta_trans h1 h2 := h2.trans h1
  Steps s0 s1 := LocalSteps P s0.pc s0.hi s0.mem s1.pc s1.hi s1.mem
  steps_trans := LocalSteps.trans
  rd8 m a v := ∃ hsz : m.size < USize.size, ∃ hfit : a.toUSize.toNat + 7 < m.size,
    ld8 m a.toUSize hfit hsz = v
  wr8 m a v m' := ∃ hsz : m.size < USize.size, ∃ hfit : a.toUSize.toNat + 7 < m.size,
    m' = st8 m a.toUSize v hfit hsz
  step_addI hinv hpc hget hkLt hd hr := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_addI hwf hbound hslice hpc hget hkLt hns hm hh hd hr
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_shlI3 hinv hpc hget hkLt hd hr := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_shlI3 hwf hbound hslice hpc hget hkLt hns hm hh hd hr
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_addM hinv hpc hget hkLt hd ha hb := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_addM hwf hbound hslice hpc hget hkLt hns hm hh hd ha hb
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_movI0 hinv hpc hget hkLt hd := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_movI0 hwf hbound hslice hpc hget hkLt hns hm hh hd
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_umulw hinv hpc hget hkLt hd0 hd1 ha hb := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_umulw64 hwf hbound hslice hpc hget hkLt hns hm hh hd0 hd1 ha hb
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_addc hinv hpc hget hkLt hd0 hd1 ha hb hc := by
    obtain ⟨hm, hh, hns⟩ := hinv
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_addc64 hwf hbound hslice hpc hget hkLt hns hm hh hd0 hd1 ha hb hc
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_ld8 hinv hpc hget hkLt hd ha hrd := by
    obtain ⟨hm, hh, hns⟩ := hinv
    rcases hrd with ⟨_, hfit, rfl⟩
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨hi', _, hst, hsz', hg⟩ := ls_ld8 hwf hbound hslice hpc hget hkLt hns hm hh hd ha hfit
    exact ⟨⟨_, hi', _⟩, hpc1, hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_st8 hinv hpc hget hkLt hv ha hwr := by
    obtain ⟨hm, hh, hns⟩ := hinv
    rcases hwr with ⟨_, hfit, rfl⟩
    have hpc1 := ls_pc_add1 hwf hbound hslice hpc hkLt
    obtain ⟨_, hst, hsz'⟩ := ls_st8 hwf hbound hslice hpc hget hkLt hns hm hh hv ha hfit
    exact ⟨⟨_, _, _⟩, hpc1, hst, rfl, ⟨hsz' ▸ hm, hh, hns⟩, rfl, fun _ => rfl⟩
  step_jult hinv hpc hget hkLt htgt ha hb := by
    obtain ⟨hm, hh, hns⟩ := hinv
    obtain ⟨pc', hpc', hst⟩ := ls_jult hwf hbound hslice hpc hget hkLt htgt hns hm hh ha hb
    exact ⟨⟨pc', _, _⟩, hpc', hst, rfl, ⟨hm, hh, hns⟩, rfl, fun _ => rfl⟩
  step_incjlt hinv hpc hget hkLt htgt hi hlim hne := by
    obtain ⟨hm, hh, hns⟩ := hinv
    obtain ⟨pc', hi', hpc', hst, hsz', hg⟩ :=
      ls_incjlt hwf hbound hslice hpc hget hkLt htgt hns hm hh hi hlim hne
    exact ⟨⟨pc', hi', _⟩, hpc', hst, rfl, ⟨hm, hsz' ▸ hh, hsz' ▸ hns⟩, hsz', hg⟩
  step_jmp hinv hpc hget htgt := by
    obtain ⟨hm, hh, hns⟩ := hinv
    obtain ⟨pc', hpc', hst⟩ := ls_jmp hbound hslice hpc hget htgt hm hh
    exact ⟨⟨pc', _, _⟩, hpc', hst, rfl, ⟨hm, hh, hns⟩, rfl, fun _ => rfl⟩

private theorem iterAddMulBA_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (j carry : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
      (hfb : bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size)
      (hfo : oPtr.toNat + (j.toNat + n) * 8 ≤ mem.size),
      let res := iterAddMulBA isAddMul bPtr oPtr mul n j carry mem hsz hfb hfo
      MachRunMem
        (fun m a v => ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
          ld8 m a.toUSize hf hz = v)
        (fun m a v m' => ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
          m' = st8 m a.toUSize v hf hz)
        isAddMul bPtr oPtr mul mem n j carry res.1 res.2
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, j, carry, mem, hsz, hfb, hfo => by
    have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
    have hbFit : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq bPtr j mem.size hsz (by omega)).2]; omega
    have hoFit : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq oPtr j mem.size hsz (by omega)).2]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    unfold iterAddMulBA
    dsimp only
    let bv := ld8 mem (bPtr + (j <<< 3)).toUSize hbFit hsz
    let st := limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbFit hoFit
    by_cases ha : isAddMul = true
    · have ih := iterAddMulBA_to_machRunMem (isAddMul := isAddMul) (bPtr := bPtr) (oPtr := oPtr)
        (mul := mul) n (j + 1) st.2 st.1
        (by rw [limbStepBA_size]; exact hsz) (by rw [hj1, limbStepBA_size]; omega)
        (by rw [hj1, limbStepBA_size]; omega)
      refine ⟨st.1, st.2, ⟨bv, ⟨hsz, hbFit, rfl⟩, ?_⟩, ih⟩
      simp only [st, limbStepBA, ha, ↓reduceIte]
      exact ⟨ld8 mem (oPtr + (j <<< 3)).toUSize hoFit hsz, ⟨hsz, hoFit, rfl⟩,
        ⟨hsz, hoFit, rfl⟩, rfl⟩
    · have haf : isAddMul = false := Bool.eq_false_iff.mpr ha
      have ih := iterAddMulBA_to_machRunMem (isAddMul := isAddMul) (bPtr := bPtr) (oPtr := oPtr)
        (mul := mul) n (j + 1) st.2 st.1
        (by rw [limbStepBA_size]; exact hsz) (by rw [hj1, limbStepBA_size]; omega)
        (by rw [hj1, limbStepBA_size]; omega)
      refine ⟨st.1, st.2, ⟨bv, ⟨hsz, hbFit, rfl⟩, ?_⟩, ih⟩
      simp only [st, limbStepBA, haf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hsz, hoFit, rfl⟩, rfl⟩

private theorem core_eq_iterAddMulBA (isAddMul : Bool)
    (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size)
    (bPtr oPtr j mul carry : UInt64) (cnt : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfb : bPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    {bOff oOff : USize} (hbOff : bOff = (bPtr + (j <<< 3)).toUSize)
    (hoOff : oOff = (oPtr + (j <<< 3)).toUSize)
    (hbFit : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hoFit : oOff.toNat + cnt.toNat * 8 ≤ mem.size) :
    (if isAddMul then
      addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff oOff cnt mul carry mem
        hsz hbFit hoFit
     else
      mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff oOff cnt mul carry mem
        hsz hbFit hoFit) =
      let res := iterAddMulBA isAddMul bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo
      some (finishAddMulHi hi sCarry sZero hasZeroInit res.2 okCarry okZero hhi, res.1) := by
  by_cases ha : isAddMul = true
  · subst ha
    exact addMul1Core_eq_iter hi sCarry sZero hasZeroInit okCarry okZero hhi bPtr oPtr j mul carry
      cnt mem hsz hfb hfo hbOff hoOff hbFit hoFit
  · have haf : isAddMul = false := Bool.eq_false_iff.mpr ha
    subst haf
    exact mul1Core_eq_iter hi sCarry sZero hasZeroInit okCarry okZero hhi bPtr oPtr j mul carry
      cnt mem hsz hfb hfo hbOff hoOff hbFit hoFit

private theorem machRunMem_congr {M : Type} {rd8 : M → UInt64 → UInt64 → Prop}
    {wr8 : M → UInt64 → UInt64 → M → Prop} {isAddMul : Bool} {bPtr oPtr mul : UInt64}
    {m m' : M} {n1 n2 : Nat} {j carry c' : UInt64} (hn : n1 = n2)
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n1 j carry m' c') :
    MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n2 j carry m' c' :=
  hn ▸ h

/-- Soundness of `checkAddMulAt` against stack-free intra-function `LocalSteps` execution of `P`. -/
public theorem checkAddMulAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  unfold checkAddMulAt at hchk
  rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk
  subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hbound := prog_wf_fn_code_bound hwf hfn
  have okIdx : Frame.SlotOk hi d.sIdx := slotOk_of_lt hns hcon.sIdx_lt
  have okLim : Frame.SlotOk hi d.sLim := slotOk_of_lt hns hcon.sLim_lt
  have okB : Frame.SlotOk hi d.sB := slotOk_of_lt hns hcon.sB_lt
  have okO : Frame.SlotOk hi d.sO := slotOk_of_lt hns hcon.sO_lt
  have okMul : Frame.SlotOk hi d.sMul := slotOk_of_lt hns hcon.sMul_lt
  have okCarry : Frame.SlotOk hi d.sCarry := slotOk_of_lt hns hcon.sCarry_lt
  have okZero : Frame.SlotOk hi d.sZero := slotOk_of_lt hns hcon.sZero_lt
  unfold execAddMulHi execAddMulHiWithMem at hexec
  simp only [hmem, ↓reduceDIte,
    slotOkFast_eq_true hhi okIdx, slotOkFast_eq_true hhi okLim,
    slotOkFast_eq_true hhi okB, slotOkFast_eq_true hhi okO,
    slotOkFast_eq_true hhi okMul, slotOkFast_eq_true hhi okCarry,
    slotOkFast_eq_true hhi okZero] at hexec
  let idx0 := Frame.get hi d.sIdx okIdx hhi
  let lim := Frame.get hi d.sLim okLim hhi
  let bPtr := Frame.get hi d.sB okB hhi
  let oPtr := Frame.get hi d.sO okO hhi
  let mul := Frame.get hi d.sMul okMul hhi
  let carry0 := Frame.get hi d.sCarry okCarry hhi
  by_cases hzeroOk : (d.hasZeroInit || (Frame.get hi d.sZero okZero hhi == 0)) = true
  · simp only [hzeroOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
    split at hexec; rotate_left; cases hexec
    next hbd =>
    have hsp := checkAddMulBoundsU_spec hmem hbd
    let hi1 := Frame.set hi d.sIdx lim okIdx hhi
    have hsz1 : hi1.size < USize.size := (Frame.set_size hi d.sIdx lim okIdx hhi).symm ▸ hhi
    have okCarry1 : Frame.SlotOk hi1 d.sCarry := frameSet_slotOk okCarry
    have okZero1 : Frame.SlotOk hi1 d.sZero := frameSet_slotOk okZero
    let nLimbs := (lim - idx0).toUSize.toNat
    have hnEq : nLimbs = lim.toNat - idx0.toNat := hsp.cnt_toNat
    have hidxLt : idx0.toNat < lim.toNat := hsp.idx_lt
    have hbEnd : bPtr.toNat + lim.toNat * 8 ≤ mem.size := hsp.b_end_le
    have hoEnd : oPtr.toNat + lim.toNat * 8 ≤ mem.size := hsp.o_end_le
    have hidxSum : idx0.toNat + nLimbs = lim.toNat := by
      dsimp only [nLimbs] at *; rw [hnEq]; omega
    have hbAll : bPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := by
      rw [hidxSum]; exact hbEnd
    have hoAll : oPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := by
      rw [hidxSum]; exact hoEnd
    have hbOffEq : bPtr.toUSize + (idx0 <<< 3).toUSize = (bPtr + (idx0 <<< 3)).toUSize := by
      apply USize.toNat.inj
      rw [hsp.bStart_toNat, (ptr_off_eq bPtr idx0 mem.size hmem (by omega)).2]
    have hoOffEq : oPtr.toUSize + (idx0 <<< 3).toUSize = (oPtr + (idx0 <<< 3)).toUSize := by
      apply USize.toNat.inj
      rw [hsp.oStart_toNat, (ptr_off_eq oPtr idx0 mem.size hmem (by omega)).2]
    have hcoreEq :
        (if d.isAddMul then
          addMul1Core hi1 d.sCarry d.sZero d.hasZeroInit okCarry1 okZero1 hsz1
            (bPtr.toUSize + (idx0 <<< 3).toUSize) (oPtr.toUSize + (idx0 <<< 3).toUSize)
            (lim - idx0).toUSize mul carry0 mem hmem hsp.b_fit hsp.o_fit
         else
          mul1Core hi1 d.sCarry d.sZero d.hasZeroInit okCarry1 okZero1 hsz1
            (bPtr.toUSize + (idx0 <<< 3).toUSize) (oPtr.toUSize + (idx0 <<< 3).toUSize)
            (lim - idx0).toUSize mul carry0 mem hmem hsp.b_fit hsp.o_fit) =
        some (hi', mem') := hexec
    rw [core_eq_iterAddMulBA d.isAddMul hi1 d.sCarry d.sZero d.hasZeroInit okCarry1 okZero1 hsz1
      bPtr oPtr idx0 mul carry0 (lim - idx0).toUSize mem hmem hbAll hoAll
      hbOffEq hoOffEq hsp.b_fit hsp.o_fit] at hcoreEq
    injection hcoreEq with hpair
    have hhi'Eq : hi' = finishAddMulHi hi1 d.sCarry d.sZero d.hasZeroInit
        (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
        okCarry1 okZero1 hsz1 := (congrArg Prod.fst hpair).symm
    have hmem'Eq : mem' =
        (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).1 :=
      (congrArg Prod.snd hpair).symm
    let step := if d.unroll4 then 4 else 1
    have hqDiv : nLimbs = (nLimbs / step) * step := by
      by_cases hu : d.unroll4 = true
      · simp only [step, hu, ↓reduceIte]; have hmod := hsp.u4_dvd hu
        rw [← hnEq] at hmod; omega
      · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
        simp only [step, huf, Bool.false_eq_true, ↓reduceIte]; omega
    have hqPos : 0 < nLimbs / step := by
      have hcp := hsp.cnt_pos; rw [← hnEq] at hcp; rw [hqDiv] at hcp
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hcp
    have hrun := machRunMem_congr hqDiv
      (@iterAddMulBA_to_machRunMem d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll)
    have hzOr : d.hasZeroInit = true ∨ getSlotD hi d.sZero = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hzeroOk
      rcases hzeroOk with ht | hz
      · exact .inl ht
      · exact .inr (by simp [getSlotD_eq okZero hhi, hz])
    have hlv0 : LoopStateInv (localMach P fn slice hwf hbound hslice) d (liveIn.getD d.exitOff #[])
        ⟨pc, hi, mem⟩ ⟨pc, hi, mem⟩ idx0 lim bPtr oPtr mul carry0 :=
      ⟨⟨hmem, hhi, hns⟩, hpc, rfl,
       by simp [localMach, getSlotD_eq okIdx hhi, idx0],
       by simp [localMach, getSlotD_eq okLim hhi, lim],
       by simp [localMach, getSlotD_eq okB hhi, bPtr],
       by simp [localMach, getSlotD_eq okO hhi, oPtr],
       by simp [localMach, getSlotD_eq okMul hhi, mul],
       by simp [localMach, getSlotD_eq okCarry hhi, carry0],
       hzOr, fun _ _ _ _ _ => rfl⟩
    obtain ⟨sEnd, hstEnd, hmEnd, hinvEnd, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
      loop_mach_steps (localMach P fn slice hwf hbound hslice) hcon (nLimbs / step) hqPos
        (by rw [← hqDiv, hnEq]; exact Nat.add_sub_cancel' (Nat.le_of_lt hidxLt))
        lim.toNat_lt hlv0 hrun
    refine ⟨sEnd.pc, sEnd.hi, hpcEnd, (hmEnd.trans hmem'Eq.symm) ▸ hstEnd, ?_⟩
    refine frameLiveAgree_of_eq hcon.exit_live_sz (hmtEnd ▸ hns) (hmtEnd ▸ hhi) ?_ ?_ ?_
    · rw [hhi'Eq]; unfold finishAddMulHi
      have hsz1Eq : hi1.size = hi.size := Frame.set_size ..
      by_cases hz : d.hasZeroInit = true
      · simp only [hz, ↓reduceIte, Frame.set_size, hsz1Eq]; exact hns
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Frame.set_size, hsz1Eq]; exact hns
    · rw [hhi'Eq]; unfold finishAddMulHi
      have hsz1Eq : hi1.size = hi.size := Frame.set_size ..
      by_cases hz : d.hasZeroInit = true
      · simp only [hz, ↓reduceIte, Frame.set_size, hsz1Eq]; exact hhi
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Frame.set_size, hsz1Eq]; exact hhi
    · intro u huLt hlv
      rw [hhi'Eq]; unfold finishAddMulHi
      have hsz2 : (Frame.set hi1 d.sCarry
          (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
          okCarry1 hsz1).size < USize.size := (Frame.set_size ..).symm ▸ hsz1
      have okZero2 : Frame.SlotOk (Frame.set hi1 d.sCarry
          (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
          okCarry1 hsz1) d.sZero := frameSet_slotOk okZero1
      by_cases husZero : d.hasZeroInit = true ∧ u = d.sZero
      · obtain ⟨hzT, rfl⟩ := husZero
        simp only [hzT, ↓reduceIte, getSlotD_set okZero2 hsz2]
        exact hzEnd hzT
      · have hneZ : d.hasZeroInit = true → u ≠ d.sZero := fun h he => husZero ⟨h, he⟩
        have hhi'U : getSlotD (if d.hasZeroInit then Frame.set (Frame.set hi1 d.sCarry
              (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
              okCarry1 hsz1) d.sZero 0 okZero2 hsz2
            else Frame.set hi1 d.sCarry
              (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
              okCarry1 hsz1) u =
            getSlotD (Frame.set hi1 d.sCarry
              (iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll).2
              okCarry1 hsz1) u := by
          by_cases hz : d.hasZeroInit = true
          · simp only [hz, ↓reduceIte, getSlotD_set okZero2 hsz2, hneZ hz]
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        rw [hhi'U, getSlotD_set okCarry1 hsz1]
        by_cases huC : u = d.sCarry
        · subst huC; simp only [↓reduceIte]; exact hcarEnd
        · simp only [huC, ↓reduceIte]
          dsimp only [hi1]; rw [getSlotD_set okIdx hhi]
          by_cases huI : u = d.sIdx
          · subst huI; simp only [↓reduceIte]; exact hjEnd
          · simp only [huI, ↓reduceIte]; exact hagrEnd u huC hlv hneZ huI
  · simp only [hzeroOk, Bool.not_false, ↓reduceIte] at hexec
    cases hexec

/-- Soundness of `checkAddMulAt` lifted to `PackedStepRel` preserving an arbitrary well-formed
`CallBank`. -/
public theorem checkAddMulAt_packedStepRel_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {c : BankCfg} {hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : c.mem.size < USize.size) (hhi : c.hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc c.hi c.mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  exact ⟨pcEnd, hiEnd, hpcEnd, hls.toPackedStepRel hbank, hagree⟩

/-- Soundness of `checkAddMulAt` lifted to full `VMSafeSteps` preserving arbitrary `stk` and
`retCount`. -/
public theorem checkAddMulAt_vmStepSafe_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  exact ⟨pcEnd, hiEnd, hpcEnd, hls.toVMSafeSteps stk rc, hagree⟩

/-- Reflexive `BEq` soundness for `AddMulDesc`. -/
public theorem addMulDesc_eq_of_beq {a b : AddMulDesc} (h : (a == b) = true) : a = b := by
  cases a; cases b
  change (_ && _) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  subst h7; subst h8; subst h9; subst h10; subst h11; subst h12
  rfl

/-- Soundness of side-table validator `checkAddMulSideTable`: every entry `(fnIdx, desc)` resolves
to a function `fn` accepted by `checkFnLive`, `checkAddMulAt`, and `addMulDescSlotsLive`. -/
public theorem checkAddMulSideTable_sound {P : Prog} {entries : Array (Nat × AddMulDesc)}
    (hs : checkAddMulSideTable P entries = true) {i fnIdx : Nat} {desc : AddMulDesc}
    (he : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkAddMulAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      addMulDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true := by
  unfold checkAddMulSideTable at hs
  exact checkKernelSideTable_sound_of addMulDesc_eq_of_beq
    (fun fn slice liveIn d => checkAddMulAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d) hs he

/-! ## 4b. `AVM.run` Soundness (`checkAddMulAt_avm_sound`) -/

private def AvmSteps (P : Prog) (s sEnd : AVM.State) : Prop :=
  ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = AVM.run P r sEnd

private theorem avmSteps_one {P : Prog} {s s1 : AVM.State} (h : AVM.step P s = .next s1) :
    AvmSteps P s s1 :=
  ⟨1, Nat.zero_lt_one, fun r => by rw [Nat.add_comm]; simp [AVM.run, h]⟩

private theorem avmSteps_trans {P : Prog} {s0 s1 s2 : AVM.State}
    (h1 : AvmSteps P s0 s1) (h2 : AvmSteps P s1 s2) : AvmSteps P s0 s2 := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  exact ⟨k1 + k2, Nat.add_pos_left hk1 k2, fun r => by rw [Nat.add_assoc, hr1, hr2]⟩

private def avmMach (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?) :
    AddMulMach P fn slice AVM.State (Mem 64) where
  pc s := s.pc
  mem s := s.mem
  get s u := AVM.frameGet s.frame u
  inv s := s.frame.length = fn.numSlots.toNat
  metaEq s0 s1 := s1.stk = s0.stk ∧ s1.retCount = s0.retCount
  meta_refl _ := ⟨rfl, rfl⟩
  meta_trans h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  Steps := AvmSteps P
  steps_trans := avmSteps_trans
  rd8 m a v := AVM.memLoad m 8 false a 0xffffffffffffffff = some v
  wr8 m a v m' := AVM.memStore m 8 a v = some m'
  step_addI := @fun k s d r imm hinv hpc hget hkLt hd _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.addI d r imm 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    let f' := AVM.frameSet s.frame d (AVM.frameGet s.frame r + imm)
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, u64_and_allOnes_eq, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hd⟩
  step_shlI3 := @fun k s d r hinv hpc hget hkLt hd _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.shlI d r 3 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    let f' := AVM.frameSet s.frame d (AVM.frameGet s.frame r <<< 3)
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, u64_and_allOnes_eq, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hd⟩
  step_addM := @fun k s d a b hinv hpc hget hkLt hd _ _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.addM d a b 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    let f' := AVM.frameSet s.frame d (AVM.frameGet s.frame a + AVM.frameGet s.frame b)
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, u64_and_allOnes_eq, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hd⟩
  step_movI0 := @fun k s d hinv hpc hget hkLt hd => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.movI d 0) := by
      rw [hpc, hk.2, hget]
    let f' := AVM.frameSet s.frame d 0
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hd⟩
  step_umulw := @fun k s d0 d1 a b hinv hpc hget hkLt hd0 hd1 _ _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    have hum : evalUmulw 64 0xffffffffffffffff (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) =
        (AVM.frameGet s.frame a * AVM.frameGet s.frame b,
         mulHi64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) := rfl
    let f' := AVM.frameSet (AVM.frameSet s.frame d0 (AVM.frameGet s.frame a * AVM.frameGet s.frame b))
      d1 (mulHi64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b))
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, hum, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩, fun u => ?_⟩
    dsimp only [f']
    rw [frameGet_frameSet (by simpa [frameSet_length] using hinv) hd1, frameGet_frameSet hinv hd0]
  step_addc := @fun k s d0 d1 a b c hinv hpc hget hkLt hd0 hd1 _ _ _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    let p := evalAddc 64 0xffffffffffffffff (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
      (AVM.frameGet s.frame c)
    let f' := AVM.frameSet (AVM.frameSet s.frame d0 p.1) d1 p.2
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, p, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩, fun u => ?_⟩
    dsimp only [f']
    rw [frameGet_frameSet (by simpa [frameSet_length] using hinv) hd1, frameGet_frameSet hinv hd0]
  step_ld8 := @fun k s d a v hinv hpc hget hkLt hd _ hrd => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.ld8 d a 0xffffffffffffffff) := by
      rw [hpc, hk.2, hget]
    let f' := AVM.frameSet s.frame d v
    refine ⟨{ s with pc := s.pc + 1, frame := f' },
      by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, hrd, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hd⟩
  step_st8 := @fun k s v a m' hinv hpc hget hkLt _ _ hwr => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.st8 v a) := by
      rw [hpc, hk.2, hget]
    exact ⟨{ s with pc := s.pc + 1, mem := m' }, by rw [hpc, Nat.add_assoc],
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, hwr]),
      rfl, hinv, ⟨rfl, rfl⟩, fun _ => rfl⟩
  step_jult := @fun k s a b tgt hinv hpc hget hkLt htgt _ _ => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.jult a b tgt) := by
      rw [hpc, hk.2, hget]
    refine ⟨{ s with pc := if AVM.frameGet s.frame a < AVM.frameGet s.frame b then tgt.toNat else s.pc + 1 },
      ?_, avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem]),
      rfl, hinv, ⟨rfl, rfl⟩, fun _ => rfl⟩
    dsimp only; rw [hpc]; split <;> omega
  step_incjlt := @fun k s i lim tgt hinv hpc hget hkLt htgt hi _ hne => by
    have hk := hcode k (Nat.lt_of_succ_lt hkLt)
    have hpcCode : P.code[s.pc]? = some (.incjlt i lim tgt) := by
      rw [hpc, hk.2, hget]
    let vi := AVM.frameGet s.frame i + 1
    let f' := AVM.frameSet s.frame i vi
    refine ⟨{ s with pc := if vi < AVM.frameGet f' lim then tgt.toNat else s.pc + 1, frame := f' },
      ?_, avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem, vi, f']),
      rfl, by simp [f', frameSet_length, hinv], ⟨rfl, rfl⟩,
      fun u => frameGet_frameSet hinv hi⟩
    dsimp only; rw [hpc, show AVM.frameGet f' lim = AVM.frameGet s.frame lim from
      frameGet_set_ne s.frame hne.symm _]
    split <;> omega
  step_jmp := @fun k s tgt hinv hpc hget htgt => by
    have hk := lt_size_of_getElem?_some hget
    have hpcCode : P.code[s.pc]? = some (.jmp tgt) := by
      rw [hpc, (hcode k hk).2, hget]
    exact ⟨{ s with pc := tgt.toNat }, by dsimp only; omega,
      avmSteps_one (by simp [AVM.step, hpcCode, AVM.dstep, Instr.sem]),
      rfl, hinv, ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem loopAddMulMem64_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (m : Mem 64) (j carry : UInt64) (m' : Mem 64) (carry' : UInt64),
      loopAddMulMem64 isAddMul bPtr oPtr mul m n j carry = some (m', carry') →
      MachRunMem
        (fun m a v => AVM.memLoad m 8 false a 0xffffffffffffffff = some v)
        (fun m a v m' => AVM.memStore m 8 a v = some m')
        isAddMul bPtr oPtr mul m n j carry m' carry'
  | 0, _, _, _, _, _, h => by
    unfold loopAddMulMem64 at h; cases h; exact ⟨rfl, rfl⟩
  | n + 1, m, j, carry, m', carry', h => by
    unfold loopAddMulMem64 at h; dsimp only at h
    cases hb : AVM.memLoad m 8 false (bPtr + (j <<< 3)) 0xffffffffffffffff with
    | none => simp [hb] at h
    | some bv =>
      rw [hb] at h; dsimp only at h
      cases isAddMul
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (mul1Step bv mul carry).1 with
        | none => simp [hs] at h
        | some m1 =>
          rw [hs] at h; dsimp only at h
          exact ⟨m1, (mul1Step bv mul carry).2,
            ⟨bv, hb, by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hs, trivial⟩⟩,
            loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩
      · simp only [↓reduceIte] at h
        cases ho : AVM.memLoad m 8 false (oPtr + (j <<< 3)) 0xffffffffffffffff with
        | none => simp [ho] at h
        | some ov =>
          rw [ho] at h; dsimp only at h
          cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (addMul1Step bv ov mul carry).1 with
          | none => simp [hs] at h
          | some m1 =>
            rw [hs] at h; dsimp only at h
            exact ⟨m1, (addMul1Step bv ov mul carry).2,
              ⟨bv, hb, by simp only [↓reduceIte]; exact ⟨ov, ho, hs, rfl⟩⟩,
              loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩

/-- Soundness of `checkAddMulAt` against abstract `AVM.run` execution of `P`. -/
public theorem checkAddMulAt_avm_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc} {s sExec : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulAVM desc fn.entry.toNat s = some sExec) :
    ∃ k sEnd, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sEnd) ∧
      sEnd.pc = sExec.pc ∧ sEnd.mem = sExec.mem ∧ sEnd.stk = s.stk ∧
      sEnd.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame sEnd.frame := by
  unfold checkAddMulAt at hchk
  rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk
  subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hbound := prog_wf_fn_code_bound hwf hfn
  have hcode := extractSlice_code_props hbound hslice
  unfold execAddMulAVM execAddMulFrame at hexec
  dsimp only at hexec
  cases hzeroOk : (d.hasZeroInit || AVM.frameGet s.frame d.sZero == 0)
  · simp [hzeroOk] at hexec
  · cases hidxLt : decide (AVM.frameGet s.frame d.sIdx < AVM.frameGet s.frame d.sLim)
    · simp [hzeroOk, hidxLt] at hexec
    · cases hu4 : (d.unroll4 && ((AVM.frameGet s.frame d.sLim - AVM.frameGet s.frame d.sIdx) &&& 3 != 0))
      · simp only [hzeroOk, hidxLt, hu4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
        have hidxLt' : AVM.frameGet s.frame d.sIdx < AVM.frameGet s.frame d.sLim := of_decide_eq_true hidxLt
        cases hloop : loopAddMulMem64 d.isAddMul (AVM.frameGet s.frame d.sB)
            (AVM.frameGet s.frame d.sO) (AVM.frameGet s.frame d.sMul) s.mem
            (AVM.frameGet s.frame d.sLim - AVM.frameGet s.frame d.sIdx).toNat
            (AVM.frameGet s.frame d.sIdx) (AVM.frameGet s.frame d.sCarry) with
        | none => simp [hloop] at hexec
        | some pM =>
          rcases pM with ⟨m', carryF⟩
          rw [hloop] at hexec; simp only at hexec
          injection hexec with hsEx
          let idx0 := AVM.frameGet s.frame d.sIdx
          let lim := AVM.frameGet s.frame d.sLim
          let bPtr := AVM.frameGet s.frame d.sB
          let oPtr := AVM.frameGet s.frame d.sO
          let mul := AVM.frameGet s.frame d.sMul
          let carry0 := AVM.frameGet s.frame d.sCarry
          have hidxN : idx0.toNat < lim.toNat := hidxLt'
          have hcnt : (lim - idx0).toNat = lim.toNat - idx0.toNat :=
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hidxLt')
          let step := if d.unroll4 then 4 else 1
          have hqDiv : (lim - idx0).toNat = ((lim - idx0).toNat / step) * step := by
            by_cases hu : d.unroll4 = true
            · simp only [step, hu, ↓reduceIte]
              have hu4' : ((lim - idx0) &&& 3) = 0 := by
                have := hu4
                simp only [hu, Bool.true_and, bne_eq_false_iff_eq] at this
                exact this
              have h0 := congrArg UInt64.toNat hu4'
              rw [UInt64.toNat_and] at h0
              change (lim - idx0).toNat &&& (2 ^ 2 - 1) = 0 at h0
              rw [Nat.and_two_pow_sub_one_eq_mod] at h0
              omega
            · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
              simp only [step, huf, Bool.false_eq_true, ↓reduceIte]; omega
          have hqPos : 0 < (lim - idx0).toNat / step := by
            have hcpos : 0 < (lim - idx0).toNat := by rw [hcnt]; omega
            rw [hqDiv] at hcpos
            exact Nat.pos_of_ne_zero fun h => by simp [h] at hcpos
          have hrun := @loopAddMulMem64_to_machRunMem d.isAddMul bPtr oPtr mul (lim - idx0).toNat
            s.mem idx0 carry0 m' carryF hloop
          rw [hqDiv] at hrun
          have hzOr : d.hasZeroInit = true ∨ AVM.frameGet s.frame d.sZero = 0 := by
            have := hzeroOk; simp only [Bool.or_eq_true, beq_iff_eq] at this; exact this
          have hlv0 : LoopStateInv (avmMach P fn slice hcode) d (liveIn.getD d.exitOff #[]) s s
              idx0 lim bPtr oPtr mul carry0 :=
            ⟨hlen, hpc, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hzOr, fun _ _ _ _ _ => rfl⟩
          obtain ⟨sEnd, ⟨k, hk, hr⟩, hmEnd, hiEnd, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
            loop_mach_steps (avmMach P fn slice hcode) hcon ((lim - idx0).toNat / step) hqPos
              (by rw [← hqDiv, hcnt]; exact Nat.add_sub_cancel' (Nat.le_of_lt hidxN))
              lim.toNat_lt hlv0 hrun
          refine ⟨k, sEnd, hk, hr, by rw [← hsEx]; exact hpcEnd, by rw [← hsEx]; exact hmEnd, hmtEnd.1, hmtEnd.2,
            ?_, hiEnd, hcon.exit_live_sz, ?_⟩
          · rw [← hsEx]; dsimp only
            by_cases hz : d.hasZeroInit = true <;> simp [hz, frameSet_length, hlen]
          · intro v hv hlv
            let u : Slot := UInt16.ofNat v
            have huN : u.toNat = v := by
              change v % 2 ^ 16 = v; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hcon.ns_le)
            rw [← huN]
            change AVM.frameGet sExec.frame u = AVM.frameGet sEnd.frame u
            rw [← hsEx]; dsimp only
            change AVM.frameGet (if d.hasZeroInit then
                  AVM.frameSet (AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF) d.sZero 0
                else AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF) u =
              AVM.frameGet sEnd.frame u
            have hhlv : (liveIn.getD d.exitOff #[]).getD u.toNat false = true := huN ▸ hlv
            have hf1 : (AVM.frameSet s.frame d.sIdx lim).length = fn.numSlots.toNat := by
              simp [frameSet_length, hlen]
            have hf2 : (AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF).length =
                fn.numSlots.toNat := by simp [frameSet_length, hlen]
            by_cases husZ : d.hasZeroInit = true ∧ u = d.sZero
            · obtain ⟨hzT, huZ⟩ := husZ
              simp only [hzT, ↓reduceIte, frameGet_frameSet hf2 hcon.sZero_lt]
              rw [huZ]; simp only [↓reduceIte]; exact (hzEnd hzT).symm
            · have hneZ : d.hasZeroInit = true → u ≠ d.sZero := fun h he => husZ ⟨h, he⟩
              have h3Eq : AVM.frameGet (if d.hasZeroInit then
                    AVM.frameSet (AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF) d.sZero 0
                  else AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF) u =
                  AVM.frameGet (AVM.frameSet (AVM.frameSet s.frame d.sIdx lim) d.sCarry carryF) u := by
                by_cases hz : d.hasZeroInit = true
                · simp only [hz, ↓reduceIte, frameGet_frameSet hf2 hcon.sZero_lt, hneZ hz]
                · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              rw [h3Eq, frameGet_frameSet hf1 hcon.sCarry_lt]
              by_cases huC : u = d.sCarry
              · rw [huC]; simp only [↓reduceIte]; exact hcarEnd.symm
              · simp only [huC, ↓reduceIte, frameGet_frameSet hlen hcon.sIdx_lt]
                by_cases huI : u = d.sIdx
                · rw [huI]; simp only [↓reduceIte]; exact hjEnd.symm
                · simp only [huI, ↓reduceIte]; exact (hagrEnd u huC hhlv hneZ huI).symm
      · simp [hzeroOk, hidxLt, hu4] at hexec

end LeanQbe.T.FastInterp
