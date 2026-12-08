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

private theorem nat_split64_eq {a b c d : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (heq : a + b * 2 ^ 64 = c + d * 2 ^ 64) : a = c ∧ b = d := by
  have hb : b = d := match Nat.lt_trichotomy b d with
    | .inl h => by have := Nat.mul_le_mul_right (2 ^ 64) h; rw [Nat.succ_mul] at this; omega
    | .inr (.inl h) => h
    | .inr (.inr h) => by have := Nat.mul_le_mul_right (2 ^ 64) h; rw [Nat.succ_mul] at this; omega
  subst hb; exact ⟨by omega, rfl⟩
private theorem mulHi64_le_sub2 (a b : UInt64) : (mulHi64 a b).toNat ≤ 2 ^ 64 - 2 := by
  have := a.toNat_lt; have := b.toNat_lt
  have := Nat.mul_le_mul (by omega : a.toNat ≤ 2 ^ 64 - 1) (by omega : b.toNat ≤ 2 ^ 64 - 1)
  have : (2 ^ 64 - 1) * (2 ^ 64 - 1) = (2 ^ 64 - 2) * 2 ^ 64 + 1 := by decide
  rw [mulHi64_toNat]; omega
private theorem add_carry_nat (a b : UInt64) : (a + b).toNat +
    (if a + b < a then (1 : UInt64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt; have hs := UInt64.toNat_add a b; split
  · have := UInt64.lt_iff_toNat_lt.mp ‹_›; change _ + 1 * 2 ^ 64 = _; rw [hs]; omega
  · have := Nat.le_of_not_lt fun h => ‹¬a + b < a› (UInt64.lt_iff_toNat_lt.mpr h)
    change _ + 0 * 2 ^ 64 = _; rw [hs]; omega
private theorem evalAddc64_nat (va vb vc : UInt64) (hc : vc.toNat ≤ 1) :
    (evalAddc 64 0xffffffffffffffff va vb vc).1 = va + vb + vc ∧
    (evalAddc 64 0xffffffffffffffff va vb vc).2.toNat ≤ 1 ∧
    (evalAddc 64 0xffffffffffffffff va vb vc).1.toNat +
      (evalAddc 64 0xffffffffffffffff va vb vc).2.toNat * 2 ^ 64 =
      va.toNat + vb.toNat + vc.toNat := by
  have hcin : (if (vc != 0) = true then (1 : UInt64) else 0) = vc := by
    by_cases hv : vc = 0; · subst hv; rfl
    · have : vc.toNat ≠ 0 := fun h => hv (UInt64.toNat.inj h)
      have := UInt64.toNat.inj (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega : vc.toNat = _)
      subst this; decide
  have := va.toNat_lt; have := vb.toNat_lt; have hs1 := UInt64.toNat_add va vb
  have hs2 : (va + vb + vc).toNat = (va.toNat + vb.toNat + vc.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hs1, Nat.mod_add_mod]
  unfold evalAddc; simp only [beq_self_eq_true, ↓reduceIte, hcin]
  refine ⟨trivial, by split <;> decide, ?_⟩; split <;> rename_i hov
  · simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs1, hs2] at hov
    rw [show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, hs2]; rcases hov with h | h <;> omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, hs1, hs2] at hov
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, hs2]; omega
private theorem evalAddc64_comm (va vb vc : UInt64) :
    evalAddc 64 0xffffffffffffffff va vb vc = evalAddc 64 0xffffffffffffffff vb va vc := by
  unfold evalAddc; simp only [beq_self_eq_true, ↓reduceIte]; rw [UInt64.add_comm va vb]
  let c := if (vc != 0) = true then (1 : UInt64) else 0
  have hs1 : (vb + va).toNat = (va.toNat + vb.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, Nat.add_comm]
  have hs2 : (vb + va + c).toNat = (va.toNat + vb.toNat + c.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hs1, Nat.mod_add_mod]
  have := va.toNat_lt; have := vb.toNat_lt; have := c.toNat_lt
  rw [show (decide (vb + va < va) || decide (vb + va + c < vb + va)) =
      (decide (vb + va < vb) || decide (vb + va + c < vb + va)) from Bool.eq_iff_iff.mpr (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs1, hs2]; omega)]
private theorem mul1Step_split {bv mul carry hv ca : UInt64}
    (hca : ca.toNat ≤ 1) (hcar : carry.toNat = hv.toNat + ca.toNat) :
    let lo := bv * mul; let hi := mulHi64 bv mul; let r := evalAddc 64 0xffffffffffffffff lo hv ca
    r.1 = (mul1Step bv mul carry).1 ∧ r.2.toNat ≤ 1 ∧
    (mul1Step bv mul carry).2.toNat = hi.toNat + r.2.toNat := by
  intro lo hi r; have hr := evalAddc64_nat lo hv ca hca
  have heq := nat_split64_eq r.1.toNat_lt (lo + carry).toNat_lt
    ((by rw [hr.2.2, hcar, Nat.add_assoc] : r.1.toNat + r.2.toNat * 2 ^ 64 = _).trans
      (add_carry_nat lo carry).symm)
  have hlt : (mulHi64 bv mul).toNat + r.2.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (mulHi64_le_sub2 bv mul) hr.2.1) (by decide)
  refine ⟨UInt64.toNat.inj heq.1, hr.2.1, ?_⟩
  unfold mul1Step; dsimp only [addMulHi64_eq_mulHi64, hi]
  rw [UInt64.toNat_add, ← heq.2, Nat.mod_eq_of_lt hlt]
private theorem nat_add2_split {s la l o hv ca1 cb1 k ca2 cb2 m : Nat}
    (ha : la + ca2 * m = l + hv + ca1) (hb : s + cb2 * m = o + la + cb1)
    (hk : k = hv + ca1 + cb1) : s + (ca2 + cb2) * m = l + o + k := by rw [Nat.add_mul]; omega
private theorem nat_hi_tot {hi lo ov k bv mul cab m sum : Nat}
    (hdiv : hi * m + lo = bv * mul) (hs : sum + cab * m = lo + ov + k) :
    (hi + cab) * m + sum = bv * mul + k + ov := by rw [Nat.add_mul]; omega
private theorem addMul1Step_carry_sum_lt (bv ov mul carry : UInt64) :
    let lo := bv * mul; let hi := mulHi64 bv mul; let loA := lo + carry
    let cA : UInt64 := if loA < lo then 1 else 0; let sum := ov + loA
    let cB : UInt64 := if sum < ov then 1 else 0; hi.toNat + cA.toNat + cB.toNat < 2 ^ 64 := by
  intro lo hi loA cA sum cB
  have hdiv : hi.toNat * 2 ^ 64 + lo.toNat = bv.toNat * mul.toNat := by
    rw [mulHi64_toNat, UInt64.toNat_mul, Nat.mul_comm, Nat.div_add_mod]
  have ha : loA.toNat + cA.toNat * 2 ^ 64 = lo.toNat + carry.toNat := add_carry_nat lo carry
  have hb : sum.toNat + cB.toNat * 2 ^ 64 = ov.toNat + loA.toNat := add_carry_nat ov loA
  have hs := nat_add2_split (ha.trans (Nat.add_zero _).symm) (hb.trans (Nat.add_zero _).symm) rfl
  simp only [Nat.add_zero] at hs
  have htot : (hi.toNat + cA.toNat + cB.toNat) * 2 ^ 64 + sum.toNat =
      bv.toNat * mul.toNat + carry.toNat + ov.toNat := by
    rw [Nat.add_assoc hi.toNat]; exact nat_hi_tot hdiv hs
  have := bv.toNat_lt; have := mul.toNat_lt; have := carry.toNat_lt; have := ov.toNat_lt
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt bv.toNat_lt) (Nat.le_sub_one_of_lt mul.toNat_lt)
  have hbd : bv.toNat * mul.toNat + carry.toNat + ov.toNat < 2 ^ 64 * 2 ^ 64 := by
    have : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
        2 ^ 64 * 2 ^ 64 - 1 := by decide
    omega
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ sum.toNat) (htot ▸ hbd))
private theorem addMul1Step_split {bv ov mul carry hv ca cb : UInt64} (hca : ca.toNat ≤ 1)
    (hcb : cb.toNat ≤ 1) (hcar : carry.toNat = hv.toNat + ca.toNat + cb.toNat) :
    let lo := bv * mul; let hi := mulHi64 bv mul
    let r1 := evalAddc 64 0xffffffffffffffff lo hv ca
    let r2 := evalAddc 64 0xffffffffffffffff ov r1.1 cb
    r2.1 = (addMul1Step bv ov mul carry).1 ∧ r1.2.toNat ≤ 1 ∧ r2.2.toNat ≤ 1 ∧
    (addMul1Step bv ov mul carry).2.toNat = hi.toNat + r1.2.toNat + r2.2.toNat := by
  intro lo hi r1 r2; have hr1 := evalAddc64_nat lo hv ca hca
  have hr2 := evalAddc64_nat ov r1.1 cb hcb; let loA := lo + carry
  let cA : UInt64 := if loA < lo then 1 else 0; let sum := ov + loA
  let cB : UInt64 := if sum < ov then 1 else 0
  have heq := nat_split64_eq r2.1.toNat_lt sum.toNat_lt
    ((nat_add2_split hr1.2.2 hr2.2.2 hcar).trans
      (nat_add2_split ((add_carry_nat lo carry).trans (Nat.add_zero _).symm)
        ((add_carry_nat ov loA).trans (Nat.add_zero _).symm) rfl).symm)
  have hlt := addMul1Step_carry_sum_lt bv ov mul carry
  refine ⟨UInt64.toNat.inj heq.1, hr1.2.1, hr2.2.1, ?_⟩
  unfold addMul1Step; dsimp only [addMulHi64_eq_mulHi64]
  change ((mulHi64 bv mul + cA) + cB).toNat = (mulHi64 bv mul).toNat + r1.2.toNat + r2.2.toNat
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _
    _) hlt), Nat.mod_eq_of_lt hlt, Nat.add_assoc, heq.2.symm, ← Nat.add_assoc]
private theorem u64_add3_eq {a b c x : UInt64} (hc : x.toNat = a.toNat + b.toNat + c.toNat) :
    a + b + c = x := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := x.toNat_lt
  apply UInt64.toNat.inj; rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; exact hc.symm
private theorem fold1_exact {hv ca carry : UInt64} (hca : ca.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat) :
    (evalAddc 64 0xffffffffffffffff hv 0 ca).1 = carry := by
  rw [(evalAddc64_nat hv 0 ca hca).1]
  exact u64_add3_eq (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
private theorem fold2_exact {hv ca cb carry : UInt64} (hca : ca.toNat ≤ 1) (hcb : cb.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat + cb.toNat) :
    let r1 := evalAddc 64 0xffffffffffffffff hv 0 ca
    (evalAddc 64 0xffffffffffffffff r1.1 0 cb).1 = carry := by
  intro r1; have hr1 := evalAddc64_nat hv 0 ca hca; have hr2 := evalAddc64_nat r1.1 0 cb hcb
  have := carry.toNat_lt; have hr1N : r1.1.toNat = hv.toNat + ca.toNat := by
    rw [hr1.1, UInt64.toNat_add, UInt64.toNat_add, show (0 : UInt64).toNat = 0 from rfl,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hr2.1]
  exact u64_add3_eq (by rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, hr1N]; exact hcar)

/-! ## 2. Concrete VM Single-Instruction & Step Combinators -/
private def vmAddc64 (va vb vc : UInt64) : UInt64 × UInt64 :=
  let cin := (!decide (vc = 0)).toUInt64; let s1 := va + vb; let s2 := s1 + cin
  (s2, (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64)
private theorem vmAddc64_eq_evalAddc (va vb vc : UInt64) :
    vmAddc64 va vb vc = evalAddc 64 0xffffffffffffffff va vb vc := by
  unfold vmAddc64 evalAddc; simp only [beq_self_eq_true, ↓reduceIte]
  rw [show (if (vc != 0) = true then (1 : UInt64) else 0) = (!decide (vc = 0)).toUInt64 from by
    by_cases hv : vc = 0 <;> simp [hv] <;> decide]
  congr 1; by_cases h1 : va + vb < va <;>
    by_cases h2 : va + vb + (!decide (vc = 0)).toUInt64 < va + vb <;> simp [h1, h2] <;> decide
private theorem lt_size_of_getElem?_some {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size := (Array.getElem?_eq_some_iff.mp h).1
private structure LocalSt where
  pc : USize
  hi : ByteArray
  mem : ByteArray
private theorem ls_one_code {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} (ins : Instr) {pc : USize} {hi mem : ByteArray}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hcr : isCallOrRet ins = false) {pc' : USize} {hi' mem' : ByteArray}
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hst : vmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    LocalSteps P pc hi mem pc' hi' mem' := have hp := extractSlice_code_props hb hs
  .one (hpc ▸ (hp k (lt_size_of_getElem?_some hk)).1) hmem hhi (code_at_pc hp hpc hk).2 hcr hins hst
private theorem ls_pc_add1 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} {pc : USize} (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  have hp := extractSlice_code_props hb hs
  rw [pc_add1_toNat hwf (by have := (hp (k + 1) hk1).1; omega), hpc]; omega
private theorem ls_set1 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} {s : LocalSt} {d : Slot} (ins : Instr) (v : UInt64)
    (h : s.mem.size < USize.size ∧ s.hi.size < USize.size ∧ fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hpc : s.pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some ins) (hk1 : k + 1 < slice.size)
    (hd : d.toNat < fn.numSlots.toNat) (hcr : isCallOrRet ins = false)
    (hst : ∀ okD, ∃ hins : VM.InstrSafe P ⟨s.pc, s.hi, s.mem, [], 0⟩ ins,
      vmStep0 P s.pc s.hi s.mem h.1 h.2.1 ins hins =
        .next (s.pc + 1) (Frame.set s.hi d v okD h.2.1) s.mem ⟨[], [], 0, 0⟩) :
    ∃ s' : LocalSt, s'.pc.toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P s.pc s.hi s.mem s'.pc s'.hi s'.mem ∧ s'.mem = s.mem ∧
      (s'.mem.size < USize.size ∧ s'.hi.size < USize.size ∧
        fn.numSlots.toNat * 8 ≤ s'.hi.size) ∧ s'.hi.size = s.hi.size ∧
      ∀ u : Slot, getSlotD s'.hi u = if u = d then v else getSlotD s.hi u := by
  have okD := slotOk_of_lt h.2.2 hd; obtain ⟨hins, hst'⟩ := hst okD
  have hsz : (Frame.set s.hi d v okD h.2.1).size = s.hi.size := Frame.set_size ..
  exact ⟨⟨s.pc + 1, _, s.mem⟩, ls_pc_add1 hwf hb hs hpc hk1,
    ls_one_code hb hs ins hpc hk h.1 h.2.1 hcr hins hst', rfl,
    ⟨h.1, hsz ▸ h.2.1, hsz ▸ h.2.2⟩, hsz, fun _ => getSlotD_set okD h.2.1⟩
private theorem ls_set2 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} {s : LocalSt} {d0 d1 : Slot} (ins : Instr) (v0 v1 : UInt64)
    (h : s.mem.size < USize.size ∧ s.hi.size < USize.size ∧ fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hpc : s.pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some ins) (hk1 : k + 1 < slice.size)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (hcr : isCallOrRet ins = false)
    (hst : ∀ ok0, Frame.SlotOk s.hi d1 →
        ∀ (ok1 : Frame.SlotOk (Frame.set s.hi d0 v0 ok0 h.2.1) d1)
          (hhi1 : (Frame.set s.hi d0 v0 ok0 h.2.1).size < USize.size),
        ∃ hins : VM.InstrSafe P ⟨s.pc, s.hi, s.mem, [], 0⟩ ins, vmStep0 P s.pc s.hi s.mem h.1 h.2.1
          ins hins = .next (s.pc + 1) (Frame.set (Frame.set s.hi d0 v0 ok0 h.2.1) d1 v1 ok1 hhi1)
          s.mem ⟨[], [], 0, 0⟩) :
    ∃ s' : LocalSt, s'.pc.toNat = fn.entry.toNat + (k + 1) ∧
      LocalSteps P s.pc s.hi s.mem s'.pc s'.hi s'.mem ∧ s'.mem = s.mem ∧
      (s'.mem.size < USize.size ∧ s'.hi.size < USize.size ∧
        fn.numSlots.toNat * 8 ≤ s'.hi.size) ∧ s'.hi.size = s.hi.size ∧ ∀ u : Slot,
      getSlotD s'.hi u = if u = d1 then v1 else if u = d0 then v0 else getSlotD s.hi u := by
  have ok0 := slotOk_of_lt h.2.2 hd0; have ok1h := slotOk_of_lt h.2.2 hd1
  let hi1 := Frame.set s.hi d0 v0 ok0 h.2.1; have hsz1 : hi1.size = s.hi.size := Frame.set_size ..
  have ok1 : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact ok1h
  have hhi1 : hi1.size < USize.size := hsz1.symm ▸ h.2.1
  obtain ⟨hins, hst'⟩ := hst ok0 ok1h ok1 hhi1; let hi2 := Frame.set hi1 d1 v1 ok1 hhi1
  have hsz2 : hi2.size = s.hi.size := (Frame.set_size ..).trans hsz1
  exact ⟨⟨s.pc + 1, hi2, s.mem⟩, ls_pc_add1 hwf hb hs hpc hk1, ls_one_code hb hs ins hpc hk h.1
    h.2.1 hcr hins hst', rfl, ⟨h.1, hsz2.symm ▸ h.2.1, hsz2.symm ▸ h.2.2⟩, hsz2, fun _ => by
      dsimp only [hi2, hi1]; rw [getSlotD_set ok1 hhi1, getSlotD_set ok0 h.2.1]⟩
private theorem frameSet2_congr {hi : ByteArray} {d0 d1 : Slot} {v0 v0' v1 v1' : UInt64}
    (hv0 : v0 = v0') (hv1 : v1 = v1') (h0 h0' : Frame.SlotOk hi d0) (hsz0 : hi.size < USize.size)
    {h1 h1' hsz1 hsz1'} : Frame.set (Frame.set hi d0 v0 h0 hsz0) d1 v1 h1 hsz1 =
    Frame.set (Frame.set hi d0 v0' h0' hsz0) d1 v1' h1' hsz1' := by subst hv0 hv1; rfl

/-! ## 3. Pure Spec Iteration (`limbStepBA`, `iterAddMulBA`) & Equivalence with Core -/
private def limbStepBA (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) : ByteArray × UInt64 :=
  let bv := ld8 mem (bPtr + (j <<< 3)).toUSize hb hsz; let oOff := (oPtr + (j <<< 3)).toUSize
  let p := if isAddMul then addMul1Step bv (ld8 mem oOff ho hsz) mul carry
    else mul1Step bv mul carry
  (st8 mem oOff p.1 ho hsz, p.2)
private theorem addmul_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (hfit : off.toNat + 7 < mem.size) (hmem : mem.size < USize.size) :
    (st8 mem off v hfit hmem).size = mem.size := ByteArray.size_usetUInt64LE mem off v hfit
private theorem limbStepBA_size (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) :
    (limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hb ho).1.size = mem.size := by
  simp only [limbStepBA, addmul_st8_size]
private theorem u64_add1_toNat {j : UInt64} {sz : Nat} (hsz : sz < USize.size)
    (hj : j.toNat + 1 ≤ sz) : (j + 1).toNat = j.toNat + 1 := by
  have := USize.size_le; rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]
private theorem ptr_off_eq (ptr j : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (hfb : ptr.toNat + (j.toNat + 1) * 8 ≤ sz) :
    (j <<< 3).toNat = j.toNat * 8 ∧ (ptr + (j <<< 3)).toUSize.toNat = ptr.toNat + j.toNat * 8 := by
  have := USize.size_le; have hszPow : USize.size = 2 ^ System.Platform.numBits := rfl
  have hshl : (j <<< 3).toNat = j.toNat * 8 := by rw [UInt64.toNat_shiftLeft,
    show (3 : UInt64).toNat % 64 = 3 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hadd : (ptr + (j <<< 3)).toNat = ptr.toNat + j.toNat * 8 := by
    rw [UInt64.toNat_add, hshl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hshl, by rw [UInt64.toNat_toUSize, hadd, ← hszPow, Nat.mod_eq_of_lt (by omega)]⟩
private theorem ptr_add8_next (ptr j : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (hfb : ptr.toNat + (j.toNat + 2) * 8 ≤ sz) :
    (ptr + (j <<< 3)).toUSize + (8 : USize) = (ptr + ((j + 1) <<< 3)).toUSize := by
  have := USize.size_le; have hj1 := u64_add1_toNat hsz (by omega : j.toNat + 1 ≤ sz)
  have ⟨_, hp0⟩ := ptr_off_eq ptr j sz hsz (by omega)
  have ⟨hsh1, _⟩ := ptr_off_eq ptr (j + 1) sz hsz (by rw [hj1]; exact hfb)
  have hszPow : USize.size = 2 ^ System.Platform.numBits := rfl
  have h8U : (8 : USize).toNat = 8 := by change (USize.ofNat 8).toNat = 8; rw [USize.toNat_ofNat',
    Nat.mod_eq_of_lt (hszPow ▸ Nat.lt_of_lt_of_le (by decide) USize.le_size)]
  have hadd1 : (ptr + ((j + 1) <<< 3)).toNat = ptr.toNat + (j.toNat + 1) * 8 := by
    rw [UInt64.toNat_add, hsh1, hj1, Nat.mod_eq_of_lt (by omega)]
  apply USize.toNat.inj; rw [USize.toNat_add, hp0, h8U, UInt64.toNat_toUSize, hadd1, ← hszPow,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private def iterAddMulBA (isAddMul : Bool) (bPtr oPtr mul : UInt64) :
    ∀ (n : Nat) (j : UInt64), UInt64 → ∀ (mem : ByteArray), mem.size < USize.size →
      (bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) →
      (oPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) → ByteArray × UInt64
  | 0, _, carry, mem, _, _, _ => (mem, carry)
  | n + 1, j, carry, mem, hsz, hfb, hfo =>
    have hbFit : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq bPtr j mem.size hsz (by omega)).2]; omega
    have hoFit : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq oPtr j mem.size hsz (by omega)).2]; omega
    let step := limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbFit hoFit
    have hmsz : step.1.size = mem.size := limbStepBA_size ..
    have hj1 := u64_add1_toNat hsz (by omega : j.toNat + 1 ≤ mem.size)
    iterAddMulBA isAddMul bPtr oPtr mul n (j + 1) step.2 step.1 (hmsz ▸ hsz)
      (by rw [hj1, hmsz]; omega) (by rw [hj1, hmsz]; omega)
private theorem iterAddMulBA_congr {isAddMul : Bool} {bPtr oPtr mul : UInt64}
    {n1 n2 : Nat} {j1 j2 carry1 carry2 : UInt64} {mem1 mem2 : ByteArray}
    (hn : n1 = n2) (hj : j1 = j2) (hc : carry1 = carry2) (hm : mem1 = mem2)
    {hz1 hz2 hfb1 hfb2 hfo1 hfo2} :
    iterAddMulBA isAddMul bPtr oPtr mul n1 j1 carry1 mem1 hz1 hfb1 hfo1 =
    iterAddMulBA isAddMul bPtr oPtr mul n2 j2 carry2 mem2 hz2 hfb2 hfo2 := by
  subst hn hj hc hm; rfl
private theorem u64_add_ofNat_step (j : UInt64) (a : Nat) :
    (j + 1) + UInt64.ofNat a = j + UInt64.ofNat (a + 1) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat.inj
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; unfold UInt64.toNat UInt64.ofNat
  dsimp only; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.add_comm 1 a]
private theorem ptr_step_fit {n : Nat} {ptr j : UInt64} {off cnt : USize} {sz sz' : Nat}
    (hsz : sz < USize.size) (hsz' : sz' = sz) (hcnt : cnt.toNat = n + 1)
    (hj1 : (j + 1).toNat = j.toNat + 1) (hfb : ptr.toNat + (j.toNat + cnt.toNat) * 8 ≤ sz)
    (hoff : off = (ptr + (j <<< 3)).toUSize) (hfit : off.toNat + cnt.toNat * 8 ≤ sz) :
    off.toNat + 7 < sz ∧ (off + (8 : USize)).toNat + (cnt - 1).toNat * 8 ≤ sz' ∧
      ptr.toNat + ((j + 1).toNat + (cnt - 1).toNat) * 8 ≤ sz' ∧
      (2 ≤ cnt.toNat → off + (8 : USize) = (ptr + ((j + 1) <<< 3)).toUSize) := by
  have hpos : 1 ≤ cnt.toNat := by omega
  have hmulSub : (cnt - 1).toNat * 8 + 8 = cnt.toNat * 8 := by rw [usize_sub1_toNat hpos,
    Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left 8 hpos)]
  refine ⟨by omega, ?_, ?_, fun hge2 => hoff ▸ ptr_add8_next ptr j sz hsz (Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.add_le_add_left hge2 j.toNat)) ptr.toNat)
    hfb)⟩
  · rw [usize_add8_toNat hpos hsz hfit, hsz', Nat.add_assoc, Nat.add_comm 8 _, hmulSub]; exact hfit
  · rw [hj1, usize_sub1_toNat hpos, hsz', show j.toNat + 1 + (cnt.toNat - 1) = j.toNat + cnt.toNat
      by omega]; exact hfb
private theorem core_eq_iterAddMulBA (isAddMul : Bool) (hi : ByteArray) (sCarry sZero : Slot)
    (hasZeroInit : Bool) (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size) (bPtr oPtr j mul carry : UInt64) (cnt : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfb : bPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size)
    (hfo : oPtr.toNat + (j.toNat + cnt.toNat) * 8 ≤ mem.size) {bOff oOff : USize}
    (hbOff : bOff = (bPtr + (j <<< 3)).toUSize) (hoOff : oOff = (oPtr + (j <<< 3)).toUSize)
    (hbFit : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hoFit : oOff.toNat + cnt.toNat * 8 ≤ mem.size) :
    (if isAddMul then addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff oOff cnt mul
      carry mem hsz hbFit hoFit else mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff
      oOff cnt mul carry mem hsz hbFit hoFit) =
    let res := iterAddMulBA isAddMul bPtr oPtr mul cnt.toNat j carry mem hsz hfb hfo
    some (finishAddMulHi hi sCarry sZero hasZeroInit res.2 okCarry okZero hhi, res.1) := by
  obtain ⟨n, hcntN⟩ : ∃ n : Nat, cnt.toNat = n := ⟨cnt.toNat, rfl⟩
  induction n generalizing cnt bOff oOff j carry mem with
  | zero =>
    have hc0 : cnt = 0 := USize.toNat.inj hcntN; subst hc0
    have hiter : iterAddMulBA isAddMul bPtr oPtr mul (0 : USize).toNat j carry mem hsz hfb hfo =
        (mem, carry) := by rw [iterAddMulBA_congr (show (0 : USize).toNat = 0 from rfl) rfl rfl rfl
          (hz1 := hsz) (hz2 := hsz) (hfb1 := hfb) (hfb2 := hfb) (hfo1 := hfo) (hfo2 := hfo)]; rfl
    rw [hiter]; cases isAddMul <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | (unfold mul1Core; simp only [beq_self_eq_true, ↓reduceDIte])
            | (unfold addMul1Core; simp only [beq_self_eq_true, ↓reduceDIte])
  | succ n ih =>
    have hne0 : (cnt == 0) = false := beq_false_of_ne fun h => by simp [h] at hcntN
    have hj1 := u64_add1_toNat hsz (by omega : j.toNat + 1 ≤ mem.size)
    have hsub : (cnt - 1).toNat = n := by rw [usize_sub1_toNat (by omega), hcntN]; rfl
    have hbf := ptr_step_fit hsz rfl hcntN hj1 hfb hbOff hbFit
    have hof := ptr_step_fit hsz rfl hcntN hj1 hfo hoOff hoFit
    rw [iterAddMulBA_congr (n2 := n + 1) hcntN rfl rfl rfl (hz1 := hsz) (hz2 := hsz)
      (hfb1 := hfb) (hfb2 := by rw [← hcntN]; exact hfb) (hfo1 := hfo)
      (hfo2 := by rw [← hcntN]; exact hfo)]
    unfold iterAddMulBA; dsimp only; have hb7 : bOff.toNat + 7 < mem.size := by omega
    have ho7 : oOff.toNat + 7 < mem.size := by omega
    let p := if isAddMul then addMul1Step (ld8 mem bOff hb7 hsz) (ld8 mem oOff ho7 hsz) mul carry
      else mul1Step (ld8 mem bOff hb7 hsz) mul carry
    let mem1 := st8 mem oOff p.1 ho7 hsz
    have hstSz : mem1.size = mem.size := addmul_st8_size mem oOff p.1 ho7 hsz
    have hlimb : limbStepBA isAddMul bPtr oPtr mul j carry mem hsz (by rw [← hbOff]; exact hbf.1)
        (by rw [← hoOff]; exact hof.1) = (mem1, p.2) := by subst hbOff hoOff; cases isAddMul <;> rfl
    cases n with
    | zero =>
      have hc1 : (cnt - 1 == 0) = true := decide_eq_true (USize.toNat.inj hsub)
      rw [show iterAddMulBA isAddMul bPtr oPtr mul 0 _ _ _ _ _ _ = (mem1, p.2) from hlimb ▸ rfl]
      dsimp only [p, mem1]; cases isAddMul <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | (unfold mul1Core; simp only [hne0, Bool.false_eq_true, ↓reduceDIte];
                  unfold mul1Core; simp only [hc1, ↓reduceDIte])
              | (unfold addMul1Core; simp only [hne0, Bool.false_eq_true, ↓reduceDIte];
                  unfold addMul1Core; simp only [hc1, ↓reduceDIte])
    | succ m =>
      have hrec : (if isAddMul then addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi bOff
            oOff cnt mul carry mem hsz hbFit hoFit else mul1Core hi sCarry sZero hasZeroInit
            okCarry okZero hhi bOff oOff cnt mul carry mem hsz hbFit hoFit) =
          (if isAddMul then addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi (bOff + 8)
              (oOff + 8) (cnt - 1) mul p.2 mem1 (hstSz ▸ hsz) (hstSz ▸ hbf.2.1) (hstSz ▸ hof.2.1)
           else mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi (bOff + 8) (oOff + 8)
              (cnt - 1) mul p.2 mem1 (hstSz ▸ hsz) (hstSz ▸ hbf.2.1) (hstSz ▸ hof.2.1)) := by
        dsimp only [p, mem1]; cases isAddMul <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          first | ((conv => lhs; unfold mul1Core); simp only [hne0, Bool.false_eq_true,
                    ↓reduceDIte])
                | ((conv => lhs; unfold addMul1Core); simp only [hne0, Bool.false_eq_true,
                    ↓reduceDIte])
      rw [hrec, ih (j + 1) p.2 (cnt - 1) mem1 (hstSz ▸ hsz) (hstSz ▸ hbf.2.2.1)
        (hstSz ▸ hof.2.2.1) (hbf.2.2.2 (by omega)) (hof.2.2.2 (by omega)) (hstSz ▸ hbf.2.1)
        (hstSz ▸ hof.2.1) hsub, iterAddMulBA_congr (isAddMul := isAddMul) hsub rfl
        (congrArg Prod.snd hlimb).symm (congrArg Prod.fst hlimb).symm
        (hz1 := by rw [hstSz]; exact hsz) (hz2 := by rw [limbStepBA_size]; exact hsz)
        (hfb1 := by rw [hstSz]; exact hbf.2.2.1)
        (hfb2 := by rw [limbStepBA_size, hj1]; omega) (hfo1 := by rw [hstSz]; exact hof.2.2.1)
        (hfo2 := by rw [limbStepBA_size, hj1]; omega)]

/-! ## 3b. Branch Specs, Recognizer Unpackers & Concrete Loop Body Execution -/
private theorem mulHi64_comm (a b : UInt64) : mulHi64 a b = mulHi64 b a :=
  UInt64.toNat.inj (by rw [mulHi64_toNat, mulHi64_toNat, Nat.mul_comm])
private def ArchSame (a b : AddMulMatchArch) : Prop := a.sIdx = b.sIdx ∧ a.sB = b.sB ∧
  a.sO = b.sO ∧ a.sMul = b.sMul ∧ a.sCarry = b.sCarry ∧ a.sZero = b.sZero ∧
  a.isAddMul = b.isAddMul ∧ a.hasZeroInit = b.hasZeroInit
private def ArchEqDesc (a : AddMulMatchArch) (d : AddMulDesc) : Prop := a.sIdx = d.sIdx ∧
  a.sB = d.sB ∧ a.sO = d.sO ∧ a.sMul = d.sMul ∧ a.sCarry = d.sCarry ∧ a.sZero = d.sZero ∧
  a.isAddMul = d.isAddMul ∧ a.hasZeroInit = d.hasZeroInit
private def carryList (isAddMul : Bool) (l : AddMulLimbLay) : List Slot :=
  if isAddMul then [l.hi, l.cA, l.cB] else [l.hi, l.cA]
private def ArchTailEq (a : AddMulMatchArch) (isAddMul : Bool) (l : AddMulLimbLay) : Prop :=
  a.hiPrev = l.hi ∧ a.cAPrev = l.cA ∧ a.cBPrev = (if isAddMul then l.cB else l.cA)
private theorem ArchSame.trans {a b c : AddMulMatchArch} (h1 : ArchSame a b)
    (h2 : ArchSame b c) : ArchSame a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩
private theorem ite_some_eq {α : Type} {c : Prop} [Decidable c] {a b : α}
    (h : (if c then some a else none) = some b) : c ∧ a = b := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h; exact ⟨hc, Option.some.inj h⟩; cases h
private theorem ite2_some_eq {α : Type} {p1 p2 : Bool} {x1 x2 y : α}
    (h : (if p1 then some x1 else if p2 then some x2 else none) = some y) :
    (p1 = true ∧ x1 = y) ∨ (p2 = true ∧ x2 = y) := by
  cases hc : p1 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  exact .inr (ite_some_eq h); exact .inl ⟨rfl, Option.some.inj h⟩
private theorem matchAddM2?_spec {ins : Instr} {base exp dst : Slot} {comm : Bool}
    (hm : matchAddM2? ins base exp = some (dst, comm)) : ins = .addM dst
      (if comm then exp else base) (if comm then base else exp) 0xffffffffffffffff := by
  unfold matchAddM2? at hm; split at hm; rotate_left; cases hm
  rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
    obtain ⟨rfl, rfl⟩ := hp; rw [h.1, h.2]; rfl)
private theorem matchAddc2?_spec {ins : Instr} {x0 y0 c0 d0 d1 : Slot} {comm : Bool}
    (hm : matchAddc2? ins x0 y0 c0 = some (d0, d1, comm)) : ins = .addc d0 d1
      (if comm then y0 else x0) (if comm then x0 else y0) c0 64 0xffffffffffffffff := by
  unfold matchAddc2? at hm; split at hm; rotate_left; cases hm
  next _ _ _ _ c =>
  split at hm; · cases hm
  next hceq =>
  rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
    obtain ⟨rfl, rfl, rfl⟩ := hp; rw [h.1, h.2, (by simpa using hceq : c = c0)]; rfl)
private theorem matchAddcFromOpt?_spec {slice : Array Instr} {off : Nat} {sZero : Slot}
    {cinW? : Option Slot} {lo cInBit loA cA sCarryOrHi : Slot} {comm : Bool}
    (hm : matchAddcFromOpt? slice off sZero cinW? lo cInBit = some (loA, cA, sCarryOrHi, comm)) :
    (∀ w, cinW? = some w → sCarryOrHi = w) ∧
    slice[off]? = some (.addc loA cA (if comm then sCarryOrHi else lo)
      (if comm then lo else sCarryOrHi) (if cinW?.isSome then cInBit else sZero)
      64 0xffffffffffffffff) := by
  unfold matchAddcFromOpt? at hm; cases hcw : cinW? <;> rw [hcw] at hm <;> split at hm
  · next _ _ _ _ _ _ hbad _ => cases hbad
  · next d0 d1 a b c _ hs =>
    split at hm; · cases hm
    next hcz =>
    have hceq : c = sZero := by simpa using hcz
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ hh => by cases hh), by rw [hs, h.1, hceq]; rfl⟩)
  · cases hm
  · next cinW' d0 d1 a b c h1 hs =>
    obtain rfl := Option.some.inj h1; split at hm; · cases hm
    next hcb =>
    have hceq : c = cInBit := by simpa using hcb
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ hh => Option.some.inj hh), by rw [hs, h.1, h.2, hceq]; rfl⟩)
  · next _ _ _ _ _ hbad _ => cases hbad
  · cases hm
private structure LimbCodeSpec (slice : Array Instr) (sIdx sB sO sMul sZero sCarry : Slot)
    (isAddMul : Bool) (off nextOff : Nat) (l : AddMulLimbLay)
    (cinW? : Option Slot) (cinA cinB : Slot) : Prop where
  m_hdr : let off0 := if l.m == 0 then off else off + 1
    if l.m == 0 then l.jSlot = sIdx else slice[off]? =
      some (.addI l.jSlot sIdx (UInt64.ofNat l.m) 0xffffffffffffffff) ∧ off0 = off + 1
  shl_eq : slice[(if l.m == 0 then off else off + 1)]? =
    some (.shlI l.tmpIdx l.jSlot 3 0xffffffffffffffff)
  addB_eq : slice[(if l.m == 0 then off else off + 1) + 1]? = some (.addM l.bAddr
    (if l.addBComm then l.tmpIdx else sB) (if l.addBComm then sB else l.tmpIdx) 0xffffffffffffffff)
  ldB_eq : slice[(if l.m == 0 then off else off + 1) + 2]? =
    some (.ld8 l.bVal l.bAddr 0xffffffffffffffff)
  umul_eq : slice[(if l.m == 0 then off else off + 1) + 3]? = some (.umulw l.lo l.hi
    (if l.mulComm then sMul else l.bVal) (if l.mulComm then l.bVal else sMul) 64 0xffffffffffffffff)
  zero_eq : if l.zeroInitHere then l.m = 0 ∧
    slice[(if l.m == 0 then off else off + 1) + 4]? = some (.movI sZero 0) else True
  addcA_eq : let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    let cinW := match cinW? with | none => sCarry | some w => w
    slice[off1]? = some (.addc l.loA l.cA (if l.addcAComm then cinW else l.lo)
      (if l.addcAComm then l.lo else cinW) cinA 64 0xffffffffffffffff)
  addO_eq : let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    slice[off1 + 1]? = some (.addM l.dstAddr (if l.addOComm then l.tmpIdx else sO)
      (if l.addOComm then sO else l.tmpIdx) 0xffffffffffffffff)
  store_eq : let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4; if !isAddMul then
      slice[off1 + 2]? = some (.st8 l.loA l.dstAddr) ∧ nextOff = off1 + 3 ∧ l.cB = l.cA
    else slice[off1 + 2]? = some (.ld8 l.ov l.dstAddr 0xffffffffffffffff) ∧
      slice[off1 + 3]? = some (.addc l.sum l.cB (if l.addcBComm then l.loA else l.ov)
        (if l.addcBComm then l.ov else l.loA) cinB 64 0xffffffffffffffff) ∧
      slice[off1 + 4]? = some (.st8 l.sum l.dstAddr) ∧ nextOff = off1 + 5
  end_le : nextOff ≤ slice.size
private theorem LimbCodeSpec.of_arch {slice : Array Instr} {a b : AddMulMatchArch}
    {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    (hab : ArchSame a b) (h : LimbCodeSpec slice a.sIdx a.sB a.sO a.sMul a.sZero a.sCarry
      a.isAddMul off nextOff l cinW? cinA cinB) : LimbCodeSpec slice b.sIdx b.sB b.sO b.sMul
      b.sZero b.sCarry b.isAddMul off nextOff l cinW? cinA cinB := by
  rcases hab with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]; exact h
private theorem LimbCodeSpec.off_lt {slice : Array Instr} {sIdx sB sO sMul sZero sCarry : Slot}
    {isAddMul : Bool} {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot}
    {cinA cinB : Slot}
    (h : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off nextOff l cinW? cinA cinB) :
    off < nextOff := by
  have hst := h.store_eq; dsimp only at hst
  cases ha : isAddMul <;> cases hz : l.zeroInitHere <;> cases hm0 : (l.m == 0) <;>
    (simp only [ha, hz, hm0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hst
     omega)
private theorem matchLimbHdr?_spec {slice : Array Instr} {off m : Nat}
    {arch? : Option AddMulMatchArch} {jSlot : Slot} {off0 : Nat} (hmZero : (m == 0) = arch?.isNone)
    (hm : matchLimbHdr? slice off m arch? = some (jSlot, off0)) :
    off0 = (if m == 0 then off else off + 1) ∧
    (if m == 0 then arch? = none ∧ ∃ x, slice[off]? = some (.shlI x jSlot 3 0xffffffffffffffff)
     else ∃ a, arch? = some a ∧
       slice[off]? = some (.addI jSlot a.sIdx (UInt64.ofNat m) 0xffffffffffffffff)) := by
  unfold matchLimbHdr? at hm; by_cases hm0 : m == 0
  · have hnone : arch? = none := by cases h : arch? <;> simp [h, hm0] at hmZero ⊢
    simp only [hm0, ↓reduceIte] at hm ⊢; split at hm
    · next x _ heq => simp at hm; exact ⟨hm.2.symm, hnone, x, hm.1 ▸ heq⟩
    · cases hm
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    cases harch : arch? with | none => simp [harch] at hm | some a =>
    rw [harch] at hm; dsimp only at hm; split at hm; rotate_left; cases hm
    next j' sI' imm heq =>
    obtain ⟨hc, hp⟩ := ite_some_eq hm
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hc hp
    exact ⟨hp.2.symm, a, rfl, hp.1 ▸ hc.1 ▸ hc.2 ▸ heq⟩
private theorem matchAddMOpt?_spec {ins : Instr} {tmpIdx dst src : Slot}
    {arch? : Option AddMulMatchArch} {getSlot : AddMulMatchArch → Slot} {comm : Bool}
    (hm : matchAddMOpt? ins tmpIdx arch? getSlot = some (dst, src, comm)) :
    (∀ a, arch? = some a → src = getSlot a) ∧ ins = .addM dst
      (if comm then tmpIdx else src) (if comm then src else tmpIdx) 0xffffffffffffffff := by
  unfold matchAddMOpt? at hm; cases harch : arch? with
  | none =>
    rw [harch] at hm; dsimp only at hm; split at hm; rotate_left; cases hm
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl⟩ := hp; exact ⟨(fun _ hh => by cases hh), by rw [h.1]; rfl⟩)
  | some a =>
    rw [harch] at hm; dsimp only at hm
    cases hm2 : matchAddM2? ins (getSlot a) tmpIdx with | none => simp [hm2] at hm | some p =>
    rw [hm2] at hm; simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨(fun _ h => Option.some.inj h ▸ rfl), matchAddM2?_spec hm2⟩
private theorem matchMulOp?_spec {mx my bVal sMul : Slot} {arch? : Option AddMulMatchArch}
    {mulComm : Bool} (hm : matchMulOp? mx my bVal arch? = some (sMul, mulComm)) :
    (∀ a, arch? = some a → sMul = a.sMul) ∧
    (if mulComm then sMul else bVal) = mx ∧ (if mulComm then bVal else sMul) = my := by
  unfold matchMulOp? at hm; cases harch : arch? <;> rw [harch] at hm <;> dsimp only at hm <;>
    (rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp; obtain ⟨rfl, rfl⟩ := hp))
  · exact ⟨(fun _ hh => by cases hh), h.1.symm, rfl⟩
  · exact ⟨(fun _ hh => by cases hh), rfl, h.1.symm⟩
  · exact ⟨(fun _ hh => Option.some.inj hh ▸ rfl), h.1.symm, h.2.symm⟩
  · exact ⟨(fun _ hh => Option.some.inj hh ▸ rfl), h.2.symm, h.1.symm⟩
private theorem matchZAndSZero?_spec {slice : Array Instr} {off0 m : Nat}
    {arch? : Option AddMulMatchArch} {zInitHere : Bool} {off1 : Nat} {sZero : Slot}
    (hmZero : (m == 0) = arch?.isNone)
    (hm : matchZAndSZero? slice off0 m arch? = some (zInitHere, off1, sZero)) :
    off1 = (if zInitHere then off0 + 5 else off0 + 4) ∧
    (zInitHere = true → m = 0 ∧ slice[off0 + 4]? = some (.movI sZero 0)) ∧
    (m ≠ 0 → zInitHere = false) ∧ (∀ a, arch? = some a → sZero = a.sZero) := by
  unfold matchZAndSZero? at hm; by_cases hm0 : m == 0
  · have hmEq : m = 0 := by simpa using hm0
    have haNone : arch? = none := by cases hc : arch? <;> simp [hc, hm0] at hmZero ⊢
    rw [haNone] at hm; simp only [hm0, ↓reduceIte] at hm; split at hm; rotate_left; cases hm
    split at hm
    · next sZ h4 =>
      obtain ⟨hc, hp⟩ := ite_some_eq hm
      simp only [Option.all_some, beq_iff_eq, Prod.mk.injEq] at hc hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, fun _ => ⟨hmEq, hc ▸ h4⟩, fun h => absurd hmEq h, fun _ h => by cases haNone ▸ h⟩
    · simp only [Option.all_none, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, (fun h => by cases h), fun h => absurd hmEq h, fun _ h => by cases haNone ▸ h⟩
  · obtain ⟨a, haEq⟩ : ∃ a, arch? = some a := by cases hc : arch? <;> simp [hc, hm0] at hmZero ⊢
    rw [haEq] at hm; simp only [Bool.eq_false_iff.mpr hm0, Bool.false_eq_true, ↓reduceIte] at hm
    simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, (fun h => by cases h), fun _ => rfl,
      fun _ h => Option.some.inj (haEq.symm.trans h) ▸ rfl⟩
private theorem matchLimbOAndStore?_spec {slice : Array Instr} {off1 m : Nat}
    {jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi : Slot}
    {addBComm mulComm addcAComm zInitHere : Bool} {arch? : Option AddMulMatchArch}
    {lay : AddMulLimbLay} {nextOff : Nat} {archOut : AddMulMatchArch} (hm : matchLimbOAndStore?
      slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi addBComm mulComm
      addcAComm zInitHere arch? = some (lay, nextOff, archOut)) : lay.m = m ∧ lay.jSlot = jSlot ∧
    lay.tmpIdx = tmpIdx ∧ lay.bAddr = bAddr ∧ lay.bVal = bVal ∧ lay.lo = lo ∧ lay.hi = hi ∧
    lay.loA = loA ∧ lay.cA = cA ∧ lay.addBComm = addBComm ∧ lay.mulComm = mulComm ∧
    lay.addcAComm = addcAComm ∧ lay.zeroInitHere = zInitHere ∧
    archOut.sIdx = arch?.elim jSlot (·.sIdx) ∧ archOut.sB = arch?.elim sB (·.sB) ∧
    archOut.sMul = arch?.elim sMul (·.sMul) ∧ archOut.sZero = arch?.elim sZero (·.sZero) ∧
    archOut.hasZeroInit = arch?.elim zInitHere (·.hasZeroInit) ∧
    archOut.sCarry = arch?.elim sCarryOrHi (·.sCarry) ∧ archOut.hiPrev = hi ∧
    archOut.cAPrev = cA ∧ (arch?.all (fun a => a.isAddMul == archOut.isAddMul) = true) ∧
    (arch?.all (fun a => a.sO == archOut.sO) = true) ∧ slice[off1 + 1]? = some (.addM lay.dstAddr
      (if lay.addOComm then tmpIdx else archOut.sO) (if lay.addOComm then archOut.sO else tmpIdx)
      0xffffffffffffffff) ∧ (if !archOut.isAddMul then
        slice[off1 + 2]? = some (.st8 loA lay.dstAddr) ∧ nextOff = off1 + 3 ∧
        lay.cB = cA ∧ archOut.cBPrev = cA
      else let cinB := arch?.elim sZero (·.cBPrev); slice[off1 + 2]? = some (.ld8 lay.ov lay.dstAddr
          0xffffffffffffffff) ∧ slice[off1 + 3]? = some (.addc lay.sum lay.cB (if lay.addcBComm
          then loA else lay.ov) (if lay.addcBComm then lay.ov else loA) cinB 64 0xffffffffffffffff)
        ∧ slice[off1 + 4]? = some (.st8 lay.sum lay.dstAddr) ∧ nextOff = off1 + 5 ∧
        archOut.cBPrev = lay.cB) := by
  unfold matchLimbOAndStore? at hm; dsimp only at hm
  cases h1 : slice[off1 + 1]? with | none => simp [h1] at hm | some insO =>
  rw [h1] at hm; dsimp only at hm
  cases ho : matchAddMOpt? insO tmpIdx arch? (·.sO) with | none => simp [ho] at hm | some po =>
  obtain ⟨dstAddr, sO, addOComm⟩ := po; rw [ho] at hm; dsimp only at hm
  obtain ⟨hsOEq, hinsOEq⟩ := matchAddMOpt?_spec ho
  cases h2 : slice[off1 + 2]? with | none => simp [h2] at hm | some ins2 =>
  rw [h2] at hm; split at hm
  · next _ _ heq2 =>
    obtain rfl := Option.some.inj heq2; obtain ⟨hcond, hp⟩ := ite_some_eq hm
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hcond hp
    obtain ⟨⟨hAll, hsum⟩, hdst⟩ := hcond; cases ha : arch?
    · rw [ha] at hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, congrArg some hinsOEq, by simp [hsum, hdst]⟩
    · rename_i a; rw [ha] at hAll hsOEq hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      have haddF : a.isAddMul = false := by simpa using hAll
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, by simp [haddF], by simp, hsOEq _ rfl ▸ congrArg some hinsOEq,
        by simp [haddF, hsum, hdst]⟩
  · next ov _ heq2 =>
    obtain rfl := Option.some.inj heq2; split at hm; rotate_left; cases hm
    next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨hAll, hdst⟩ := hcond
    cases h3 : slice[off1 + 3]? with | none => simp [h3] at hm | some insAddcB =>
    cases h4 : slice[off1 + 4]? with | none => simp [h3, h4] at hm | some ins4 =>
    cases ins4
    case st8 sum' dstAddr'' =>
      rw [h3, h4] at hm; dsimp only at hm; cases ha : arch?
      · rw [ha] at hm; dsimp only at hm
        cases hc2 : matchAddc2? insAddcB ov loA sZero with | none => simp [hc2] at hm | some p =>
        rcases p with ⟨sum, cB, addcBComm⟩; rw [hc2] at hm; dsimp only at hm
        obtain ⟨heq2, hp⟩ := ite_some_eq hm; simp only [Bool.and_eq_true, beq_iff_eq,
          Prod.mk.injEq] at heq2 hp; obtain ⟨rfl, rfl, rfl⟩ := hp
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, congrArg some hinsOEq, ⟨by simp [hdst], congrArg some
          (matchAddc2?_spec hc2), by simp [heq2.1, heq2.2], rfl, rfl⟩⟩
      · rename_i a; rw [ha] at hm hAll hsOEq; dsimp only at hm
        cases hc2 : matchAddc2? insAddcB ov loA a.cBPrev with | none => simp [hc2] at hm | some p =>
        rcases p with ⟨sum, cB, addcBComm⟩; rw [hc2] at hm; dsimp only at hm
        obtain ⟨heq2, hp⟩ := ite_some_eq hm; simp only [Bool.and_eq_true, beq_iff_eq,
          Prod.mk.injEq] at heq2 hp; obtain ⟨rfl, rfl, rfl⟩ := hp
        have haddT : a.isAddMul = true := by simpa using hAll
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, by simp [haddT], by simp, hsOEq _ rfl ▸ congrArg some hinsOEq, by
            rw [ite_eq_right_iff.mpr fun h => by simp [haddT] at h]
            exact ⟨by simp [hdst], congrArg some (matchAddc2?_spec hc2), by simp [heq2.1, heq2.2],
              rfl, rfl⟩⟩
    all_goals simp [h3, h4] at hm
  · cases hm
private theorem matchLimb?_spec {slice : Array Instr} {off m : Nat} {arch? : Option AddMulMatchArch}
    {lay : AddMulLimbLay} {nextOff : Nat} {archOut : AddMulMatchArch}
    (hmZero : (m == 0) = arch?.isNone)
    (hm : matchLimb? slice off m arch? = some (lay, nextOff, archOut)) :
    lay.m = m ∧ (∀ a, arch? = some a → ArchSame a archOut) ∧ (m = 0 → archOut.hasZeroInit =
      lay.zeroInitHere) ∧ (m ≠ 0 → lay.zeroInitHere = false) ∧ ArchTailEq archOut archOut.isAddMul
      lay ∧ LimbCodeSpec slice archOut.sIdx archOut.sB archOut.sO archOut.sMul archOut.sZero
      archOut.sCarry archOut.isAddMul off nextOff lay (arch?.map (·.hiPrev))
      (arch?.elim archOut.sZero (·.cAPrev)) (arch?.elim archOut.sZero (·.cBPrev)) := by
  unfold matchLimb? at hm
  cases hhdr : matchLimbHdr? slice off m arch? with | none => simp [hhdr] at hm | some p =>
  rcases p with ⟨jSlot, off0⟩; rw [hhdr] at hm; dsimp only at hm
  obtain ⟨hoff0Eq, hhdrProp⟩ := matchLimbHdr?_spec hmZero hhdr; split at hm; rotate_left; cases hm
  next tmpIdx jSlot' insAddB bVal bAddr' lo hi mx my hS hB hL hU =>
  split at hm; · cases hm
  rw [show jSlot' = jSlot by simpa [bne_iff_ne] using ‹¬(jSlot' != jSlot) = true›] at hS
  cases hbm : matchAddMOpt? insAddB tmpIdx arch? (·.sB) with
  | none => simp [hbm] at hm | some pb =>
  rcases pb with ⟨bAddr, sB, addBComm⟩; rw [hbm] at hm; dsimp only at hm
  obtain ⟨hsBEq, hinsBEq⟩ := matchAddMOpt?_spec hbm; split at hm; · cases hm
  rw [show bAddr' = bAddr by simpa [bne_iff_ne] using ‹¬(bAddr' != bAddr) = true›] at hL
  cases hmm : matchMulOp? mx my bVal arch? with | none => simp [hmm] at hm | some pm =>
  rcases pm with ⟨sMul, mulComm⟩; rw [hmm] at hm; dsimp only at hm
  obtain ⟨hsMulEq, hmx, hmy⟩ := matchMulOp?_spec hmm
  cases hzm : matchZAndSZero? slice off0 m arch? with | none => simp [hzm] at hm | some pz =>
  rcases pz with ⟨zInitHere, off1, sZero⟩; rw [hzm] at hm; dsimp only at hm
  have hmn :
      (match matchAddcFromOpt? slice off1 sZero (arch?.map (·.hiPrev)) lo
          (arch?.elim sZero (·.cAPrev)) with
        | none => none
        | some (loA, cA, sCarryOrHi, addcAComm) => matchLimbOAndStore? slice off1 m jSlot
          tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi addBComm mulComm addcAComm
          zInitHere arch?) = some (lay, nextOff, archOut) := by cases arch? <;> exact hm
  obtain ⟨hoff1Eq, hzT, hmNz, hsZeroEq⟩ := matchZAndSZero?_spec hmZero hzm
  cases ham : matchAddcFromOpt? slice off1 sZero (arch?.map (·.hiPrev)) lo
      (arch?.elim sZero (·.cAPrev)) with | none => simp [ham] at hmn | some pa =>
  rcases pa with ⟨loA, cA, sCarryOrHi, addcAComm⟩
  obtain ⟨hcinWEq, haddcEq⟩ := matchAddcFromOpt?_spec ham
  obtain ⟨hlm, hlj, hlt, hlb, hbv, hll, hlh, hloa, hlca, hlbc, hlmc, hlac, hlz, hoIdx, hoB, hoMul,
    hoZ, hoHz, hoC, hoHi, hoCA, hoAddAll, hoOAll, hAddOEq, hStore⟩ :=
    matchLimbOAndStore?_spec (by simpa [ham] using hmn)
  have hsZOut : sZero = archOut.sZero := by
    cases ha : arch? <;> rw [ha] at hoZ; exact hoZ.symm; simp [hoZ, hsZeroEq _ ha]
  refine ⟨hlm, fun a ha => ?_, fun hm0 => ?_, fun hmNe => hlz ▸ hmNz hmNe,
    ⟨hoHi.trans hlh.symm, hoCA.trans hlca.symm, ?_⟩, ?_⟩
  · rw [ha] at hoAddAll hoOAll; simp only [Option.all_some, beq_iff_eq] at hoAddAll hoOAll
    exact ⟨by simp [hoIdx, ha], by simp [hoB, ha], hoOAll, by simp [hoMul, ha], by simp [hoC, ha],
      by simp [hoZ, ha], hoAddAll, by simp [hoHz, ha]⟩
  · have haN : arch? = none := by cases h : arch? <;> simp [h, hm0] at hmZero ⊢
    rw [hoHz, haN, hlz]; rfl
  · cases hadd : archOut.isAddMul <;> simp [hadd] at hStore ⊢
    exact hStore.2.2.2.trans hlca.symm; exact hStore.2.2.2.2
  · refine { m_hdr := ?_, shl_eq := by rw [hlm, ← hoff0Eq, hlt, hlj, hS], addB_eq := ?_,
             ldB_eq := by rw [hlm, ← hoff0Eq, hbv, hlb, hL], umul_eq := ?_, zero_eq := ?_,
             addcA_eq := ?_, store_eq := ?_, end_le := ?_,
             addO_eq := by dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq, hlt]; exact hAddOEq }
    · dsimp only; cases hm0 : (m == 0)
      · simp only [hlm, hm0, Bool.false_eq_true, ↓reduceIte] at hhdrProp ⊢
        obtain ⟨a, haEq, hs0⟩ := hhdrProp; rw [hlj, hoIdx, haEq]; exact ⟨hs0, trivial⟩
      · simp only [hlm, hm0, ↓reduceIte] at hhdrProp ⊢; rw [hlj, hoIdx, hhdrProp.1]; rfl
    · rw [hlm, ← hoff0Eq, hlb, hlt, hlbc, show archOut.sB = sB from by cases ha : arch? <;>
        (rw [ha] at hoB; first | simpa using hoB | simpa [hsBEq _ ha] using hoB), hB, hinsBEq]
    · rw [hlm, ← hoff0Eq, hll, hlh, hlmc, show archOut.sMul = sMul from by cases ha : arch? <;>
        (rw [ha] at hoMul; first | simpa using hoMul | simpa [hsMulEq _ ha] using hoMul),
        hbv, hmx, hmy, hU]
    · rw [hlm, ← hoff0Eq, hlz]; by_cases hzh : zInitHere = true
      · simp only [hzh, ↓reduceIte]; exact ⟨(hzT hzh).1, hsZOut ▸ (hzT hzh).2⟩
      · simp [hzh]
    · have hcinZ : (if (arch?.map (·.hiPrev)).isSome = true then arch?.elim sZero (·.cAPrev)
          else archOut.sZero) = arch?.elim archOut.sZero (·.cAPrev) := by cases arch? <;> rfl
      have heqC : (match arch?.map (·.hiPrev) with | none => archOut.sCarry | some w => w) =
          sCarryOrHi := by
        cases ha : arch?; simpa [ha] using hoC; exact (hcinWEq _ (by simp [ha])).symm
      dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq, hloa, hlca, hlac, hll, heqC, ← hcinZ]
      simpa [hsZOut] using haddcEq
    · dsimp only; rw [hlm, ← hoff0Eq, hlz, ← hoff1Eq]
      by_cases hadd : archOut.isAddMul = true <;> simp [hadd] at hStore ⊢
      · rw [hloa, show Option.elim arch? archOut.sZero (·.cBPrev) = arch?.elim sZero (·.cBPrev) from
          by cases arch? <;> simp [hsZOut]]
        exact ⟨hStore.1, hStore.2.1, hStore.2.2.1, hStore.2.2.2.1⟩
      · rw [hloa, hlca]; exact ⟨hStore.1, hStore.2.1, hStore.2.2.1⟩
    · by_cases hadd : archOut.isAddMul = true <;> simp [hadd] at hStore
      · rw [hStore.2.2.2.1]; exact lt_size_of_getElem?_some hStore.2.2.1
      · rw [hStore.2.1]; exact lt_size_of_getElem?_some hStore.1
private theorem LimbCodeSpec.nextOff_eq {slice : Array Instr}
    {sIdx sB sO sMul sZero sCarry : Slot} {isAddMul : Bool} {off nextOff : Nat}
    {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot}
    (h : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off nextOff l cinW? cinA cinB) :
    nextOff = (if l.m == 0 then off else off + 1) + (if l.zeroInitHere then 5 else 4) +
      (if !isAddMul then 3 else 5) := by
  have hs := h.store_eq
  by_cases hm : l.m == 0 <;> by_cases hz : l.zeroInitHere = true <;>
    by_cases ha : (!isAddMul) = true <;>
    simp only [hm, hz, ha, ↓reduceIte, Bool.false_eq_true] at hs ⊢ <;>
    first | exact hs.2.1 | exact hs.2.2.2
private structure FoldLatchSpec (fnEntry : Nat) (slice : Array Instr) (hdr foldOff : Nat)
    (arch : AddMulMatchArch) (unroll4 : Bool) (sLim tFold deadC1 deadC2 : Slot)
    (foldCarrySwap fold1Comm fold2Comm : Bool) (bodyLen exitOff : Nat) (hasJmp : Bool) : Prop where
  fold_eq : if !arch.isAddMul then foldOff + 1 ≤ slice.size ∧
      slice[foldOff]? = some (.addc arch.sCarry deadC1
        (if fold1Comm then arch.sZero else arch.hiPrev)
        (if fold1Comm then arch.hiPrev else arch.sZero) arch.cAPrev 64 0xffffffffffffffff)
    else let c1 := if foldCarrySwap then arch.cBPrev else arch.cAPrev
      let c2 := if foldCarrySwap then arch.cAPrev else arch.cBPrev
      foldOff + 2 ≤ slice.size ∧
      slice[foldOff]? = some (.addc tFold deadC1 (if fold1Comm then arch.sZero else arch.hiPrev)
        (if fold1Comm then arch.hiPrev else arch.sZero) c1 64 0xffffffffffffffff) ∧
      slice[foldOff + 1]? = some (.addc arch.sCarry deadC2 (if fold2Comm then arch.sZero else tFold)
        (if fold2Comm then tFold else arch.sZero) c2 64 0xffffffffffffffff)
  latch_eq : let latchOff := if !arch.isAddMul then foldOff + 1 else foldOff + 2
    if !unroll4 then latchOff + 1 ≤ slice.size ∧ bodyLen = latchOff + 1 - hdr ∧
      ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
        slice[latchOff]? = some (.incjlt arch.sIdx sLim backPc)
    else latchOff + 2 ≤ slice.size ∧ bodyLen = latchOff + 2 - hdr ∧
      slice[latchOff]? = some (.addI arch.sIdx arch.sIdx 4 0xffffffffffffffff) ∧
      ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
        slice[latchOff + 1]? = some (.jult arch.sIdx sLim backPc)
  exit_eq : let afterOff := hdr + bodyLen
    afterOff ≤ slice.size ∧ if hasJmp then ∃ exitPc : UInt32, fnEntry ≤ exitPc.toNat ∧
      exitPc.toNat - fnEntry = exitOff ∧ exitOff < slice.size ∧
      slice[afterOff]? = some (.jmp exitPc)
    else afterOff < slice.size ∧ exitOff = afterOff
private theorem tryOrder_spec {slice : Array Instr} {foldOff : Nat}
    {hiPrev sZero cFirst cSecond sCarry tFold deadC1 deadC2 : Slot}
    {inSwap outSwap comm1 comm2 : Bool} {latchOff : Nat} {insF1 insF2 : Instr}
    (hf1 : slice[foldOff]? = some insF1) (hf2 : slice[foldOff + 1]? = some insF2)
    (ht : (match matchAddc2? insF1 hiPrev sZero cFirst with
        | some (tF, d1, cm1) => match matchAddc2? insF2 tF sZero cSecond with
          | some (sC, d2, cm2) =>
            if sC == sCarry then some (tF, d1, d2, inSwap, cm1, cm2, foldOff + 2) else none
          | none => none
        | none => none) = some (tFold, deadC1, deadC2, outSwap, comm1, comm2, latchOff)) :
    outSwap = inSwap ∧ latchOff = foldOff + 2 ∧ foldOff + 2 ≤ slice.size ∧
    slice[foldOff]? = some (.addc tFold deadC1 (if comm1 then sZero else hiPrev)
      (if comm1 then hiPrev else sZero) cFirst 64 0xffffffffffffffff) ∧
    slice[foldOff + 1]? = some (.addc sCarry deadC2 (if comm2 then sZero else tFold)
      (if comm2 then tFold else sZero) cSecond 64 0xffffffffffffffff) := by
  cases hm1 : matchAddc2? insF1 hiPrev sZero cFirst with | none => simp [hm1] at ht | some p1 =>
  rcases p1 with ⟨tF, d1, cm1⟩; rw [hm1] at ht; dsimp only at ht
  cases hm2 : matchAddc2? insF2 tF sZero cSecond with | none => simp [hm2] at ht | some p2 =>
  rcases p2 with ⟨sC, d2, cm2⟩; rw [hm2] at ht; dsimp only at ht
  obtain ⟨hsc, hp⟩ := ite_some_eq ht; simp only [beq_iff_eq, Prod.mk.injEq] at hsc hp
  obtain ⟨rfl, rfl, rfl, hsw, rfl, rfl, rfl⟩ := hp
  exact ⟨hsw.symm, rfl, lt_size_of_getElem?_some hf2, by rw [hf1, matchAddc2?_spec hm1],
    by rw [hf2, matchAddc2?_spec hm2, hsc]⟩
private theorem matchFoldAndLatch?_spec {fnEntry : Nat} {slice : Array Instr}
    {hdr foldOff : Nat} {arch : AddMulMatchArch} {unroll4 : Bool}
    {sLim tFold deadC1 deadC2 : Slot} {foldCarrySwap fold1Comm fold2Comm : Bool}
    {bodyLen exitOff : Nat} {hasJmp : Bool} (hm : matchFoldAndLatch? fnEntry slice hdr foldOff arch
      unroll4 = some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, bodyLen,
        exitOff, hasJmp)) : FoldLatchSpec fnEntry slice hdr foldOff arch unroll4 sLim tFold deadC1
      deadC2 foldCarrySwap fold1Comm fold2Comm bodyLen exitOff hasJmp := by
  unfold matchFoldAndLatch? at hm; dsimp only at hm; split at hm; · cases hm
  next tFold' deadC1' deadC2' fSwap f1C f2C latchOff hfold =>
  have hfoldProp : latchOff = (if !arch.isAddMul then foldOff + 1 else foldOff + 2) ∧
      (if !arch.isAddMul then foldOff + 1 ≤ slice.size ∧ slice[foldOff]? = some (.addc arch.sCarry
          deadC1' (if f1C then arch.sZero else arch.hiPrev)
          (if f1C then arch.hiPrev else arch.sZero) arch.cAPrev 64 0xffffffffffffffff)
       else let c1 := if fSwap then arch.cBPrev else arch.cAPrev
          let c2 := if fSwap then arch.cAPrev else arch.cBPrev
          foldOff + 2 ≤ slice.size ∧ slice[foldOff]? = some (.addc tFold' deadC1'
            (if f1C then arch.sZero else arch.hiPrev) (if f1C then arch.hiPrev else arch.sZero)
            c1 64 0xffffffffffffffff) ∧ slice[foldOff + 1]? = some (.addc arch.sCarry deadC2'
            (if f2C then arch.sZero else tFold') (if f2C then tFold' else arch.sZero)
            c2 64 0xffffffffffffffff)) := by
    by_cases ha : arch.isAddMul = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
      cases hf1 : slice[foldOff]? with | none => simp [hf1] at hfold | some insF1 =>
      cases hf2 : slice[foldOff + 1]? with | none => simp [hf1, hf2] at hfold | some insF2 =>
      rw [hf1, hf2] at hfold; dsimp only at hfold; split at hfold
      · next r hr =>
        obtain rfl := Option.some.inj hfold
        obtain ⟨hfSw, hl, hsz, h1, h2⟩ := tryOrder_spec (inSwap := false) hf1 hf2 hr
        subst hfSw; exact ⟨hl, hsz, hf1 ▸ h1, hf2 ▸ h2⟩
      · have hsw : fSwap = true := by
          split at hfold; rotate_left; cases hfold; split at hfold; rotate_left; cases hfold
          obtain ⟨_, hp⟩ := ite_some_eq hfold; simp only [Prod.mk.injEq] at hp
          exact hp.2.2.2.1.symm
        subst hsw; obtain ⟨_, hl, hsz, h1, h2⟩ := tryOrder_spec (inSwap := true) hf1 hf2 hfold
        exact ⟨hl, hsz, hf1 ▸ h1, hf2 ▸ h2⟩
    · simp only [Bool.eq_false_iff.mpr ha, Bool.not_false, ↓reduceIte] at hfold ⊢
      cases hf1 : slice[foldOff]? with | none => simp [hf1] at hfold | some insF1 =>
      rw [hf1] at hfold; dsimp only at hfold
      cases hm1 : matchAddc2? insF1 arch.hiPrev arch.sZero arch.cAPrev with
      | none => simp [hm1] at hfold | some p1 =>
      rcases p1 with ⟨sC, d1, cm1⟩; rw [hm1] at hfold; dsimp only at hfold
      obtain ⟨hsc, hp⟩ := ite_some_eq hfold; simp only [beq_iff_eq, Prod.mk.injEq] at hsc hp
      obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl⟩ := hp
      exact ⟨rfl, lt_size_of_getElem?_some hf1, by rw [matchAddc2?_spec hm1, hsc]⟩
  split at hm; · cases hm
  next sLim' bodyLen' hlatch =>
  have hlatchProp : if !unroll4 then latchOff + 1 ≤ slice.size ∧ bodyLen' = latchOff + 1 - hdr ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff]? = some (.incjlt arch.sIdx sLim' backPc)
      else latchOff + 2 ≤ slice.size ∧ bodyLen' = latchOff + 2 - hdr ∧
        slice[latchOff]? = some (.addI arch.sIdx arch.sIdx 4 0xffffffffffffffff) ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff + 1]? = some (.jult arch.sIdx sLim' backPc) := by
    by_cases hu : unroll4 = true <;> simp only [hu, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at hlatch ⊢ <;> (split at hlatch; rotate_left; cases hlatch)
    · next sI0 sI1 sI2 backPc hi1 hi2 =>
      obtain ⟨hcond, hp⟩ := ite_some_eq hlatch; simp only [Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, Prod.mk.injEq] at hcond hp; obtain ⟨rfl, rfl⟩ := hp
      rcases hcond with ⟨⟨⟨⟨h0, h1⟩, h2⟩, hle⟩, hbk⟩
      exact ⟨lt_size_of_getElem?_some hi2, rfl, by rw [h0, h1] at hi1; exact hi1, backPc, hle,
        hbk, by rw [h2] at hi2; exact hi2⟩
    · next sI backPc hi1 =>
      obtain ⟨hcond, hp⟩ := ite_some_eq hlatch; simp only [Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, Prod.mk.injEq] at hcond hp; obtain ⟨rfl, rfl⟩ := hp
      rcases hcond with ⟨⟨h0, hle⟩, hbk⟩
      exact ⟨lt_size_of_getElem?_some hi1, rfl, backPc, hle, hbk, by rw [h0] at hi1; exact hi1⟩
  split at hm; rotate_left; cases hm
  next hafter =>
  have heqVars : sLim' = sLim ∧ tFold' = tFold ∧ deadC1' = deadC1 ∧ deadC2' = deadC2 ∧
      fSwap = foldCarrySwap ∧ f1C = fold1Comm ∧ f2C = fold2Comm ∧ bodyLen' = bodyLen := by
    split at hm <;> (try split at hm) <;> (try split at hm) <;> first | (cases hm; done) | (
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1,
        hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heqVars
  refine ⟨hfoldProp.2, (by rw [← hfoldProp.1]; exact hlatchProp), ?_⟩
  split at hm
  · next exitPc he =>
    cases hc : (decide (fnEntry ≤ exitPc.toNat) && decide (exitPc.toNat - fnEntry < slice.size))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm; obtain ⟨hlt, hp⟩ := ite_some_eq hm
      simp only [Prod.mk.injEq] at hp; obtain ⟨_, _, _, _, _, _, _, _, hex, hj⟩ := hp
      rw [← hj]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hafter, hlt, hex.symm⟩
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨_, _, _, _, _, _, _, _, hex, hj⟩ := hm; rw [← hj]; simp only [↓reduceIte]
      exact ⟨hafter, exitPc, hc.1, hex, hex ▸ hc.2, he⟩
  · obtain ⟨hlt, hp⟩ := ite_some_eq hm; simp only [Prod.mk.injEq] at hp
    obtain ⟨_, _, _, _, _, _, _, _, hex, hj⟩ := hp; rw [← hj]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hafter, hlt, hex.symm⟩
private structure LimbValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (prevCarries : List Slot) (l : AddMulLimbLay) : Prop where
  wr_ok : ∀ s ∈ limbWrittenSlots d.isAddMul l, s.toNat < ns ∧ s ≠ d.sIdx ∧ s ≠ d.sLim ∧ s ≠ d.sB ∧
    s ≠ d.sO ∧ s ≠ d.sMul ∧ s ≠ d.sZero ∧ (s = d.sCarry ∨ exitLive.getD s.toNat false = false)
  j_ok : l.m ≠ 0 → l.jSlot ∉ prevCarries
  tmp_ne : l.tmpIdx ∉ prevCarries
  bAddr_ne : l.bAddr ∉ prevCarries ∧ l.bAddr ≠ l.tmpIdx
  bVal_ne : l.bVal ∉ prevCarries ∧ l.bVal ≠ l.tmpIdx
  lo_hi_ne : l.lo ≠ l.hi ∧ l.lo ∉ prevCarries ∧ l.hi ∉ prevCarries ∧ l.lo ≠ l.tmpIdx ∧
    l.hi ≠ l.tmpIdx
  z_ne : l.zeroInitHere = true → d.sZero ∉ prevCarries ∧ d.sZero ≠ l.tmpIdx ∧ d.sZero ≠ l.lo ∧
    d.sZero ≠ l.hi
  addcA_ne : l.loA ≠ l.cA ∧ l.loA ≠ l.tmpIdx ∧ l.cA ≠ l.tmpIdx ∧ l.loA ≠ l.hi ∧ l.cA ≠ l.hi ∧
    (d.isAddMul = true → l.m ≠ 0 →
      l.loA ≠ prevCarries.getD 2 d.sCarry ∧ l.cA ≠ prevCarries.getD 2 d.sCarry)
  dst_ne : l.dstAddr ≠ l.loA ∧ l.dstAddr ≠ l.hi ∧ l.dstAddr ≠ l.cA ∧
    (d.isAddMul = true → l.m ≠ 0 → l.dstAddr ≠ prevCarries.getD 2 d.sCarry)
  addmul_ne : d.isAddMul = true → l.ov ≠ l.dstAddr ∧ l.ov ≠ l.loA ∧ l.ov ≠ l.hi ∧ l.ov ≠ l.cA ∧
    (l.m ≠ 0 → l.ov ≠ prevCarries.getD 2 d.sCarry) ∧ l.sum ≠ l.cB ∧ l.sum ≠ l.dstAddr ∧
    l.cB ≠ l.dstAddr ∧ l.sum ≠ l.hi ∧ l.cB ≠ l.hi ∧ l.sum ≠ l.cA ∧ l.cB ≠ l.cA
private theorem validateLimb_spec {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {prevCarries cNext : List Slot} {l : AddMulLimbLay}
    (hv : validateLimb ns d exitLive prevCarries l = some cNext) :
    LimbValid ns d exitLive prevCarries l ∧ cNext = carryList d.isAddMul l := by
  unfold validateLimb at hv; obtain ⟨hc, rfl⟩ := ite_some_eq hv
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨hBnd, hInv⟩, hEx⟩, hJok⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
    h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    h22⟩, hAm⟩⟩
  refine ⟨⟨fun s hs => have hi := hInv s hs; ⟨hBnd s hs, fun e => hi (by simp [e]), fun e => hi
    (by simp [e]), fun e => hi (by simp [e]), fun e => hi (by simp [e]), fun e => hi (by simp [e]),
    fun e => hi (by simp [e]), hEx s hs⟩, fun hm => hJok.resolve_left hm, h1, ⟨h2, h3⟩, ⟨h4, h5⟩,
    ⟨h6, h7, h8, h9, h10⟩, fun hz => ?_, ⟨h12, h13, h14, h15, h16, fun had hm => by
      simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
        List.mem_singleton] at h17 h18; exact ⟨h17, h18⟩⟩, ⟨h19, h20, h21, fun had hm => by
      simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
        List.mem_singleton] at h22; exact h22⟩, fun had => ?_⟩, rfl⟩
  · cases h11 with
    | inl hf => rw [hz] at hf; cases hf | inr hok => exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
  · rcases hAm with hf | h; · rw [had] at hf; cases hf
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩
    exact ⟨a1, a2, a3, a4, fun hm => by simpa [had, hm] using a5, a6, a7, a8, a9, a10, a11, a12⟩
private def slotNotInv (d : AddMulDesc) (s : Slot) : Prop :=
  s ≠ d.sIdx ∧ s ≠ d.sLim ∧ s ≠ d.sB ∧ s ≠ d.sO ∧ s ≠ d.sMul ∧ s ≠ d.sZero
private theorem slotNotInv_iff_not_contains {d : AddMulDesc} {s : Slot} :
    !([d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains s) = true ↔ slotNotInv d s := by
  simp [slotNotInv]
private def FoldValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (cLast : List Slot) (lay : AddMulLayout) : Prop :=
  if !d.isAddMul then lay.deadC1.toNat < ns ∧ lay.deadC1 ≠ d.sCarry ∧
    slotNotInv d lay.deadC1 ∧ exitLive.getD lay.deadC1.toNat false = false
  else let sc := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
    lay.tFold.toNat < ns ∧ lay.deadC1.toNat < ns ∧ lay.deadC2.toNat < ns ∧
    lay.deadC1 ≠ lay.tFold ∧ lay.tFold ≠ sc ∧ lay.deadC1 ≠ sc ∧ slotNotInv d lay.tFold ∧
    slotNotInv d lay.deadC1 ∧ lay.deadC2 ≠ d.sCarry ∧ slotNotInv d lay.deadC2 ∧
    (lay.tFold = d.sCarry ∨ exitLive.getD lay.tFold.toNat false = false) ∧
    exitLive.getD lay.deadC1.toNat false = false ∧ exitLive.getD lay.deadC2.toNat false = false
private theorem foldValid_of_bool {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {cLast : List Slot} {lay : AddMulLayout}
    (hv : (if !d.isAddMul then lay.deadC1.toNat < ns && lay.deadC1 != d.sCarry &&
      ![d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC1 &&
      !(exitLive.getD lay.deadC1.toNat false) else
        let secondC := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
        lay.tFold.toNat < ns && lay.deadC1.toNat < ns && lay.deadC2.toNat < ns &&
        lay.deadC1 != lay.tFold && lay.tFold != secondC && lay.deadC1 != secondC &&
        ![d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.tFold &&
        ![d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC1 &&
        lay.deadC2 != d.sCarry &&
        ![d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero].contains lay.deadC2 &&
        (lay.tFold == d.sCarry || !(exitLive.getD lay.tFold.toNat false)) &&
        !(exitLive.getD lay.deadC1.toNat false) && !(exitLive.getD lay.deadC2.toNat false))
      = true) : FoldValid ns d exitLive cLast lay := by
  unfold FoldValid; by_cases had : d.isAddMul = true <;> simp only [had, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hv ⊢
  · rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩, f11⟩, f12⟩, f13⟩
    exact ⟨f1, f2, f3, f4, f5, f6, slotNotInv_iff_not_contains.mp (by simpa using f7),
      slotNotInv_iff_not_contains.mp (by simpa using f8), f9,
      slotNotInv_iff_not_contains.mp (by simpa using f10), f11, f12, f13⟩
  · exact ⟨hv.1.1.1, hv.1.1.2, slotNotInv_iff_not_contains.mp (by simpa using hv.1.2), hv.2⟩
private structure DescRegsOk (ns : Nat) (d : AddMulDesc) : Prop where
  sIdx_lt : d.sIdx.toNat < ns
  sLim_lt : d.sLim.toNat < ns
  sB_lt : d.sB.toNat < ns
  sO_lt : d.sO.toNat < ns
  sMul_lt : d.sMul.toNat < ns
  sCarry_lt : d.sCarry.toNat < ns
  sZero_lt : d.sZero.toNat < ns
  sIdx_ne : d.sIdx ≠ d.sLim ∧ d.sIdx ≠ d.sB ∧ d.sIdx ≠ d.sO ∧ d.sIdx ≠ d.sMul ∧
    d.sIdx ≠ d.sCarry ∧ d.sIdx ≠ d.sZero
  sZero_ne : d.hasZeroInit = true → d.sZero ≠ d.sLim ∧ d.sZero ≠ d.sB ∧ d.sZero ≠ d.sO ∧
    d.sZero ≠ d.sMul
  sCarry_ne : slotNotInv d d.sCarry
private theorem validateAddMul_spec {ns : Nat} {liveIn : Array (Array Bool)} {d : AddMulDesc}
    {lay : AddMulLayout} (hv : validateAddMul ns liveIn d lay = true) :
    DescRegsOk ns d ∧ (liveIn.getD d.headerOff #[]).size = ns ∧
    (liveIn.getD d.exitOff #[]).size = ns ∧ addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d =
      true ∧ ∃ cLast : List Slot, (match lay.tail3? with
        | none => LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
            cLast = carryList d.isAddMul lay.l0
        | some (l1, l2, l3) => LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 ∧
            LimbValid ns d (liveIn.getD d.exitOff #[]) (carryList d.isAddMul lay.l0) l1 ∧
            LimbValid ns d (liveIn.getD d.exitOff #[]) (carryList d.isAddMul l1) l2 ∧ LimbValid ns d
              (liveIn.getD d.exitOff #[]) (carryList d.isAddMul l2) l3 ∧ cLast =
              carryList d.isAddMul l3) ∧ FoldValid ns d (liveIn.getD d.exitOff #[]) cLast lay := by
  unfold validateAddMul at hv; dsimp only at hv; split at hv; rotate_left; cases hv
  next cLast harchLive hcar =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at harchLive
  rcases harchLive with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, hz⟩, hcar0⟩, ⟨⟨hl1, hl2⟩, hl3⟩⟩
  have hregs : DescRegsOk ns d := ⟨h1, h2, h3, h4, h5, h6, h7, ⟨h8, h9, h10, h11, h12, h13⟩,
    fun hzt => by simp only [hzt, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hz
                  exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩,
    slotNotInv_iff_not_contains.mp (by simpa using hcar0)⟩
  cases hc0 : validateLimb ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0 with
  | none => rw [hc0] at hcar; cases lay.tail3? <;> simp at hcar | some v0 =>
  cases ht : lay.tail3? with
  | none =>
    rw [hc0, ht] at hcar; obtain rfl := Option.some.inj hcar
    exact ⟨hregs, hl1, hl2, hl3, v0, validateLimb_spec hc0, foldValid_of_bool hv⟩
  | some p =>
    rcases p with ⟨l1, l2, l3⟩; rw [hc0, ht] at hcar; dsimp only at hcar
    cases hc1 : validateLimb ns d (liveIn.getD d.exitOff #[]) v0 l1 with
    | none => rw [hc1] at hcar; simp at hcar | some v1 =>
    rw [hc1] at hcar; dsimp only at hcar
    cases hc2 : validateLimb ns d (liveIn.getD d.exitOff #[]) v1 l2 with
    | none => rw [hc2] at hcar; simp at hcar | some v2 =>
    rw [hc2] at hcar; dsimp only at hcar
    obtain ⟨hlv0, hc0Eq⟩ := validateLimb_spec hc0; obtain ⟨hlv1, hc1Eq⟩ := validateLimb_spec hc1
    obtain ⟨hlv2, hc2Eq⟩ := validateLimb_spec hc2; obtain ⟨hlv3, hc3Eq⟩ := validateLimb_spec hcar
    subst hc0Eq hc1Eq hc2Eq
    exact ⟨hregs, hl1, hl2, hl3, cLast, ⟨hlv0, hlv1, hlv2, hlv3, hc3Eq⟩, foldValid_of_bool hv⟩
private structure AddMulContract (ns fnEntry : Nat) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (d : AddMulDesc) (lay : AddMulLayout) (off1 foldOff : Nat)
    (arch0 archF : AddMulMatchArch) (cLast : List Slot) : Prop where
  ns_pos : 0 < ns
  ns_le : ns ≤ 65536
  live_sz : liveIn.size = slice.size
  regs : DescRegsOk ns d
  hdr_lt : d.headerOff < slice.size
  exit_lt : d.exitOff < slice.size
  hdr_live_sz : (liveIn.getD d.headerOff #[]).size = ns
  exit_live_sz : (liveIn.getD d.exitOff #[]).size = ns
  hdr_live : addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d = true
  hdr_lt_fold : d.headerOff < foldOff
  arch0_eq : ArchEqDesc arch0 d ∧ arch0.hasZeroInit = lay.l0.zeroInitHere ∧
    ArchTailEq arch0 d.isAddMul lay.l0
  archF_eq : ArchEqDesc archF d
  l0_m : lay.l0.m = 0
  l0_code : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul
    d.headerOff off1 lay.l0 none d.sZero d.sZero
  l0_valid : LimbValid ns d (liveIn.getD d.exitOff #[]) [d.sCarry] lay.l0
  tail_spec : if !d.unroll4 then lay.tail3? = none ∧ foldOff = off1 ∧ archF = arch0 ∧
      cLast = carryList d.isAddMul lay.l0
    else ∃ (l1 l2 l3 : AddMulLimbLay) (off2 off3 : Nat) (arch1 arch2 : AddMulMatchArch),
      lay.tail3? = some (l1, l2, l3) ∧ l1.m = 1 ∧ l1.zeroInitHere = false ∧ l2.m = 2 ∧
      l2.zeroInitHere = false ∧ l3.m = 3 ∧ l3.zeroInitHere = false ∧
      LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul off1 off2 l1
        (some lay.l0.hi) arch0.cAPrev arch0.cBPrev ∧
      LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul off2 off3 l2
        (some l1.hi) arch1.cAPrev arch1.cBPrev ∧
      LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero d.sCarry d.isAddMul off3 foldOff l3
        (some l2.hi) arch2.cAPrev arch2.cBPrev ∧ ArchTailEq arch1 d.isAddMul l1 ∧
      ArchTailEq arch2 d.isAddMul l2 ∧ ArchTailEq archF d.isAddMul l3 ∧
      LimbValid ns d (liveIn.getD d.exitOff #[]) (carryList d.isAddMul lay.l0) l1 ∧
      LimbValid ns d (liveIn.getD d.exitOff #[]) (carryList d.isAddMul l1) l2 ∧
      LimbValid ns d (liveIn.getD d.exitOff #[]) (carryList d.isAddMul l2) l3 ∧
      cLast = carryList d.isAddMul l3
  fold_latch_spec : FoldLatchSpec fnEntry slice d.headerOff foldOff archF d.unroll4 d.sLim
    lay.tFold lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm lay.loopBodyLen
    d.exitOff lay.hasJmp
  fold_valid : FoldValid ns d (liveIn.getD d.exitOff #[]) cLast lay
private def matchAddMulTryKind (ns fnEntry : Nat) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) (l0 : AddMulLimbLay) (off1 : Nat)
    (arch0 : AddMulMatchArch) (unroll4 : Bool) : Option (AddMulDesc × AddMulLayout) :=
  let tailRes? := if !unroll4 then some (none, off1, arch0) else
    match matchLimb? slice off1 1 (some arch0) with
    | none => none | some (l1, off2, arch1) => match matchLimb? slice off2 2 (some arch1) with
      | none => none | some (l2, off3, arch2) => match matchLimb? slice off3 3 (some arch2) with
        | none => none | some (l3, off4, arch3) => some (some (l1, l2, l3), off4, arch3)
  match tailRes? with
  | none => none
  | some (tail3?, foldOff, archF) =>
    match matchFoldAndLatch? fnEntry slice hdr foldOff archF unroll4 with
    | none => none
    | some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, loopBodyLen,
        exitOff, hasJmp) =>
      let d : AddMulDesc := ⟨archF.sIdx, sLim, archF.sB, archF.sO, archF.sMul, archF.sCarry,
        archF.sZero, archF.isAddMul, unroll4, archF.hasZeroInit, hdr, exitOff⟩
      let lay : AddMulLayout := ⟨l0, tail3?, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm,
        fold2Comm, loopBodyLen, hasJmp⟩
      if validateAddMul ns liveIn d lay then some (d, lay) else none
private theorem matchAddMulAt_tryKind_contract {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {l0 : AddMulLimbLay} {off1 : Nat}
    {arch0 : AddMulMatchArch} {unroll4 : Bool} {d : AddMulDesc} {lay : AddMulLayout}
    (hnsPos : 0 < fn.numSlots.toNat) (hnsLe : fn.numSlots.toNat ≤ 65536)
    (hlvSz : liveIn.size = slice.size) (hl0 : matchLimb? slice hdr 0 none = some (l0, off1, arch0))
    (htry : matchAddMulTryKind fn.numSlots.toNat fn.entry.toNat slice liveIn hdr l0 off1 arch0
      unroll4 = some (d, lay)) : ∃ (foldOff : Nat) (archF : AddMulMatchArch) (cLast : List Slot),
      AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff arch0
        archF cLast := by
  unfold matchAddMulTryKind at htry; dsimp only at htry
  obtain ⟨hl0m, _, hl0Z, _, hl0Tail, hl0Spec⟩ := matchLimb?_spec (by rfl) hl0
  simp only [Option.map_none, Option.elim_none] at hl0Spec
  have h0lt : hdr < off1 := hl0Spec.off_lt
  have hhdrLt : hdr < slice.size := Nat.lt_of_lt_of_le h0lt hl0Spec.end_le
  split at htry; · cases htry
  next tail3? foldOff archF htail =>
  cases hfl : matchFoldAndLatch? fn.entry.toNat slice hdr foldOff archF unroll4 with
  | none => simp [hfl] at htry | some fl =>
  rcases fl with ⟨sLim, tFold, deadC1, deadC2, fSwap, f1C, f2C, bLen, exOff, hJmp⟩
  rw [hfl] at htry; dsimp only at htry; split at htry; rotate_left; cases htry
  next hv =>
  obtain ⟨rfl, rfl⟩ := Option.some.inj htry; have hflSpec := matchFoldAndLatch?_spec hfl
  obtain ⟨hregs, hHdrSz, hExSz, hHdrLv, cLast, hCar, hFv⟩ := validateAddMul_spec hv
  have hexLt : exOff < slice.size := by
    have hx := hflSpec.exit_eq; dsimp only at hx; by_cases hj : hJmp = true
    · simp only [hj, ↓reduceIte] at hx; exact hx.2.choose_spec.2.2.1
    · simp only [Bool.eq_false_iff.mpr hj, Bool.false_eq_true, ↓reduceIte] at hx; rw [hx.2.2]
      exact hx.2.1
  by_cases hu : unroll4 = true
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
    cases hm1 : matchLimb? slice off1 1 (some arch0) with | none => simp [hm1] at htail | some p1 =>
    rcases p1 with ⟨l1, off2, arch1⟩; rw [hm1] at htail; dsimp only at htail
    cases hm2 : matchLimb? slice off2 2 (some arch1) with | none => simp [hm2] at htail | some p2 =>
    rcases p2 with ⟨l2, off3, arch2⟩; rw [hm2] at htail; dsimp only at htail
    cases hm3 : matchLimb? slice off3 3 (some arch2) with | none => simp [hm3] at htail | some p3 =>
    rcases p3 with ⟨l3, off4, arch3⟩; rw [hm3] at htail
    simp only [Option.some.injEq, Prod.mk.injEq] at htail; obtain ⟨rfl, hfoldEq, harchFEq⟩ := htail
    obtain ⟨hl1m, ha1, _, hl1Nz, hl1Tail, hl1Spec⟩ := matchLimb?_spec (by rfl) hm1
    obtain ⟨hl2m, ha2, _, hl2Nz, hl2Tail, hl2Spec⟩ := matchLimb?_spec (by rfl) hm2
    obtain ⟨hl3m, ha3, _, hl3Nz, hl3Tail, hl3Spec⟩ := matchLimb?_spec (by rfl) hm3
    simp only [Option.map_some, Option.elim_some] at hl1Spec hl2Spec hl3Spec
    have hs12 := ha2 _ rfl; have hs2F := harchFEq ▸ ha3 _ rfl
    have hs1F := hs12.trans hs2F; have hs0F := (ha1 _ rfl).trans hs1F
    rw [hfoldEq] at hl3Spec; rw [harchFEq] at hl3Tail hl3Spec
    have hl0SpecF := hl0Spec.of_arch hs0F; rw [hs0F.2.2.2.2.2.1] at hl0SpecF; dsimp only at hCar
    refine ⟨foldOff, archF, cLast, hnsPos, hnsLe, hlvSz, hregs, hhdrLt, hexLt, hHdrSz, hExSz,
      hHdrLv, Nat.lt_trans h0lt (Nat.lt_trans hl1Spec.off_lt (Nat.lt_trans hl2Spec.off_lt
        hl3Spec.off_lt)), ⟨⟨hs0F.1, hs0F.2.1, hs0F.2.2.1, hs0F.2.2.2.1, hs0F.2.2.2.2.1,
        hs0F.2.2.2.2.2.1, hs0F.2.2.2.2.2.2.1, hs0F.2.2.2.2.2.2.2⟩, hl0Z rfl,
       by obtain ⟨a, b, c⟩ := hl0Tail; exact ⟨a, b, hs0F.2.2.2.2.2.2.1 ▸ c⟩⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, hl0SpecF, hCar.1, ?_, hflSpec, hFv⟩
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCar ⊢
    exact ⟨l1, l2, l3, off2, off3, arch1, arch2, rfl, hl1m, hl1Nz (by decide), hl2m,
      hl2Nz (by decide), hl3m, hl3Nz (by decide), hl0Tail.1 ▸ (hl1Spec.of_arch hs1F),
      hl1Tail.1 ▸ (hl2Spec.of_arch hs2F), hl2Tail.1 ▸ hl3Spec,
      ⟨hl1Tail.1, hl1Tail.2.1, hs1F.2.2.2.2.2.2.1 ▸ hl1Tail.2.2⟩,
      ⟨hl2Tail.1, hl2Tail.2.1, hs2F.2.2.2.2.2.2.1 ▸ hl2Tail.2.2⟩, hl3Tail, hCar.2.1,
      hCar.2.2.1, hCar.2.2.2.1, hCar.2.2.2.2⟩
  · have huf : unroll4 = false := Bool.eq_false_iff.mpr hu
    simp only [huf, Bool.not_false, ↓reduceIte] at htail; obtain ⟨rfl, rfl, rfl⟩ := htail
    dsimp only at hCar
    refine ⟨off1, arch0, cLast, hnsPos, hnsLe, hlvSz, hregs, hhdrLt, hexLt, hHdrSz, hExSz, hHdrLv,
      h0lt, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0Z rfl, hl0Tail⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, hl0Spec, hCar.1, ?_, hflSpec, hFv⟩
    simp only [huf, Bool.not_false, ↓reduceIte]; exact ⟨trivial, trivial, trivial, hCar.2⟩
private theorem matchAddMulAt_contract {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {d : AddMulDesc} {lay : AddMulLayout}
    (hm : matchAddMulAt fns fn slice liveIn hdr = some (d, lay)) : ∃ (off1 foldOff : Nat)
      (arch0 archF : AddMulMatchArch) (cLast : List Slot), AddMulContract fn.numSlots.toNat
        fn.entry.toNat slice liveIn d lay off1 foldOff arch0 archF cLast := by
  unfold matchAddMulAt at hm; dsimp only at hm; split at hm; · cases hm
  next hchk =>
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hchk
  have hnsPos : 0 < fn.numSlots.toNat := Nat.pos_of_ne_zero fun h => hchk (.inl (.inl h))
  have hnsLe : fn.numSlots.toNat ≤ 65536 := Nat.not_lt.mp fun h => hchk (.inl (.inr h))
  have hlvSz : liveIn.size = slice.size := Classical.not_not.mp fun h => hchk (.inr h)
  cases hl0 : matchLimb? slice hdr 0 none with | none => simp [hl0] at hm | some p0 =>
  rcases p0 with ⟨l0, off1, arch0⟩; rw [hl0] at hm; dsimp only at hm; split at hm
  · next _ htr =>
    obtain rfl := Option.some.inj hm; obtain ⟨fO, aF, cL, h⟩ :=
      matchAddMulAt_tryKind_contract (unroll4 := true) hnsPos hnsLe hlvSz hl0 htr
    exact ⟨off1, fO, arch0, aF, cL, h⟩
  · obtain ⟨fO, aF, cL, h⟩ := matchAddMulAt_tryKind_contract (unroll4 := false) hnsPos hnsLe hlvSz
      hl0 hm; exact ⟨off1, fO, arch0, aF, cL, h⟩
/-! ## 3c. Machine-Generic Verified AddMul Loop Simulation & Frame Helpers -/
private theorem frameLiveAgree_of_eq {ns : UInt16} {exitLive : Array Bool} {hiE hi' : ByteArray}
    (hszL : exitLive.size = ns.toNat) (hnsE : ns.toNat * 8 ≤ hiE.size) (hhiE : hiE.size <
      USize.size) (hns' : ns.toNat * 8 ≤ hi'.size) (hhi' : hi'.size < USize.size) (hagree : ∀ s :
      Slot, s.toNat < ns.toNat → exitLive.getD s.toNat false = true → getSlotD hiE s =
      getSlotD hi' s) : FrameLiveAgree ns exitLive hiE hi' := ⟨hszL, hnsE, hhiE, hns', hhi',
  fun s hs hlv ha hb hza hzb => by
    rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hagree s hs hlv).symm⟩
private theorem limbWrittenSlots_mem (isAddMul : Bool) (l : AddMulLimbLay) :
    (l.m ≠ 0 → l.jSlot ∈ limbWrittenSlots isAddMul l) ∧ l.tmpIdx ∈ limbWrittenSlots isAddMul l ∧
    l.bAddr ∈ limbWrittenSlots isAddMul l ∧ l.bVal ∈ limbWrittenSlots isAddMul l ∧
    l.lo ∈ limbWrittenSlots isAddMul l ∧ l.hi ∈ limbWrittenSlots isAddMul l ∧ l.loA ∈
      limbWrittenSlots isAddMul l ∧ l.cA ∈ limbWrittenSlots isAddMul l ∧ l.dstAddr ∈
      limbWrittenSlots isAddMul l ∧ (isAddMul = true → l.ov ∈ limbWrittenSlots isAddMul l ∧
      l.sum ∈ limbWrittenSlots isAddMul l ∧ l.cB ∈ limbWrittenSlots isAddMul l) := by
  unfold limbWrittenSlots; exact ⟨fun hm => by simp [beq_false_of_ne hm], by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, fun had => by simp [had]⟩
private theorem usize_ofNat_lt (n : Nat) (h : n < USize.size) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt h]
private theorem slotOkFast_eq_true {hi : ByteArray} (hhi : hi.size < USize.size) {s : Slot}
    (hok : Frame.SlotOk hi s) : slotOkFast hi hhi s = true := by
  unfold slotOkFast; rw [decide_eq_true_eq, USize.lt_iff_toNat_lt]
  have hszPow : USize.size = 2 ^ System.Platform.numBits := rfl
  have hlt8 : 8 < USize.size := Nat.lt_of_lt_of_le (by decide) (hszPow ▸ USize.le_size)
  have h7 : (7 : USize).toNat = 7 := usize_ofNat_lt 7 (Nat.lt_trans (by decide) hlt8)
  have h8 : (8 : USize).toNat = 8 := usize_ofNat_lt 8 hlt8; have hsN : s.toNat * 8 + 7 < hi.size :=
    hok
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, UInt16.toNat_toUSize, h8, ← hszPow, Nat.mod_eq_of_lt (by omega)]
  have hszU : hi.usize.toNat = hi.size := usize_ofNat_lt hi.size hhi
  rw [USize.toNat_add, hmul, h7, ← hszPow, Nat.mod_eq_of_lt (by omega), hszU]; exact hsN
private abbrev MachPost {S M : Type} (pc : S → Nat) (mem : S → M) (get : S → Slot → UInt64)
    (inv : S → Prop) (metaEq : S → S → Prop) (Steps : S → S → Prop) (fn : FnInfo)
    (s : S) (off' : Nat) (m' : M) (upd : Slot → UInt64) : Prop :=
  ∃ s', pc s' = fn.entry.toNat + off' ∧ Steps s s' ∧ mem s' = m' ∧ inv s' ∧
    metaEq s s' ∧ ∀ u, get s' u = upd u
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
  step_addI : ∀ {k} {s : S} {d r} {imm : UInt64}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addI d r imm 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s r + imm else get s u)
  step_shlI3 : ∀ {k} {s : S} {d r}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.shlI d r 3 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s r <<< 3 else get s u)
  step_addM : ∀ {k} {s : S} {d a b}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addM d a b 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s a + get s b else get s u)
  step_movI0 : ∀ {k} {s : S} {d}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.movI d 0) → k + 1 < slice.size → d.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then 0 else get s u)
  step_umulw : ∀ {k} {s : S} {d0 d1 a b}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff) → k + 1 < slice.size →
    d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    b.toNat < fn.numSlots.toNat → MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d1 then mulHi64 (get s a) (get s b) else
        if u = d0 then get s a * get s b else get s u)
  step_addc : ∀ {k} {s : S} {d0 d1 a b c}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff) → k + 1 < slice.size →
    d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    b.toNat < fn.numSlots.toNat → c.toNat < fn.numSlots.toNat →
    let p := evalAddc 64 0xffffffffffffffff (get s a) (get s b) (get s c)
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d1 then p.2 else if u = d0 then p.1 else get s u)
  step_ld8 : ∀ {k} {s : S} {d a} {v}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.ld8 d a 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat → rd8 (mem s) (get s a) v →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then v else get s u)
  step_st8 : ∀ {k} {s : S} {v a} {m'}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.st8 v a) → k + 1 < slice.size → v.toNat < fn.numSlots.toNat →
    a.toNat < fn.numSlots.toNat → wr8 (mem s) (get s a) (get s v) m' →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) m' (get s)
  step_jult : ∀ {k} {s : S} {a b} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.jult a b tgt) → k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat → MachPost pc mem get inv metaEq Steps
      fn s (if get s a < get s b then tgt.toNat - fn.entry.toNat else k + 1) (mem s) (get s)
  step_incjlt : ∀ {k} {s : S} {i lim} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.incjlt i lim tgt) → k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    i.toNat < fn.numSlots.toNat → lim.toNat < fn.numSlots.toNat → i ≠ lim → MachPost pc mem get inv
      metaEq Steps fn s (if get s i + 1 < get s lim then tgt.toNat - fn.entry.toNat else k + 1)
      (mem s) (fun u => if u = i then get s i + 1 else get s u)
  step_jmp : ∀ {k} {s : S} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.jmp tgt) → fn.entry.toNat ≤ tgt.toNat →
    MachPost pc mem get inv metaEq Steps fn s (tgt.toNat - fn.entry.toNat) (mem s) (get s)
private def MachStepMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : M)
    (j carry : UInt64) (m' : M) (carry' : UInt64) : Prop :=
  ∃ bv : UInt64, rd8 m (bPtr + (j <<< 3)) bv ∧
    if isAddMul then ∃ ov : UInt64, rd8 m (oPtr + (j <<< 3)) ov ∧
      let st := addMul1Step bv ov mul carry; wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2
    else let st := mul1Step bv mul carry; wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2
private def MachRunMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : M) :
    Nat → UInt64 → UInt64 → M → UInt64 → Prop
  | 0, _, carry, m', carry' => m' = m ∧ carry' = carry
  | n + 1, j, carry, m', carry' => ∃ m1 c1, MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j
      carry m1 c1 ∧ MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 n (j + 1) c1 m' carry'
section
variable {M : Type} {rd8 : M → UInt64 → UInt64 → Prop} {wr8 : M → UInt64 → UInt64 → M → Prop}
  {isAddMul : Bool} {bPtr oPtr mul : UInt64}
private theorem machRunMem_1 {m m' : M} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m 1 j carry m' c') :
    MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j carry m' c' := by
  rcases h with ⟨_, _, hs, rfl, rfl⟩; exact hs
private theorem machRunMem_add {m m' : M} {k1 k2 : Nat} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m (k1 + k2) j carry m' c') :
    ∃ m1 c1, MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m k1 j carry m1 c1 ∧
      MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 k2 (j + UInt64.ofNat k1) c1 m' c' := by
  induction k1 generalizing m j carry with
  | zero => exact ⟨m, carry, ⟨rfl, rfl⟩, by simpa [UInt64.add_zero] using h⟩
  | succ k ih =>
    rw [show k + 1 + k2 = (k + k2) + 1 by omega] at h; rcases h with ⟨m1, c1, hs1, hrem⟩
    obtain ⟨m2, c2, h1, h2⟩ := ih hrem; rw [u64_add_ofNat_step] at h2
    exact ⟨m2, c2, ⟨m1, c1, hs1, h1⟩, h2⟩
end
section
variable {S : Type} {get : S → Slot → UInt64}
private def LimbInvPres (get : S → Slot → UInt64) (d : AddMulDesc) (exitLive : Array Bool)
    (s0 s1 : S) (j lim bPtr oPtr mul : UInt64) : Prop :=
  get s1 d.sIdx = j ∧ get s1 d.sLim = lim ∧ get s1 d.sB = bPtr ∧ get s1 d.sO = oPtr ∧
  get s1 d.sMul = mul ∧ (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
    u ≠ d.sZero → get s1 u = get s0 u)
private theorem invPres_of_wr {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {prev : List Slot} {l : AddMulLimbLay} {s0 s1 s2 : S} {j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l)
    (hwr : ∀ u, get s2 u = get s1 u ∨ u ∈ limbWrittenSlots d.isAddMul l)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul := by
  have hnot : ∀ r, (∀ s' ∈ limbWrittenSlots d.isAddMul l, r ≠ s') → get s2 r = get s1 r :=
    fun r hr => (hwr r).resolve_right fun h => hr r h rfl
  have hw := hval.wr_ok
  refine ⟨(hnot _ fun _ s h => (hw _ s).2.1 h.symm).trans hp.1, (hnot _ fun _ s h =>
    (hw _ s).2.2.1 h.symm).trans hp.2.1, (hnot _ fun _ s h => (hw _ s).2.2.2.1 h.symm).trans
    hp.2.2.1, (hnot _ fun _ s h => (hw _ s).2.2.2.2.1 h.symm).trans hp.2.2.2.1, (hnot _ fun _ s h
    => (hw _ s).2.2.2.2.2.1 h.symm).trans hp.2.2.2.2.1, fun u huC hlv huZ => (hnot u fun _ s he =>
    (hw _ s).2.2.2.2.2.2.2.elim (fun h1 => huC (he.trans h1)) fun h2 => by
      rw [he, h2] at hlv; cases hlv).trans (hp.2.2.2.2.2 u huC hlv huZ)⟩
private theorem invPres_of_all_eq {d : AddMulDesc} {exitLive : Array Bool} {s0 s1 s2 : S}
    {j lim bPtr oPtr mul : UInt64} (hg : ∀ u, get s2 u = get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  ⟨by rw [hg, hp.1], by rw [hg, hp.2.1], by rw [hg, hp.2.2.1], by rw [hg, hp.2.2.2.1],
   by rw [hg, hp.2.2.2.2.1], fun u hc hlv hz => by rw [hg, hp.2.2.2.2.2 u hc hlv hz]⟩
private theorem invPres_upd1 {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool} {prev : List Slot}
    {l : AddMulLimbLay} {s0 s1 s2 : S} {d' : Slot} {v j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l) (hm : d' ∈ limbWrittenSlots d.isAddMul l)
    (hg : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  invPres_of_wr hval (fun u => if h : u = d' then .inr (h ▸ hm) else .inl (by simp [hg, h])) hp
private theorem invPres_upd2 {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool} {prev : List Slot}
    {l : AddMulLimbLay} {s0 s1 s2 : S} {d0 d1 : Slot} {v0 v1 j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l) (hm0 : d0 ∈ limbWrittenSlots d.isAddMul l)
    (hm1 : d1 ∈ limbWrittenSlots d.isAddMul l)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  invPres_of_wr hval (fun u => if h1 : u = d1 then .inr (h1 ▸ hm1)
    else if h0 : u = d0 then .inr (h0 ▸ hm0) else .inl (by simp [hg, h1, h0])) hp
private theorem upd1_not_mem {prev : List Slot} {s0 s1 s2 : S} {d' : Slot} {v : UInt64}
    (hd : d' ∉ prev) (hg : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u :=
  fun u hu => by simp [hg, show u ≠ d' from fun h => hd (h ▸ hu), hp u hu]
private theorem upd2_not_mem {prev : List Slot} {s0 s1 s2 : S} {d0 d1 : Slot} {v0 v1 : UInt64}
    (hd0 : d0 ∉ prev) (hd1 : d1 ∉ prev)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u := fun u hu => by
  simp [hg, show u ≠ d0 from fun h => hd0 (h ▸ hu), show u ≠ d1 from fun h => hd1 (h ▸ hu), hp u hu]
private theorem upd2_pres_regs {d : AddMulDesc} {s s1 s2 : S} {d0 d1 : Slot} {v0 v1 : UInt64}
    (hn0 : slotNotInv d d0) (hn1 : slotNotInv d d1)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : get s1 d.sIdx = get s d.sIdx ∧ get s1 d.sLim = get s d.sLim ∧ get s1 d.sB = get s d.sB ∧
      get s1 d.sO = get s d.sO ∧ get s1 d.sMul = get s d.sMul ∧ get s1 d.sZero = get s d.sZero) :
    get s2 d.sIdx = get s d.sIdx ∧ get s2 d.sLim = get s d.sLim ∧ get s2 d.sB = get s d.sB ∧
      get s2 d.sO = get s d.sO ∧ get s2 d.sMul = get s d.sMul ∧ get s2 d.sZero = get s d.sZero :=
  ⟨by simp [hg, hn1.1.symm, hn0.1.symm, hp.1], by simp [hg, hn1.2.1.symm, hn0.2.1.symm, hp.2.1],
   by simp [hg, hn1.2.2.1.symm, hn0.2.2.1.symm, hp.2.2.1], by simp [hg, hn1.2.2.2.1.symm,
     hn0.2.2.2.1.symm, hp.2.2.2.1], by simp [hg, hn1.2.2.2.2.1.symm, hn0.2.2.2.2.1.symm,
     hp.2.2.2.2.1], by simp [hg, hn1.2.2.2.2.2.symm, hn0.2.2.2.2.2.symm, hp.2.2.2.2.2]⟩
end
private theorem limb_hoff_bnd {slice : Array Instr} {sIdx sB sO sMul sZero sCarry : Slot}
    {isAddMul : Bool} {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot}
    {cinA cinB : Slot} (hcode : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off
      nextOff l cinW? cinA cinB) (hendLt : nextOff < slice.size) :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    off0 + 1 < slice.size ∧ off0 + 2 < slice.size ∧ off0 + 3 < slice.size ∧
    off0 + 4 < slice.size ∧ off1 + 1 < slice.size ∧ off1 + 2 < slice.size ∧
    off1 + 3 < slice.size ∧ (isAddMul = true → off1 + 4 < slice.size ∧ off1 + 5 < slice.size) := by
  have hnx := hcode.nextOff_eq
  cases hm : (l.m == 0) <;> cases hz : l.zeroInitHere <;> cases ha : isAddMul <;> (
    simp only [hm, hz, ha, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hnx ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by first | exact fun h => False.elim h | exact fun _ => ⟨by omega, by omega⟩⟩)
section
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
  (mach : AddMulMach P fn slice S M)
private abbrev LimbStepPost (exitLive : Array Bool) (d : AddMulDesc) (nextOff : Nat)
    (l : AddMulLimbLay) (s : S) (j lim bPtr oPtr mul carryNext : UInt64) (mNext : M) : Prop :=
  ∃ sE : S, mach.pc sE = fn.entry.toNat + nextOff ∧ mach.Steps s sE ∧ mach.mem sE = mNext ∧
    mach.inv sE ∧ mach.metaEq s sE ∧ LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧
    mach.get sE d.sZero = 0 ∧ (mach.get sE l.cA).toNat ≤ 1 ∧
    (d.isAddMul = true → (mach.get sE l.cB).toNat ≤ 1) ∧ carryNext.toNat =
      (mach.get sE l.hi).toNat + (mach.get sE l.cA).toNat +
        (if d.isAddMul then (mach.get sE l.cB).toNat else 0)
private abbrev LimbMCond (ns : Nat) (d : AddMulDesc) (prevCarries : List Slot)
    (l : AddMulLimbLay) (cinW? : Option Slot) (cinA cinB : Slot) (s : S)
    (hvPrev caPrev cbPrev : UInt64) : Prop :=
  if l.m == 0 then cinW? = none ∧ cinA = d.sZero ∧ cinB = d.sZero ∧
    prevCarries = [d.sCarry] ∧ hvPrev = mach.get s d.sCarry ∧ caPrev = 0 ∧ cbPrev = 0 ∧
    (l.zeroInitHere = true ∨ mach.get s d.sZero = 0)
  else ∃ wPrev, cinW? = some wPrev ∧ wPrev ∈ prevCarries ∧ cinA ∈ prevCarries ∧
    (d.isAddMul = true → cinB ∈ prevCarries) ∧
    (d.isAddMul = true → cinB = prevCarries.getD 2 d.sCarry) ∧
    wPrev.toNat < ns ∧ cinA.toNat < ns ∧ (d.isAddMul = true → cinB.toNat < ns) ∧
    hvPrev = mach.get s wPrev ∧ caPrev = mach.get s cinA ∧
    cbPrev = (if d.isAddMul then mach.get s cinB else 0) ∧
    l.zeroInitHere = false ∧ mach.get s d.sZero = 0
private theorem limb_front_steps {exitLive : Array Bool} {prevCarries : List Slot}
    {d : AddMulDesc} {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot}
    {cinA cinB : Slot} {s : S} {j lim bPtr oPtr mul hvPrev caPrev cbPrev bv : UInt64}
    (hreg : DescRegsOk fn.numSlots.toNat d) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul
      d.sZero d.sCarry d.isAddMul off nextOff l cinW? cinA cinB)
    (hvalid : LimbValid fn.numSlots.toNat d exitLive prevCarries l)
    (hzimpl : l.zeroInitHere = true → d.hasZeroInit = true)
    (hmcond : LimbMCond mach fn.numSlots.toNat d prevCarries l cinW? cinA cinB s hvPrev
      caPrev cbPrev) (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + off)
    (hendLt : nextOff < slice.size) (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim)
    (hb : mach.get s d.sB = bPtr) (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hbvRd : mach.rd8 (mach.mem s) (bPtr + ((j + UInt64.ofNat l.m) <<< 3)) bv) :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
    ∃ sG : S, mach.pc sG = fn.entry.toNat + (off1 + 2) ∧ mach.Steps s sG ∧
      mach.mem sG = mach.mem s ∧ mach.inv sG ∧ mach.metaEq s sG ∧
      LimbInvPres mach.get d exitLive s sG j lim bPtr oPtr mul ∧ mach.get sG d.sZero = 0 ∧
      mach.get sG l.loA = pA.1 ∧ mach.get sG l.cA = pA.2 ∧ mach.get sG l.hi = mulHi64 bv mul ∧
      mach.get sG l.dstAddr = oPtr + ((j + UInt64.ofNat l.m) <<< 3) ∧
      (d.isAddMul = true → mach.get sG cinB = cbPrev ∧ cinB.toNat < fn.numSlots.toNat ∧
        ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠ cinB) := by
  rcases limbWrittenSlots_mem d.isAddMul l with
    ⟨hJW, hTW, hBAW, hBVW, hLoW, hHiW, hLoAW, hcAW, hDstW, hAmW⟩
  have htmpOk := hvalid.wr_ok _ hTW; have hbAddrOk := hvalid.wr_ok _ hBAW
  have hbValOk := hvalid.wr_ok _ hBVW; have hloOk := hvalid.wr_ok _ hLoW
  have hhiOk := hvalid.wr_ok _ hHiW; have hloAOk := hvalid.wr_ok _ hLoAW
  have hcAOk := hvalid.wr_ok _ hcAW; have hdstOk := hvalid.wr_ok _ hDstW
  let jCur := j + UInt64.ofNat l.m; let off0 := if l.m == 0 then off else off + 1
  let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
  have hoffBnd := limb_hoff_bnd hcode hendLt
  have hpres0 : LimbInvPres mach.get d exitLive s s j lim bPtr oPtr mul :=
    ⟨hj, hlim, hb, ho, hmul, fun _ _ _ _ => rfl⟩
  obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hAtmp, hpA, hAz, hApc⟩ : ∃ sA : S,
      mach.pc sA = fn.entry.toNat + (off0 + 1) ∧ mach.Steps s sA ∧ mach.mem sA = mach.mem s ∧
      mach.inv sA ∧ mach.metaEq s sA ∧ mach.get sA l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sA j lim bPtr oPtr mul ∧
      mach.get sA d.sZero = mach.get s d.sZero ∧
      ∀ u ∈ prevCarries, mach.get sA u = mach.get s u := by
    have hhdr := hcode.m_hdr; have hshl := hcode.shl_eq; dsimp only at hhdr hshl
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hhdr hshl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_shlI3 hinv hpc (hhdr ▸ hshl)
        (by simp [hm0b] at hoffBnd; exact hoffBnd.1) htmpOk.1 hreg.sIdx_lt
      exact ⟨sA, by simp [off0, hm0b, hpcA], hstA, hmA, hiA, hmtA,
        by simp [hgA, hj, jCur, hm0, UInt64.add_zero], invPres_upd1 hvalid hTW hgA hpres0,
        by simp [hgA, htmpOk.2.2.2.2.2.2.1.symm], upd1_not_mem hvalid.tmp_ne hgA fun _ _ => rfl⟩
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hhdr hshl
      have hjOk := hvalid.wr_ok _ (hJW hm0)
      obtain ⟨s0, hpc0, hst0, hm0e, hi0, hmt0, hg0⟩ := mach.step_addI hinv hpc hhdr.1
        (by simp [hm0b] at hoffBnd; omega) hjOk.1 hreg.sIdx_lt
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_shlI3 hi0 hpc0 hshl
        (by simp [hm0b] at hoffBnd; exact hoffBnd.1) htmpOk.1 hjOk.1
      exact ⟨sA, by simp [off0, hm0b, hpcA], mach.steps_trans hst0 hstA, hmA.trans hm0e, hiA,
        mach.meta_trans hmt0 hmtA, by simp [hgA, hg0, hj, jCur],
        invPres_upd1 hvalid hTW hgA (invPres_upd1 hvalid (hJW hm0) hg0 hpres0),
        by simp [hgA, hg0, htmpOk.2.2.2.2.2.2.1.symm, hjOk.2.2.2.2.2.2.1.symm],
        upd1_not_mem hvalid.tmp_ne hgA (upd1_not_mem (hvalid.j_ok hm0) hg0 fun _ _ => rfl)⟩
  obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ := mach.step_addM hiA hpcA hcode.addB_eq hoffBnd.2.1
    hbAddrOk.1 (by cases l.addBComm <;> simp [htmpOk.1, hreg.sB_lt])
    (by cases l.addBComm <;> simp [htmpOk.1, hreg.sB_lt])
  obtain ⟨sC, hpcC, hstC, hmC, hiC, hmtC, hgC⟩ := mach.step_ld8 hiB hpcB hcode.ldB_eq
    hoffBnd.2.2.1 hbValOk.1 hbAddrOk.1 (by
      rw [hmB, hmA, show mach.get sB l.bAddr = bPtr + (jCur <<< 3) by
        simp only [hgB, ↓reduceIte]; cases l.addBComm <;> simp [hpA.2.2.1, hAtmp]
        exact UInt64.add_comm _ _]; exact hbvRd)
  have hpC := invPres_upd1 hvalid hBVW hgC (invPres_upd1 hvalid hBAW hgB hpA)
  obtain ⟨sD, hpcD, hstD, hmD, hiD, hmtD, hgD⟩ := mach.step_umulw hiC hpcC hcode.umul_eq
    hoffBnd.2.2.2.1 hloOk.1 hhiOk.1 (by cases l.mulComm <;> simp [hbValOk.1, hreg.sMul_lt])
    (by cases l.mulComm <;> simp [hbValOk.1, hreg.sMul_lt])
  have hpD := invPres_upd2 hvalid hLoW hHiW hgD hpC
  have hCb : mach.get sC l.bVal = bv := by simp [hgC]
  have hDlo : mach.get sD l.lo = bv * mul := by
    simp only [hgD, hvalid.lo_hi_ne.1, ↓reduceIte]
    cases l.mulComm <;> simp [hCb, hpC.2.2.2.2.1]; exact UInt64.mul_comm _ _
  have hDhi : mach.get sD l.hi = mulHi64 bv mul := by
    simp only [hgD, ↓reduceIte]
    cases l.mulComm <;> simp [hCb, hpC.2.2.2.2.1]; exact mulHi64_comm _ _
  have hDtmp : mach.get sD l.tmpIdx = jCur <<< 3 := by simp [hgD,
    hvalid.lo_hi_ne.2.2.2.2.symm, hvalid.lo_hi_ne.2.2.2.1.symm, hgC, hvalid.bVal_ne.2.symm, hgB,
    hvalid.bAddr_ne.2.symm, hAtmp]
  have hDz : mach.get sD d.sZero = mach.get s d.sZero := by simp [hgD, hhiOk.2.2.2.2.2.2.1.symm,
    hloOk.2.2.2.2.2.2.1.symm, hgC, hbValOk.2.2.2.2.2.2.1.symm, hgB,
    hbAddrOk.2.2.2.2.2.2.1.symm, hAz]
  have hDpc := upd2_not_mem hvalid.lo_hi_ne.2.1 hvalid.lo_hi_ne.2.2.1 hgD
    (upd1_not_mem hvalid.bVal_ne.1 hgC (upd1_not_mem hvalid.bAddr_ne.1 hgB hApc))
  have hstAD := mach.steps_trans hstA (mach.steps_trans hstB (mach.steps_trans hstC hstD))
  have hmAD := hmD.trans (hmC.trans (hmB.trans hmA))
  have hmtAD := mach.meta_trans hmtA (mach.meta_trans hmtB (mach.meta_trans hmtC hmtD))
  obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hEtmp, hpE, hEz, hElo, hEhi, hEw, hEa, hEbPrev, hwLt,
      haLt, hbLt, hcinBNe⟩ : ∃ sE : S, mach.pc sE = fn.entry.toNat + off1 ∧ mach.Steps s sE ∧
      mach.mem sE = mach.mem s ∧ mach.inv sE ∧ mach.metaEq s sE ∧
      mach.get sE l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧ mach.get sE d.sZero = 0 ∧
      mach.get sE l.lo = bv * mul ∧ mach.get sE l.hi = mulHi64 bv mul ∧
      mach.get sE (cinW?.getD d.sCarry) = hvPrev ∧ mach.get sE cinA = caPrev ∧
      (d.isAddMul = true → mach.get sE cinB = cbPrev) ∧ (cinW?.getD d.sCarry).toNat <
      fn.numSlots.toNat ∧ cinA.toNat < fn.numSlots.toNat ∧ (d.isAddMul = true → cinB.toNat <
      fn.numSlots.toNat) ∧ (d.isAddMul = true → ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠
      cinB) := by
    by_cases hm0 : l.m = 0
    · simp only [LimbMCond, beq_iff_eq.mpr hm0, ↓reduceIte] at hmcond
      rcases hmcond with ⟨rfl, rfl, rfl, rfl, rhv, rca, rcb, hzOr⟩
      have hcin : d.isAddMul = true → ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠ d.sZero :=
        fun hT s' hs => by rcases (by simpa using hs : s' = l.loA ∨ s' = l.cA ∨ s' = l.dstAddr ∨
          s' = l.ov) with rfl | rfl | rfl | rfl <;> simp [(hvalid.wr_ok _ (hAmW hT).1
          ).2.2.2.2.2.2.1, hloAOk.2.2.2.2.2.2.1, hcAOk.2.2.2.2.2.2.1, hdstOk.2.2.2.2.2.2.1]
      have hzc := hcode.zero_eq; by_cases hzh : l.zeroInitHere = true
      · simp only [hzh, ↓reduceIte] at hzc; have hzn := hreg.sZero_ne (hzimpl hzh)
        have hzV := hvalid.z_ne hzh
        obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hgE⟩ := mach.step_movI0 hiD hpcD hzc.2
          (by dsimp only [off1] at hoffBnd; simp only [hzh, ↓reduceIte] at hoffBnd; omega)
          hreg.sZero_lt
        exact ⟨sE, by simp [off1, hzh, hpcE], mach.steps_trans hstAD hstE, hmE.trans hmAD, hiE,
          mach.meta_trans hmtAD hmtE, by simp [hgE, hzV.2.1.symm, hDtmp], ⟨by simp [hgE,
          hreg.sIdx_ne.2.2.2.2.2, hpD.1], by simp [hgE, hzn.1.symm, hpD.2.1], by simp [hgE,
          hzn.2.1.symm, hpD.2.2.1], by simp [hgE, hzn.2.2.1.symm, hpD.2.2.2.1], by simp [hgE,
          hzn.2.2.2.symm, hpD.2.2.2.2.1], fun u huC hlv huZ => by simp [hgE, huZ,
          hpD.2.2.2.2.2 u huC hlv huZ]⟩, by simp [hgE], by simp [hgE, hzV.2.2.1.symm, hDlo],
          by simp [hgE, hzV.2.2.2.symm, hDhi], by simp [Option.getD, hgE, hreg.sCarry_ne.2.2.2.2.2,
          hDpc d.sCarry (by simp), rhv], by simp [hgE, rca], fun _ => by simp [hgE, rcb],
          hreg.sCarry_lt, hreg.sZero_lt, fun _ => hreg.sZero_lt, hcin⟩
      · have hzhF : l.zeroInitHere = false := Bool.eq_false_iff.mpr hzh
        rcases hzOr with hbad | hzEq; · rw [hbad] at hzhF; cases hzhF
        · exact ⟨sD, by simp [off1, hzhF, hpcD], hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, hDz.trans
            hzEq, hDlo, hDhi, by simp [Option.getD, hDpc d.sCarry (by simp), rhv], by rw [rca, hDz,
            hzEq], fun _ => by rw [rcb, hDz, hzEq], hreg.sCarry_lt, hreg.sZero_lt, fun _ =>
            hreg.sZero_lt, hcin⟩
    · simp only [LimbMCond, beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨wP, rcW, hwIn, haIn, hbIn, hcBeq, hwLt, haLt, hbLt, rhv, rca, rcb,
        hzhF, hzEq⟩; subst rcW
      refine ⟨sD, by simp [off1, hzhF, hpcD], hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, hDz.trans hzEq,
        hDlo, hDhi, by simp [Option.getD, hDpc wP hwIn, rhv], (hDpc cinA haIn).trans rca.symm,
        fun hT => by rw [hDpc cinB (hbIn hT), rcb]; simp [hT], hwLt, haLt, hbLt,
        fun hT s' hs' => ?_⟩
      have haNe := hvalid.addcA_ne.2.2.2.2.2 hT hm0; have hdNe := hvalid.dst_ne.2.2.2 hT hm0
      have hoNe := (hvalid.addmul_ne hT).2.2.2.2.1 hm0; rw [← hcBeq hT] at haNe hdNe hoNe
      rcases (by simpa using hs' : s' = l.loA ∨ s' = l.cA ∨ s' = l.dstAddr ∨ s' = l.ov) with
        rfl | rfl | rfl | rfl <;> simp [haNe.1, haNe.2, hdNe, hoNe]
  have haddcA_c := hcode.addcA_eq; dsimp only at haddcA_c
  let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
  rw [show ∀ (o : Option Slot) (d : Slot), (match o with | none => d | some w => w) = o.getD d
    from fun o _ => by cases o <;> rfl] at haddcA_c
  obtain ⟨sF, hpcF, hstF, hmF, hiF, hmtF, hgF⟩ := mach.step_addc hiE hpcE haddcA_c
    hoffBnd.2.2.2.2.1 hloAOk.1 hcAOk.1 (by cases l.addcAComm <;> simp [hloOk.1, hwLt])
    (by cases l.addcAComm <;> simp [hloOk.1, hwLt]) haLt
  have hpF := invPres_upd2 hvalid hLoAW hcAW hgF hpE
  have hpAEq : evalAddc 64 0xffffffffffffffff (mach.get sE (if l.addcAComm then cinW?.getD d.sCarry
      else l.lo)) (mach.get sE (if l.addcAComm then l.lo else cinW?.getD d.sCarry))
      (mach.get sE cinA) = pA := by
    dsimp only [pA]; cases l.addcAComm <;> simp [hEa, hElo, hEw]; exact evalAddc64_comm _ _ _
  obtain ⟨sG, hpcG, hstG, hmG, hiG, hmtG, hgG⟩ := mach.step_addM hiF hpcF hcode.addO_eq
    hoffBnd.2.2.2.2.2.1 hdstOk.1 (by cases l.addOComm <;> simp [htmpOk.1, hreg.sO_lt])
    (by cases l.addOComm <;> simp [htmpOk.1, hreg.sO_lt])
  refine ⟨sG, hpcG, mach.steps_trans hstE (mach.steps_trans hstF hstG), hmG.trans (hmF.trans hmE),
    hiG, mach.meta_trans hmtE (mach.meta_trans hmtF hmtG), invPres_upd1 hvalid hDstW hgG hpF,
    (by simp [hgG, hdstOk.2.2.2.2.2.2.1.symm, hgF, hcAOk.2.2.2.2.2.2.1.symm,
      hloAOk.2.2.2.2.2.2.1.symm, hEz]),
    (by simp [hgG, hvalid.dst_ne.1.symm, hgF, hvalid.addcA_ne.1, hpAEq]; rfl),
    (by simp [hgG, hvalid.dst_ne.2.2.1.symm, hgF, hpAEq]; rfl),
    (by simp [hgG, hvalid.dst_ne.2.1.symm, hgF, hvalid.addcA_ne.2.2.2.2.1.symm,
      hvalid.addcA_ne.2.2.2.1.symm, hEhi]),
    by
      simp only [hgG, ↓reduceIte]; cases l.addOComm <;> simp [hpF.2.2.2.1, hgF,
        hvalid.addcA_ne.2.2.1.symm, hvalid.addcA_ne.2.1.symm, hEtmp, jCur]
      exact UInt64.add_comm _ _,
    fun hT => ⟨by simp [hgG, ((hcinBNe hT) l.dstAddr (by simp)).symm, hgF,
      ((hcinBNe hT) l.cA (by simp)).symm, ((hcinBNe hT) l.loA (by simp)).symm, hEbPrev hT],
      hbLt hT, hcinBNe hT⟩⟩
private theorem limb_mach_steps {exitLive : Array Bool} {prevCarries : List Slot} {d : AddMulDesc}
    {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot} {s : S}
    {j lim bPtr oPtr mul carry hvPrev caPrev cbPrev carryNext : UInt64} {mNext : M}
    (hreg : DescRegsOk fn.numSlots.toNat d) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul
      d.sZero d.sCarry d.isAddMul off nextOff l cinW? cinA cinB)
    (hvalid : LimbValid fn.numSlots.toNat d exitLive prevCarries l)
    (hzimpl : l.zeroInitHere = true → d.hasZeroInit = true)
    (hmcond : LimbMCond mach fn.numSlots.toNat d prevCarries l cinW? cinA cinB s hvPrev caPrev
      cbPrev) (hcaBnd : caPrev.toNat ≤ 1) (hcbBnd : d.isAddMul = true → cbPrev.toNat ≤ 1)
    (hcar : carry.toNat = hvPrev.toNat + caPrev.toNat + (if d.isAddMul then cbPrev.toNat else 0))
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + off) (hendLt : nextOff < slice.size)
    (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim) (hb : mach.get s d.sB = bPtr)
    (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
      (j + UInt64.ofNat l.m) carry mNext carryNext) :
    LimbStepPost mach exitLive d nextOff l s j lim bPtr oPtr mul carryNext mNext := by
  have hwrM := limbWrittenSlots_mem d.isAddMul l; have hoffBnd := limb_hoff_bnd hcode hendLt
  have hloAOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.1
  have hdstOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.2.2.1; rcases hstepM with ⟨bv, hbvRd, hstepM'⟩
  obtain ⟨sG, hpcG, hstEG, hmEG, hiG, hmtEG, hpG, hGz, hGloA, hGcA, hGhi, hGdst, hGcin⟩ :=
    limb_front_steps mach hreg hcode hvalid hzimpl hmcond hinv hpc hendLt hj hlim hb ho hmul hbvRd
  let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
  let jCur := j + UInt64.ofNat l.m; let hi := mulHi64 bv mul
  have hstore := hcode.store_eq; dsimp only at hstore; by_cases hadd : d.isAddMul = true
  · simp only [hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepM' hstore
    rcases hstepM' with ⟨ov, hovRd, hwrO, hcarN⟩; rcases hstore with ⟨hldO_c, haddcB_c, hstO_c, hnx⟩
    have hbn := hoffBnd.2.2.2.2.2.2.2 hadd; have hwrAm := hwrM.2.2.2.2.2.2.2.2.2 hadd
    have hovOk := hvalid.wr_ok _ hwrAm.1; have hsumOk := hvalid.wr_ok _ hwrAm.2.1
    have hcBOk := hvalid.wr_ok _ hwrAm.2.2; obtain ⟨hGbPrev, hcinBLt, hcinBNe⟩ := hGcin hadd
    rcases hvalid.addmul_ne hadd with ⟨hOD, hOA, hOH, hOC, _, hSC, hSD, hCD, hSH, hCH, hSA, hCA⟩
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ := mach.step_ld8 hiG hpcG hldO_c
      hoffBnd.2.2.2.2.2.2.1 hovOk.1 hdstOk.1 (by rw [hmEG, hGdst]; exact hovRd)
    let pB := evalAddc 64 0xffffffffffffffff ov pA.1 cbPrev
    obtain ⟨sI, hpcI, hstI, hmI, hiI, hmtI, hgI⟩ := mach.step_addc hiH hpcH haddcB_c hbn.1
      hsumOk.1 hcBOk.1 (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1])
      (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1]) hcinBLt
    have hpBEq : evalAddc 64 0xffffffffffffffff (mach.get sH (if l.addcBComm then l.loA else l.ov))
        (mach.get sH (if l.addcBComm then l.ov else l.loA)) (mach.get sH cinB) = pB := by
      dsimp only [pB, pA]; cases l.addcBComm <;> simp [hgH, (hcinBNe l.ov (by simp)).symm,
        hGbPrev, hOA.symm, hGloA]; exact evalAddc64_comm _ _ _
    have hIcA : mach.get sI l.cA = pA.2 := by
      dsimp only [pA]; simp [hgI, hCA.symm, hSA.symm, hgH, hOC.symm, hGcA]
    have hsplit := addMul1Step_split hcaBnd (hcbBnd hadd) (bv := bv) (ov := ov) (mul := mul)
      (by simpa [hadd] using hcar)
    obtain ⟨sJ, hpcJ, hstJ, hmJ, hiJ, hmtJ, hgJ⟩ := mach.step_st8 hiI hpcI hstO_c hbn.2 hsumOk.1
      hdstOk.1 (by rw [hmI.trans (hmH.trans hmEG), show mach.get sI l.dstAddr = oPtr + (jCur <<< 3)
        from by dsimp only [jCur]; simp [hgI, hCD.symm, hSD.symm, hgH, hOD.symm, hGdst],
        show mach.get sI l.sum = pB.1 from by simp [hgI, hSC, hpBEq], hsplit.1]; exact hwrO)
    refine ⟨sJ, hnx ▸ hpcJ, mach.steps_trans hstEG (mach.steps_trans hstH (mach.steps_trans hstI
      hstJ)), hmJ, hiJ, mach.meta_trans hmtEG (mach.meta_trans hmtH (mach.meta_trans hmtI hmtJ)),
      invPres_of_all_eq hgJ (invPres_upd2 hvalid hwrAm.2.1 hwrAm.2.2 hgI (invPres_upd1 hvalid
        hwrAm.1 hgH hpG)), by simp [hgJ, hgI, hcBOk.2.2.2.2.2.2.1.symm,
        hsumOk.2.2.2.2.2.2.1.symm, hgH, hovOk.2.2.2.2.2.2.1.symm, hGz], by rw [hgJ, hIcA]; exact
        hsplit.2.1, fun _ => by simp [hgJ, hgI, hpBEq]; exact hsplit.2.2.1, ?_⟩
    rw [hcarN, show mach.get sJ l.hi = hi by simp [hi, hgJ, hgI, hCH.symm, hSH.symm, hgH, hOH.symm,
      hGhi], show mach.get sJ l.cA = pA.2 by rw [hgJ, hIcA],
      show mach.get sJ l.cB = pB.2 by simp [hgJ, hgI, hpBEq], hadd]; simp [hsplit.2.2.2]; rfl
  · have haddF : d.isAddMul = false := Bool.eq_false_iff.mpr hadd
    simp only [haddF, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hstepM' hstore
    rcases hstepM' with ⟨hwrO, hcarN⟩; rcases hstore with ⟨hstO_c, hnx, _⟩
    have hsplit := mul1Step_split hcaBnd (bv := bv) (mul := mul) (by simpa [haddF] using hcar)
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ := mach.step_st8 hiG hpcG hstO_c
      hoffBnd.2.2.2.2.2.2.1 hloAOk.1 hdstOk.1 (by rw [hmEG, hGdst, hGloA, hsplit.1]; exact hwrO)
    refine ⟨sH, hnx ▸ hpcH, mach.steps_trans hstEG hstH, hmH, hiH, mach.meta_trans hmtEG hmtH,
      invPres_of_all_eq hgH hpG, by rw [hgH]; exact hGz, by rw [hgH, hGcA]; exact hsplit.2.1,
      fun h => absurd h hadd, by rw [hcarN, show mach.get sH l.hi = hi by rw [hgH, hGhi],
        show mach.get sH l.cA = pA.2 by rw [hgH, hGcA], haddF]; simp [hsplit.2.2]; rfl⟩
end
private theorem fold_lt_slice {fnEntry hdr foldOff : Nat} {slice : Array Instr}
    {arch : AddMulMatchArch} {unroll4 : Bool} {sLim tFold deadC1 deadC2 : Slot}
    {foldCarrySwap fold1Comm fold2Comm : Bool} {bodyLen exitOff : Nat} {hasJmp : Bool}
    (hhl : hdr < foldOff) (hfl : FoldLatchSpec fnEntry slice hdr foldOff arch unroll4 sLim tFold
      deadC1 deadC2 foldCarrySwap fold1Comm fold2Comm bodyLen exitOff hasJmp) :
    foldOff + (if arch.isAddMul then 2 else 1) < slice.size ∧
    (foldOff + (if arch.isAddMul then 2 else 1)) + (if unroll4 then 2 else 1) < slice.size := by
  have hl := hfl.latch_eq; have he := hfl.exit_eq; dsimp only at hl he
  have haLt : hdr + bodyLen < slice.size := by
    by_cases hj : hasJmp = true <;> simp only [hj, Bool.false_eq_true, ↓reduceIte] at he
    · exact lt_size_of_getElem?_some he.2.choose_spec.2.2.2
    · exact he.2.1
  cases ha : arch.isAddMul <;> cases hu : unroll4 <;>
    simp only [ha, hu, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;>
    omega
section
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
  (mach : AddMulMach P fn slice S M)
private theorem evalAddc64_comm0_fst {s : S} {comm : Bool} {x z : Slot} {vc : UInt64}
    (hz : mach.get s z = 0) :
    (evalAddc 64 0xffffffffffffffff (mach.get s (if comm then z else x))
      (mach.get s (if comm then x else z)) vc).1 =
    (evalAddc 64 0xffffffffffffffff (mach.get s x) 0 vc).1 := by
  cases comm <;> simp [hz]; exact congrArg Prod.fst (evalAddc64_comm _ _ _)
private theorem fold_mach_steps {liveIn : Array (Array Bool)} {d : AddMulDesc}
    {lay : AddMulLayout} {hdr foldOff : Nat} {archF : AddMulMatchArch} {cLast : List Slot}
    {s : S} {carryOut : UInt64} (harch : ArchEqDesc archF d)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim lay.tFold
      lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm lay.loopBodyLen d.exitOff
      lay.hasJmp) (hFv : FoldValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) cLast lay)
    (hreg : DescRegsOk fn.numSlots.toNat d) (hhiLt : archF.hiPrev.toNat < fn.numSlots.toNat)
    (hcALt : archF.cAPrev.toNat < fn.numSlots.toNat)
    (hcBLt : d.isAddMul = true → archF.cBPrev.toNat < fn.numSlots.toNat)
    (hc2Eq : d.isAddMul = true → (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)) (hinv : mach.inv s)
    (hpc : mach.pc s = fn.entry.toNat + foldOff)
    (hfBnd : foldOff + (if d.isAddMul then 2 else 1) < slice.size) (hsz0 : mach.get s d.sZero = 0)
    (hcaBnd : (mach.get s archF.cAPrev).toNat ≤ 1)
    (hcbBnd : d.isAddMul = true → (mach.get s archF.cBPrev).toNat ≤ 1)
    (hcar : carryOut.toNat = (mach.get s archF.hiPrev).toNat + (mach.get s archF.cAPrev).toNat +
      (if d.isAddMul then (mach.get s archF.cBPrev).toNat else 0)) :
    ∃ s' : S, mach.pc s' = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1) ∧
      mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.get s' d.sCarry = carryOut ∧ mach.get s' d.sZero = 0 ∧ mach.get s' d.sIdx =
      mach.get s d.sIdx ∧ mach.get s' d.sLim = mach.get s d.sLim ∧ mach.get s' d.sB =
      mach.get s d.sB ∧ mach.get s' d.sO = mach.get s d.sO ∧ mach.get s' d.sMul = mach.get s d.sMul
      ∧ (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
        u ≠ d.sZero → mach.get s' u = mach.get s u) := by
  dsimp only [ArchEqDesc] at harch; have hfe := hfl.fold_eq; have hok := hFv
  dsimp only [FoldValid] at hfe hok
  rw [harch.2.2.2.2.1, harch.2.2.2.2.2.1, harch.2.2.2.2.2.2.1] at hfe
  by_cases had : d.isAddMul = true
  · simp only [had, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨htLt, hd1Lt, hd2Lt, hd1Nt, htNc2, hd1Nc2, htNinv, hd1Ninv, hd2Nc, hd2Ninv,
      htfLive, hd1Dead, hd2Dead⟩; rw [hc2Eq had] at htNc2 hd1Nc2
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_addc hinv hpc hfe.2.1 (by omega) htLt
      hd1Lt (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt])
      (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt]) (by cases lay.foldCarrySwap <;>
        simp [hcALt, hcBLt had])
    have hs1r := upd2_pres_regs htNinv hd1Ninv hg1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    let c1 := mach.get s (if lay.foldCarrySwap then archF.cBPrev else archF.cAPrev)
    let c2 := mach.get s (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)
    have htf1 : mach.get s1 lay.tFold =
        (evalAddc 64 0xffffffffffffffff (mach.get s archF.hiPrev) 0 c1).1 := by
      simp only [hg1, hd1Nt.symm, ↓reduceIte]; exact evalAddc64_comm0_fst mach hsz0
    obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ := mach.step_addc hi1 hpc1 hfe.2.2 hfBnd
      hreg.sCarry_lt hd2Lt (by cases lay.fold2Comm <;> simp [htLt, hreg.sZero_lt])
      (by cases lay.fold2Comm <;> simp [htLt, hreg.sZero_lt]) (by cases lay.foldCarrySwap <;>
        simp [hcALt, hcBLt had])
    have hs2r := upd2_pres_regs hreg.sCarry_ne hd2Ninv hg2 hs1r
    have hsz2 : mach.get s1 (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) = c2 := by
      simp [hg1, hd1Nc2.symm, htNc2.symm, c2]
    have hs2c : mach.get s2 d.sCarry = carryOut := by
      simp only [hg2, hd2Nc.symm, ↓reduceIte]; rw [hsz2]
      rw [evalAddc64_comm0_fst mach (hs1r.2.2.2.2.2.trans hsz0), htf1]
      exact fold2_exact (by cases h : lay.foldCarrySwap <;> simp [c1, h, hcaBnd, hcbBnd had])
        (by cases h : lay.foldCarrySwap <;> simp [c2, h, hcaBnd, hcbBnd had]) (by cases hsw :
          lay.foldCarrySwap <;> simp only [c1, c2, hsw, ↓reduceIte, Bool.false_eq_true] <;>
          (rw [hcar]; simp [had]; try omega))
    refine ⟨s2, by simpa [had] using hpc2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2,
      mach.meta_trans hmt1 hmt2, hs2c, hs2r.2.2.2.2.2.trans hsz0, hs2r.1, hs2r.2.1, hs2r.2.2.1,
      hs2r.2.2.2.1, hs2r.2.2.2.2.1, fun u huC hlv _ => ?_⟩
    have hu2 : u ≠ lay.deadC2 := fun h => by rw [h, hd2Dead] at hlv; cases hlv
    have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
    have hut : u ≠ lay.tFold := fun h => by
      rcases htfLive with htf | htd; exact huC (h.trans htf); rw [h, htd] at hlv; cases hlv
    simp [hg2, hu2, huC, hg1, hu1, hut]
  · have hadf : d.isAddMul = false := Bool.eq_false_iff.mpr had
    simp only [hadf, Bool.not_false, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨hd1Lt, hd1Nc, hd1Ninv, hd1Dead⟩
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_addc hinv hpc hfe.2 hfBnd
      hreg.sCarry_lt hd1Lt (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt])
      (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt]) hcALt
    have hs1r := upd2_pres_regs hreg.sCarry_ne hd1Ninv hg1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨s1, by simpa [hadf] using hpc1, hst1, hm1, hi1, hmt1, ?_, hs1r.2.2.2.2.2.trans hsz0,
      hs1r.1, hs1r.2.1, hs1r.2.2.1, hs1r.2.2.2.1, hs1r.2.2.2.2.1, fun u huC hlv _ => by
        have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
        simp [hg1, hu1, huC]⟩
    simp only [hg1, hd1Nc.symm, ↓reduceIte]
    rw [evalAddc64_comm0_fst mach hsz0]; exact fold1_exact hcaBnd (by rw [hcar, hadf]; simp)
private theorem latch_mach_step {d : AddMulDesc} {lay : AddMulLayout} {hdr foldOff : Nat}
    {archF : AddMulMatchArch} {s : S} (harch : archF.sIdx = d.sIdx ∧ archF.isAddMul = d.isAddMul)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim lay.tFold
      lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm lay.loopBodyLen d.exitOff
      lay.hasJmp) (hsIdxLt : d.sIdx.toNat < fn.numSlots.toNat)
    (hsLimLt : d.sLim.toNat < fn.numSlots.toNat) (hsIdxNeLim : d.sIdx ≠ d.sLim)
    (hhdrLtFold : hdr < foldOff) (hinv : mach.inv s)
    (hpc : mach.pc s = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1))
    (hlBnd : (foldOff + if d.isAddMul then 2 else 1) + (if d.unroll4 then 2 else 1) < slice.size) :
    let jNext := mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1)
    ∃ s' : S, mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.pc s' = fn.entry.toNat + (if jNext < mach.get s d.sLim then hdr else d.exitOff) ∧
      (∀ u : Slot, mach.get s' u = if u = d.sIdx then jNext else mach.get s u) := by
  dsimp only; let latchOff := if !archF.isAddMul then foldOff + 1 else foldOff + 2
  let afterOff := latchOff + if d.unroll4 then 2 else 1
  rw [show foldOff + (if d.isAddMul then 2 else 1) = latchOff from by
    dsimp only [latchOff]; rw [harch.2]; cases d.isAddMul <;> rfl] at hpc hlBnd
  have hl := hfl.latch_eq; have he := hfl.exit_eq; dsimp only at hl he; rw [harch.1] at hl
  have hlatGe : hdr ≤ latchOff := by dsimp only [latchOff]; cases archF.isAddMul <;> simp <;> omega
  rw [show hdr + lay.loopBodyLen = afterOff from by
    dsimp only [latchOff, afterOff] at hlatGe ⊢
    cases ha : archF.isAddMul <;> cases hu : d.unroll4 <;> simp only [ha, hu, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> rw [hl.2.1] <;> omega] at he
  obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩ : ∃ s1 : S, mach.Steps s s1 ∧
      mach.mem s1 = mach.mem s ∧ mach.inv s1 ∧ mach.metaEq s s1 ∧ mach.pc s1 = fn.entry.toNat +
        (if mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
          then hdr else afterOff) ∧ (∀ u : Slot, mach.get s1 u = if u = d.sIdx then
          mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) else mach.get s u) := by
    by_cases hu : d.unroll4 = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, haddI, _, hbGe, hbDiff, hjult⟩ := hl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_addI hinv hpc haddI (by omega)
        hsIdxLt hsIdxLt
      obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ := mach.step_jult hiA hpcA hjult hlBnd hbGe
        hsIdxLt hsLimLt
      refine ⟨sB, mach.steps_trans hstA hstB, hmB.trans hmA, hiB, mach.meta_trans hmtA hmtB,
        by rw [hpcB, show mach.get sA d.sLim = mach.get s d.sLim by simp [hgA, hsIdxNeLim.symm],
          show mach.get sA d.sIdx = mach.get s d.sIdx + 4 by simp [hgA], show UInt64.ofNat 4 = 4
          from rfl, hbDiff]; split <;> simp [afterOff, latchOff, hu], fun u => by simp [hgB, hgA]⟩
    · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, _, hbGe, hbDiff, hinc⟩ := hl
      obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_incjlt hinv hpc hinc hlBnd hbGe
        hsIdxLt hsLimLt hsIdxNeLim
      refine ⟨s1, hst1, hm1, hi1, hmt1, by
        rw [hpc1, show UInt64.ofNat 1 = 1 from rfl, hbDiff]; split <;> simp [afterOff, latchOff,
          huf], fun u => by simp [hg1]⟩
  by_cases hjmp : lay.hasJmp = true
  · simp only [hjmp, ↓reduceIte] at he; obtain ⟨_, _, heGe, heDiff, _, hjmpC⟩ := he
    by_cases hlt : mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
    · simp only [hlt, ↓reduceIte] at hpc1 ⊢; exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩
    · simp only [hlt, ↓reduceIte] at hpc1
      obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ := mach.step_jmp hi1 hpc1 hjmpC heGe
      exact ⟨s2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2, mach.meta_trans hmt1 hmt2,
        by simp [hlt, hpc2, heDiff], fun u => by rw [hg2, hg1]⟩
  · simp only [Bool.eq_false_iff.mpr hjmp, Bool.false_eq_true, ↓reduceIte] at he
    rw [he.2.2]; exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩
private def LoopStateInv (d : AddMulDesc) (exitLive : Array Bool) (s0 s : S)
    (j lim bPtr oPtr mul carry : UInt64) : Prop :=
  mach.inv s ∧ mach.pc s = fn.entry.toNat + d.headerOff ∧ mach.metaEq s0 s ∧
  mach.get s d.sIdx = j ∧ mach.get s d.sLim = lim ∧ mach.get s d.sB = bPtr ∧
  mach.get s d.sO = oPtr ∧ mach.get s d.sMul = mul ∧ mach.get s d.sCarry = carry ∧
  (d.hasZeroInit = true ∨ mach.get s d.sZero = 0) ∧ (∀ u : Slot, u ≠ d.sCarry →
    exitLive.getD u.toNat false = true → (d.hasZeroInit = true → u ≠ d.sZero) →
    u ≠ d.sIdx → mach.get s u = mach.get s0 u)
private abbrev LoopStepPost (d : AddMulDesc) (exitLive : Array Bool) (s0 sStart : S)
    (nextOff : Nat) (jNext lim bPtr oPtr mul carryNext : UInt64) (mNext : M) : Prop :=
  ∃ s' : S, mach.Steps sStart s' ∧ mach.mem s' = mNext ∧ mach.inv s' ∧ mach.metaEq s0 s' ∧
    mach.pc s' = fn.entry.toNat + nextOff ∧ mach.get s' d.sIdx = jNext ∧
    mach.get s' d.sLim = lim ∧ mach.get s' d.sB = bPtr ∧ mach.get s' d.sO = oPtr ∧
    mach.get s' d.sMul = mul ∧ mach.get s' d.sCarry = carryNext ∧ mach.get s' d.sZero = 0 ∧
    (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
      (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s' u = mach.get s0 u)
private theorem invPres_trans {S : Type} {get : S → Slot → UInt64} {d : AddMulDesc}
    {exitLive : Array Bool} {s0 s1 s2 : S} {j lim bPtr oPtr mul : UInt64}
    (h1 : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul)
    (h2 : LimbInvPres get d exitLive s1 s2 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    fun u hc hlv hz => (h2.2.2.2.2.2 u hc hlv hz).trans (h1.2.2.2.2.2 u hc hlv hz)⟩
section
variable {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
  {off1 foldOff : Nat} {arch0 archF : AddMulMatchArch} {cLast : List Slot}
  (hcon : AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff
    arch0 archF cLast)
include hcon
private theorem fold_latch_loop_tail {s0 sStart sB : S}
    {j jNext lim bPtr oPtr mul carryNext : UInt64} {mNext : M} {lLast : AddMulLimbLay}
    {cPrev : List Slot} (hlv : LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[])
      cPrev lLast) (haHi : archF.hiPrev = lLast.hi) (haCA : archF.cAPrev = lLast.cA)
    (haCB : d.isAddMul = true → archF.cBPrev = lLast.cB) (hcLast : d.isAddMul = true →
      (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)) (hmt0 : mach.metaEq s0 sStart)
    (hzOr : d.hasZeroInit = true ∨ mach.get sStart d.sZero = 0)
    (hagr : ∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
      (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get sStart u = mach.get s0 u)
    (hstB : mach.Steps sStart sB) (hmB : mach.mem sB = mNext) (hiB : mach.inv sB)
    (hmtB : mach.metaEq sStart sB) (hpcB : mach.pc sB = fn.entry.toNat + foldOff)
    (hpB : LimbInvPres mach.get d (liveIn.getD d.exitOff #[]) sStart sB j lim bPtr oPtr mul)
    (hjN : j + UInt64.ofNat (if d.unroll4 then 4 else 1) = jNext) (hszB : mach.get sB d.sZero = 0)
    (hcaB : (mach.get sB lLast.cA).toNat ≤ 1) (hcbB : d.isAddMul = true → (mach.get sB
      lLast.cB).toNat ≤ 1) (hcarB : carryNext.toNat = (mach.get sB lLast.hi).toNat +
      (mach.get sB lLast.cA).toNat + (if d.isAddMul then (mach.get sB lLast.cB).toNat else 0)) :
    LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 sStart
      (if jNext < lim then d.headerOff else d.exitOff) jNext lim bPtr oPtr mul carryNext mNext := by
  have harchF := hcon.archF_eq; dsimp only [ArchEqDesc] at harchF
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec
  have hlwr := limbWrittenSlots_mem d.isAddMul lLast
  obtain ⟨sF, hpcF, hstF, hmF, hiF, hmtF, hcarF, hszF, hidxF, hlimF, hbF, hoF, hmulF, hagrF⟩ :=
    fold_mach_steps mach harchF hcon.fold_latch_spec hcon.fold_valid hcon.regs (haHi ▸ (hlv.wr_ok _
      hlwr.2.2.2.2.2.1).1) (haCA ▸ (hlv.wr_ok _ hlwr.2.2.2.2.2.2.2.1).1) (fun had => haCB had ▸
      (hlv.wr_ok _ (hlwr.2.2.2.2.2.2.2.2.2 had).2.2).1) hcLast hiB hpcB (harchF.2.2.2.2.2.2.1 ▸
      hfoldBnd.1) hszB (carryOut := carryNext) (haCA ▸ hcaB) (fun had => haCB had ▸ hcbB had)
      (by by_cases had : d.isAddMul = true <;> simp [had, haHi, haCA, haCB, hcarB])
  obtain ⟨sL, hstL, hmL, hiL, hmtL, hpcL, hgL⟩ := latch_mach_step mach ⟨harchF.1,
    harchF.2.2.2.2.2.2.1⟩ hcon.fold_latch_spec hcon.regs.sIdx_lt hcon.regs.sLim_lt
    hcon.regs.sIdx_ne.1 hcon.hdr_lt_fold hiF hpcF (harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.2)
  have hjEq : mach.get sF d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) = jNext :=
    hidxF.symm ▸ hpB.1.symm ▸ hjN
  rcases hcon.regs.sIdx_ne with ⟨hneLim, hneB, hneO, hneMul, hneCar, hneZero⟩
  refine ⟨sL, mach.steps_trans hstB (mach.steps_trans hstF hstL), hmL.trans (hmF.trans hmB), hiL,
    mach.meta_trans hmt0 (mach.meta_trans hmtB (mach.meta_trans hmtF hmtL)), by simpa [hjEq,
    hlimF, hpB.2.1] using hpcL, by simp [hgL, hjEq], by simp [hgL, hneLim.symm, hlimF, hpB.2.1],
    by simp [hgL, hneB.symm, hbF, hpB.2.2.1], by simp [hgL, hneO.symm, hoF, hpB.2.2.2.1],
    by simp [hgL, hneMul.symm, hmulF, hpB.2.2.2.2.1], by simp [hgL, hneCar.symm, hcarF],
    by simp [hgL, hneZero.symm, hszF], fun u huC hlvU huZ huI => ?_⟩
  simp only [hgL, huI, ↓reduceIte]; by_cases hu0 : u = d.sZero
  · subst hu0; rcases hzOr with hbad | hz0; · exact absurd rfl (huZ hbad)
    · rw [hszF, hz0.symm.trans (hagr d.sZero huC hlvU huZ huI)]
  · rw [hagrF u huC hlvU hu0, hpB.2.2.2.2.2 u huC hlvU hu0, hagr u huC hlvU huZ huI]
private theorem iter_l0_mach_step {s : S} {j lim bPtr oPtr mul carry cNext : UInt64} {mNext : M}
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + d.headerOff)
    (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim) (hb : mach.get s d.sB = bPtr)
    (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hcarS : mach.get s d.sCarry = carry) (hzOr : d.hasZeroInit = true ∨ mach.get s d.sZero = 0)
    (hoff : off1 < slice.size) (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul
      (mach.mem s) j carry mNext cNext) : LimbStepPost mach (liveIn.getD d.exitOff #[]) d off1
      lay.l0 s j lim bPtr oPtr mul cNext mNext := by
  obtain ⟨ha0, ha0z, _⟩ := hcon.arch0_eq; dsimp only [ArchEqDesc] at ha0
  refine limb_mach_steps mach hcon.regs hcon.l0_code hcon.l0_valid (hvPrev := carry) (caPrev := 0)
    (cbPrev := 0) (carryNext := cNext) (fun hz => by rw [← ha0.2.2.2.2.2.2.2, ha0z, hz]) (by
      simp only [LimbMCond, hcon.l0_m, beq_self_eq_true, ↓reduceIte]; exact ⟨trivial, trivial,
        trivial, trivial, hcarS.symm, trivial, trivial, hzOr.elim (fun h => .inl (by
        rw [← ha0z, ha0.2.2.2.2.2.2.2, h])) .inr⟩) (by decide) (fun _ => by decide)
    (by simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]; split <;> rfl)
    hinv hpc hoff hj hlim hb ho hmul (by simpa [hcon.l0_m] using hstepM)
private theorem iter1_mach_steps (hu : d.unroll4 = false) {s0 s : S}
    {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s) j carry mNext
      carryNext) : LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + 1 < lim then
      d.headerOff else d.exitOff) (j + 1) lim bPtr oPtr mul carryNext mNext := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec; simp only [hu, Bool.not_false, ↓reduceIte] at htail
  rcases htail with ⟨_, rfl, rfl, hcLastEq⟩
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec
  obtain ⟨_, _, ha0Hi, ha0CA, ha0CB⟩ := hcon.arch0_eq; unfold carryList at hcLastEq
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ :=
    iter_l0_mach_step mach hcon hinv hpc hj hlim hb ho hmul hcarS hzOr (by omega) hstepM
  exact fold_latch_loop_tail mach hcon hcon.l0_valid ha0Hi ha0CA
    (fun had => by rw [ha0CB, had]; simp)
    (fun had => by rw [hcLastEq, ha0CA, ha0CB, had]; cases lay.foldCarrySwap <;> simp)
    hmt0 hzOr hagr hst1 hm1 hi1 hmt1 hpc1 hp1 (by rw [hu]; rfl) hsz1 hca1 hcb1 hcar1
private theorem iter4_limb_step {offCur nextOff m : Nat} {lPrev l : AddMulLimbLay}
    {archPrev : AddMulMatchArch} {prevCarries : List Slot} {sBase s : S}
    {j lim bPtr oPtr mul carryPrev cNext : UInt64} {mNext : M} (hm : l.m = m) (hmPos : m ≠ 0)
    (hlz : l.zeroInitHere = false) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero
      d.sCarry d.isAddMul offCur nextOff l (some lPrev.hi) archPrev.cAPrev archPrev.cBPrev)
    (hlVal : LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) prevCarries l) (hlpVal : ∃
      pc', LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) pc' lPrev) (hprevC :
      prevCarries = if d.isAddMul then [lPrev.hi, lPrev.cA, lPrev.cB] else [lPrev.hi, lPrev.cA])
    (haCA : archPrev.cAPrev = lPrev.cA) (haCB : archPrev.cBPrev = if d.isAddMul then lPrev.cB else
      lPrev.cA) (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + offCur) (hnext : nextOff <
      slice.size) (hp : LimbInvPres mach.get d (liveIn.getD d.exitOff #[]) sBase s j lim bPtr oPtr
      mul) (hsz : mach.get s d.sZero = 0) (hca : (mach.get s lPrev.cA).toNat ≤ 1)
    (hcb : d.isAddMul = true → (mach.get s lPrev.cB).toNat ≤ 1) (hcarP : carryPrev.toNat =
      (mach.get s lPrev.hi).toNat + (mach.get s lPrev.cA).toNat + (if d.isAddMul then (mach.get s
      lPrev.cB).toNat else 0)) (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul
      (mach.mem s) (j + UInt64.ofNat m) carryPrev mNext cNext) :
    LimbStepPost mach (liveIn.getD d.exitOff #[]) d nextOff l s j lim bPtr oPtr mul cNext mNext
      := by
  have hwrP := limbWrittenSlots_mem d.isAddMul lPrev
  have hpOk : ∀ u ∈ limbWrittenSlots d.isAddMul lPrev, u.toNat < fn.numSlots.toNat := fun u hu =>
    (hlpVal.choose_spec.wr_ok u hu).1
  refine limb_mach_steps mach hcon.regs hcode hlVal (hvPrev := mach.get s lPrev.hi) (caPrev :=
    mach.get s lPrev.cA) (cbPrev := if d.isAddMul then mach.get s lPrev.cB else 0) (carryNext :=
    cNext) (fun hz => by rw [hlz] at hz; cases hz) ?_ hca (fun h => by simp [h, hcb h])
    (by rw [hcarP]; cases d.isAddMul <;> simp) hinv hpc hnext hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    hp.2.2.2.2.1 (by rw [hm]; exact hstepM)
  simp only [LimbMCond, beq_false_of_ne (hm ▸ hmPos), Bool.false_eq_true, ↓reduceIte]
  refine ⟨lPrev.hi, rfl, (by rw [hprevC]; cases d.isAddMul <;> simp),
    (by rw [hprevC, haCA]; cases d.isAddMul <;> simp),
    (fun h => by rw [hprevC, haCB, h]; simp), (fun h => by rw [hprevC, haCB, h]; simp),
    hpOk _ hwrP.2.2.2.2.2.1, haCA ▸ hpOk _ hwrP.2.2.2.2.2.2.2.1,
    (fun h => by rw [haCB, h]; exact hpOk _ (hwrP.2.2.2.2.2.2.2.2.2 h).2.2), rfl,
    by rw [haCA], (by by_cases ha : d.isAddMul = true <;> simp [ha, haCB]), hlz, hsz⟩
private theorem iter4_mach_steps (hu : d.unroll4 = true) {s0 s : S}
    {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s) 4
      j carry mNext carryNext) :
    LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + 4 < lim then d.headerOff else
      d.exitOff) (j + 4) lim bPtr oPtr mul carryNext mNext := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec; simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    at htail
  rcases htail with ⟨l1, l2, l3, off2, off3, arch1, arch2, _, hl1m, hl1z, hl2m, hl2z, hl3m, hl3z,
    hl1Code, hl2Code, hl3Code, ⟨ha1Hi, ha1CA, ha1CB⟩, ⟨ha2Hi, ha2CA, ha2CB⟩,
    ⟨ha3Hi, ha3CA, ha3CB⟩, hl1Val, hl2Val, hl3Val, hcLastEq⟩
  dsimp only [carryList] at hl1Val hl2Val hl3Val hcLastEq
  have h1 := hcon.archF_eq.2.2.2.2.2.2.1 ▸ (fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec).1
  have hoff3Lt : off3 < slice.size := Nat.lt_of_lt_of_le hl3Code.off_lt (by omega)
  have hoff2Lt : off2 < slice.size := Nat.lt_of_lt_of_le hl2Code.off_lt (by omega)
  have hoff1Lt : off1 < slice.size := Nat.lt_of_lt_of_le hl1Code.off_lt (by omega)
  rcases hstepM with ⟨m1, c1, hsM0, m2, c2, hsM1, m3, c3, hsM2, hrest3⟩
  obtain ⟨_, _, ha0Hi, ha0CA, ha0CB⟩ := hcon.arch0_eq
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ := iter_l0_mach_step mach
    hcon hinv hpc hj hlim hb ho hmul hcarS hzOr hoff1Lt hsM0
  obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hp2, hsz2, hca2, hcb2, hcar2⟩ := iter4_limb_step mach
    hcon hl1m (by decide) hl1z (ha0Hi ▸ hl1Code) hl1Val ⟨_, hcon.l0_valid⟩ rfl ha0CA ha0CB hi1
    hpc1 hoff2Lt hp1 hsz1 hca1 hcb1 hcar1 (hm1 ▸ hsM1)
  obtain ⟨s3, hpc3, hst3, hm3, hi3, hmt3, hp3, hsz3, hca3, hcb3, hcar3⟩ := iter4_limb_step mach
    hcon hl2m (by decide) hl2z (ha1Hi ▸ hl2Code) hl2Val ⟨_, hl1Val⟩ rfl ha1CA ha1CB hi2 hpc2
    hoff3Lt hp2 hsz2 hca2 hcb2 hcar2 (hm2 ▸ (u64_add_ofNat_step j 1) ▸ hsM2)
  obtain ⟨s4, hpc4, hst4, hm4, hi4, hmt4, hp4, hsz4, hca4, hcb4, hcar4⟩ := iter4_limb_step mach
    hcon hl3m (by decide) hl3z (nextOff := foldOff) (ha2Hi ▸ hl3Code) hl3Val ⟨_, hl2Val⟩ rfl
    ha2CA ha2CB hi3 hpc3 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1) hp3 hsz3 hca3 hcb3 hcar3
    (hm3 ▸ (by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl :
      ((j + 1) + 1) + UInt64.ofNat 1 = j + UInt64.ofNat 3) ▸ machRunMem_1 hrest3)
  exact fold_latch_loop_tail mach hcon hl3Val ha3Hi ha3CA (fun h => by rw [ha3CB, h]; simp)
    (fun had => by rw [hcLastEq, ha3CA, ha3CB, had]; cases lay.foldCarrySwap <;> simp) hmt0 hzOr
    hagr (mach.steps_trans hst1 (mach.steps_trans hst2 (mach.steps_trans hst3 hst4))) hm4 hi4
    (mach.meta_trans hmt1 (mach.meta_trans hmt2 (mach.meta_trans hmt3 hmt4))) hpc4
    (invPres_trans hp1 (invPres_trans hp2 (invPres_trans hp3 hp4))) (by rw [hu]; rfl) hsz4 hca4
    hcb4 hcar4
private theorem loop_mach_steps : ∀ (q : Nat) {s0 s : S} {j lim bPtr oPtr mul carry carryF : UInt64}
      {mF : M}, 0 < q → j.toNat + q * (if d.unroll4 then 4 else 1) = lim.toNat →
      lim.toNat < 2 ^ 64 →
      LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry →
      MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
        (q * (if d.unroll4 then 4 else 1)) j carry mF carryF →
      ∃ sEnd : S, mach.Steps s sEnd ∧ mach.mem sEnd = mF ∧ mach.inv sEnd ∧
        mach.metaEq s0 sEnd ∧ mach.pc sEnd = fn.entry.toNat + d.exitOff ∧
        mach.get sEnd d.sIdx = lim ∧ mach.get sEnd d.sCarry = carryF ∧
        (d.hasZeroInit = true → mach.get sEnd d.sZero = 0) ∧ (∀ u : Slot, u ≠ d.sCarry →
          (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get sEnd u = mach.get s0 u)
  | 0, _, _, _, _, _, _, _, _, _, _, hq => absurd hq (Nat.lt_irrefl 0)
  | q' + 1, s0, s, j, lim, bPtr, oPtr, mul, carry, carryF, mF, _ => by
    intro hjq hlimB hlv hrun; let step := if d.unroll4 then 4 else 1
    have hstepPos : 0 < step := by cases hu : d.unroll4 <;> simp [step, hu]
    have hqAdd : (q' + 1) * step = step + q' * step := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hjStepLt : j.toNat + step ≤ lim.toNat := by
      have := Nat.le_mul_of_pos_left step (Nat.succ_pos q'); dsimp only [step] at *; omega
    rw [hqAdd] at hrun; obtain ⟨m1, c1, hrun1, hrun2⟩ := machRunMem_add hrun
    have hjN := u64_add_ofNat_toNat (by omega : j.toNat + step < 2 ^ 64)
    obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1, hlim1, hb1, ho1, hmul1, hcar1, hsz1, hagr1⟩ :
        LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + UInt64.ofNat step < lim
          then d.headerOff else d.exitOff) (j + UInt64.ofNat step) lim bPtr oPtr mul c1 m1 := by
      by_cases hu : d.unroll4 = true
      · simp only [step, hu, ↓reduceIte] at hrun1 ⊢; exact iter4_mach_steps mach hcon hu hlv hrun1
      · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
        simp only [step, huf, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
        exact iter1_mach_steps mach hcon huf hlv (machRunMem_1 hrun1)
    cases q' with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at hjq hrun2; rcases hrun2 with ⟨rfl, rfl⟩
      have hjEq : j + UInt64.ofNat step = lim := UInt64.toNat.inj (hjN.trans hjq)
      simp only [(hjEq ▸ UInt64.lt_irrefl lim : ¬ (j + UInt64.ofNat step < lim)), ↓reduceIte]
        at hpc1
      exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1.trans hjEq, hcar1, fun _ => hsz1, hagr1⟩
    | succ q'' =>
      have hpos : 0 < (q'' + 1) * step := Nat.mul_pos (Nat.succ_pos q'') hstepPos
      have hjq' : (j + UInt64.ofNat step).toNat + (q'' + 1) * (if d.unroll4 then 4 else 1) =
          lim.toNat := by
        rw [hjN]; change j.toNat + ((q'' + 1) + 1) * step = lim.toNat at hjq
        rw [Nat.add_mul, Nat.one_mul] at hjq; dsimp only [step] at hjq ⊢; omega
      have hltLim : j + UInt64.ofNat step < lim := by
        rw [UInt64.lt_iff_toNat_lt]; dsimp only [step] at hpos; omega
      simp only [hltLim, ↓reduceIte] at hpc1
      obtain ⟨sEnd, hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩ := loop_mach_steps (q'' + 1)
        (Nat.succ_pos q'') hjq' hlimB ⟨hi1, hpc1, hmt1, hj1, hlim1, hb1, ho1, hmul1, hcar1,
        .inr hsz1, hagr1⟩ (hm1.symm ▸ hrun2)
      exact ⟨sEnd, mach.steps_trans hst1 hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩
end
end

/-! ## 4a. Concrete Bytecode VM (`LocalSteps`, `PackedStepRel`, `VMSafeSteps`, Side-Table) -/
private def localMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (hwf : Prog.wf P = true)
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) : AddMulMach P fn slice LocalSt ByteArray where
  pc s := s.pc.toNat; mem s := s.mem; get s u := getSlotD s.hi u
  inv s := s.mem.size < USize.size ∧ s.hi.size < USize.size ∧ fn.numSlots.toNat * 8 ≤ s.hi.size
  metaEq s0 s1 := s1.hi.size = s0.hi.size; meta_refl _ := rfl; meta_trans h1 h2 := h2.trans h1
  Steps s0 s1 := LocalSteps P s0.pc s0.hi s0.mem s1.pc s1.hi s1.mem; steps_trans := LocalSteps.trans
  rd8 m a v := ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
    ld8 m a.toUSize hf hz = v
  wr8 m a v m' := ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
    m' = st8 m a.toUSize v hf hz
  step_addI := @fun _ _ d a imm h hpc hg hk hd ha => ls_set1 hwf hbound hslice (.addI d a imm
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => have okA := slotOk_of_lt h.2.2 ha
    ⟨⟨okD, okA⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1, u64_and_all1]⟩
  step_shlI3 := @fun _ _ d a h hpc hg hk hd ha => ls_set1 hwf hbound hslice (.shlI d a 3
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => have okA := slotOk_of_lt h.2.2 ha
    ⟨⟨okD, okA⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1, u64_and_all1]; rfl⟩
  step_addM := @fun _ _ d a b h hpc hg hk hd ha hb => ls_set1 hwf hbound hslice (.addM d a b
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD =>
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    ⟨⟨okD, okA, okB⟩, by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1,
      ← getSlotD_eq okB h.2.1, u64_and_all1]⟩
  step_movI0 := @fun _ _ d h hpc hg hk hd =>
    ls_set1 hwf hbound hslice (.movI d 0) _ h hpc hg hk hd rfl fun okD => ⟨okD, rfl⟩
  step_umulw := @fun _ s d0 d1 a b h hpc hg hk hd0 hd1 ha hb => ls_set2 hwf hbound hslice
    (.umulw d0 d1 a b 64 0xffffffffffffffff) (getSlotD s.hi a * getSlotD s.hi b)
    (mulHi64 (getSlotD s.hi a) (getSlotD s.hi b)) h hpc hg hk hd0 hd1 rfl fun ok0 ok1h _ _ =>
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    ⟨⟨ok0, ok1h, okA, okB⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; simp only [beq_self_eq_true, ↓reduceIte]; congr 1
      exact frameSet2_congr (by rw [getSlotD_eq okA h.2.1, getSlotD_eq okB h.2.1])
        (by rw [getSlotD_eq okA h.2.1, getSlotD_eq okB h.2.1, VM.vmMulHi64_eq_mulHi64])
        ok0 ok0 h.2.1⟩
  step_addc := @fun _ s d0 d1 a b c h hpc hg hk hd0 hd1 ha hb hc => by
    let p := vmAddc64 (getSlotD s.hi a) (getSlotD s.hi b) (getSlotD s.hi c)
    have hr := ls_set2 hwf hbound hslice (.addc d0 d1 a b c 64 0xffffffffffffffff) p.1 p.2
      h hpc hg hk hd0 hd1 rfl fun ok0 ok1h _ _ =>
      have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
      have okC := slotOk_of_lt h.2.2 hc
      ⟨⟨ok0, ok1h, okA, okB, okC⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [← getSlotD_eq okA h.2.1, ← getSlotD_eq okB h.2.1, ← getSlotD_eq okC h.2.1, show
          (decide (getSlotD s.hi c != 0)).toUInt64 = (!decide (getSlotD s.hi c = 0)).toUInt64 from
          by by_cases hvc : getSlotD s.hi c = 0 <;> simp [hvc] <;> decide]; rfl⟩
    dsimp only [p] at hr; rw [vmAddc64_eq_evalAddc] at hr; exact hr
  step_ld8 := @fun _ s d a _ h hpc hg hk hd ha ⟨_, hfit, hveq⟩ => hveq ▸ ls_set1 hwf hbound hslice
    (.ld8 d a 0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => by
      have okA := slotOk_of_lt h.2.2 ha
      have hfit' : (getSlotD s.hi a).toUSize.toNat + MemWidth.w8.bytes ≤ s.mem.size := by
        change (getSlotD s.hi a).toUSize.toNat + 8 ≤ s.mem.size; omega
      obtain ⟨hins, hst⟩ := ldPtr_vm (w := .w8) okD okA h.1 h.2.1 (by rw [getSlotD_eq okA h.2.1])
        hfit' (P := P) (pc := s.pc) (mask := 0xffffffffffffffff)
      rw [show loadWidthBA .w8 s.mem (getSlotD s.hi a).toUSize hfit' h.1 &&& 0xffffffffffffffff =
        ld8 s.mem (getSlotD s.hi a).toUSize hfit h.1 from by rw [u64_and_all1]; rfl] at hst
      exact ⟨hins, hst⟩
  step_st8 := @fun _ s v a _ h hpc hg hk hv ha ⟨_, hfit, hmeq⟩ =>
    let p := stPtr_vm (w := .w8) (slotOk_of_lt h.2.2 hv) (slotOk_of_lt h.2.2 ha) h.1 h.2.1
      (by rw [getSlotD_eq (slotOk_of_lt h.2.2 ha) h.2.1])
      (by change (getSlotD s.hi a).toUSize.toNat + 8 ≤ s.mem.size; omega) (P := P) (pc := s.pc)
    hmeq ▸ ⟨⟨s.pc + 1, s.hi, _⟩, ls_pc_add1 hwf hbound hslice hpc hk,
      ls_one_code hbound hslice (.st8 v a) hpc hg h.1 h.2.1 rfl p.1 p.2, rfl,
      ⟨(ByteArray.size_usetUInt64LE s.mem (getSlotD s.hi a).toUSize (getSlotD s.hi v) hfit).symm
        ▸ h.1, h.2.1, h.2.2⟩, rfl, fun _ => rfl⟩
  step_jult := @fun _ s a b tgt h hpc hg hk _ ha hb => by
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    have hst := ls_one_code hbound hslice (.jult a b tgt) hpc hg h.1 h.2.1 rfl ⟨okA, okB⟩ rfl
    rw [← getSlotD_eq okA h.2.1, ← getSlotD_eq okB h.2.1] at hst
    refine ⟨⟨if getSlotD s.hi a < getSlotD s.hi b then tgt.toUSize else s.pc + 1, s.hi, s.mem⟩,
      ?_, hst, rfl, h, rfl, fun _ => rfl⟩
    by_cases hlt : getSlotD s.hi a < getSlotD s.hi b; · simp [hlt, UInt32.toNat_toUSize]; omega
    · simp [hlt, ls_pc_add1 hwf hbound hslice hpc hk]
  step_incjlt := @fun _ s i lim tgt h hpc hg hk _ hi hl hne => by
    have okI := slotOk_of_lt h.2.2 hi; have okL := slotOk_of_lt h.2.2 hl
    let vi := getSlotD s.hi i + 1; let hi' := Frame.set s.hi i vi okI h.2.1
    have hsz' : hi'.size = s.hi.size := Frame.set_size ..
    have okL' : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact okL
    refine ⟨⟨if vi < getSlotD s.hi lim then tgt.toUSize else s.pc + 1, hi', s.mem⟩, ?_,
      ls_one_code hbound hslice (.incjlt i lim tgt) hpc hg h.1 h.2.1 rfl ⟨okI, okL⟩ (by
        dsimp only [vmStep0, VM.stepSafeAux]; simp only [(getSlotD_eq okI h.2.1).symm, hi', vi,
          (getSlotD_eq okL' (hsz' ▸ h.2.1)).symm, getSlotD_set_ne okI h.2.1 hne.symm]),
      rfl, ⟨h.1, hsz' ▸ h.2.1, hsz' ▸ h.2.2⟩, hsz', fun _ => getSlotD_set okI h.2.1⟩
    dsimp only [vi]; by_cases hlt : getSlotD s.hi i + 1 < getSlotD s.hi lim
    · simp only [hlt, ↓reduceIte, UInt32.toNat_toUSize]; omega
    · simp only [hlt, ↓reduceIte, ls_pc_add1 hwf hbound hslice hpc hk]
  step_jmp := @fun _ s tgt h hpc hg _ => ⟨⟨tgt.toUSize, s.hi, s.mem⟩,
    (by dsimp only; rw [UInt32.toNat_toUSize]; omega), ls_one_code hbound hslice (.jmp tgt) hpc hg
    h.1 h.2.1 rfl trivial rfl, rfl, h, rfl, fun _ => rfl⟩
private theorem iterAddMulBA_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (j carry : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
      (hfb : bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) (hfo : oPtr.toNat + (j.toNat + n) * 8 ≤
      mem.size), let res := iterAddMulBA isAddMul bPtr oPtr mul n j carry mem hsz hfb hfo
      MachRunMem (fun m a v => ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
        ld8 m a.toUSize hf hz = v) (fun m a v m' => ∃ hz : m.size < USize.size, ∃ hf :
        a.toUSize.toNat + 7 < m.size, m' = st8 m a.toUSize v hf hz) isAddMul bPtr oPtr mul mem n j
        carry res.1 res.2
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, j, carry, mem, hsz, hfb, hfo => by
    have hbFit : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq bPtr j mem.size hsz (by omega)).2]; omega
    have hoFit : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq oPtr j mem.size hsz (by omega)).2]; omega
    have hj1 := u64_add1_toNat hsz (by omega : j.toNat + 1 ≤ mem.size); unfold iterAddMulBA
    let bv := ld8 mem (bPtr + (j <<< 3)).toUSize hbFit hsz
    let st := limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbFit hoFit
    refine ⟨st.1, st.2, ⟨bv, ⟨hsz, hbFit, rfl⟩, ?_⟩, iterAddMulBA_to_machRunMem n (j + 1) st.2 st.1
      (by rw [limbStepBA_size]; exact hsz) (by rw [hj1, limbStepBA_size]; omega)
      (by rw [hj1, limbStepBA_size]; omega)⟩
    cases ha : isAddMul <;> simp only [st, limbStepBA, ha, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨⟨hsz, hoFit, rfl⟩, rfl⟩
    · exact ⟨_, ⟨hsz, hoFit, rfl⟩, ⟨hsz, hoFit, rfl⟩, rfl⟩
private theorem machRunMem_congr {M : Type} {rd8 : M → UInt64 → UInt64 → Prop}
    {wr8 : M → UInt64 → UInt64 → M → Prop} {isAddMul : Bool} {bPtr oPtr mul : UInt64} {m m' : M}
    {n1 n2 : Nat} {j carry c' : UInt64} (hn : n1 = n2)
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n1 j carry m' c') :
    MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n2 j carry m' c' := hn ▸ h
private theorem getSlotD_finishAddMulHi {hi1 : ByteArray} {sCarry sZero u : Slot} {hz : Bool}
    {c : UInt64} {okC : Frame.SlotOk hi1 sCarry} {okZ : Frame.SlotOk hi1 sZero}
    {hsz : hi1.size < USize.size} : getSlotD (finishAddMulHi hi1 sCarry sZero hz c okC okZ hsz) u =
      if hz && (u == sZero) then 0 else if u = sCarry then c else getSlotD hi1 u := by
  unfold finishAddMulHi
  have hsz2 : (Frame.set hi1 sCarry c okC hsz).size < USize.size := (Frame.set_size ..).symm ▸ hsz
  cases hz <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · rw [getSlotD_set okC hsz]
  · rw [getSlotD_set (frameSet_slotOk okZ) hsz2]; by_cases h : u = sZero <;>
      simp [h, getSlotD_set okC hsz]
private theorem u4_q_div {n : Nat} {u4 : Bool} (hpos : 0 < n) (hdvd : u4 = true → n % 4 = 0) :
    n = (n / if u4 then 4 else 1) * (if u4 then 4 else 1) ∧ 0 < n / if u4 then 4 else 1 := by
  have hq : n = (n / if u4 then 4 else 1) * (if u4 then 4 else 1) := by
    by_cases hu : u4 = true; · simp only [hu, ↓reduceIte]; have := hdvd hu; omega
    · simp [Bool.eq_false_iff.mpr hu]
  exact ⟨hq, Nat.pos_of_ne_zero fun h => by rw [hq, h, Nat.zero_mul] at hpos; omega⟩
private theorem slot_agree_of_loop {d : AddMulDesc} {exitLive : Array Bool} {lim carryF : UInt64}
    {getE get0 : Slot → UInt64} (hz : d.hasZeroInit = true → getE d.sZero = 0)
    (hc : getE d.sCarry = carryF) (hi : getE d.sIdx = lim) (hagr : ∀ u, u ≠ d.sCarry →
      exitLive.getD u.toNat false = true → (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx →
      getE u = get0 u) {u : Slot} (hlv : exitLive.getD u.toNat false = true) :
    getE u = if d.hasZeroInit && (u == d.sZero) then 0 else if u = d.sCarry then carryF
      else if u = d.sIdx then lim else get0 u := by
  by_cases husZ : d.hasZeroInit = true ∧ u = d.sZero; · simp [husZ.1, husZ.2, hz husZ.1]
  have hneZ : d.hasZeroInit = true → u ≠ d.sZero := fun h he => husZ ⟨h, he⟩
  rw [show (d.hasZeroInit && (u == d.sZero)) = false from by
    cases hd : d.hasZeroInit <;> simp only [Bool.false_and, Bool.true_and, beq_eq_false_iff_ne]
    exact hneZ hd]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases huC : u = d.sCarry; · simp [huC, hc]
  simp only [huC, ↓reduceIte]
  by_cases huI : u = d.sIdx; · simp [huI, hi]
  simp [huI, hagr u huC hlv hneZ huI]

/-- Soundness of `checkAddMulAt` against stack-free intra-function `LocalSteps` execution of `P`. -/
public theorem checkAddMulAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  unfold checkAddMulAt at hchk; rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk; subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hbound := prog_wf_fn_code_bound hwf hfn; have okIdx := slotOk_of_lt hns hcon.regs.sIdx_lt
  have okLim := slotOk_of_lt hns hcon.regs.sLim_lt; have okB := slotOk_of_lt hns hcon.regs.sB_lt
  have okO := slotOk_of_lt hns hcon.regs.sO_lt; have okMul := slotOk_of_lt hns hcon.regs.sMul_lt
  have okCarry := slotOk_of_lt hns hcon.regs.sCarry_lt
  have okZero := slotOk_of_lt hns hcon.regs.sZero_lt
  unfold execAddMulHi execAddMulHiWithMem at hexec
  simp only [hmem, ↓reduceDIte, slotOkFast_eq_true hhi okIdx, slotOkFast_eq_true hhi okLim,
    slotOkFast_eq_true hhi okB, slotOkFast_eq_true hhi okO, slotOkFast_eq_true hhi okMul,
    slotOkFast_eq_true hhi okCarry, slotOkFast_eq_true hhi okZero] at hexec
  let idx0 := Frame.get hi d.sIdx okIdx hhi; let lim := Frame.get hi d.sLim okLim hhi
  let bPtr := Frame.get hi d.sB okB hhi; let oPtr := Frame.get hi d.sO okO hhi
  let mul := Frame.get hi d.sMul okMul hhi; let carry0 := Frame.get hi d.sCarry okCarry hhi
  by_cases hzeroOk : (d.hasZeroInit || (Frame.get hi d.sZero okZero hhi == 0)) = true
  · simp only [hzeroOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
    split at hexec; rotate_left; cases hexec
    next hbd =>
    have hsp := checkAddMulBoundsU_spec hmem hbd; let hi1 := Frame.set hi d.sIdx lim okIdx hhi
    have hsz1 : hi1.size < USize.size := (Frame.set_size ..).symm ▸ hhi
    have okCarry1 : Frame.SlotOk hi1 d.sCarry := frameSet_slotOk okCarry
    have okZero1 : Frame.SlotOk hi1 d.sZero := frameSet_slotOk okZero
    let nLimbs := (lim - idx0).toUSize.toNat; have hidxLt : idx0.toNat < lim.toNat := hsp.idx_lt
    have hnEq : nLimbs = lim.toNat - idx0.toNat := hsp.cnt_toNat
    have hidxSum : idx0.toNat + nLimbs = lim.toNat := by dsimp only [nLimbs] at *; rw [hnEq]; omega
    have hbAll : bPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := hidxSum ▸ hsp.b_end_le
    have hoAll : oPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := hidxSum ▸ hsp.o_end_le
    rw [core_eq_iterAddMulBA d.isAddMul hi1 d.sCarry d.sZero d.hasZeroInit okCarry1 okZero1 hsz1
      bPtr oPtr idx0 mul carry0 (lim - idx0).toUSize mem hmem hbAll hoAll (USize.toNat.inj
        (hsp.bStart_toNat.trans (ptr_off_eq bPtr idx0 mem.size hmem (by omega)).2.symm))
      (USize.toNat.inj (hsp.oStart_toNat.trans
        (ptr_off_eq oPtr idx0 mem.size hmem (by omega)).2.symm)) hsp.b_fit hsp.o_fit] at hexec
    injection hexec with hpair
    let res := iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll
    have hhi'Eq : hi' = finishAddMulHi hi1 d.sCarry d.sZero d.hasZeroInit res.2 okCarry1 okZero1
        hsz1 := (congrArg Prod.fst hpair).symm
    obtain ⟨hqDiv, hqPos⟩ := u4_q_div (hnEq ▸ Nat.sub_pos_of_lt hidxLt)
      fun hu => hnEq ▸ hsp.u4_dvd hu
    have hzOr : d.hasZeroInit = true ∨ getSlotD hi d.sZero = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hzeroOk
      exact hzeroOk.elim .inl fun hz => .inr (by simp [getSlotD_eq okZero hhi, hz])
    have hlv0 : LoopStateInv (localMach P fn slice hwf hbound hslice) d
        (liveIn.getD d.exitOff #[]) ⟨pc, hi, mem⟩ ⟨pc, hi, mem⟩ idx0 lim bPtr oPtr mul carry0 :=
      ⟨⟨hmem, hhi, hns⟩, hpc, rfl, by simp [localMach, getSlotD_eq okIdx hhi, idx0],
        by simp [localMach, getSlotD_eq okLim hhi, lim], by simp [localMach, getSlotD_eq okB hhi,
        bPtr], by simp [localMach, getSlotD_eq okO hhi, oPtr], by simp [localMach,
        getSlotD_eq okMul hhi, mul], by simp [localMach, getSlotD_eq okCarry hhi, carry0], hzOr,
        fun _ _ _ _ _ => rfl⟩
    obtain ⟨sEnd, hstEnd, hmEnd, _, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
      loop_mach_steps (localMach P fn slice hwf hbound hslice) hcon
        (nLimbs / if d.unroll4 then 4 else 1) hqPos (by
          rw [← hqDiv, hnEq]; exact Nat.add_sub_cancel' (Nat.le_of_lt hidxLt)) lim.toNat_lt hlv0
        (machRunMem_congr hqDiv (@iterAddMulBA_to_machRunMem d.isAddMul bPtr oPtr mul nLimbs idx0
          carry0 mem hmem hbAll hoAll))
    have hfiSz : hi'.size = hi.size := by
      rw [hhi'Eq]; unfold finishAddMulHi; cases d.hasZeroInit <;> simp [hi1, Frame.set_size]
    have hmEq : sEnd.mem = mem' := hmEnd.trans (congrArg Prod.snd hpair)
    refine ⟨sEnd.pc, sEnd.hi, hpcEnd, hmEq ▸ hstEnd, frameLiveAgree_of_eq hcon.exit_live_sz
      (hmtEnd ▸ hns) (hmtEnd ▸ hhi) (hfiSz ▸ hns) (hfiSz ▸ hhi) fun u _ hlv => ?_⟩
    rw [hhi'Eq, getSlotD_finishAddMulHi]; dsimp only [hi1]; rw [getSlotD_set okIdx hhi]
    exact slot_agree_of_loop hzEnd hcarEnd hjEnd hagrEnd hlv
  · simp only [hzeroOk, Bool.not_false, ↓reduceIte] at hexec; cases hexec

/-- Soundness of `checkAddMulAt` lifted to `PackedStepRel` preserving an arbitrary well-formed
`CallBank`. -/
public theorem checkAddMulAt_packedStepRel_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc} {c : BankCfg}
    {hi' mem' : ByteArray} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc) (hmem : c.mem.size < USize.size)
    (hhi : c.hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ c.hi.size)
    (hbank : CallBankOk c.bank) (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc c.hi c.mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
  let ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  ⟨pcEnd, hiEnd, hpcEnd, hls.toPackedStepRel hbank, hagree⟩

/-- Soundness of `checkAddMulAt` lifted to full `VMSafeSteps` preserving arbitrary `stk` and
`retCount`. -/
public theorem checkAddMulAt_vmStepSafe_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
  let ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  ⟨pcEnd, hiEnd, hpcEnd, hls.toVMSafeSteps stk rc, hagree⟩

/-- Reflexive `BEq` soundness for `AddMulDesc`. -/
public theorem addMulDesc_eq_of_beq {a b : AddMulDesc} (h : (a == b) = true) : a = b := by
  cases a; cases b; change (_ && _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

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
    AvmSteps P s s1 := ⟨1, Nat.zero_lt_one, fun r => by rw [Nat.add_comm]; simp [AVM.run, h]⟩
private theorem avmSteps_trans {P : Prog} {s0 s1 s2 : AVM.State}
    (h1 : AvmSteps P s0 s1) (h2 : AvmSteps P s1 s2) : AvmSteps P s0 s2 :=
  ⟨h1.choose + h2.choose, Nat.add_pos_left h1.choose_spec.1 _, fun r => by
    rw [Nat.add_assoc, h1.choose_spec.2, h2.choose_spec.2]⟩
private theorem avm_step1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {s : AVM.State} {k : Nat}
    {d : Slot} {v : UInt64} {ins : Instr} (hc : ∀ k, k < slice.size →
      fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?)
    (hi : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + k)
    (hg : slice[k]? = some ins) (hk : k + 1 < slice.size) (hd : d.toNat < fn.numSlots.toNat)
    (hs : P.code[s.pc]? = some ins →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }) :
    ∃ s', s'.pc = fn.entry.toNat + (k + 1) ∧ AvmSteps P s s' ∧ s'.mem = s.mem ∧ s'.frame.length =
      fn.numSlots.toNat ∧ (s'.stk = s.stk ∧ s'.retCount = s.retCount) ∧
      ∀ u, AVM.frameGet s'.frame u = if u = d then v else AVM.frameGet s.frame u :=
  ⟨_, by rw [hpc, Nat.add_assoc], avmSteps_one (hs (by rw [hpc, (hc k (Nat.lt_of_succ_lt hk)).2,
    hg])), rfl, by simp [frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => frameGet_frameSet hi hd⟩
private theorem avm_step2 {P : Prog} {fn : FnInfo} {slice : Array Instr} {s : AVM.State} {k : Nat}
    {d0 d1 : Slot} {v0 v1 : UInt64} {ins : Instr} (hc : ∀ k, k < slice.size →
      fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?)
    (hi : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + k)
    (hg : slice[k]? = some ins) (hk : k + 1 < slice.size)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (hs : P.code[s.pc]? = some ins → AVM.step P s = .next
      { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1 }) :
    ∃ s', s'.pc = fn.entry.toNat + (k + 1) ∧ AvmSteps P s s' ∧ s'.mem = s.mem ∧ s'.frame.length =
      fn.numSlots.toNat ∧ (s'.stk = s.stk ∧ s'.retCount = s.retCount) ∧
      ∀ u, AVM.frameGet s'.frame u = if u = d1 then v1 else if u = d0 then v0 else
      AVM.frameGet s.frame u :=
  ⟨_, by rw [hpc, Nat.add_assoc], avmSteps_one (hs (by rw [hpc, (hc k (Nat.lt_of_succ_lt hk)).2,
    hg])), rfl, by simp [frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => by
    rw [frameGet_frameSet (by simpa [frameSet_length] using hi) hd1, frameGet_frameSet hi hd0]⟩
private def avmMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (hcode : ∀ k, k < slice.size →
    fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?) :
    AddMulMach P fn slice AVM.State (Mem 64) where
  pc s := s.pc; mem s := s.mem; get s u := AVM.frameGet s.frame u
  inv s := s.frame.length = fn.numSlots.toNat
  metaEq s0 s1 := s1.stk = s0.stk ∧ s1.retCount = s0.retCount
  meta_refl _ := ⟨rfl, rfl⟩; meta_trans h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  Steps := AvmSteps P; steps_trans := avmSteps_trans
  rd8 m a v := AVM.memLoad m 8 false a 0xffffffffffffffff = some v
  wr8 m a v m' := AVM.memStore m 8 a v = some m'
  step_addI := @fun _ _ _ _ _ hi hpc hg hk hd _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_shlI3 := @fun _ _ _ _ hi hpc hg hk hd _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_addM := @fun _ _ _ _ _ hi hpc hg hk hd _ _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_movI0 := @fun _ _ _ hi hpc hg hk hd =>
    avm_step1 hcode hi hpc hg hk hd fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem]
  step_umulw := @fun _ s _ _ a b hi hpc hg hk hd0 hd1 _ _ => avm_step2 hcode hi hpc hg hk hd0
    hd1 fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem, show evalUmulw 64 0xffffffffffffffff
      (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = (AVM.frameGet s.frame a *
        AVM.frameGet s.frame b, mulHi64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) from rfl]
  step_addc := @fun _ _ _ _ _ _ _ hi hpc hg hk hd0 hd1 _ _ _ =>
    avm_step2 hcode hi hpc hg hk hd0 hd1 fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem]
  step_ld8 := @fun _ _ _ _ _ hi hpc hg hk hd _ hrd =>
    avm_step1 hcode hi hpc hg hk hd fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem, hrd]
  step_st8 := @fun k s v a m' hi hpc hg hk _ _ hwr =>
    ⟨{ s with pc := s.pc + 1, mem := m' }, (by rw [hpc, Nat.add_assoc]), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.st8 v a) from by
        rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, hwr]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
  step_jult := @fun k s a b tgt hi hpc hg hk _ _ _ =>
    let npc := if AVM.frameGet s.frame a < AVM.frameGet s.frame b then tgt.toNat else s.pc + 1
    ⟨{ s with pc := npc }, (by dsimp only [npc]; rw [hpc]; split <;> omega), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.jult a b tgt) from by
        rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, npc]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
  step_incjlt := @fun k s i lim tgt hi hpc hg hk _ hI _ hne =>
    let vi := AVM.frameGet s.frame i + 1; let f' := AVM.frameSet s.frame i vi
    let npc := if vi < AVM.frameGet f' lim then tgt.toNat else s.pc + 1
    ⟨{ s with pc := npc, frame := f' },
      (by dsimp only [npc]; rw [hpc, frameGet_set_ne s.frame hne.symm]; split <;> omega),
      avmSteps_one (by
        simp [AVM.step, show P.code[s.pc]? = some (.incjlt i lim tgt) from by
          rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, npc, vi, f']),
      rfl, by simp [f', frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => frameGet_frameSet hi hI⟩
  step_jmp := @fun k s tgt hi hpc hg _ =>
    ⟨{ s with pc := tgt.toNat }, (by dsimp only; omega), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.jmp tgt) from by
        rw [hpc, (hcode k (lt_size_of_getElem?_some hg)).2, hg], AVM.dstep, Instr.sem]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
private theorem loopAddMulMem64_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (m : Mem 64) (j carry : UInt64) (m' : Mem 64) (carry' : UInt64),
      loopAddMulMem64 isAddMul bPtr oPtr mul m n j carry = some (m', carry') →
      MachRunMem (fun m a v => AVM.memLoad m 8 false a 0xffffffffffffffff = some v)
        (fun m a v m' => AVM.memStore m 8 a v = some m') isAddMul bPtr oPtr mul m n j carry m'
        carry'
  | 0, _, _, _, _, _, h => by unfold loopAddMulMem64 at h; cases h; exact ⟨rfl, rfl⟩
  | n + 1, m, j, carry, m', carry', h => by
    unfold loopAddMulMem64 at h; dsimp only at h
    cases hb : AVM.memLoad m 8 false (bPtr + (j <<< 3)) 0xffffffffffffffff with
    | none => simp [hb] at h | some bv =>
    rw [hb] at h; cases ha : isAddMul <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    · cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (mul1Step bv mul carry).1 with
      | none => simp [hs] at h | some m1 =>
      rw [hs] at h; exact ⟨m1, (mul1Step bv mul carry).2, ⟨bv, hb, by simp [hs]⟩,
        loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩
    · cases ho : AVM.memLoad m 8 false (oPtr + (j <<< 3)) 0xffffffffffffffff with
      | none => simp [ho] at h | some ov =>
      rw [ho] at h; dsimp only at h
      cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (addMul1Step bv ov mul carry).1 with
      | none => simp [hs] at h | some m1 =>
      rw [hs] at h; exact ⟨m1, (addMul1Step bv ov mul carry).2, ⟨bv, hb, ⟨ov, ho, by simp [hs]⟩⟩,
        loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩
private theorem frameGet_execAddMul {f : List UInt64} {n : Nat} (hl : f.length = n)
    {sIdx sCarry sZero u : Slot} {lim carry : UInt64} {hz : Bool} (hI : sIdx.toNat < n)
    (hC : sCarry.toNat < n) (hZ : sZero.toNat < n) : AVM.frameGet (if hz then AVM.frameSet
      (AVM.frameSet (AVM.frameSet f sIdx lim) sCarry carry) sZero 0 else AVM.frameSet
      (AVM.frameSet f sIdx lim) sCarry carry) u = if hz && (u == sZero) then 0 else if u = sCarry
      then carry else if u = sIdx then lim else AVM.frameGet f u := by
  have hf1 : (AVM.frameSet f sIdx lim).length = n := by simp [frameSet_length, hl]
  cases hz <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · simp [frameGet_frameSet hf1 hC, frameGet_frameSet hl hI]
  · rw [frameGet_frameSet (by simp [frameSet_length, hl]) hZ]; by_cases h : u = sZero <;>
      simp [h, frameGet_frameSet hf1 hC, frameGet_frameSet hl hI]

/-- Soundness of `checkAddMulAt` against abstract `AVM.run` execution of `P`. -/
public theorem checkAddMulAt_avm_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc} {s sExec : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hlen : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulAVM desc fn.entry.toNat s = some sExec) :
    ∃ k sEnd, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sEnd) ∧
      sEnd.pc = sExec.pc ∧ sEnd.mem = sExec.mem ∧ sEnd.stk = s.stk ∧
      sEnd.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame sEnd.frame := by
  unfold checkAddMulAt at hchk; rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk; subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold execAddMulAVM execAddMulFrame at hexec; dsimp only at hexec
  cases hzeroOk : (d.hasZeroInit || AVM.frameGet s.frame d.sZero == 0); · simp [hzeroOk] at hexec
  cases hidxLt : decide (AVM.frameGet s.frame d.sIdx < AVM.frameGet s.frame d.sLim)
  · simp [hzeroOk, hidxLt] at hexec
  cases hu4 : (d.unroll4 && ((AVM.frameGet s.frame d.sLim - AVM.frameGet s.frame d.sIdx) &&&
      3 != 0)); rotate_left; · simp [hzeroOk, hidxLt, hu4] at hexec
  simp only [hzeroOk, hidxLt, hu4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
  let idx0 := AVM.frameGet s.frame d.sIdx; let lim := AVM.frameGet s.frame d.sLim
  let bPtr := AVM.frameGet s.frame d.sB; let oPtr := AVM.frameGet s.frame d.sO
  let mul := AVM.frameGet s.frame d.sMul; let carry0 := AVM.frameGet s.frame d.sCarry
  have hidxLt' : idx0 < lim := of_decide_eq_true hidxLt
  cases hloop : loopAddMulMem64 d.isAddMul bPtr oPtr mul s.mem (lim - idx0).toNat idx0 carry0 with
  | none => simp [lim, idx0, bPtr, oPtr, mul, carry0, hloop] at hexec | some pM =>
  rcases pM with ⟨m', carryF⟩; dsimp only [lim, idx0, bPtr, oPtr, mul, carry0] at hloop
  rw [hloop] at hexec; dsimp only at hexec; injection hexec with hsEx
  have hcnt := UInt64.toNat_sub_of_le lim idx0 (UInt64.le_of_lt hidxLt')
  obtain ⟨hqDiv, hqPos⟩ := u4_q_div (n := (lim - idx0).toNat) (u4 := d.unroll4)
      (by rw [hcnt]; exact Nat.sub_pos_of_lt hidxLt') fun hu => by
    have h0 := congrArg UInt64.toNat (show ((lim - idx0) &&& 3) = 0 from by
      dsimp only [lim, idx0]; simpa [hu, bne_eq_false_iff_eq] using hu4)
    rw [UInt64.toNat_and] at h0; change (lim - idx0).toNat &&& (2 ^ 2 - 1) = 0 at h0
    rw [Nat.and_two_pow_sub_one_eq_mod] at h0; omega
  have hzOr : d.hasZeroInit = true ∨ AVM.frameGet s.frame d.sZero = 0 := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hzeroOk
  obtain ⟨sEnd, ⟨k, hk, hr⟩, hmEnd, hiEnd, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
    loop_mach_steps (avmMach P fn slice hcode) hcon ((lim - idx0).toNat / if d.unroll4 then 4 else
      1) hqPos (by rw [← hqDiv, hcnt]; exact Nat.add_sub_cancel' (UInt64.le_of_lt hidxLt'))
      lim.toNat_lt ⟨hlen, hpc, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hzOr,
        fun _ _ _ _ _ => rfl⟩ (hqDiv ▸ (@loopAddMulMem64_to_machRunMem d.isAddMul bPtr oPtr mul
          (lim - idx0).toNat s.mem idx0 carry0 m' carryF hloop))
  refine ⟨k, sEnd, hk, hr, hsEx ▸ hpcEnd, hsEx ▸ hmEnd, hmtEnd.1, hmtEnd.2, ?_, hiEnd,
    hcon.exit_live_sz, fun v hv hlv => ?_⟩
  · rw [← hsEx]; cases d.hasZeroInit <;> simp [frameSet_length, hlen]
  · let u : Slot := UInt16.ofNat v
    have huN : u.toNat = v := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hcon.ns_le)
    rw [← huN]; change AVM.frameGet sExec.frame u = AVM.frameGet sEnd.frame u; rw [← hsEx]
    rw [frameGet_execAddMul hlen hcon.regs.sIdx_lt hcon.regs.sCarry_lt hcon.regs.sZero_lt]
    exact (slot_agree_of_loop hzEnd hcarEnd hjEnd hagrEnd (huN ▸ hlv)).symm

end LeanQbe.T.FastInterp
