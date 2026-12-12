/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.AddMulKernel
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Base Algebra, VM Combinators & Loop Contracts for `AddMulKernel`
(`LeanQbe.T.FastInterp.AddMulKernelBaseLemmas`)

Base lemmas and unpacked contracts supporting `LeanQbe.T.FastInterp.AddMulKernelLemmas`:
- Pure arithmetic and carry-splitting algebra (`mul1Step_split`, `addMul1Step_split`,
  `fold1_exact`, `fold2_exact`).
- Concrete VM single-instruction and step combinators (`LocalSt`, `ls_set1`, `ls_set2`).
- Pure spec iteration (`limbStepBA`, `iterAddMulBA`) and `core_eq_iterAddMulBA`.
- Recognizer/validator unpackers and `AddMulContract` (`matchAddMulAt_contract`).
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
public theorem evalAddc64_comm (va vb vc : UInt64) :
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
public theorem mul1Step_split {bv mul carry hv ca : UInt64}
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
public theorem addMul1Step_split {bv ov mul carry hv ca cb : UInt64} (hca : ca.toNat ≤ 1)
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
public theorem fold1_exact {hv ca carry : UInt64} (hca : ca.toNat ≤ 1)
    (hcar : carry.toNat = hv.toNat + ca.toNat) :
    (evalAddc 64 0xffffffffffffffff hv 0 ca).1 = carry := by
  rw [(evalAddc64_nat hv 0 ca hca).1]
  exact u64_add3_eq (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
public theorem fold2_exact {hv ca cb carry : UInt64} (hca : ca.toNat ≤ 1) (hcb : cb.toNat ≤ 1)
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
@[expose] public def vmAddc64 (va vb vc : UInt64) : UInt64 × UInt64 :=
  let cin := (!decide (vc = 0)).toUInt64; let s1 := va + vb; let s2 := s1 + cin
  (s2, (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64)
public theorem vmAddc64_eq_evalAddc (va vb vc : UInt64) :
    vmAddc64 va vb vc = evalAddc 64 0xffffffffffffffff va vb vc := by
  unfold vmAddc64 evalAddc; simp only [beq_self_eq_true, ↓reduceIte]
  rw [show (if (vc != 0) = true then (1 : UInt64) else 0) = (!decide (vc = 0)).toUInt64 from by
    by_cases hv : vc = 0 <;> simp [hv] <;> decide]
  congr 1; by_cases h1 : va + vb < va <;>
    by_cases h2 : va + vb + (!decide (vc = 0)).toUInt64 < va + vb <;> simp [h1, h2] <;> decide
public theorem lt_size_of_getElem?_some {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size := (Array.getElem?_eq_some_iff.mp h).1
public structure LocalSt where
  pc : USize
  hi : ByteArray
  mem : ByteArray
public theorem ls_one_code {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} (ins : Instr) {pc : USize} {hi mem : ByteArray}
    (hpc : pc.toNat = fn.entry.toNat + k) (hk : slice[k]? = some ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hcr : isCallOrRet ins = false) {pc' : USize} {hi' mem' : ByteArray}
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hst : vmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    LocalSteps P pc hi mem pc' hi' mem' := have hp := extractSlice_code_props hb hs
  .one (hpc ▸ (hp k (lt_size_of_getElem?_some hk)).1) hmem hhi (code_at_pc hp hpc hk).2 hcr hins hst
public theorem ls_pc_add1 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
    (hb : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) (hs : slice = extractSlice P.code fn)
    {k : Nat} {pc : USize} (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  have hp := extractSlice_code_props hb hs
  rw [pc_add1_toNat hwf (by have := (hp (k + 1) hk1).1; omega), hpc]; omega
public theorem ls_set1 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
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
public theorem ls_set2 {P : Prog} {fn : FnInfo} {slice : Array Instr} (hwf : Prog.wf P = true)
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
public theorem frameSet2_congr {hi : ByteArray} {d0 d1 : Slot} {v0 v0' v1 v1' : UInt64}
    (hv0 : v0 = v0') (hv1 : v1 = v1') (h0 h0' : Frame.SlotOk hi d0) (hsz0 : hi.size < USize.size)
    {h1 h1' hsz1 hsz1'} : Frame.set (Frame.set hi d0 v0 h0 hsz0) d1 v1 h1 hsz1 =
    Frame.set (Frame.set hi d0 v0' h0' hsz0) d1 v1' h1' hsz1' := by subst hv0 hv1; rfl

/-! ## 3. Pure Spec Iteration (`limbStepBA`, `iterAddMulBA`) & Equivalence with Core -/
@[expose] public def limbStepBA (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) : ByteArray × UInt64 :=
  let bv := ld8 mem (bPtr + (j <<< 3)).toUSize hb hsz; let oOff := (oPtr + (j <<< 3)).toUSize
  let p := if isAddMul then addMul1Step bv (ld8 mem oOff ho hsz) mul carry
    else mul1Step bv mul carry
  (st8 mem oOff p.1 ho hsz, p.2)
private theorem addmul_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (hfit : off.toNat + 7 < mem.size) (hmem : mem.size < USize.size) :
    (st8 mem off v hfit hmem).size = mem.size := ByteArray.size_usetUInt64LE mem off v hfit
public theorem limbStepBA_size (isAddMul : Bool) (bPtr oPtr mul j carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hb : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size)
    (ho : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size) :
    (limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hb ho).1.size = mem.size := by
  simp only [limbStepBA, addmul_st8_size]
public theorem u64_add1_toNat {j : UInt64} {sz : Nat} (hsz : sz < USize.size)
    (hj : j.toNat + 1 ≤ sz) : (j + 1).toNat = j.toNat + 1 := by
  have := USize.size_le; rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]
public theorem ptr_off_eq (ptr j : UInt64) (sz : Nat) (hsz : sz < USize.size)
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
@[expose] public def iterAddMulBA (isAddMul : Bool) (bPtr oPtr mul : UInt64) :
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
public theorem u64_add_ofNat_step (j : UInt64) (a : Nat) :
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
public theorem core_eq_iterAddMulBA (isAddMul : Bool) (hi : ByteArray) (sCarry sZero : Slot)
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
public theorem mulHi64_comm (a b : UInt64) : mulHi64 a b = mulHi64 b a :=
  UInt64.toNat.inj (by rw [mulHi64_toNat, mulHi64_toNat, Nat.mul_comm])
private def ArchSame (a b : AddMulMatchArch) : Prop := a.sIdx = b.sIdx ∧ a.sB = b.sB ∧
  a.sO = b.sO ∧ a.sMul = b.sMul ∧ a.sCarry = b.sCarry ∧ a.sZero = b.sZero ∧
  a.isAddMul = b.isAddMul ∧ a.hasZeroInit = b.hasZeroInit
@[expose] public def ArchEqDesc (a : AddMulMatchArch) (d : AddMulDesc) : Prop := a.sIdx = d.sIdx ∧
  a.sB = d.sB ∧ a.sO = d.sO ∧ a.sMul = d.sMul ∧ a.sCarry = d.sCarry ∧ a.sZero = d.sZero ∧
  a.isAddMul = d.isAddMul ∧ a.hasZeroInit = d.hasZeroInit
@[expose] public def carryList (isAddMul : Bool) (l : AddMulLimbLay) : List Slot :=
  if isAddMul then [l.hi, l.cA, l.cB] else [l.hi, l.cA]
@[expose] public def ArchTailEq (a : AddMulMatchArch) (isAddMul : Bool)
    (l : AddMulLimbLay) : Prop :=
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
private theorem opt_or_eq {α : Type} {x y : Option α} {r : α}
    (h : x.or y = some r) : x = some r ∨ (x = none ∧ y = some r) := by
  cases x with | some _ => exact .inl h | none => exact .inr ⟨rfl, h⟩
private theorem elim_some_true {α : Type} {x : Option α} {f : α → Bool}
    (h : x.elim false f = true) : ∃ a, x = some a ∧ f a = true := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩
private theorem bool_ite_neg_eq {c k : Bool}
    (h : (if c then false else k) = true) : c = false ∧ k = true := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem opt_elim_eq {α β : Type} {o : Option α} {f : α → β} {d : β}
    (h : ∀ a, o = some a → d = f a) : o.elim d f = d := by
  cases o with | none => rfl | some a => exact (h a rfl).symm
private def AddMulInstrView.Matches (ins : Instr) (v : AddMulInstrView) : Prop :=
  v.casesOn (motive := fun _ => Prop)
    (fun d a b => ins = .addM d a b 0xffffffffffffffff)
    (fun d0 d1 a b c => ins = .addc d0 d1 a b c 64 0xffffffffffffffff)
    (fun d a => ins = .shlI d a 3 0xffffffffffffffff)
    (fun d a imm => ins = .addI d a imm 0xffffffffffffffff)
    (fun d => ins = .movI d 0) (fun d a => ins = .ld8 d a 0xffffffffffffffff)
    (fun v a => ins = .st8 v a) (fun d0 d1 a b => ins = .umulw d0 d1 a b 64 0xffffffffffffffff)
    (fun i lim tgt => ins = .incjlt i lim tgt) (fun a b tgt => ins = .jult a b tgt)
    (fun tgt => ins = .jmp tgt) True
private theorem toAddMulInstrView_sound (ins : Instr) :
    AddMulInstrView.Matches ins (toAddMulInstrView ins) := by
  cases ins <;> dsimp only [toAddMulInstrView, AddMulInstrView.Matches]
  all_goals first
    | rfl | exact trivial
    | (split <;> dsimp only [AddMulInstrView.Matches] <;> simp_all [Bool.and_eq_true, beq_iff_eq])
private theorem viewAt_elim {slice : Array Instr} {off : Nat} {α : Type}
    {f : AddMulInstrView → Option α} {x : α} (ho : f .other = none)
    (h : f (viewAt slice off) = some x) :
    ∃ ins v, slice[off]? = some ins ∧ f v = some x ∧ AddMulInstrView.Matches ins v := by
  unfold viewAt at h; cases hg : slice[off]? with
  | none => rw [hg] at h; dsimp only at h; rw [ho] at h; cases h
  | some ins => exact ⟨ins, _, rfl, by rw [hg] at h; exact h, toAddMulInstrView_sound ins⟩
private theorem view_addM {ins : Instr} {d a b : Slot}
    (h : (toAddMulInstrView ins).addM? = some (d, a, b)) :
    ins = .addM d a b 0xffffffffffffffff := by
  have hs := toAddMulInstrView_sound ins
  cases hv : toAddMulInstrView ins <;> rw [hv] at h hs <;> cases h; exact hs
private theorem view_addc {ins : Instr} {d0 d1 a b c : Slot}
    (h : (toAddMulInstrView ins).addc? = some (d0, d1, a, b, c)) :
    ins = .addc d0 d1 a b c 64 0xffffffffffffffff := by
  have hs := toAddMulInstrView_sound ins
  cases hv : toAddMulInstrView ins <;> rw [hv] at h hs <;> cases h; exact hs
private theorem viewAt_addc {slice : Array Instr} {off : Nat} {d0 d1 a b c : Slot}
    (h : (viewAt slice off).addc? = some (d0, d1, a, b, c)) :
    slice[off]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_shlI {slice : Array Instr} {off : Nat} {d a : Slot}
    (h : (viewAt slice off).shlI? = some (d, a)) :
    slice[off]? = some (.shlI d a 3 0xffffffffffffffff) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_addI {slice : Array Instr} {off : Nat} {d a : Slot} {imm : UInt64}
    (h : (viewAt slice off).addI? = some (d, a, imm)) :
    slice[off]? = some (.addI d a imm 0xffffffffffffffff) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_movI0 {slice : Array Instr} {off : Nat} {d : Slot}
    (h : (viewAt slice off).movI0? = some d) : slice[off]? = some (.movI d 0) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_ld8 {slice : Array Instr} {off : Nat} {d a : Slot}
    (h : (viewAt slice off).ld8? = some (d, a)) :
    slice[off]? = some (.ld8 d a 0xffffffffffffffff) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_st8 {slice : Array Instr} {off : Nat} {v a : Slot}
    (h : (viewAt slice off).st8? = some (v, a)) : slice[off]? = some (.st8 v a) := by
  obtain ⟨_, vw, hg, hv, hs⟩ := viewAt_elim rfl h
  cases vw <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_umulw {slice : Array Instr} {off : Nat} {d0 d1 a b : Slot}
    (h : (viewAt slice off).umulw? = some (d0, d1, a, b)) :
    slice[off]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_incjlt {slice : Array Instr} {off : Nat} {i lim : Slot} {tgt : UInt32}
    (h : (viewAt slice off).incjlt? = some (i, lim, tgt)) :
    slice[off]? = some (.incjlt i lim tgt) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_jult {slice : Array Instr} {off : Nat} {a b : Slot} {tgt : UInt32}
    (h : (viewAt slice off).jult? = some (a, b, tgt)) :
    slice[off]? = some (.jult a b tgt) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem viewAt_jmp {slice : Array Instr} {off : Nat} {tgt : UInt32}
    (h : (viewAt slice off).jmp? = some tgt) : slice[off]? = some (.jmp tgt) := by
  obtain ⟨_, v, hg, hv, hs⟩ := viewAt_elim rfl h; cases v <;> cases hv; exact hg ▸ congrArg some hs
private theorem matchAddM2?_spec {ins : Instr} {base exp dst : Slot} {comm : Bool}
    (hm : matchAddM2? ins base exp = some (dst, comm)) : ins = .addM dst
      (if comm then exp else base) (if comm then base else exp) 0xffffffffffffffff := by
  unfold matchAddM2? at hm; obtain ⟨⟨_, a, b⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
  rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
    obtain ⟨rfl, rfl⟩ := hp; rw [view_addM hv, h.1, h.2]; rfl)
private theorem matchAddc2?_spec {ins : Instr} {x0 y0 c0 d0 d1 : Slot} {comm : Bool}
    (hm : matchAddc2? ins x0 y0 c0 = some (d0, d1, comm)) : ins = .addc d0 d1
      (if comm then y0 else x0) (if comm then x0 else y0) c0 64 0xffffffffffffffff := by
  unfold matchAddc2? at hm; obtain ⟨⟨_, _, a, b, c⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨hceq, hm⟩ := km_ite_none hm
  rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    rw [view_addc hv, h.1, h.2, (by simpa using hceq : c = c0)]; rfl)
private theorem matchAddcFromOpt?_spec {slice : Array Instr} {off : Nat} {sZero : Slot}
    {cinW? : Option Slot} {lo cInBit loA cA sCarryOrHi : Slot} {comm : Bool}
    (hm : matchAddcFromOpt? slice off sZero cinW? lo cInBit = some (loA, cA, sCarryOrHi, comm)) :
    (∀ w, cinW? = some w → sCarryOrHi = w) ∧ slice[off]? = some (.addc loA cA
      (if comm then sCarryOrHi else lo) (if comm then lo else sCarryOrHi)
      (if cinW?.isSome then cInBit else sZero) 64 0xffffffffffffffff) := by
  unfold matchAddcFromOpt? at hm; obtain ⟨⟨_, _, a, b, c⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
  have hs := viewAt_addc hv; cases hcw : cinW? <;> rw [hcw] at hm <;> dsimp only at hm
  · obtain ⟨hcz, hm⟩ := km_ite_none hm; have hceq : c = sZero := by simpa using hcz
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ hh => by cases hh), by rw [hs, h.1, hceq]; rfl⟩)
  · obtain ⟨hcb, hm⟩ := km_ite_none hm; have hceq : c = cInBit := by simpa using hcb
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ hh => Option.some.inj hh), by rw [hs, h.1, h.2, hceq]; rfl⟩)
public structure LimbCodeSpec (slice : Array Instr) (sIdx sB sO sMul sZero sCarry : Slot)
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
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4; let cinW := cinW?.getD sCarry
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
public theorem LimbCodeSpec.off_lt {slice : Array Instr} {sIdx sB sO sMul sZero sCarry : Slot}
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
    simp only [hm0, ↓reduceIte] at hm ⊢
    obtain ⟨⟨x, sIdx'⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm); exact ⟨rfl, hnone, x, viewAt_shlI hv⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    obtain ⟨a, haEq, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨⟨j', sI', imm⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨hc, hp⟩ := ite_some_eq hm
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hc hp
    exact ⟨hp.2.symm, a, haEq, hp.1 ▸ hc.1 ▸ hc.2 ▸ viewAt_addI hv⟩
private theorem matchAddMOpt?_spec {ins : Instr} {tmpIdx dst src : Slot}
    {arch? : Option AddMulMatchArch} {getSlot : AddMulMatchArch → Slot} {comm : Bool}
    (hm : matchAddMOpt? ins tmpIdx arch? getSlot = some (dst, src, comm)) :
    (∀ a, arch? = some a → src = getSlot a) ∧ ins = .addM dst
      (if comm then tmpIdx else src) (if comm then src else tmpIdx) 0xffffffffffffffff := by
  unfold matchAddMOpt? at hm; cases harch : arch? with
  | none =>
    rw [harch] at hm; dsimp only at hm; obtain ⟨⟨_, a, b⟩, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
    rcases ite2_some_eq hm with ⟨h, hp⟩ | ⟨h, hp⟩ <;> (
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ hh => by cases hh), by rw [view_addM hv, h.1]; rfl⟩)
  | some a =>
    rw [harch] at hm; dsimp only at hm
    obtain ⟨⟨_, comm'⟩, hm2, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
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
    rw [haNone] at hm; simp only [hm0, ↓reduceIte] at hm
    cases hv4 : (viewAt slice (off0 + 4)).movI0? with
    | none =>
      rw [hv4] at hm
      obtain ⟨⟨_, _, _, _, c⟩, hv1, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨_, hp⟩ := ite_some_eq hm
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨rfl, (fun h => by cases h), fun h => absurd hmEq h, fun _ h => by cases haNone ▸ h⟩
    | some sZ =>
      rw [hv4] at hm
      obtain ⟨⟨_, _, _, _, c⟩, hv1, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨hc, hp⟩ := ite_some_eq hm
      simp only [Option.elim_some, Option.all_some, beq_iff_eq] at hc
      simp only [Option.elim_some, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, fun _ => ⟨hmEq, hc ▸ viewAt_movI0 hv4⟩, fun h => absurd hmEq h,
        fun _ h => by cases haNone ▸ h⟩
  · obtain ⟨a, haEq⟩ : ∃ a, arch? = some a := by
      cases hc : arch? <;> simp [hc, hm0] at hmZero ⊢
    rw [haEq] at hm; simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    exact ⟨rfl, (fun h => by cases h), fun _ => rfl,
      fun _ h => Option.some.inj (haEq.symm.trans h) ▸ rfl⟩
private structure LimbOStoreSpec (slice : Array Instr) (off1 m : Nat) (jSlot tmpIdx bAddr bVal lo hi
    loA cA sB sMul sZero sCarryOrHi : Slot) (addBComm mulComm addcAComm zInitHere : Bool)
    (arch? : Option AddMulMatchArch) (lay : AddMulLimbLay) (nextOff : Nat)
    (archOut : AddMulMatchArch) : Prop where
  lay_eq : lay =
    { m, jSlot, tmpIdx, bAddr, bVal, lo, hi, loA, cA, dstAddr := lay.dstAddr,
      ov := lay.ov, sum := lay.sum, cB := lay.cB, addBComm, mulComm, addcAComm,
      addOComm := lay.addOComm, addcBComm := lay.addcBComm, zeroInitHere := zInitHere }
  arch_eq : archOut =
    { sIdx := arch?.elim jSlot (·.sIdx), sB := arch?.elim sB (·.sB), sO := archOut.sO,
      sMul := arch?.elim sMul (·.sMul), sZero := arch?.elim sZero (·.sZero),
      isAddMul := archOut.isAddMul, hasZeroInit := arch?.elim zInitHere (·.hasZeroInit),
      sCarry := arch?.elim sCarryOrHi (·.sCarry), hiPrev := hi, cAPrev := cA,
      cBPrev := archOut.cBPrev }
  addAll : arch?.all (fun a => a.isAddMul == archOut.isAddMul) = true
  oAll : arch?.all (fun a => a.sO == archOut.sO) = true
  addO_eq : slice[off1 + 1]? = some (.addM lay.dstAddr (if lay.addOComm then tmpIdx else
    archOut.sO) (if lay.addOComm then archOut.sO else tmpIdx) 0xffffffffffffffff)
  store_eq : if !archOut.isAddMul then slice[off1 + 2]? = some (.st8 loA lay.dstAddr) ∧
      nextOff = off1 + 3 ∧ lay.cB = cA ∧ archOut.cBPrev = cA
    else let cinB := arch?.elim sZero (·.cBPrev); slice[off1 + 2]? = some (.ld8 lay.ov
      lay.dstAddr 0xffffffffffffffff) ∧ slice[off1 + 3]? = some (.addc lay.sum lay.cB (if
      lay.addcBComm then loA else lay.ov) (if lay.addcBComm then lay.ov else loA) cinB 64
      0xffffffffffffffff) ∧ slice[off1 + 4]? = some (.st8 lay.sum lay.dstAddr) ∧
      nextOff = off1 + 5 ∧ archOut.cBPrev = lay.cB
  end_le : nextOff ≤ slice.size
private theorem matchLimbOAndStore?_spec {slice : Array Instr} {off1 m : Nat}
    {jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi : Slot}
    {addBComm mulComm addcAComm zInitHere : Bool} {arch? : Option AddMulMatchArch}
    {lay : AddMulLimbLay} {nextOff : Nat} {archOut : AddMulMatchArch} (hm : matchLimbOAndStore?
      slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi addBComm mulComm
      addcAComm zInitHere arch? = some (lay, nextOff, archOut)) :
    LimbOStoreSpec slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi
      addBComm mulComm addcAComm zInitHere arch? lay nextOff archOut := by
  unfold matchLimbOAndStore? at hm
  obtain ⟨⟨dstAddr, sO, addOComm⟩, hmo, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨insO, h1, ho⟩ := Option.bind_eq_some_iff.mp hmo
  obtain ⟨hsOEq, hinsOEq⟩ := matchAddMOpt?_spec ho
  rcases opt_or_eq hm with hmSt | ⟨_, hmLd⟩
  · obtain ⟨⟨sum', dstAddr'⟩, hv2s, hmSt⟩ := Option.bind_eq_some_iff.mp hmSt
    obtain ⟨hcond, hp⟩ := ite_some_eq hmSt
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hcond hp
    have hs2 := hcond.2 ▸ hcond.1.2 ▸ viewAt_st8 hv2s
    cases ha : arch? with
    | none =>
      rw [ha] at hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, rfl, rfl, rfl, h1 ▸ congrArg some hinsOEq, ⟨hs2, rfl, rfl, rfl⟩,
        lt_size_of_getElem?_some hs2⟩
    | some a =>
      rw [ha] at hcond hsOEq hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      have haddFa : a.isAddMul = false := by simpa using hcond.1.1
      exact ⟨rfl, rfl, by simp only [Option.all_some, haddFa, beq_self_eq_true],
        by simp only [Option.all_some, beq_self_eq_true], hsOEq _ rfl ▸ h1 ▸ congrArg some hinsOEq,
        by rw [haddFa]; dsimp only; exact ⟨hs2, rfl, rfl, rfl⟩, lt_size_of_getElem?_some hs2⟩
  · obtain ⟨⟨ov, dstAddr'⟩, hv2l, hmLd⟩ := Option.bind_eq_some_iff.mp hmLd
    obtain ⟨hcond, hmLd⟩ := km_ite_none hmLd
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hcond
    have hs2 := hcond.2 ▸ viewAt_ld8 hv2l
    obtain ⟨insAddcB, h3, hmLd⟩ := Option.bind_eq_some_iff.mp hmLd
    obtain ⟨⟨sum', dstAddr''⟩, hv4s, hmLd⟩ := Option.bind_eq_some_iff.mp hmLd
    obtain ⟨⟨sum, cB, addcBComm⟩, hc2, hmLd⟩ := Option.bind_eq_some_iff.mp hmLd
    obtain ⟨heq2, hp⟩ := ite_some_eq hmLd
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at heq2 hp
    have hs4 := heq2.1 ▸ heq2.2 ▸ viewAt_st8 hv4s
    cases ha : arch? with
    | none =>
      rw [ha] at hc2 hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, rfl, rfl, rfl, h1 ▸ congrArg some hinsOEq,
        ⟨hs2, h3 ▸ congrArg some (matchAddc2?_spec hc2), hs4, rfl, rfl⟩,
        lt_size_of_getElem?_some hs4⟩
    | some a =>
      rw [ha] at hcond hsOEq hc2 hp; obtain ⟨rfl, rfl, rfl⟩ := hp
      have haddTa : a.isAddMul = true := by simpa using hcond.1
      exact ⟨rfl, rfl, by simp only [Option.all_some, haddTa, beq_self_eq_true],
        by simp only [Option.all_some, beq_self_eq_true], hsOEq _ rfl ▸ h1 ▸ congrArg some hinsOEq,
        by rw [haddTa]; dsimp only; exact ⟨hs2, h3 ▸ congrArg some (matchAddc2?_spec hc2),
          hs4, rfl, rfl⟩, lt_size_of_getElem?_some hs4⟩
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
  obtain ⟨⟨jSlot, off0⟩, hhdr, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨tmpIdx, jSlot'⟩, hv0, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨hjNe, hm⟩ := km_ite_none hm
  obtain ⟨insAddB, h1, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨bAddr, sB, addBComm⟩, hbm, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨bVal, bAddr'⟩, hv2, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨hbNe, hm⟩ := km_ite_none hm
  obtain ⟨⟨lo, hi, mx, my⟩, hv3, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨sMul, mulComm⟩, hmm, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨zInitHere, off1, sZero⟩, hzm, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨⟨loA, cA, sCarryOrHi, addcAComm⟩, ham, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨hoff0Eq, hhdrProp⟩ := matchLimbHdr?_spec hmZero hhdr
  have hS := (by simpa [bne_iff_ne] using hjNe : jSlot' = jSlot) ▸ viewAt_shlI hv0
  obtain ⟨hsBEq, hinsBEq⟩ := matchAddMOpt?_spec hbm
  have hL := (by simpa [bne_iff_ne] using hbNe : bAddr' = bAddr) ▸ viewAt_ld8 hv2
  have hU := viewAt_umulw hv3; obtain ⟨hsMulEq, hmx, hmy⟩ := matchMulOp?_spec hmm
  obtain ⟨hoff1Eq, hzT, hmNz, hsZeroEq⟩ := matchZAndSZero?_spec hmZero hzm
  obtain ⟨hcinWEq, haddcEq⟩ := matchAddcFromOpt?_spec ham
  rcases matchLimbOAndStore?_spec hm with ⟨hlEq, haEq, haA, haO, haddO, hst, heLe⟩
  have hsZOut : archOut.sZero = sZero := (congrArg (·.sZero) haEq).trans (opt_elim_eq hsZeroEq)
  have hsBOut : archOut.sB = sB := (congrArg (·.sB) haEq).trans (opt_elim_eq hsBEq)
  have hsMulOut : archOut.sMul = sMul := (congrArg (·.sMul) haEq).trans (opt_elim_eq hsMulEq)
  refine ⟨by rw [hlEq], fun a ha => ?_, fun hm0 => ?_, fun hmNe => by rw [hlEq]; exact hmNz hmNe,
    ⟨by rw [haEq, hlEq], by rw [haEq, hlEq], ?_⟩, ?_⟩
  · rw [ha] at haA haO; simp only [Option.all_some, beq_iff_eq] at haA haO
    exact ⟨by rw [haEq, ha]; rfl, by rw [haEq, ha]; rfl, haO, by rw [haEq, ha]; rfl,
      by rw [haEq, ha]; rfl, by rw [haEq, ha]; rfl, haA, by rw [haEq, ha]; rfl⟩
  · have haN : arch? = none := by cases h : arch? <;> simp [h, hm0] at hmZero ⊢
    rw [haEq, hlEq, haN]; rfl
  · cases hadd : archOut.isAddMul <;> simp only [hadd, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hst ⊢
    · exact hst.2.2.2.trans (by rw [hlEq])
    · exact hst.2.2.2.2
  · refine
      { m_hdr := ?_, shl_eq := ?_, addB_eq := ?_, ldB_eq := ?_, umul_eq := ?_, zero_eq := ?_,
        addcA_eq := ?_, addO_eq := ?_, store_eq := ?_, end_le := heLe }
    · dsimp only; rw [hlEq, haEq]; dsimp only; cases hm0 : (m == 0)
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hhdrProp ⊢
        obtain ⟨a, haEq', hs0⟩ := hhdrProp; rw [haEq']; exact ⟨hs0, trivial⟩
      · simp only [hm0, ↓reduceIte] at hhdrProp ⊢; rw [hhdrProp.1]; rfl
    · rw [hlEq]; dsimp only; rw [← hoff0Eq, hS]
    · rw [hlEq]; dsimp only; rw [← hoff0Eq, hsBOut, h1, hinsBEq]
    · rw [hlEq]; dsimp only; rw [← hoff0Eq, hL]
    · rw [hlEq]; dsimp only; rw [← hoff0Eq, hsMulOut, hmx, hmy, hU]
    · rw [hlEq]; dsimp only; rw [← hoff0Eq]; by_cases hzh : zInitHere = true
      · simp only [hzh, ↓reduceIte]; exact ⟨(hzT hzh).1, hsZOut.symm ▸ (hzT hzh).2⟩
      · simp only [hzh, Bool.false_eq_true, ↓reduceIte]
    · have hcinZ : (if (arch?.map (·.hiPrev)).isSome = true then arch?.elim sZero (·.cAPrev)
          else archOut.sZero) = arch?.elim archOut.sZero (·.cAPrev) := by cases arch? <;> rfl
      have heqC : (arch?.map (·.hiPrev)).getD archOut.sCarry = sCarryOrHi := by
        cases ha : arch?; rw [haEq, ha]; rfl; exact (hcinWEq _ (by simp [ha])).symm
      dsimp only; rw [hlEq]; dsimp only; rw [← hoff0Eq, ← hoff1Eq, heqC, ← hcinZ]
      simpa [hsZOut] using haddcEq
    · dsimp only; rw [hlEq]; dsimp only; rw [← hoff0Eq, ← hoff1Eq]; exact haddO
    · dsimp only; rw [hlEq]; dsimp only; rw [← hoff0Eq, ← hoff1Eq]
      cases hadd : archOut.isAddMul <;> simp only [hadd, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hst ⊢
      · exact ⟨hst.1, hst.2.1, hst.2.2.1⟩
      · rw [show Option.elim arch? archOut.sZero (·.cBPrev) =
          arch?.elim sZero (·.cBPrev) from by cases arch? <;> simp [hsZOut]]
        exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩
public theorem LimbCodeSpec.nextOff_eq {slice : Array Instr}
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
public structure FoldLatchSpec (fnEntry : Nat) (slice : Array Instr) (hdr foldOff : Nat)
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
    (ht : ((matchAddc2? insF1 hiPrev sZero cFirst).bind fun (tFold, deadC1, comm1) =>
        (matchAddc2? insF2 tFold sZero cSecond).bind fun (sC, deadC2, comm2) =>
        if sC == sCarry then some (tFold, deadC1, deadC2, inSwap, comm1, comm2, foldOff + 2)
        else none) = some (tFold, deadC1, deadC2, outSwap, comm1, comm2, latchOff)) :
    outSwap = inSwap ∧ latchOff = foldOff + 2 ∧ foldOff + 2 ≤ slice.size ∧
    slice[foldOff]? = some (.addc tFold deadC1 (if comm1 then sZero else hiPrev)
      (if comm1 then hiPrev else sZero) cFirst 64 0xffffffffffffffff) ∧
    slice[foldOff + 1]? = some (.addc sCarry deadC2 (if comm2 then sZero else tFold)
      (if comm2 then tFold else sZero) cSecond 64 0xffffffffffffffff) := by
  obtain ⟨⟨tF, d1, cm1⟩, hm1, ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨⟨sC, d2, cm2⟩, hm2, ht⟩ := Option.bind_eq_some_iff.mp ht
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
  unfold matchFoldAndLatch? at hm
  obtain ⟨⟨tFold', deadC1', deadC2', fSwap, f1C, f2C, latchOff⟩, hfold,
    hm⟩ := Option.bind_eq_some_iff.mp hm
  have ⟨hlatchOff, hfoldProp⟩ : latchOff = (if !arch.isAddMul then foldOff + 1 else foldOff + 2) ∧
      (if !arch.isAddMul then foldOff + 1 ≤ slice.size ∧ slice[foldOff]? = some (.addc arch.sCarry
          deadC1' (if f1C then arch.sZero else arch.hiPrev)
          (if f1C then arch.hiPrev else arch.sZero) arch.cAPrev 64 0xffffffffffffffff)
       else let c1 := if fSwap then arch.cBPrev else arch.cAPrev
          let c2 := if fSwap then arch.cAPrev else arch.cBPrev
          foldOff + 2 ≤ slice.size ∧ slice[foldOff]? = some (.addc tFold' deadC1'
            (if f1C then arch.sZero else arch.hiPrev) (if f1C then arch.hiPrev else arch.sZero) c1
            64 0xffffffffffffffff) ∧ slice[foldOff + 1]? = some (.addc arch.sCarry deadC2'
            (if f2C then arch.sZero else tFold') (if f2C then tFold' else arch.sZero) c2 64
            0xffffffffffffffff)) := by
    dsimp only at hfold; by_cases ha : arch.isAddMul = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
      obtain ⟨insF1, hf1, hfold⟩ := Option.bind_eq_some_iff.mp hfold
      obtain ⟨insF2, hf2, hfold⟩ := Option.bind_eq_some_iff.mp hfold
      rcases opt_or_eq hfold with h1 | ⟨_, h2⟩
      · obtain ⟨hsw, hl, hsz, ha1, ha2⟩ := tryOrder_spec (inSwap := false) hf1 hf2 h1
        subst hsw; exact ⟨hl, hsz, ha1, ha2⟩
      · obtain ⟨hsw, hl, hsz, ha1, ha2⟩ := tryOrder_spec (inSwap := true) hf1 hf2 h2
        subst hsw; exact ⟨hl, hsz, ha1, ha2⟩
    · simp only [Bool.eq_false_iff.mpr ha, Bool.not_false, ↓reduceIte] at hfold ⊢
      obtain ⟨insF1, hf1, hfold⟩ := Option.bind_eq_some_iff.mp hfold
      obtain ⟨⟨sC, d1, cm1⟩, hm1, hfold⟩ := Option.bind_eq_some_iff.mp hfold
      obtain ⟨hsc, hp⟩ := ite_some_eq hfold; simp only [beq_iff_eq, Prod.mk.injEq] at hsc hp
      obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl⟩ := hp
      exact ⟨rfl, lt_size_of_getElem?_some hf1, by rw [hf1, matchAddc2?_spec hm1, hsc]⟩
  obtain ⟨⟨sLim', bodyLen'⟩, hlatch, hm⟩ := Option.bind_eq_some_iff.mp hm
  have hlatchProp : if !unroll4 then latchOff + 1 ≤ slice.size ∧ bodyLen' = latchOff + 1 - hdr ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff]? = some (.incjlt arch.sIdx sLim' backPc)
      else latchOff + 2 ≤ slice.size ∧ bodyLen' = latchOff + 2 - hdr ∧
        slice[latchOff]? = some (.addI arch.sIdx arch.sIdx 4 0xffffffffffffffff) ∧
        ∃ backPc : UInt32, fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = hdr ∧
          slice[latchOff + 1]? = some (.jult arch.sIdx sLim' backPc) := by
    by_cases hu : unroll4 = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlatch ⊢
      obtain ⟨⟨sI0, sI1, imm⟩, hv0, hlatch⟩ := Option.bind_eq_some_iff.mp hlatch
      obtain ⟨himm, hlatch⟩ := km_ite_none hlatch; have himm4 : imm = 4 := by simpa using himm
      obtain ⟨⟨sI2, sLim'', backPc⟩, hv1, hlatch⟩ := Option.bind_eq_some_iff.mp hlatch
      have hs0 := viewAt_addI hv0; have hs1 := viewAt_jult hv1
      obtain ⟨hcond, hp⟩ := ite_some_eq hlatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq] at hcond hp
      obtain ⟨rfl, rfl⟩ := hp; rcases hcond with ⟨⟨⟨⟨h0, h1⟩, h2⟩, hle⟩, hbk⟩
      exact ⟨lt_size_of_getElem?_some hs1, rfl, by rw [h0, h1, himm4] at hs0; exact hs0,
        backPc, hle, hbk, by rw [h2] at hs1; exact hs1⟩
    · have huf : unroll4 = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.not_false, ↓reduceIte] at hlatch ⊢
      obtain ⟨⟨sI, sLim'', backPc⟩, hv0, hlatch⟩ := Option.bind_eq_some_iff.mp hlatch
      have hs0 := viewAt_incjlt hv0; obtain ⟨hcond, hp⟩ := ite_some_eq hlatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq] at hcond hp
      obtain ⟨rfl, rfl⟩ := hp; rcases hcond with ⟨⟨h0, hle⟩, hbk⟩
      exact ⟨lt_size_of_getElem?_some hs0, rfl, backPc, hle, hbk, by rw [h0] at hs0; exact hs0⟩
  dsimp only at hm; obtain ⟨hafter, hm⟩ := km_prop_ite hm
  rcases opt_or_eq hm with hjmp | ⟨_, hfn⟩
  · obtain ⟨exitPc, hvA, hjmp⟩ := Option.bind_eq_some_iff.mp hjmp
    obtain ⟨hc, hp⟩ := ite_some_eq hjmp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hc hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hex, rfl⟩ := hp
    refine ⟨hfoldProp, hlatchOff ▸ hlatchProp, by
      simp only [↓reduceIte]; exact ⟨hafter, exitPc, hc.1, hex, hex ▸ hc.2, viewAt_jmp hvA⟩⟩
  · obtain ⟨hlt, hp⟩ := ite_some_eq hfn; simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hex, rfl⟩ := hp
    refine ⟨hfoldProp, hlatchOff ▸ hlatchProp, by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hafter, hlt, hex.symm⟩⟩
public structure LimbValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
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
@[expose] public def slotNotInv (d : AddMulDesc) (s : Slot) : Prop :=
  s ≠ d.sIdx ∧ s ≠ d.sLim ∧ s ≠ d.sB ∧ s ≠ d.sO ∧ s ≠ d.sMul ∧ s ≠ d.sZero
private theorem slotNotInv_of_not_mem {d : AddMulDesc} {s : Slot}
    (h : s ∉ [d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero]) : slotNotInv d s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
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
  refine ⟨⟨fun s hs =>
      have hi := slotNotInv_of_not_mem (hInv s hs)
      ⟨hBnd s hs, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2, hEx s hs⟩,
    fun hm => hJok.resolve_left hm, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩,
    fun hz => (h11.resolve_left (by simp [hz])).elim fun ⟨⟨a, b⟩, c⟩ e => ⟨a, b, c, e⟩,
    ⟨h12, h13, h14, h15, h16, fun had hm => by
      simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
        List.mem_singleton] at h17 h18; exact ⟨h17, h18⟩⟩, ⟨h19, h20, h21, fun had hm => by
      simp only [had, hm, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
        List.mem_singleton] at h22; exact h22⟩, fun had => ?_⟩, rfl⟩
  rcases hAm with hf | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩
  · rw [had] at hf; cases hf
  · exact ⟨a1, a2, a3, a4, fun hm => by simpa [had, hm] using a5, a6, a7, a8, a9, a10, a11, a12⟩
@[expose] public def FoldValid (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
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
      bne_iff_ne, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hv ⊢
  · rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩, f11⟩, f12⟩, f13⟩
    exact ⟨f1, f2, f3, f4, f5, f6, slotNotInv_of_not_mem f7, slotNotInv_of_not_mem f8, f9,
      slotNotInv_of_not_mem f10, f11, f12, f13⟩
  · exact ⟨hv.1.1.1, hv.1.1.2, slotNotInv_of_not_mem hv.1.2, hv.2⟩
public structure DescRegsOk (ns : Nat) (d : AddMulDesc) : Prop where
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
  unfold validateAddMul at hv; dsimp only at hv
  obtain ⟨harchLive, hv⟩ := bool_ite_neg_eq hv
  simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not] at harchLive
  rcases harchLive with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, hz⟩, hcar0⟩, ⟨⟨hl1, hl2⟩, hl3⟩⟩
  have hregs : DescRegsOk ns d := ⟨h1, h2, h3, h4, h5, h6, h7, ⟨h8, h9, h10, h11, h12, h13⟩,
    fun hzt => by
      simp only [hzt, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hz
      exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩,
    slotNotInv_of_not_mem hcar0⟩
  obtain ⟨cLast, hcOut, hv⟩ := elim_some_true hv
  obtain ⟨v0, hc0, hcOut⟩ := Option.bind_eq_some_iff.mp hcOut
  cases ht : lay.tail3? with
  | none =>
    rw [ht] at hcOut; obtain rfl := Option.some.inj hcOut
    exact ⟨hregs, hl1, hl2, hl3, v0, validateLimb_spec hc0, foldValid_of_bool hv⟩
  | some p =>
    rcases p with ⟨l1, l2, l3⟩; rw [ht] at hcOut; dsimp only at hcOut
    obtain ⟨v1, hc1, hcOut⟩ := Option.bind_eq_some_iff.mp hcOut
    obtain ⟨v2, hc2, hc3⟩ := Option.bind_eq_some_iff.mp hcOut
    obtain ⟨hlv0, hc0Eq⟩ := validateLimb_spec hc0; obtain ⟨hlv1, hc1Eq⟩ := validateLimb_spec hc1
    obtain ⟨hlv2, hc2Eq⟩ := validateLimb_spec hc2; obtain ⟨hlv3, hc3Eq⟩ := validateLimb_spec hc3
    subst hc0Eq hc1Eq hc2Eq
    exact ⟨hregs, hl1, hl2, hl3, cLast, ⟨hlv0, hlv1, hlv2, hlv3, hc3Eq⟩, foldValid_of_bool hv⟩
public structure AddMulContract (ns fnEntry : Nat) (slice : Array Instr)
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
    (matchLimb? slice off1 1 (some arch0)).bind fun (l1, off2, arch1) =>
    (matchLimb? slice off2 2 (some arch1)).bind fun (l2, off3, arch2) =>
    (matchLimb? slice off3 3 (some arch2)).bind fun (l3, off4, arch3) =>
    some (some (l1, l2, l3), off4, arch3)
  tailRes?.bind fun (tail3?, foldOff, archF) =>
  (matchFoldAndLatch? fnEntry slice hdr foldOff archF unroll4).bind
    fun (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, loopBodyLen,
        exitOff, hasJmp) =>
      let d : AddMulDesc :=
        { sIdx := archF.sIdx, sLim, sB := archF.sB, sO := archF.sO, sMul := archF.sMul,
          sCarry := archF.sCarry, sZero := archF.sZero, isAddMul := archF.isAddMul, unroll4,
          hasZeroInit := archF.hasZeroInit, headerOff := hdr, exitOff }
      let lay : AddMulLayout :=
        { l0, tail3?, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, loopBodyLen,
          hasJmp }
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
  unfold matchAddMulTryKind at htry
  obtain ⟨hl0m, _, hl0Z, _, hl0Tail, hl0Spec⟩ := matchLimb?_spec (by rfl) hl0
  simp only [Option.map_none, Option.elim_none] at hl0Spec
  have h0lt : hdr < off1 := hl0Spec.off_lt
  have hhdrLt : hdr < slice.size := Nat.lt_of_lt_of_le h0lt hl0Spec.end_le
  obtain ⟨⟨tail3?, foldOff, archF⟩, htail, htry⟩ := Option.bind_eq_some_iff.mp htry
  obtain ⟨⟨sLim, tFold, deadC1, deadC2, fSwap, f1C, f2C, bLen, exOff, hJmp⟩, hfl, htry⟩ :=
    Option.bind_eq_some_iff.mp htry
  obtain ⟨hv, hp⟩ := ite_some_eq htry; simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp; have hflSpec := matchFoldAndLatch?_spec hfl
  obtain ⟨hregs, hHdrSz, hExSz, hHdrLv, cLast, hCar, hFv⟩ := validateAddMul_spec hv
  have hexLt : exOff < slice.size := by
    have hx := hflSpec.exit_eq; dsimp only at hx; by_cases hj : hJmp = true
    · simp only [hj, ↓reduceIte] at hx; exact hx.2.choose_spec.2.2.1
    · simp only [Bool.eq_false_iff.mpr hj, Bool.false_eq_true, ↓reduceIte] at hx
      exact hx.2.2 ▸ hx.2.1
  by_cases hu : unroll4 = true
  · subst hu; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail hCar
    obtain ⟨⟨l1, off2, arch1⟩, hm1, htail⟩ := Option.bind_eq_some_iff.mp htail
    obtain ⟨⟨l2, off3, arch2⟩, hm2, htail⟩ := Option.bind_eq_some_iff.mp htail
    obtain ⟨⟨l3, off4, arch3⟩, hm3, htail⟩ := Option.bind_eq_some_iff.mp htail
    simp only [Option.some.injEq, Prod.mk.injEq] at htail; obtain ⟨rfl, rfl, harchFEq⟩ := htail
    obtain ⟨hl1m, ha1, _, hl1Nz, hl1Tail, hl1Spec⟩ := matchLimb?_spec (by rfl) hm1
    obtain ⟨hl2m, ha2, _, hl2Nz, hl2Tail, hl2Spec⟩ := matchLimb?_spec (by rfl) hm2
    obtain ⟨hl3m, ha3, _, hl3Nz, hl3Tail, hl3Spec⟩ := matchLimb?_spec (by rfl) hm3
    simp only [Option.map_some, Option.elim_some] at hl1Spec hl2Spec hl3Spec
    have hs12 := ha2 _ rfl; have hs2F := harchFEq ▸ ha3 _ rfl
    have hs1F := hs12.trans hs2F; have hs0F := (ha1 _ rfl).trans hs1F
    rw [harchFEq] at hl3Tail hl3Spec
    have hl0SpecF := hl0Spec.of_arch hs0F; rw [hs0F.2.2.2.2.2.1] at hl0SpecF
    refine ⟨off4, archF, cLast, hnsPos, hnsLe, hlvSz, hregs, hhdrLt, hexLt, hHdrSz, hExSz,
      hHdrLv, Nat.lt_trans h0lt (Nat.lt_trans hl1Spec.off_lt (Nat.lt_trans hl2Spec.off_lt
        hl3Spec.off_lt)), ⟨hs0F, hl0Z rfl, ⟨hl0Tail.1, hl0Tail.2.1, hs0F.2.2.2.2.2.2.1 ▸
          hl0Tail.2.2⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, hl0SpecF, hCar.1, ?_,
      hflSpec, hFv⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨l1, l2, l3, off2, off3, arch1, arch2, rfl, hl1m, hl1Nz (by decide), hl2m,
      hl2Nz (by decide), hl3m, hl3Nz (by decide), hl0Tail.1 ▸ (hl1Spec.of_arch hs1F),
      hl1Tail.1 ▸ (hl2Spec.of_arch hs2F), hl2Tail.1 ▸ hl3Spec,
      ⟨hl1Tail.1, hl1Tail.2.1, hs1F.2.2.2.2.2.2.1 ▸ hl1Tail.2.2⟩,
      ⟨hl2Tail.1, hl2Tail.2.1, hs2F.2.2.2.2.2.2.1 ▸ hl2Tail.2.2⟩, hl3Tail, hCar.2.1,
      hCar.2.2.1, hCar.2.2.2.1, hCar.2.2.2.2⟩
  · have huf : unroll4 = false := Bool.eq_false_iff.mpr hu
    subst huf; simp only [Bool.not_false, ↓reduceIte] at htail hCar
    obtain ⟨rfl, rfl, rfl⟩ := htail
    refine ⟨off1, arch0, cLast, hnsPos, hnsLe, hlvSz, hregs, hhdrLt, hexLt, hHdrSz, hExSz,
      hHdrLv, h0lt, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0Z rfl, hl0Tail⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl0m, hl0Spec, hCar.1, ?_, hflSpec, hFv⟩
    simp only [Bool.not_false, ↓reduceIte]; exact ⟨trivial, trivial, trivial, hCar.2⟩
public theorem matchAddMulAt_contract {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {d : AddMulDesc} {lay : AddMulLayout}
    (hm : matchAddMulAt fns fn slice liveIn hdr = some (d, lay)) : ∃ (off1 foldOff : Nat)
      (arch0 archF : AddMulMatchArch) (cLast : List Slot), AddMulContract fn.numSlots.toNat
        fn.entry.toNat slice liveIn d lay off1 foldOff arch0 archF cLast := by
  unfold matchAddMulAt at hm; obtain ⟨hchk, hm⟩ := km_ite_none hm
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not,
    bne_eq_false_iff_eq] at hchk
  have hnsPos : 0 < fn.numSlots.toNat := Nat.pos_of_ne_zero hchk.1.1
  have hnsLe : fn.numSlots.toNat ≤ 65536 := Nat.not_lt.mp hchk.1.2
  have hlvSz : liveIn.size = slice.size := hchk.2
  obtain ⟨⟨l0, off1, arch0⟩, hl0, hm⟩ := Option.bind_eq_some_iff.mp hm
  rcases opt_or_eq hm with htr | ⟨_, htr⟩
  · obtain ⟨fO, aF, cL, h⟩ :=
      matchAddMulAt_tryKind_contract (unroll4 := true) hnsPos hnsLe hlvSz hl0 htr
    exact ⟨off1, fO, arch0, aF, cL, h⟩
  · obtain ⟨fO, aF, cL, h⟩ :=
      matchAddMulAt_tryKind_contract (unroll4 := false) hnsPos hnsLe hlvSz hl0 htr
    exact ⟨off1, fO, arch0, aF, cL, h⟩

end LeanQbe.T.FastInterp
