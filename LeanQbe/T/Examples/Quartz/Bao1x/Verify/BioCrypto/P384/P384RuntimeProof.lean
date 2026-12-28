/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MemKit

/-!
# RV32IMAC Lifting Proofs for Core Runtime Primitives (`P384RuntimeProof`)

Exact machine-code lifting directly over `P384SafeSteps` (zero panic, zero OOB, full
callee-saved register & separation-logic memory framing):
1. `slice_range_from_index_spec` (`0x6009_102e`, 0 B stack, panic-free when `start ≤ len`)
2. `memset_spec` (`0x6009_1078`, 0 B stack) + `memset_fe12_zero_spec`
3. `memcpy_spec` (`0x6009_1062`, 0 B stack) + `memcpy_words_spec`, `memcpy_fe12_spec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

theorem p384SymRun_step {n : Nat} {cs0 cs1 cs2 : P384SymState}
    (h1 : p384SymStep cs0 = some cs1) (h2 : p384SymRun n cs1 = some cs2) :
    p384SymRun (n + 1) cs0 = some cs2 := by
  simp [p384SymRun, h1, h2]

theorem p384SymRun_zero (cs : P384SymState) : p384SymRun 0 cs = some cs := rfl

private theorem byte_update_prefix {m k : Nat} {bsSrc bsDst : Nat → UInt8} (hk : k + 1 ≤ m + 1) :
    ∀ j, (if j == m + 1 - (k + 1) then bsSrc (m + 1 - (k + 1))
          else if j < m + 1 - (k + 1) then bsSrc j else bsDst j) =
      (if j < m + 1 - k then bsSrc j else bsDst j) := fun j => by
  by_cases he : j = m + 1 - (k + 1)
  · subst he
    simp only [beq_self_eq_true, ↓reduceIte, show m + 1 - (k + 1) < m + 1 - k by omega]
  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : j < m + 1 - (k + 1)
    · simp only [hlt, show j < m + 1 - k by omega, ↓reduceIte]
    · simp only [hlt, show ¬(j < m + 1 - k) by omega, ↓reduceIte]

/-! ## 1. `slice_range_from_index` (`0x6009_102e`, 0 B stack, panic-free when `start ≤ len`) -/

/-- Exact RV32IMAC lifting of `RangeFrom<usize>::index` (`0x6009_102e`).
Whenever `start.toNat ≤ len.toNat`, executes 5 panic-free steps returning `a0 = ptr + start`,
`a1 = len - start`, `a2 = len - start`, with memory and all callee-saved registers unchanged. -/
theorem slice_range_from_index_spec {st0 : MachineState 32} {ra start ptr len : BitVec 32}
    (hPc : st0.pc = p384Pc64 PC_SLICE_RANGE_FROM_INDEX)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = start) (hA1 : st0.data.regs.get .a1 = ptr)
    (hA2 : st0.data.regs.get .a2 = len)
    (hBnd : start.toNat ≤ len.toNat) :
    ∃ n st1, P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = ptr + start ∧
      st1.data.regs.get .a1 = len - start ∧
      st1.data.regs.get .a2 = len - start ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem = st0.data.dmem := by
  have hS0 : P384SafeSteps 1 st0 ⟨st0.data, p384Pc64 0x60091032#32⟩ := by
    have hBr := p384Step_bltu_at PC_SLICE_RANGE_FROM_INDEX 4 .a2 .a0 12 hPc
    rw [hA2, hA0, show len.ult start = false by
      rw [BitVec.ult]
      simp [Nat.not_lt.mpr hBnd]] at hBr
    exact hBr
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr1 := cr0.set .a2 (.val (len - start))
  let cr2 := cr1.set .a0 (.val (start + ptr))
  let cr3 := cr2.set .a1 (.val (len - start))
  have hM1 : (⟨0x60091032#32, cr0, P384Mem.empty⟩ : P384SymState).Matches (Eq st0.data.dmem)
      ⟨st0.data, p384Pc64 0x60091032#32⟩ :=
    ⟨rfl, p384RegsAgree_ofRegFile _ _, trivial, trivial, trivial, trivial, trivial, trivial, by
      simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, P384Region.asSep, Std.ExtHashMap.emp_sep]⟩
  obtain ⟨st2, hS1, hM2⟩ := p384SymRun_sound 3 hM1 (by
    apply p384SymRun_step (cs1 := ⟨0x60091034#32, cr1, P384Mem.empty⟩)
    · rw [p384SymStep_at 0x60091032#32 2 (.SUB .a2 .a2 .a0)]
      simp [p384SymOp, p384SymAlu, cr0, cr1, p384Get_ofRegFile, RVal.eval, hA2, hA0]
    apply p384SymRun_step (cs1 := ⟨0x60091036#32, cr2, P384Mem.empty⟩)
    · rw [p384SymStep_at 0x60091034#32 2 (.ADD .a0 .a0 .a1)]
      simp [p384SymOp, p384SymAlu, cr1, cr2, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, hA0, hA1]
    apply p384SymRun_step (cs1 := ⟨0x60091038#32, cr3, P384Mem.empty⟩)
    · rw [p384SymStep_at 0x60091036#32 2 (.ADD .a1 .x0 .a2)]
      simp [p384SymOp, p384SymAlu, cr2, cr3, cr1, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RegFile.get_x0]
    exact p384SymRun_zero _
    : p384SymRun 3 ⟨0x60091032#32, cr0, P384Mem.empty⟩ = some ⟨0x60091038#32, cr3, P384Mem.empty⟩)
  have hRa2 : st2.data.regs.get .ra = ra := by
    simpa [cr3, cr2, cr1, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa] using
      (hM2.2.1 .ra).1
  have hRet := p384Step_ret_at 0x60091038#32 2 hM2.1 hRa2 hRaAl
  refine ⟨_, ⟨st2.data, p384Pc64 ra⟩, (hS0.trans hS1).trans hRet, rfl, hRa2, ?_,
    by simpa [cr3, CryptoRegsV2.get_set, RVal.eval] using (hM2.2.1 .a1).1,
    by simpa [cr3, cr2, cr1, CryptoRegsV2.get_set, RVal.eval] using (hM2.2.1 .a2).1, ?_, ?_⟩
  · have h := (hM2.2.1 .a0).1
    simp [cr3, cr2, CryptoRegsV2.get_set, RVal.eval] at h
    rw [h, BitVec.add_comm]
  · intro r hr
    have h := (hM2.2.1 r).1
    cases r <;> simp_all [p384IsCalleeSaved, cr3, cr2, cr1, cr0, CryptoRegsV2.get_set,
      p384Get_ofRegFile, RVal.eval]
  · have hSep := hM2.2.2.2.2.2.2.2.2
    simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, P384Region.asSep,
      Std.ExtHashMap.emp_sep] at hSep
    exact hSep.symm

/-! ## 2. `memset` (`0x6009_1078`, 0 B stack) -/

/-- Exact RV32IMAC lifting of `memset` (`0x6009_1078`). -/
theorem memset_spec {st0 : MachineState 32} {ra dst val : BitVec 32} {n : Nat}
    {bs0 : Nat → UInt8} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMSET)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = val)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hN : n < 2 ^ 32) (hWrap : dst.toNat + n ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ (P384Region.byte dst n bs0).asSep ⋆ frame) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆
        (P384Region.byte dst n (fun _ => UInt8.ofBitVec (val.setWidth 8))).asSep ⋆ frame := by
  let fillB : UInt8 := UInt8.ofBitVec (val.setWidth 8)
  let m0 : P384Mem := { P384Mem.empty with r0 := .byte dst n bs0 }
  have hM0 : (⟨PC_MEMSET, CryptoRegsV2.ofRegFile st0.data.regs, m0⟩ : P384SymState).Matches
      frame st0 := ⟨hPc, p384RegsAgree_ofRegFile _ _, p384Mem1_matches hWrap hMem⟩
  obtain ⟨st1, hS0, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at PC_MEMSET 2 (.ADD .a3 .x0 .a0)]
    simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RegFile.get_x0, hA0, PC_MEMSET]
    : p384SymStep ⟨PC_MEMSET, CryptoRegsV2.ofRegFile st0.data.regs, m0⟩ =
        some ⟨0x6009107a#32, (CryptoRegsV2.ofRegFile st0.data.regs).set .a3 (.val dst), m0⟩)
  have hRa1 : st1.data.regs.get .ra = ra := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa] using (hM1.2.1 .ra).1
  have hA0_1 : st1.data.regs.get .a0 = dst := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA0] using (hM1.2.1 .a0).1
  have hA1_1 : st1.data.regs.get .a1 = val := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA1] using (hM1.2.1 .a1).1
  have hA2_1 : st1.data.regs.get .a2 = BitVec.ofNat 32 n := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA2] using (hM1.2.1 .a2).1
  have hA3_1 : st1.data.regs.get .a3 = dst := by
    simpa [CryptoRegsV2.get_set, RVal.eval] using (hM1.2.1 .a3).1
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := fun r hr => by
    have h := (hM1.2.1 r).1
    cases r <;> simp_all [p384IsCalleeSaved, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval]
  have hMem1 := p384Mem1_unmatch hM1.2.2
  have hBr0 := p384Step_beq_at 0x6009107a#32 2 .a2 .x0 12 hM1.1
  rw [hA2_1, RegFile.get_x0, bv32_ofNat_eq_zero_iff hN] at hBr0
  cases n with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte] at hBr0
    have hRet := p384Step_ret_at 0x60091086#32 2 (st := ⟨st1.data, p384Pc64 0x60091086#32⟩)
      rfl hRa1 hRaAl
    rw [byteRegion_congr (bs2 := fun _ => fillB) (fun _ hi =>
      absurd hi (Nat.not_lt_zero _))] at hMem1
    exact ⟨_, _, (hS0.trans hBr0).trans hRet, rfl, hRa1, hA0_1, hAbi1, hMem1⟩
  | succ m =>
    simp only [show (m + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hBr0
    let I : Nat → MachineState 32 → Prop := fun rem st =>
      rem ≤ m + 1 ∧
      st.pc = p384Pc64 (if rem = 0 then 0x60091086#32 else 0x6009107c#32) ∧
      st.data.regs.get .ra = ra ∧ st.data.regs.get .a0 = dst ∧ st.data.regs.get .a1 = val ∧
      st.data.regs.get .a2 = BitVec.ofNat 32 rem ∧
      st.data.regs.get .a3 = dst + BitVec.ofNat 32 (m + 1 - rem) ∧
      P384AbiPreserved st0.data.regs st.data.regs ∧
      st.data.dmem =⋆
        (P384Region.byte dst (m + 1) (fun j => if j < m + 1 - rem then fillB else bs0 j)).asSep ⋆
          frame
    have hInit : I (m + 1) ⟨st1.data, p384Pc64 0x6009107c#32⟩ :=
      ⟨Nat.le_refl _, rfl, hRa1, hA0_1, hA1_1, hA2_1, by simp [hA3_1], hAbi1,
        by
          rw [byteRegion_congr (bs2 := bs0) (fun _ _ => by simp)]
          exact hMem1⟩
    have hLoopStep : ∀ k st, I (k + 1) st → ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
      intro k st ⟨hLe, hPcK, hRaK, hA0K, hA1K, hA2K, hA3K, hAbiK, hMemK⟩
      let idx := m + 1 - (k + 1)
      have hIdxLt : idx < m + 1 := by omega
      let curBs := fun j => if j < idx then fillB else bs0 j
      let mK : P384Mem := { P384Mem.empty with r0 := .byte dst (m + 1) curBs }
      let mK' : P384Mem := { P384Mem.empty with
        r0 := .byte dst (m + 1) (fun j => if j == idx then fillB else curBs j) }
      let crK := (CryptoRegsV2.ofRegFile st.data.regs).set .a3 (.ptr 0 dst (BitVec.ofNat 32 idx))
      let crB := crK.set .a3 (.ptr 0 dst (BitVec.ofNat 32 (idx + 1)))
      let crC := crB.set .a2 (.val (BitVec.ofNat 32 k))
      have hMK : (⟨0x6009107c#32, crK, mK⟩ : P384SymState).Matches frame st :=
        ⟨by simpa using hPcK, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs) .a3
          (.ptr 0 dst (BitVec.ofNat 32 idx)) rfl hA3K, p384Mem1_matches hWrap hMemK⟩
      have hIdxMod : idx % 4294967296 = idx := Nat.mod_eq_of_lt (by omega)
      have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
        bv32_ofNat_sub_one (by omega)
      obtain ⟨stC, hPC, hMC⟩ := p384SymRun_sound 3 hMK (by
        apply p384SymRun_step (cs1 := ⟨0x60091080#32, crK, mK'⟩)
        · rw [p384SymStep_at 0x6009107c#32 4 (.SB .a1 ⟨.a3, .int64 0⟩)]
          simp [crK, mK, mK', fillB, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            p384Get_ofRegFile, P384Mem.get, P384Mem.set, RVal.eval, hIdxMod, hIdxLt, hA1K]
        apply p384SymRun_step (cs1 := ⟨0x60091082#32, crB, mK'⟩)
        · rw [p384SymStep_at 0x60091080#32 2 (.ADDI .a3 .a3 (.int64 1))]
          simp [crK, crB, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, bv32_ofNat_add_one]
        apply p384SymRun_step (cs1 := ⟨0x60091084#32, crC, mK'⟩)
        · rw [p384SymStep_at 0x60091082#32 2 (.ADDI .a2 .a2 (.int64 (-1)))]
          simp [crB, crC, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile,
            hA2K, hSub1]
        exact p384SymRun_zero _
        : p384SymRun 3 ⟨0x6009107c#32, crK, mK⟩ = some ⟨0x60091084#32, crC, mK'⟩)
      have hA2C : stC.data.regs.get .a2 = BitVec.ofNat 32 k := by
        simpa [crC, CryptoRegsV2.get_set, RVal.eval] using (hMC.2.1 .a2).1
      have hBrC := p384Step_bne_at 0x60091084#32 2 .a2 .x0 (-8) hMC.1
      rw [hA2C, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega),
        show (if (k != 0) = true then 0x60091084#32 + (-8 : Int64).toBitVec.setWidth 32
            else 0x60091084#32 + BitVec.ofNat 32 2) =
          (if k = 0 then 0x60091086#32 else 0x6009107c#32) by by_cases hk0 : k = 0 <;> simp [hk0]]
        at hBrC
      have hMemC := p384Mem1_unmatch hMC.2.2
      rw [byteRegion_congr (fun j _ => byte_update_prefix (bsSrc := fun _ => fillB) (bsDst :=
        bs0) hLe j)]
        at hMemC
      refine ⟨_, _, hPC.trans hBrC, by omega, rfl,
        by simpa [crC, crB, crK, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
          hRaK] using (hMC.2.1 .ra).1,
        by simpa [crC, crB, crK, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
          hA0K] using (hMC.2.1 .a0).1,
        by simpa [crC, crB, crK, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
          hA1K] using (hMC.2.1 .a1).1,
        hA2C, ?_, ?_, hMemC⟩
      · have h := (hMC.2.1 .a3).1
        simp [crC, crB, CryptoRegsV2.get_set, RVal.eval] at h
        rw [h, show idx + 1 = m + 1 - k by omega]
      · intro r hr
        have h := (hMC.2.1 r).1
        have hPrev := hAbiK r hr
        cases r <;> simp_all [p384IsCalleeSaved, crC, crB, crK, CryptoRegsV2.get_set,
          p384Get_ofRegFile, RVal.eval]
    obtain ⟨_, stEnd, hLoop, ⟨_, hPcEnd, hRaEnd, hA0End, _, _, _, hAbiEnd, hMemEnd⟩⟩ :=
      p384Loop_ind I hLoopStep (m + 1) _ hInit
    simp only [↓reduceIte, Nat.sub_zero] at hPcEnd hMemEnd
    have hRet := p384Step_ret_at 0x60091086#32 2 hPcEnd hRaEnd hRaAl
    rw [byteRegion_congr (bs2 := fun _ => fillB) (fun j hj => by simp [hj])] at hMemEnd
    exact ⟨_, _, ((hS0.trans hBr0).trans hLoop).trans hRet, rfl, hRaEnd, hA0End, hAbiEnd, hMemEnd⟩

/-- Zero-fill a 48-byte `fe12Sep` buffer using `memset(dst, 0, 48)`. -/
theorem memset_fe12_zero_spec {st0 : MachineState 32} {ra dst : BitVec 32}
    {old : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMSET)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = 0#32)
    (hA2 : st0.data.regs.get .a2 = 48#32)
    (hWrap : dst.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ fe12Sep dst old ⋆ frame) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ fe12Sep dst ZERO_FE ⋆ frame := by
  rw [fe12Sep_eq_bytes] at hMem
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hA01, hAbi1, hMem1⟩ :=
    memset_spec hPc hRa hRaAl hA0 hA1 hA2 (by decide) hWrap hMem
  rw [byteRegion_congr (bs2 := wordsToBytes (fe12Words ZERO_FE))
    (fun i hi => by
        unfold wordsToBytes fe12Words ZERO_FE fe12OfNat
        simp [show i / 4 < 12 by
        omega])]
    at hMem1
  exact ⟨steps, st1, hSt, hPc1, hRa1, hA01, hAbi1, by rwa [fe12Sep_eq_bytes]⟩

/-! ## 3. `memcpy` (`0x6009_1062`, 0 B stack) -/

/-- Exact RV32IMAC lifting of `memcpy` (`0x6009_1062`). -/
theorem memcpy_spec {st0 : MachineState 32} {ra dst src : BitVec 32} {n : Nat}
    {bsDst bsSrc : Nat → UInt8} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = src)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hN : n < 2 ^ 32) (hWrapD : dst.toNat + n ≤ 2 ^ 32) (hWrapS : src.toNat + n ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆
      (P384Region.byte dst n bsDst).asSep ⋆ ((P384Region.byte src n bsSrc).asSep ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆
        (P384Region.byte dst n bsSrc).asSep ⋆ ((P384Region.byte src n bsSrc).asSep ⋆ frame) := by
  let m0 : P384Mem := { P384Mem.empty with r0 := .byte dst n bsDst, r1 := .byte src n bsSrc }
  have hM0 : (⟨PC_MEMCPY, CryptoRegsV2.ofRegFile st0.data.regs, m0⟩ : P384SymState).Matches
      frame st0 := ⟨hPc, p384RegsAgree_ofRegFile _ _, p384Mem2_matches hWrapD hWrapS hMem⟩
  obtain ⟨st1, hS0, hM1⟩ := p384SymStep_sound hM0 (by
    rw [p384SymStep_at PC_MEMCPY 2 (.ADD .a3 .x0 .a0)]
    simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RegFile.get_x0, hA0, PC_MEMCPY]
    : p384SymStep ⟨PC_MEMCPY, CryptoRegsV2.ofRegFile st0.data.regs, m0⟩ =
        some ⟨0x60091064#32, (CryptoRegsV2.ofRegFile st0.data.regs).set .a3 (.val dst), m0⟩)
  have hRa1 : st1.data.regs.get .ra = ra := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa] using (hM1.2.1 .ra).1
  have hA0_1 : st1.data.regs.get .a0 = dst := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA0] using (hM1.2.1 .a0).1
  have hA1_1 : st1.data.regs.get .a1 = src := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA1] using (hM1.2.1 .a1).1
  have hA2_1 : st1.data.regs.get .a2 = BitVec.ofNat 32 n := by
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA2] using (hM1.2.1 .a2).1
  have hA3_1 : st1.data.regs.get .a3 = dst := by
    simpa [CryptoRegsV2.get_set, RVal.eval] using (hM1.2.1 .a3).1
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := fun r hr => by
    have h := (hM1.2.1 r).1
    cases r <;> simp_all [p384IsCalleeSaved, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval]
  have hMem1 := p384Mem2_unmatch hM1.2.2
  have hBr0 := p384Step_beq_at 0x60091064#32 2 .a2 .x0 18 hM1.1
  rw [hA2_1, RegFile.get_x0, bv32_ofNat_eq_zero_iff hN] at hBr0
  cases n with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte] at hBr0
    have hRet := p384Step_ret_at 0x60091076#32 2 (st := ⟨st1.data, p384Pc64 0x60091076#32⟩)
      rfl hRa1 hRaAl
    rw [byteRegion_congr (bs2 := bsSrc) (fun _ hi => absurd hi (Nat.not_lt_zero _))] at hMem1
    exact ⟨_, _, (hS0.trans hBr0).trans hRet, rfl, hRa1, hA0_1, hAbi1, hMem1⟩
  | succ m =>
    simp only [show (m + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hBr0
    let I : Nat → MachineState 32 → Prop := fun rem st =>
      rem ≤ m + 1 ∧
      st.pc = p384Pc64 (if rem = 0 then 0x60091076#32 else 0x60091066#32) ∧
      st.data.regs.get .ra = ra ∧ st.data.regs.get .a0 = dst ∧
      st.data.regs.get .a1 = src + BitVec.ofNat 32 (m + 1 - rem) ∧
      st.data.regs.get .a2 = BitVec.ofNat 32 rem ∧
      st.data.regs.get .a3 = dst + BitVec.ofNat 32 (m + 1 - rem) ∧
      P384AbiPreserved st0.data.regs st.data.regs ∧
      st.data.dmem =⋆
        (P384Region.byte dst (m + 1)
          (fun j => if j < m + 1 - rem then bsSrc j else bsDst j)).asSep ⋆
        ((P384Region.byte src (m + 1) bsSrc).asSep ⋆ frame)
    have hInit : I (m + 1) ⟨st1.data, p384Pc64 0x60091066#32⟩ :=
      ⟨Nat.le_refl _, rfl, hRa1, hA0_1, by simp [hA1_1], hA2_1, by simp [hA3_1], hAbi1,
        by
          rw [byteRegion_congr (bs2 := bsDst) (fun _ _ => by simp)]
          exact hMem1⟩
    have hLoopStep : ∀ k st, I (k + 1) st → ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
      intro k st ⟨hLe, hPcK, hRaK, hA0K, hA1K, hA2K, hA3K, hAbiK, hMemK⟩
      let idx := m + 1 - (k + 1)
      have hIdxLt : idx < m + 1 := by omega
      let curBs := fun j => if j < idx then bsSrc j else bsDst j
      let mK : P384Mem := { P384Mem.empty with
        r0 := .byte dst (m + 1) curBs, r1 := .byte src (m + 1) bsSrc }
      let mK' : P384Mem := { P384Mem.empty with
        r0 := .byte dst (m + 1) (fun j => if j == idx then bsSrc idx else curBs j),
        r1 := .byte src (m + 1) bsSrc }
      let crK := ((CryptoRegsV2.ofRegFile st.data.regs).set .a3
        (.ptr 0 dst (BitVec.ofNat 32 idx))).set .a1 (.ptr 1 src (BitVec.ofNat 32 idx))
      have hMK : (⟨0x60091066#32, crK, mK⟩ : P384SymState).Matches frame st :=
        ⟨by simpa using hPcK, p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_ofRegFile mK st.data.regs)
          .a3 (.ptr 0 dst (BitVec.ofNat 32 idx)) rfl hA3K)
          .a1 (.ptr 1 src (BitVec.ofNat 32 idx)) rfl hA1K, p384Mem2_matches hWrapD hWrapS hMemK⟩
      have hIdxMod : idx % 4294967296 = idx := Nat.mod_eq_of_lt (by omega)
      have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
        bv32_ofNat_sub_one (by omega)
      let bVal : BitVec 32 := (bsSrc idx).toBitVec.zeroExtend 32
      have hByteTrunc : UInt8.ofBitVec (bVal.setWidth 8) = bsSrc idx :=
        UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          simp only [bVal, BitVec.toNat_setWidth, BitVec.zeroExtend]
          rw [Nat.mod_eq_of_lt (Nat.lt_trans (bsSrc idx).toBitVec.isLt (by decide)),
            Nat.mod_eq_of_lt (bsSrc idx).toBitVec.isLt]))
      let cr1 := crK.set .a4 (.val bVal)
      let cr2 := cr1.set .a1 (.ptr 1 src (BitVec.ofNat 32 (idx + 1)))
      let cr4 := cr2.set .a3 (.ptr 0 dst (BitVec.ofNat 32 (idx + 1)))
      let cr5 := cr4.set .a2 (.val (BitVec.ofNat 32 k))
      obtain ⟨st5, hP5, hM5⟩ := p384SymRun_sound 5 hMK (by
        apply p384SymRun_step (cs1 := ⟨0x6009106a#32, cr1, mK⟩)
        · rw [p384SymStep_at 0x60091066#32 4 (.LBU .a4 ⟨.a1, .int64 0⟩)]
          simp [crK, cr1, mK, bVal, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, hIdxMod, hIdxLt]
        apply p384SymRun_step (cs1 := ⟨0x6009106c#32, cr2, mK⟩)
        · rw [p384SymStep_at 0x6009106a#32 2 (.ADDI .a1 .a1 (.int64 1))]
          simp [cr1, cr2, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, bv32_ofNat_add_one]
        apply p384SymRun_step (cs1 := ⟨0x60091070#32, cr2, mK'⟩)
        · rw [p384SymStep_at 0x6009106c#32 4 (.SB .a4 ⟨.a3, .int64 0⟩)]
          simp [cr2, cr1, crK, mK, mK', p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, P384Mem.set, RVal.eval, hIdxMod, hIdxLt, hByteTrunc]
        apply p384SymRun_step (cs1 := ⟨0x60091072#32, cr4, mK'⟩)
        · rw [p384SymStep_at 0x60091070#32 2 (.ADDI .a3 .a3 (.int64 1))]
          simp [cr2, cr4, cr1, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, bv32_ofNat_add_one]
        apply p384SymRun_step (cs1 := ⟨0x60091074#32, cr5, mK'⟩)
        · rw [p384SymStep_at 0x60091072#32 2 (.ADDI .a2 .a2 (.int64 (-1)))]
          simp [cr4, cr5, cr2, cr1, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set,
            p384Get_ofRegFile, hA2K, hSub1]
        exact p384SymRun_zero _
        : p384SymRun 5 ⟨0x60091066#32, crK, mK⟩ = some ⟨0x60091074#32, cr5, mK'⟩)
      have hA2C : st5.data.regs.get .a2 = BitVec.ofNat 32 k := by
        simpa [cr5, CryptoRegsV2.get_set, RVal.eval] using (hM5.2.1 .a2).1
      have hBrC := p384Step_bne_at 0x60091074#32 2 .a2 .x0 (-14) hM5.1
      rw [hA2C, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega),
        show (if (k != 0) = true then 0x60091074#32 + (-14 : Int64).toBitVec.setWidth 32
            else 0x60091074#32 + BitVec.ofNat 32 2) =
          (if k = 0 then 0x60091076#32 else 0x60091066#32) by by_cases hk0 : k = 0 <;> simp [hk0]]
        at hBrC
      have hMemC := p384Mem2_unmatch hM5.2.2
      rw [byteRegion_congr (base := dst) (fun j _ => byte_update_prefix hLe j)] at hMemC
      refine ⟨_, _, hP5.trans hBrC, by omega, rfl,
        by simpa [cr5, cr4, cr2, cr1, crK, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
          hRaK] using (hM5.2.1 .ra).1,
        by simpa [cr5, cr4, cr2, cr1, crK, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
          hA0K] using (hM5.2.1 .a0).1,
        ?_, hA2C, ?_, ?_, hMemC⟩
      · have h := (hM5.2.1 .a1).1
        simp [cr5, cr4, cr2, CryptoRegsV2.get_set, RVal.eval] at h
        rw [h, show idx + 1 = m + 1 - k by omega]
      · have h := (hM5.2.1 .a3).1
        simp [cr5, cr4, CryptoRegsV2.get_set, RVal.eval] at h
        rw [h, show idx + 1 = m + 1 - k by omega]
      · intro r hr
        have h := (hM5.2.1 r).1
        have hPrev := hAbiK r hr
        cases r <;> simp_all [p384IsCalleeSaved, cr5, cr4, cr2, cr1, crK, CryptoRegsV2.get_set,
          p384Get_ofRegFile, RVal.eval]
    obtain ⟨_, stEnd, hLoop, ⟨_, hPcEnd, hRaEnd, hA0End, _, _, _, hAbiEnd, hMemEnd⟩⟩ :=
      p384Loop_ind I hLoopStep (m + 1) _ hInit
    simp only [↓reduceIte, Nat.sub_zero] at hPcEnd hMemEnd
    have hRet := p384Step_ret_at 0x60091076#32 2 hPcEnd hRaEnd hRaAl
    rw [byteRegion_congr (base := dst) (bs2 := bsSrc) (fun j hj => by simp [hj])] at hMemEnd
    exact ⟨_, _, ((hS0.trans hBr0).trans hLoop).trans hRet, rfl, hRaEnd, hA0End, hAbiEnd, hMemEnd⟩

/-- Word-region specialization of `memcpy`. -/
theorem memcpy_words_spec {st0 : MachineState 32} {ra dst src : BitVec 32} {nWords : Nat}
    {wsDst wsSrc : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = src)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hN : 4 * nWords < 2 ^ 32)
    (hWrapD : dst.toNat + 4 * nWords ≤ 2 ^ 32) (hWrapS : src.toNat + 4 * nWords ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆
      (P384Region.word dst nWords wsDst).asSep ⋆
      ((P384Region.word src nWords wsSrc).asSep ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆
        (P384Region.word dst nWords wsSrc).asSep ⋆
        ((P384Region.word src nWords wsSrc).asSep ⋆ frame) := by
  rw [wordRegion_eq_byteRegion, wordRegion_eq_byteRegion] at hMem
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hA01, hAbi1, hMem1⟩ :=
    memcpy_spec hPc hRa hRaAl hA0 hA1 hA2 hN hWrapD hWrapS hMem
  rw [← wordRegion_eq_byteRegion, ← wordRegion_eq_byteRegion] at hMem1
  exact ⟨steps, st1, hSt, hPc1, hRa1, hA01, hAbi1, hMem1⟩

/-- `fe12Sep` specialization of `memcpy(dst, src, 48)`. -/
theorem memcpy_fe12_spec {st0 : MachineState 32} {ra dst src : BitVec 32}
    {xDst xSrc : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = src)
    (hA2 : st0.data.regs.get .a2 = 48#32)
    (hWrapD : dst.toNat + 48 ≤ 2 ^ 32) (hWrapS : src.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ fe12Sep dst xDst ⋆ (fe12Sep src xSrc ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ fe12Sep dst xSrc ⋆ (fe12Sep src xSrc ⋆ frame) :=
  memcpy_words_spec hPc hRa hRaAl hA0 hA1 hA2 (by decide) hWrapD hWrapS hMem

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
