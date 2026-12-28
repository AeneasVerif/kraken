/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384RuntimeProof

/-!
# RV32IMAC Lifting Proofs for Comparison & Zero-Test Primitives (`P384CmpProof`)

Exact machine-code lifting directly over `P384SafeSteps` (zero panic, zero OOB, full
callee-saved register & separation-logic memory framing):
1. `memcmp_spec` (`0x6009_1044`, 0 B stack)
2. `fe_ne_spec` (`0x6009_1014`, 16 B stack)
3. `is_zero_spec` (`0x6009_0b7e`, 0 B stack)
4. `ge_spec` (`0x6009_07d0`, 0 B stack)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- Reading a callee-saved register through a `.set` on a caller-saved register is a no-op. -/
theorem p384Regs_get_set_callee {cr : CryptoRegsV2} {r w : Reg} {v : RVal}
    (hw : p384IsCalleeSaved w = false) (hr : p384IsCalleeSaved r = true) :
    (cr.set w v).get r = cr.get r := by
  rw [CryptoRegsV2.get_set]
  have hne : w ≠ r := fun h => by subst h; rw [hw] at hr; cases hr
  simp [hne]

/-- `a ||| b = 0 ↔ a = 0 ∧ b = 0` for 32-bit words. -/
private theorem bv32_or_eq_zero_iff (a b : BitVec 32) :
    (a ||| b = 0#32) ↔ (a = 0#32 ∧ b = 0#32) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x => x.getLsbD i) h
      simp [BitVec.getLsbD_or] at this
      simpa [BitVec.getLsbD_zero] using this.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x => x.getLsbD i) h
      simp [BitVec.getLsbD_or] at this
      simpa [BitVec.getLsbD_zero] using this.2
  · rintro ⟨rfl, rfl⟩; rfl

/-- Cumulative bitwise OR of the first `k` limbs of `a : Fe12`. -/
private noncomputable def accOr (a : Fe12) : Nat → BitVec 32
  | 0 => 0#32
  | i + 1 => accOr a i ||| fe12Words a i

/-! ## 1. `memcmp` (`0x6009_1044`, 0 B stack) -/

/-- Exact RV32IMAC lifting of `memcmp` (`0x6009_1044`). -/
theorem memcmp_spec {st0 : MachineState 32} {ra pA pB : BitVec 32} {n : Nat}
    {bsA bsB : Nat → UInt8} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCMP)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = pA) (hA1 : st0.data.regs.get .a1 = pB)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hN : n < 2 ^ 32) (hWrapA : pA.toNat + n ≤ 2 ^ 32) (hWrapB : pB.toNat + n ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆
      (P384Region.byte pA n bsA).asSep ⋆ ((P384Region.byte pB n bsB).asSep ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      (st1.data.regs.get .a0 = 0#32 ↔ ∀ i < n, bsA i = bsB i) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆
        (P384Region.byte pA n bsA).asSep ⋆ ((P384Region.byte pB n bsB).asSep ⋆ frame) := by
  let mK : P384Mem := { P384Mem.empty with r0 := .byte pA n bsA, r1 := .byte pB n bsB }
  have hRec : ∀ (rem : Nat) (st : MachineState 32),
      rem ≤ n →
      st.pc = p384Pc64 PC_MEMCMP →
      st.data.regs.get .ra = ra →
      st.data.regs.get .a0 = pA + BitVec.ofNat 32 (n - rem) →
      st.data.regs.get .a1 = pB + BitVec.ofNat 32 (n - rem) →
      st.data.regs.get .a2 = BitVec.ofNat 32 rem →
      P384AbiPreserved st0.data.regs st.data.regs →
      mK.Matches frame st.data.dmem →
      ∃ steps st1, P384SafeSteps steps st st1 ∧
        st1.pc = p384Pc64 ra ∧
        st1.data.regs.get .ra = ra ∧
        (st1.data.regs.get .a0 = 0#32 ↔ ∀ i, n - rem ≤ i → i < n → bsA i = bsB i) ∧
        P384AbiPreserved st0.data.regs st1.data.regs ∧
        mK.Matches frame st1.data.dmem := by
    intro rem
    induction rem with
    | zero =>
      intro st _ hPcK hRaK _ _ hA2K hAbiK hMemK
      have hBr := p384Step_beq_at PC_MEMCMP 2 .a2 .x0 26 hPcK
      rw [hA2K, RegFile.get_x0] at hBr
      simp only [beq_self_eq_true, ↓reduceIte] at hBr
      let csA : P384SymState := ⟨0x6009105e#32, CryptoRegsV2.ofRegFile st.data.regs, mK⟩
      have hMA : csA.Matches frame ⟨st.data, p384Pc64 0x6009105e#32⟩ :=
        ⟨rfl, p384RegsAgree_ofRegFile _ _, hMemK⟩
      have hS1 : p384SymStep csA = some ⟨0x60091060#32,
          (CryptoRegsV2.ofRegFile st.data.regs).set .a0 (.val 0#32), mK⟩ := by
        rw [p384SymStep_at 0x6009105e#32 2 (.ADDI .a0 .x0 (.int64 0))]
        simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RegFile.get_x0]
      obtain ⟨stB, hPB, hMB⟩ := p384SymStep_sound hMA hS1
      have hRaB : stB.data.regs.get .ra = ra := by
        have h := (hMB.2.1 .ra).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaK] using h
      have hA0B : stB.data.regs.get .a0 = 0#32 := by
        have h := (hMB.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
      have hRet := p384Step_ret_at 0x60091060#32 2 hMB.1 hRaB hRaAl
      refine ⟨1 + 1 + 1, _, (hBr.trans hPB).trans hRet, rfl, hRaB, ?_, ?_, hMB.2.2⟩
      · simp only [hA0B, true_iff]; intro i hi1 hi2; omega
      · intro r hr; have h := (hMB.2.1 r).1
        rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h
        exact h.trans (hAbiK r hr)
    | succ k ih =>
      intro st hLe hPcK hRaK hA0K hA1K hA2K hAbiK hMemK
      have hBr := p384Step_beq_at PC_MEMCMP 2 .a2 .x0 26 hPcK
      rw [hA2K, RegFile.get_x0, bv32_ofNat_eq_zero_iff (by omega)] at hBr
      have hNe0 : (k + 1 == 0) = false := by simp
      rw [hNe0] at hBr; dsimp only [ite_false] at hBr
      let idx := n - (k + 1)
      have hIdxLt : idx < n := by omega
      have hIdxMod : idx % 4294967296 = idx := Nat.mod_eq_of_lt (by omega)
      have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
        bv32_ofNat_sub_one (by omega)
      let crK := ((CryptoRegsV2.ofRegFile st.data.regs).set .a0
        (.ptr 0 pA (BitVec.ofNat 32 idx))).set .a1 (.ptr 1 pB (BitVec.ofNat 32 idx))
      have hMK : (⟨0x60091046#32, crK, mK⟩ : P384SymState).Matches frame
          ⟨st.data, p384Pc64 0x60091046#32⟩ :=
        ⟨rfl, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs)
          .a0 (.ptr 0 pA (BitVec.ofNat 32 idx)) rfl hA0K)
          .a1 (.ptr 1 pB (BitVec.ofNat 32 idx)) rfl hA1K, hMemK⟩
      let vA : BitVec 32 := (bsA idx).toBitVec.zeroExtend 32
      let vB : BitVec 32 := (bsB idx).toBitVec.zeroExtend 32
      let cr1 := crK.set .a3 (.val vA)
      let cr2 := cr1.set .a4 (.val vB)
      let cr3 := cr2.set .a0 (.ptr 0 pA (BitVec.ofNat 32 (idx + 1)))
      let cr4 := cr3.set .a1 (.ptr 1 pB (BitVec.ofNat 32 (idx + 1)))
      let cr5 := cr4.set .a2 (.val (BitVec.ofNat 32 k))
      have hRun5 : p384SymRun 5 ⟨0x60091046#32, crK, mK⟩ = some ⟨0x60091054#32, cr5, mK⟩ := by
        apply p384SymRun_step (cs1 := ⟨0x6009104a#32, cr1, mK⟩)
        · rw [p384SymStep_at 0x60091046#32 4 (.LBU .a3 ⟨.a0, .int64 0⟩)]
          simp [crK, cr1, mK, vA, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, hIdxMod, hIdxLt]
        apply p384SymRun_step (cs1 := ⟨0x6009104e#32, cr2, mK⟩)
        · rw [p384SymStep_at 0x6009104a#32 4 (.LBU .a4 ⟨.a1, .int64 0⟩)]
          simp [cr1, cr2, crK, mK, vB, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, hIdxMod, hIdxLt]
        apply p384SymRun_step (cs1 := ⟨0x60091050#32, cr3, mK⟩)
        · rw [p384SymStep_at 0x6009104e#32 2 (.ADDI .a0 .a0 (.int64 1))]
          simp [cr2, cr3, cr1, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, bv32_ofNat_add_one]
        apply p384SymRun_step (cs1 := ⟨0x60091052#32, cr4, mK⟩)
        · rw [p384SymStep_at 0x60091050#32 2 (.ADDI .a1 .a1 (.int64 1))]
          simp [cr3, cr4, cr2, cr1, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set,
            bv32_ofNat_add_one]
        apply p384SymRun_step (cs1 := ⟨0x60091054#32, cr5, mK⟩)
        · rw [p384SymStep_at 0x60091052#32 2 (.ADDI .a2 .a2 (.int64 (-1)))]
          simp [cr4, cr5, cr3, cr2, cr1, crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set,
            p384Get_ofRegFile, hA2K, hSub1]
        exact p384SymRun_zero _
      obtain ⟨st5, hP5, hM5⟩ := p384SymRun_sound 5 hMK hRun5
      have hA3_5 : st5.data.regs.get .a3 = vA := by
        have h := (hM5.2.1 .a3).1
        simpa [cr5, cr4, cr3, cr2, cr1, CryptoRegsV2.get_set, RVal.eval] using h
      have hA4_5 : st5.data.regs.get .a4 = vB := by
        have h := (hM5.2.1 .a4).1
        simpa [cr5, cr4, cr3, cr2, CryptoRegsV2.get_set, RVal.eval] using h
      have hRa5 : st5.data.regs.get .ra = ra := by
        have h := (hM5.2.1 .ra).1
        simpa [cr5, cr4, cr3, cr2, cr1, crK, CryptoRegsV2.get_set, p384Get_ofRegFile,
          RVal.eval, hRaK] using h
      have hAbi5 : P384AbiPreserved st0.data.regs st5.data.regs := by
        intro r hr; have h := (hM5.2.1 r).1
        dsimp only [cr5, cr4, cr3, cr2, cr1, crK] at h
        repeat rw [p384Regs_get_set_callee rfl hr] at h
        rw [p384Get_ofRegFile] at h
        exact h.trans (hAbiK r hr)
      have hBr5 := p384Step_beq_at 0x60091054#32 4 .a3 .a4 (-16) hM5.1
      rw [hA3_5, hA4_5] at hBr5
      by_cases hEqB : bsA idx = bsB idx
      · have hEqV : vA = vB := by simp [vA, vB, hEqB]
        rw [hEqV] at hBr5; simp only [beq_self_eq_true, ↓reduceIte] at hBr5
        have hA0_5 : st5.data.regs.get .a0 = pA + BitVec.ofNat 32 (n - k) := by
          have h := (hM5.2.1 .a0).1
          simp [cr5, cr4, cr3, CryptoRegsV2.get_set, RVal.eval] at h
          rw [h, show idx + 1 = n - k by omega]
        have hA1_5 : st5.data.regs.get .a1 = pB + BitVec.ofNat 32 (n - k) := by
          have h := (hM5.2.1 .a1).1
          simp [cr5, cr4, CryptoRegsV2.get_set, RVal.eval] at h
          rw [h, show idx + 1 = n - k by omega]
        have hA2_5 : st5.data.regs.get .a2 = BitVec.ofNat 32 k := by
          have h := (hM5.2.1 .a2).1; simpa [cr5, CryptoRegsV2.get_set, RVal.eval] using h
        obtain ⟨nRest, stEnd, hRest, hPcE, hRaE, hIffE, hAbiE, hMemE⟩ :=
          ih ⟨st5.data, p384Pc64 PC_MEMCMP⟩ (by omega) rfl hRa5 hA0_5 hA1_5 hA2_5 hAbi5 hM5.2.2
        refine ⟨1 + 5 + 1 + nRest, stEnd, ((hBr.trans hP5).trans hBr5).trans hRest,
          hPcE, hRaE, ?_, hAbiE, hMemE⟩
        rw [hIffE]
        constructor
        · intro hall i hi1 hi2
          by_cases he : i = idx
          · subst he; exact hEqB
          · exact hall i (by omega) hi2
        · intro hall i hi1 hi2; exact hall i (by omega) hi2
      · have hNeV : vA ≠ vB := by
          intro hEqV
          have hNat := congrArg BitVec.toNat hEqV
          have hALt : (bsA idx).toBitVec.toNat < 2 ^ 32 :=
            Nat.lt_trans (bsA idx).toBitVec.isLt (by decide)
          have hBLt : (bsB idx).toBitVec.toNat < 2 ^ 32 :=
            Nat.lt_trans (bsB idx).toBitVec.isLt (by decide)
          simp only [vA, vB, BitVec.zeroExtend, BitVec.toNat_setWidth] at hNat
          rw [Nat.mod_eq_of_lt hALt, Nat.mod_eq_of_lt hBLt] at hNat
          exact hEqB (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
        rw [beq_false_of_ne hNeV] at hBr5; dsimp only [ite_false] at hBr5
        let csSub : P384SymState := ⟨0x60091058#32, CryptoRegsV2.ofRegFile st5.data.regs, mK⟩
        have hMSub : csSub.Matches frame ⟨st5.data, p384Pc64 0x60091058#32⟩ :=
          ⟨rfl, p384RegsAgree_ofRegFile _ _, hM5.2.2⟩
        have hSSub : p384SymStep csSub = some ⟨0x6009105c#32,
            (CryptoRegsV2.ofRegFile st5.data.regs).set .a0 (.val (vA - vB)), mK⟩ := by
          rw [p384SymStep_at 0x60091058#32 4 (.SUB .a0 .a3 .a4)]
          simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RVal.eval, hA3_5, hA4_5]
        obtain ⟨st6, hP6, hM6⟩ := p384SymStep_sound hMSub hSSub
        have hRa6 : st6.data.regs.get .ra = ra := by
          have h := (hM6.2.1 .ra).1
          simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa5] using h
        have hA0_6 : st6.data.regs.get .a0 = vA - vB := by
          have h := (hM6.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
        have hRet := p384Step_ret_at 0x6009105c#32 2 hM6.1 hRa6 hRaAl
        refine ⟨1 + 5 + 1 + 1 + 1, _, (((hBr.trans hP5).trans hBr5).trans hP6).trans hRet,
          rfl, hRa6, ?_, ?_, hM6.2.2⟩
        · have hSubNe : vA - vB ≠ 0#32 := by
            intro h0
            have hEq : vA = vB := by
              have h1 := congrArg (· + vB) h0
              simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
            exact hNeV hEq
          rw [hA0_6]
          constructor
          · intro h0; exact absurd h0 hSubNe
          · intro hall; exact absurd (hall idx (by omega) hIdxLt) hEqB
        · intro r hr; have h := (hM6.2.1 r).1
          rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h
          exact h.trans (hAbi5 r hr)
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hIff, hAbi1, hMem1⟩ :=
    hRec n st0 (Nat.le_refl n) hPc hRa (by simp [hA0]) (by simp [hA1]) hA2
      (P384AbiPreserved.refl _) (p384Mem2_matches hWrapA hWrapB hMem)
  refine ⟨steps, st1, hSt, hPc1, hRa1, ?_, hAbi1, p384Mem2_unmatch hMem1⟩
  rw [hIff]
  simp only [Nat.sub_self]
  exact ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩

/-! ## 2. `fe_ne` (`0x6009_1014`, 16 B stack) -/

/-- Exact RV32IMAC lifting of `<[u32; 12] as PartialEq>::ne` (`0x6009_1014`, 16 B stack). -/
theorem fe_ne_spec {st0 : MachineState 32} {ra sp pA pB : BitVec 32}
    {a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_NE)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 16 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pA) (hA1 : st0.data.regs.get .a1 = pB)
    (hWrapA : pA.toNat + 48 ≤ 2 ^ 32) (hWrapB : pB.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 4 wsSp ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = (if fe12Val a ≠ fe12Val b then 1#32 else 0#32) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 4 wsSp' ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)) := by
  let spB : BitVec 32 := sp - 16#32
  have hSpB : spB + 16#32 = sp := BitVec.sub_add_cancel sp 16#32
  have hSpBValid : (P384Region.word spB 4 wsSp).Valid := by
    have hSub : spB.toNat = sp.toNat - 16 := by
      dsimp only [spB]; rw [BitVec.toNat_sub_of_le hSpGe]; rfl
    exact ⟨by omega, by have := sp.isLt; omega⟩
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 spB 16#32)
  let m0 : P384Mem := { P384Mem.empty with r0 := .word spB 4 wsSp }
  have hM0 : (⟨PC_FE_NE, cr0, m0⟩ : P384SymState).Matches (fe12Sep pA a ⋆
  (fe12Sep pB b ⋆ frame)) st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs) .sp
      (.ptr 0 spB 16#32) rfl (by rw [hSp]; exact hSpB.symm),
      p384Mem1_matches hSpBValid hMem⟩
  let ws1 := fun j => if j == 3 then ra else wsSp j
  let crA := cr0.set .sp (.ptr 0 spB 0#32)
  let crB := crA.set .a2 (.val 48#32)
  let crC := crB.set .ra (.val 0x6009101c#32)
  let cr1 := crC.set .ra (.val 0x60091024#32)
  let m1 : P384Mem := { P384Mem.empty with r0 := .word spB 4 ws1 }
  have hRun5 : p384SymRun 5 ⟨PC_FE_NE, cr0, m0⟩ = some ⟨PC_MEMCMP, cr1, m1⟩ := by
    apply p384SymRun_step (cs1 := ⟨0x60091016#32, crA, m0⟩)
    · rw [p384SymStep_at PC_FE_NE 2 (.ADDI .sp .sp (.int64 (-16)))]
      simp [cr0, crA, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, PC_FE_NE]
    apply p384SymRun_step (cs1 := ⟨0x60091018#32, crA, m1⟩)
    · rw [p384SymStep_at 0x60091016#32 2 (.SW .ra ⟨.sp, .int64 12⟩)]
      simp [crA, cr0, m0, m1, ws1, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        p384Get_ofRegFile, P384Mem.get, P384Mem.set, RVal.eval, hRa]
    apply p384SymRun_step (cs1 := ⟨0x6009101c#32, crB, m1⟩)
    · rw [p384SymStep_at 0x60091018#32 4 (.ADDI .a2 .x0 (.int64 48))]
      simp [crA, crB, cr0, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RegFile.get_x0]
    apply p384SymRun_step (cs1 := ⟨0x60091020#32, crC, m1⟩)
    · rw [p384SymStep_at 0x6009101c#32 4 (.AUIPC .ra (.int64 0))]
      simp [crB, crC, p384SymOp, p384SymAlu]
    apply p384SymRun_step (cs1 := ⟨PC_MEMCMP, cr1, m1⟩)
    · rw [p384SymStep_at 0x60091020#32 4 (.JALR .ra .ra (.int64 40))]
      simp [crC, cr1, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, RVal.eval, PC_MEMCMP]
    exact p384SymRun_zero _
  obtain ⟨st1, hP1, hM1⟩ := p384SymRun_sound 5 hM0 hRun5
  have hMem1 : st1.data.dmem =⋆
      (P384Region.byte pA 48 (wordsToBytes (fe12Words a))).asSep ⋆
      ((P384Region.byte pB 48 (wordsToBytes (fe12Words b))).asSep ⋆
        ((P384Region.word spB 4 ws1).asSep ⋆ frame)) := by
    have h := p384Mem1_unmatch hM1.2.2
    rw [fe12Sep_eq_bytes, fe12Sep_eq_bytes] at h
    rw [Std.ExtHashMap.sep_comm_l (P384Region.word spB 4 ws1).asSep _,
        Std.ExtHashMap.sep_comm_l (P384Region.word spB 4 ws1).asSep _] at h
    exact h
  have hRa1 : st1.data.regs.get .ra = 0x60091024#32 := by
    have h := (hM1.2.1 .ra).1; simpa [cr1, CryptoRegsV2.get_set, RVal.eval] using h
  have hA0_1 : st1.data.regs.get .a0 = pA := by
    have h := (hM1.2.1 .a0).1
    simpa [cr1, crC, crB, crA, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA0] using h
  have hA1_1 : st1.data.regs.get .a1 = pB := by
    have h := (hM1.2.1 .a1).1
    simpa [cr1, crC, crB, crA, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA1] using h
  have hA2_1 : st1.data.regs.get .a2 = 48#32 := by
    have h := (hM1.2.1 .a2).1; simpa [cr1, crC, crB, CryptoRegsV2.get_set, RVal.eval] using h
  obtain ⟨nCmp, st2, hPCmp, hPc2, _, hCmpIff, hAbiCmp, hMem2⟩ :=
    memcmp_spec hM1.1 hRa1 (by decide) hA0_1 hA1_1 hA2_1 (by decide) hWrapA hWrapB hMem1
  have hMem2' : st2.data.dmem =⋆
      (P384Region.word spB 4 ws1).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)) := by
    rw [Std.ExtHashMap.sep_comm_l _ (P384Region.word spB 4 ws1).asSep,
        Std.ExtHashMap.sep_comm_l _ (P384Region.word spB 4 ws1).asSep,
        ← fe12Sep_eq_bytes, ← fe12Sep_eq_bytes] at hMem2
    exact hMem2
  have hSp2 : st2.data.regs.get .sp = spB := by
    have h1 := hAbiCmp .sp rfl
    have h2 := (hM1.2.1 .sp).1
    simp [cr1, crC, crB, crA, CryptoRegsV2.get_set, RVal.eval] at h2
    exact h1.trans h2
  let cr2 := (CryptoRegsV2.ofRegFile st2.data.regs).set .sp (.ptr 0 spB 0#32)
  have hM2 : (⟨0x60091024#32, cr2, m1⟩ : P384SymState).Matches
      (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)) st2 :=
    ⟨hPc2, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m1 st2.data.regs) .sp
      (.ptr 0 spB 0#32) rfl (by simpa [RVal.eval] using hSp2), p384Mem1_matches hSpBValid hMem2'⟩
  let resA0 : BitVec 32 := if (0#32 : BitVec 32).ult (st2.data.regs.get .a0) then 1#32 else 0#32
  let cr3a := cr2.set .a0 (.val resA0)
  let cr3b := cr3a.set .ra (.val ra)
  let cr3 := cr3b.set .sp (.ptr 0 spB 16#32)
  have hRun3 : p384SymRun 3 ⟨0x60091024#32, cr2, m1⟩ = some ⟨0x6009102c#32, cr3, m1⟩ := by
    apply p384SymRun_step (cs1 := ⟨0x60091028#32, cr3a, m1⟩)
    · rw [p384SymStep_at 0x60091024#32 4 (.SLTU .a0 .x0 .a0)]
      simp [cr2, cr3a, resA0, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RegFile.get_x0, RVal.eval]
    apply p384SymRun_step (cs1 := ⟨0x6009102a#32, cr3b, m1⟩)
    · rw [p384SymStep_at 0x60091028#32 2 (.LW .ra ⟨.sp, .int64 12⟩)]
      simp [cr3a, cr3b, cr2, m1, ws1, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get]
    apply p384SymRun_step (cs1 := ⟨0x6009102c#32, cr3, m1⟩)
    · rw [p384SymStep_at 0x6009102a#32 2 (.ADDI .sp .sp (.int64 16))]
      simp [cr3b, cr3, cr3a, cr2, p384SymOp, p384SymAlu, CryptoRegsV2.get_set]
    exact p384SymRun_zero _
  obtain ⟨st3, hP3, hM3⟩ := p384SymRun_sound 3 hM2 hRun3
  have hRa3 : st3.data.regs.get .ra = ra := by
    have h := (hM3.2.1 .ra).1; simpa [cr3, cr3b, CryptoRegsV2.get_set, RVal.eval] using h
  have hRet := p384Step_ret_at 0x6009102c#32 2 hM3.1 hRa3 hRaAl
  refine ⟨5 + nCmp + 3 + 1, _, ws1, ((hP1.trans hPCmp).trans hP3).trans hRet,
    rfl, hRa3, ?_, ?_, p384Mem1_unmatch hM3.2.2⟩
  · have hA0_3 : st3.data.regs.get .a0 = resA0 := by
      have h := (hM3.2.1 .a0).1; simpa [cr3, cr3b, cr3a, CryptoRegsV2.get_set, RVal.eval] using h
    rw [hA0_3]
    dsimp only [resA0]
    by_cases hEq : fe12Val a = fe12Val b
    · have hFeEq : a = b := fe12Val_injective hEq
      subst hFeEq
      have h0 : st2.data.regs.get .a0 = 0#32 := hCmpIff.mpr (fun _ _ => rfl)
      simp [h0]
    · have hNe0 : st2.data.regs.get .a0 ≠ 0#32 := fun h0 =>
        hEq (congrArg fe12Val (fe12Words_inj (hCmpIff.mp h0)))
      have hUlt : (0#32 : BitVec 32).ult (st2.data.regs.get .a0) = true := by
        rw [BitVec.ult]
        have hPos : 0 < (st2.data.regs.get .a0).toNat := by
          cases hN : (st2.data.regs.get .a0).toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq hN) hNe0
          | succ _ => exact Nat.succ_pos _
        simp [hPos]
      simp [hEq, hUlt]
  · intro r hr
    have h := (hM3.2.1 r).1
    by_cases hsp : r = .sp
    · subst hsp
      simp [cr3, CryptoRegsV2.get_set, RVal.eval] at h
      rw [h, hSpB, hSp]
    · have hC := hAbiCmp r hr
      have h1 := (hM1.2.1 r).1
      have hNeSp : Reg.sp ≠ r := Ne.symm hsp
      dsimp only [cr3, cr3b, cr3a, cr2] at h
      rw [CryptoRegsV2.get_set] at h; simp only [hNeSp, false_and, ↓reduceIte] at h
      repeat rw [p384Regs_get_set_callee rfl hr] at h
      rw [CryptoRegsV2.get_set] at h; simp only [hNeSp, false_and, ↓reduceIte] at h
      rw [p384Get_ofRegFile] at h
      dsimp only [cr1, crC, crB, crA, cr0] at h1
      repeat rw [p384Regs_get_set_callee rfl hr] at h1
      rw [CryptoRegsV2.get_set] at h1; simp only [hNeSp, false_and, ↓reduceIte] at h1
      rw [CryptoRegsV2.get_set] at h1; simp only [hNeSp, false_and, ↓reduceIte] at h1
      rw [p384Get_ofRegFile] at h1
      exact h.trans (hC.trans h1)

/-! ## 3. `is_zero` (`0x6009_0b7e`, 0 B stack) -/

/-- Exact RV32IMAC lifting of `is_zero` (`0x6009_0b7e`, 0 B stack). -/
theorem is_zero_spec {st0 : MachineState 32} {ra pA : BitVec 32}
    {a : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_IS_ZERO)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = pA)
    (hAl : pA.toNat % 4 = 0) (hWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ fe12Sep pA a ⋆ frame) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = (if fe12Val a = 0 then 1#32 else 0#32) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ fe12Sep pA a ⋆ frame := by
  let mK : P384Mem := { P384Mem.empty with r0 := .word pA 12 (fe12Words a) }
  have hMemK0 : mK.Matches frame st0.data.dmem := p384Mem1_matches ⟨hAl, hWrap⟩ hMem
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr0a := cr0.set .a1 (.val 0#32)
  let cr1 := cr0a.set .a2 (.val 48#32)
  have hM0 : (⟨PC_IS_ZERO, cr0, mK⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_ofRegFile _ _, hMemK0⟩
  have hRun2 : p384SymRun 2 ⟨PC_IS_ZERO, cr0, mK⟩ = some ⟨0x60090b84#32, cr1, mK⟩ := by
    apply p384SymRun_step (cs1 := ⟨0x60090b80#32, cr0a, mK⟩)
    · rw [p384SymStep_at PC_IS_ZERO 2 (.ADDI .a1 .x0 (.int64 0))]
      simp [cr0, cr0a, p384SymOp, p384SymAlu, p384Get_ofRegFile, RegFile.get_x0, PC_IS_ZERO]
    apply p384SymRun_step (cs1 := ⟨0x60090b84#32, cr1, mK⟩)
    · rw [p384SymStep_at 0x60090b80#32 4 (.ADDI .a2 .x0 (.int64 48))]
      simp [cr0a, cr1, cr0, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RegFile.get_x0]
    exact p384SymRun_zero _
  obtain ⟨st1, hP1, hM1⟩ := p384SymRun_sound 2 hM0 hRun2
  have hA2_1 : st1.data.regs.get .a2 = 48#32 := by
    have h := (hM1.2.1 .a2).1; simpa [cr1, CryptoRegsV2.get_set, RVal.eval] using h
  have hBr0 := p384Step_beq_at 0x60090b84#32 2 .a2 .x0 12 hM1.1
  rw [hA2_1, RegFile.get_x0] at hBr0
  simp only [show (48#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBr0
  have hAccZero : ∀ k, (accOr a k = 0#32) ↔ (∀ i < k, fe12Words a i = 0#32) := by
    intro k
    induction k with
    | zero => simp [accOr]
    | succ j ih =>
      simp only [accOr, bv32_or_eq_zero_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases he : i = j
        · subst he; exact h2
        · exact h1 i (by omega)
      · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x60090b90#32 else 0x60090b86#32) ∧
    st.data.regs.get .ra = ra ∧
    st.data.regs.get .a0 = pA + BitVec.ofNat 32 (4 * (12 - rem)) ∧
    st.data.regs.get .a1 = accOr a (12 - rem) ∧
    st.data.regs.get .a2 = BitVec.ofNat 32 (4 * rem) ∧
    P384AbiPreserved st0.data.regs st.data.regs ∧
    mK.Matches frame st.data.dmem
  have hInit : I 12 ⟨st1.data, p384Pc64 0x60090b86#32⟩ := by
    refine ⟨Nat.le_refl _, rfl, ?_, ?_, ?_, hA2_1, ?_, hM1.2.2⟩
    · have h := (hM1.2.1 .ra).1
      simpa [cr1, cr0a, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa] using h
    · have h := (hM1.2.1 .a0).1
      simpa [cr1, cr0a, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA0] using h
    · have h := (hM1.2.1 .a1).1; simpa [cr1, cr0a, CryptoRegsV2.get_set, RVal.eval, accOr] using h
    · intro r hr; have h := (hM1.2.1 r).1
      dsimp only [cr1, cr0a, cr0] at h
      repeat rw [p384Regs_get_set_callee rfl hr] at h
      rw [p384Get_ofRegFile] at h
      exact h
  have hLoopStep : ∀ k st, I (k + 1) st → ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hRaK, hA0K, hA1K, hA2K, hAbiK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090b86#32 := by simpa using hPcK
    let idx := 12 - (k + 1)
    have hOffMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hOffAl : (4 * idx) % 4 = 0 := by omega
    have hOffBnd : 4 * idx + 4 ≤ 48 := by omega
    have hOffDiv : (4 * idx) / 4 = idx := by omega
    have hSub4 : BitVec.ofNat 32 (4 * (k + 1)) + 4294967292#32 = BitVec.ofNat 32 (4 * k) :=
      bv32_ofNat_sub_four (by omega)
    let crK := (CryptoRegsV2.ofRegFile st.data.regs).set .a0
      (.ptr 0 pA (BitVec.ofNat 32 (4 * idx)))
    have hMK : (⟨0x60090b86#32, crK, mK⟩ : P384SymState).Matches frame st :=
      ⟨hPcK', p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK st.data.regs) .a0
        (.ptr 0 pA (BitVec.ofNat 32 (4 * idx))) rfl hA0K, hMemK⟩
    let cr1' := crK.set .a3 (.val (fe12Words a idx))
    let cr2' := cr1'.set .a0 (.ptr 0 pA (BitVec.ofNat 32 (4 * (idx + 1))))
    let cr3' := cr2'.set .a1 (.val (accOr a idx ||| fe12Words a idx))
    let cr4 := cr3'.set .a2 (.val (BitVec.ofNat 32 (4 * k)))
    have hRun4 : p384SymRun 4 ⟨0x60090b86#32, crK, mK⟩ = some ⟨0x60090b8e#32, cr4, mK⟩ := by
      apply p384SymRun_step (cs1 := ⟨0x60090b88#32, cr1', mK⟩)
      · rw [p384SymStep_at 0x60090b86#32 2 (.LW .a3 ⟨.a0, .int64 0⟩)]
        simp [crK, cr1', mK, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set, P384Mem.get,
          hOffMod, hOffAl, hOffBnd, hOffDiv]
      apply p384SymRun_step (cs1 := ⟨0x60090b8a#32, cr2', mK⟩)
      · rw [p384SymStep_at 0x60090b88#32 2 (.ADDI .a0 .a0 (.int64 4))]
        simp [cr1', cr2', crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, bv32_ofNat_add_four]
      apply p384SymRun_step (cs1 := ⟨0x60090b8c#32, cr3', mK⟩)
      · rw [p384SymStep_at 0x60090b8a#32 2 (.OR .a1 .a1 .a3)]
        simp [cr2', cr3', cr1', crK, idx, p384SymOp, p384SymAlu, CryptoRegsV2.get_set,
          p384Get_ofRegFile, RVal.eval, hA1K]
      apply p384SymRun_step (cs1 := ⟨0x60090b8e#32, cr4, mK⟩)
      · rw [p384SymStep_at 0x60090b8c#32 2 (.ADDI .a2 .a2 (.int64 (-4)))]
        simp [cr3', cr4, cr2', cr1', crK, p384SymOp, p384SymAlu, CryptoRegsV2.get_set,
          p384Get_ofRegFile, hA2K, hSub4]
      exact p384SymRun_zero _
    obtain ⟨st4, hP4, hM4⟩ := p384SymRun_sound 4 hMK hRun4
    have hA2_4 : st4.data.regs.get .a2 = BitVec.ofNat 32 (4 * k) := by
      have h := (hM4.2.1 .a2).1; simpa [cr4, CryptoRegsV2.get_set, RVal.eval] using h
    have hBr4 := p384Step_bne_at 0x60090b8e#32 2 .a2 .x0 (-8) hM4.1
    rw [hA2_4, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBr4
    have hNextPc : (if (4 * k != 0) = true then 0x60090b8e#32 + (-8 : Int64).toBitVec.setWidth 32
        else 0x60090b8e#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x60090b90#32 else 0x60090b86#32) := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · have h4k : 4 * k ≠ 0 := by omega
        simp [hk0, h4k]
    rw [hNextPc] at hBr4
    refine ⟨4 + 1, _, hP4.trans hBr4, by omega, rfl, ?_, ?_, ?_, hA2_4, ?_, hM4.2.2⟩
    · have h := (hM4.2.1 .ra).1
      simpa [cr4, cr3', cr2', cr1', crK, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RVal.eval, hRaK] using h
    · have h := (hM4.2.1 .a0).1
      simp [cr4, cr3', cr2', CryptoRegsV2.get_set, RVal.eval] at h
      rw [h, show idx + 1 = 12 - k by omega]
    · have h := (hM4.2.1 .a1).1
      simp [cr4, cr3', CryptoRegsV2.get_set, RVal.eval] at h
      rw [h, show 12 - k = idx + 1 by omega]; rfl
    · intro r hr; have h := (hM4.2.1 r).1
      dsimp only [cr4, cr3', cr2', cr1', crK] at h
      repeat rw [p384Regs_get_set_callee rfl hr] at h
      rw [p384Get_ofRegFile] at h
      exact h.trans (hAbiK r hr)
  obtain ⟨nLoop, stEnd, hLoop, ⟨_, hPcEnd, hRaEnd, _, hA1End, _, hAbiEnd, hMemEnd⟩⟩ :=
    p384Loop_ind I hLoopStep 12 _ hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPcEnd hA1End
  let csEnd : P384SymState := ⟨0x60090b90#32, CryptoRegsV2.ofRegFile stEnd.data.regs, mK⟩
  have hMEnd : csEnd.Matches frame stEnd := ⟨hPcEnd, p384RegsAgree_ofRegFile _ _, hMemEnd⟩
  have hSEnd : p384SymStep csEnd = some ⟨0x60090b94#32,
      (CryptoRegsV2.ofRegFile stEnd.data.regs).set .a0
        (.val (if (accOr a 12).ult 1#32 then 1#32 else 0#32)), mK⟩ := by
    rw [p384SymStep_at 0x60090b90#32 4 (.SLTIU .a0 .a1 (.int64 1))]
    simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RVal.eval, hA1End]
  obtain ⟨stFin, hPFin, hMFin⟩ := p384SymStep_sound hMEnd hSEnd
  have hRaFin : stFin.data.regs.get .ra = ra := by
    have h := (hMFin.2.1 .ra).1
    simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaEnd] using h
  have hRet := p384Step_ret_at 0x60090b94#32 2 hMFin.1 hRaFin hRaAl
  refine ⟨2 + 1 + nLoop + 1 + 1, _, (((hP1.trans hBr0).trans hLoop).trans hPFin).trans hRet,
    rfl, hRaFin, ?_, ?_, p384Mem1_unmatch hMFin.2.2⟩
  · have hA0F : stFin.data.regs.get .a0 = (if (accOr a 12).ult 1#32 then 1#32 else 0#32) := by
      have h := (hMFin.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
    rw [hA0F]
    have hUlt0 : (accOr a 12).ult 1#32 = true ↔ accOr a 12 = 0#32 := by
      rw [BitVec.ult]
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1, decide_eq_true_eq]
      constructor
      · intro h
        have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
        exact BitVec.eq_of_toNat_eq (by omega)
      · intro h; rw [h]; decide
    have hVal0 : fe12Val a = 0 ↔ ∀ i < 12, fe12Words a i = 0#32 := by
      constructor
      · intro h0 i hi
        have hEq : a = ZERO_FE := fe12Val_injective (by rw [h0, fe12Val_ZERO])
        subst hEq; simp [fe12Words, hi, ZERO_FE, fe12OfNat]
      · intro hall
        have hEq : a = ZERO_FE := by
          funext ⟨i, hi⟩
          have h := hall i hi
          simp only [fe12Words, hi, ↓reduceDIte] at h
          simpa [ZERO_FE, fe12OfNat] using h
        rw [hEq, fe12Val_ZERO]
    by_cases hz : fe12Val a = 0
    · have h1 : (accOr a 12).ult 1#32 = true := hUlt0.mpr ((hAccZero 12).mpr (hVal0.mp hz))
      simp [hz, h1]
    · have h0 : (accOr a 12).ult 1#32 = false := by
        cases hc : (accOr a 12).ult 1#32 with
        | false => rfl
        | true => exact absurd (hVal0.mpr ((hAccZero 12).mp (hUlt0.mp hc))) hz
      simp [hz, h0]
  · intro r hr; have h := (hMFin.2.1 r).1
    rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h
    exact h.trans (hAbiEnd r hr)

/-! ## 4. `ge` (`0x6009_07d0`, 0 B stack) -/

private theorem limbsVal_ge_succ_eq {f g : Nat → BitVec 32} {k : Nat} (h : f k = g k) :
    limbsVal g (k + 1) ≤ limbsVal f (k + 1) ↔ limbsVal g k ≤ limbsVal f k := by
  simp only [limbsVal, h]
  omega

private theorem limbsVal_ge_succ_ne {f g : Nat → BitVec 32} {k : Nat} (h : f k ≠ g k) :
    limbsVal g (k + 1) ≤ limbsVal f (k + 1) ↔ (g k).toNat < (f k).toNat := by
  have h1 := limbsVal_lt f k
  have h2 := limbsVal_lt g k
  have hne : (f k).toNat ≠ (g k).toNat := fun he => h (BitVec.eq_of_toNat_eq he)
  simp only [limbsVal]
  constructor
  · intro hle
    rcases Nat.lt_or_ge (g k).toNat (f k).toNat with hlt | hge
    · exact hlt
    · have hgt : (f k).toNat + 1 ≤ (g k).toNat := by omega
      have hmul := Nat.mul_le_mul_right (2 ^ (32 * k)) hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  · intro hlt
    have hge : (g k).toNat + 1 ≤ (f k).toNat := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ (32 * k)) hge
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Exact RV32IMAC lifting of `ge` (`0x6009_07d0`, 0 B stack). -/
theorem ge_spec {st0 : MachineState 32} {ra pA pB : BitVec 32}
    {a b : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_GE)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = pA) (hA1 : st0.data.regs.get .a1 = pB)
    (hAlA : pA.toNat % 4 = 0) (hWrapA : pA.toNat + 48 ≤ 2 ^ 32)
    (hAlB : pB.toNat % 4 = 0) (hWrapB : pB.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = (if fe12Val b ≤ fe12Val a then 1#32 else 0#32) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame) := by
  let mK : P384Mem := { P384Mem.empty with
    r0 := .word pA 12 (fe12Words a), r1 := .word pB 12 (fe12Words b) }
  have hMemK0 : mK.Matches frame st0.data.dmem :=
    p384Mem2_matches ⟨hAlA, hWrapA⟩ ⟨hAlB, hWrapB⟩ hMem
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr0a := cr0.set .a2 (.val (pA + 44#32))
  let cr0b := cr0a.set .a1 (.val (pB + 44#32))
  let cr1 := cr0b.set .a0 (.val (-BitVec.ofNat 32 13))
  have hM0 : (⟨PC_GE, cr0, mK⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_ofRegFile _ _, hMemK0⟩
  have hRun3 : p384SymRun 3 ⟨PC_GE, cr0, mK⟩ = some ⟨0x600907da#32, cr1, mK⟩ := by
    apply p384SymRun_step (cs1 := ⟨0x600907d4#32, cr0a, mK⟩)
    · rw [p384SymStep_at PC_GE 4 (.ADDI .a2 .a0 (.int64 44))]
      simp [cr0, cr0a, p384SymOp, p384SymAlu, p384Get_ofRegFile, hA0, PC_GE]
    apply p384SymRun_step (cs1 := ⟨0x600907d8#32, cr0b, mK⟩)
    · rw [p384SymStep_at 0x600907d4#32 4 (.ADDI .a1 .a1 (.int64 44))]
      simp [cr0a, cr0b, cr0, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile, hA1]
    apply p384SymRun_step (cs1 := ⟨0x600907da#32, cr1, mK⟩)
    · rw [p384SymStep_at 0x600907d8#32 2 (.ADDI .a0 .x0 (.int64 (-13)))]
      simp [cr0b, cr1, cr0a, cr0, p384SymOp, p384SymAlu, CryptoRegsV2.get_set, p384Get_ofRegFile,
        RegFile.get_x0]
    exact p384SymRun_zero _
  obtain ⟨st1, hP1, hM1⟩ := p384SymRun_sound 3 hM0 hRun3
  have hRec : ∀ (rem : Nat) (st : MachineState 32),
      rem ≤ 12 →
      st.pc = p384Pc64 0x600907da#32 →
      st.data.regs.get .ra = ra →
      st.data.regs.get .a0 = -BitVec.ofNat 32 (rem + 1) →
      (rem > 0 → st.data.regs.get .a2 = pA + BitVec.ofNat 32 (4 * (rem - 1))) →
      (rem > 0 → st.data.regs.get .a1 = pB + BitVec.ofNat 32 (4 * (rem - 1))) →
      P384AbiPreserved st0.data.regs st.data.regs →
      mK.Matches frame st.data.dmem →
      ∃ steps stEnd, P384SafeSteps steps st stEnd ∧
        stEnd.pc = p384Pc64 ra ∧
        stEnd.data.regs.get .ra = ra ∧
        stEnd.data.regs.get .a0 =
          (if limbsVal (fe12Words b) rem ≤ limbsVal (fe12Words a) rem then 1#32 else 0#32) ∧
        P384AbiPreserved st0.data.regs stEnd.data.regs ∧
        mK.Matches frame stEnd.data.dmem := by
    intro rem
    induction rem with
    | zero =>
      intro st _ hPcK hRaK hA0K _ _ hAbiK hMemK
      let csA : P384SymState := ⟨0x600907da#32, CryptoRegsV2.ofRegFile st.data.regs, mK⟩
      have hMA : csA.Matches frame st := ⟨hPcK, p384RegsAgree_ofRegFile _ _, hMemK⟩
      have hS1 : p384SymStep csA = some ⟨0x600907dc#32,
          (CryptoRegsV2.ofRegFile st.data.regs).set .a0 (.val 0#32), mK⟩ := by
        rw [p384SymStep_at 0x600907da#32 2 (.ADDI .a0 .a0 (.int64 1))]
        simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, hA0K]
      obtain ⟨stA, hPA, hMA'⟩ := p384SymStep_sound hMA hS1
      have hA0A : stA.data.regs.get .a0 = 0#32 := by
        have h := (hMA'.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
      have hRaA : stA.data.regs.get .ra = ra := by
        have h := (hMA'.2.1 .ra).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaK] using h
      have hBr := p384Step_beq_at 0x600907dc#32 2 .a0 .x0 20 hMA'.1
      rw [hA0A, RegFile.get_x0] at hBr; simp only [beq_self_eq_true, ↓reduceIte] at hBr
      let csB : P384SymState := ⟨0x600907f0#32, CryptoRegsV2.ofRegFile stA.data.regs, mK⟩
      have hMB : csB.Matches frame ⟨stA.data, p384Pc64 0x600907f0#32⟩ :=
        ⟨rfl, p384RegsAgree_ofRegFile _ _, hMA'.2.2⟩
      have hS2 : p384SymStep csB = some ⟨0x600907f2#32,
          (CryptoRegsV2.ofRegFile stA.data.regs).set .a0 (.val 1#32), mK⟩ := by
        rw [p384SymStep_at 0x600907f0#32 2 (.ADDI .a0 .x0 (.int64 1))]
        simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RegFile.get_x0]
      obtain ⟨stB, hPB, hMB'⟩ := p384SymStep_sound hMB hS2
      have hRaB : stB.data.regs.get .ra = ra := by
        have h := (hMB'.2.1 .ra).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaA] using h
      have hA0B : stB.data.regs.get .a0 = 1#32 := by
        have h := (hMB'.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
      have hRet := p384Step_ret_at 0x600907f2#32 2 hMB'.1 hRaB hRaAl
      refine ⟨1 + 1 + 1 + 1, _, ((hPA.trans hBr).trans hPB).trans hRet, rfl, hRaB, ?_, ?_, hMB'.2.2⟩
      · simp [hA0B, limbsVal]
      · intro r hr
        have h := (hMB'.2.1 r).1
        have h1' := (hMA'.2.1 r).1
        rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h h1'
        exact h.trans (h1'.trans (hAbiK r hr))
    | succ k ih =>
      intro st hLe hPcK hRaK hA0K hA2K hA1K hAbiK hMemK
      have hA2K' : st.data.regs.get .a2 = pA + BitVec.ofNat 32 (4 * k) := hA2K (Nat.succ_pos k)
      have hA1K' : st.data.regs.get .a1 = pB + BitVec.ofNat 32 (4 * k) := hA1K (Nat.succ_pos k)
      let csA : P384SymState := ⟨0x600907da#32, CryptoRegsV2.ofRegFile st.data.regs, mK⟩
      have hMA : csA.Matches frame st := ⟨hPcK, p384RegsAgree_ofRegFile _ _, hMemK⟩
      have hAdd1 : -BitVec.ofNat 32 (k + 2) + 1#32 = -BitVec.ofNat 32 (k + 1) :=
        bv32_neg_ofNat_add_one (k + 1) (by omega)
      have hS1 : p384SymStep csA = some ⟨0x600907dc#32,
          (CryptoRegsV2.ofRegFile st.data.regs).set .a0 (.val (-BitVec.ofNat 32 (k + 1))), mK⟩ := by
        rw [p384SymStep_at 0x600907da#32 2 (.ADDI .a0 .a0 (.int64 1))]
        simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, hA0K, hAdd1]
      obtain ⟨stA, hPA, hMA'⟩ := p384SymStep_sound hMA hS1
      have hA0A : stA.data.regs.get .a0 = -BitVec.ofNat 32 (k + 1) := by
        have h := (hMA'.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
      have hA2A : stA.data.regs.get .a2 = pA + BitVec.ofNat 32 (4 * k) := by
        have h := (hMA'.2.1 .a2).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA2K'] using h
      have hA1A : stA.data.regs.get .a1 = pB + BitVec.ofNat 32 (4 * k) := by
        have h := (hMA'.2.1 .a1).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA1K'] using h
      have hRaA : stA.data.regs.get .ra = ra := by
        have h := (hMA'.2.1 .ra).1
        simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaK] using h
      have hBr := p384Step_beq_at 0x600907dc#32 2 .a0 .x0 20 hMA'.1
      rw [hA0A, RegFile.get_x0, bv32_neg_ofNat_ne_zero k (by omega)] at hBr
      dsimp only [ite_false] at hBr
      have hOffMod : (4 * k) % 4294967296 = 4 * k := Nat.mod_eq_of_lt (by omega)
      have hOffAl : (4 * k) % 4 = 0 := by omega
      have hOffBnd : 4 * k + 4 ≤ 48 := by omega
      have hOffDiv : (4 * k) / 4 = k := by omega
      let crB := ((CryptoRegsV2.ofRegFile stA.data.regs).set .a2
        (.ptr 0 pA (BitVec.ofNat 32 (4 * k)))).set .a1 (.ptr 1 pB (BitVec.ofNat 32 (4 * k)))
      have hMB : (⟨0x600907de#32, crB, mK⟩ : P384SymState).Matches frame
          ⟨stA.data, p384Pc64 0x600907de#32⟩ :=
        ⟨rfl, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mK stA.data.regs)
          .a2 (.ptr 0 pA (BitVec.ofNat 32 (4 * k))) rfl hA2A)
          .a1 (.ptr 1 pB (BitVec.ofNat 32 (4 * k))) rfl hA1A, hMA'.2.2⟩
      let offPrev : BitVec 32 := BitVec.ofNat 32 (4 * k) + 4294967292#32
      let crB1 := crB.set .a3 (.val (fe12Words a k))
      let crB2 := crB1.set .a4 (.val (fe12Words b k))
      let crB3 := crB2.set .a2 (.ptr 0 pA offPrev)
      let crC := crB3.set .a1 (.ptr 1 pB offPrev)
      have hRun4 : p384SymRun 4 ⟨0x600907de#32, crB, mK⟩ = some ⟨0x600907e6#32, crC, mK⟩ := by
        apply p384SymRun_step (cs1 := ⟨0x600907e0#32, crB1, mK⟩)
        · rw [p384SymStep_at 0x600907de#32 2 (.LW .a3 ⟨.a2, .int64 0⟩)]
          simp [crB, crB1, mK, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
        apply p384SymRun_step (cs1 := ⟨0x600907e2#32, crB2, mK⟩)
        · rw [p384SymStep_at 0x600907e0#32 2 (.LW .a4 ⟨.a1, .int64 0⟩)]
          simp [crB1, crB2, crB, mK, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
            P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
        apply p384SymRun_step (cs1 := ⟨0x600907e4#32, crB3, mK⟩)
        · rw [p384SymStep_at 0x600907e2#32 2 (.ADDI .a2 .a2 (.int64 (-4)))]
          simp [crB2, crB3, crB1, crB, offPrev, p384SymOp, p384SymAlu, CryptoRegsV2.get_set]
        apply p384SymRun_step (cs1 := ⟨0x600907e6#32, crC, mK⟩)
        · rw [p384SymStep_at 0x600907e4#32 2 (.ADDI .a1 .a1 (.int64 (-4)))]
          simp [crB3, crC, crB2, crB1, crB, offPrev, p384SymOp, p384SymAlu, CryptoRegsV2.get_set]
        exact p384SymRun_zero _
      obtain ⟨stC, hPC, hMC⟩ := p384SymRun_sound 4 hMB hRun4
      have hA3C : stC.data.regs.get .a3 = fe12Words a k := by
        have h := (hMC.2.1 .a3).1
        simpa [crC, crB3, crB2, crB1, CryptoRegsV2.get_set, RVal.eval] using h
      have hA4C : stC.data.regs.get .a4 = fe12Words b k := by
        have h := (hMC.2.1 .a4).1; simpa [crC, crB3, crB2, CryptoRegsV2.get_set, RVal.eval] using h
      have hRaC : stC.data.regs.get .ra = ra := by
        have h := (hMC.2.1 .ra).1
        simpa [crC, crB3, crB2, crB1, crB, CryptoRegsV2.get_set, p384Get_ofRegFile,
          RVal.eval, hRaA] using h
      have hAbiC : P384AbiPreserved st0.data.regs stC.data.regs := by
        intro r hr
        have h := (hMC.2.1 r).1
        have h1' := (hMA'.2.1 r).1
        dsimp only [crC, crB3, crB2, crB1, crB] at h
        repeat rw [p384Regs_get_set_callee rfl hr] at h
        rw [p384Get_ofRegFile] at h
        rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h1'
        exact h.trans (h1'.trans (hAbiK r hr))
      have hBrC := p384Step_beq_at 0x600907e6#32 4 .a3 .a4 (-12) hMC.1
      rw [hA3C, hA4C] at hBrC
      by_cases hEqW : fe12Words a k = fe12Words b k
      · rw [hEqW] at hBrC; simp only [beq_self_eq_true, ↓reduceIte] at hBrC
        have hA0C : stC.data.regs.get .a0 = -BitVec.ofNat 32 (k + 1) := by
          have h := (hMC.2.1 .a0).1
          simpa [crC, crB3, crB2, crB1, crB, CryptoRegsV2.get_set, p384Get_ofRegFile,
            RVal.eval, hA0A] using h
        have hPrevOff : k > 0 → offPrev = BitVec.ofNat 32 (4 * (k - 1)) := fun hkpos => by
          dsimp only [offPrev]
          have hk' : 4 * k = 4 * ((k - 1) + 1) := by omega
          rw [hk']
          exact bv32_ofNat_sub_four (by omega)
        obtain ⟨nRest, stEnd, hRest, hPcE, hRaE, hA0E, hAbiE, hMemE⟩ :=
          ih ⟨stC.data, p384Pc64 0x600907da#32⟩ (by omega) rfl hRaC hA0C
            (fun hk => by
              have h := (hMC.2.1 .a2).1
              simp [crC, crB3, CryptoRegsV2.get_set, RVal.eval] at h
              rw [h, hPrevOff hk])
            (fun hk => by
              have h := (hMC.2.1 .a1).1
              simp [crC, CryptoRegsV2.get_set, RVal.eval] at h
              rw [h, hPrevOff hk])
            hAbiC hMC.2.2
        refine ⟨1 + 1 + 4 + 1 + nRest, stEnd, (((hPA.trans hBr).trans hPC).trans hBrC).trans hRest,
          hPcE, hRaE, ?_, hAbiE, hMemE⟩
        simp only [hA0E, limbsVal_ge_succ_eq hEqW]
      · rw [beq_false_of_ne hEqW] at hBrC; dsimp only [ite_false] at hBrC
        let csS : P384SymState := ⟨0x600907ea#32, CryptoRegsV2.ofRegFile stC.data.regs, mK⟩
        have hMS : csS.Matches frame ⟨stC.data, p384Pc64 0x600907ea#32⟩ :=
          ⟨rfl, p384RegsAgree_ofRegFile _ _, hMC.2.2⟩
        have hSS : p384SymStep csS = some ⟨0x600907ee#32,
            (CryptoRegsV2.ofRegFile stC.data.regs).set .a0
              (.val (if (fe12Words b k).ult (fe12Words a k) then 1#32 else 0#32)), mK⟩ := by
          rw [p384SymStep_at 0x600907ea#32 4 (.SLTU .a0 .a4 .a3)]
          simp [p384SymOp, p384SymAlu, p384Get_ofRegFile, RVal.eval, hA3C, hA4C]
        obtain ⟨stD, hPD, hMD⟩ := p384SymStep_sound hMS hSS
        have hRaD : stD.data.regs.get .ra = ra := by
          have h := (hMD.2.1 .ra).1
          simpa [CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRaC] using h
        have hA0D : stD.data.regs.get .a0 =
            (if (fe12Words b k).ult (fe12Words a k) then 1#32 else 0#32) := by
          have h := (hMD.2.1 .a0).1; simpa [CryptoRegsV2.get_set, RVal.eval] using h
        have hRet := p384Step_ret_at 0x600907ee#32 2 hMD.1 hRaD hRaAl
        refine ⟨1 + 1 + 4 + 1 + 1 + 1, _,
          ((((hPA.trans hBr).trans hPC).trans hBrC).trans hPD).trans hRet,
          rfl, hRaD, ?_, ?_, hMD.2.2⟩
        · simp only [hA0D, limbsVal_ge_succ_ne hEqW, BitVec.ult, decide_eq_true_eq]
        · intro r hr; have h := (hMD.2.1 r).1
          rw [p384Regs_get_set_callee rfl hr, p384Get_ofRegFile] at h
          exact h.trans (hAbiC r hr)
  have hRa1 : st1.data.regs.get .ra = ra := by
    have h := (hM1.2.1 .ra).1
    simpa [cr1, cr0b, cr0a, cr0, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hRa] using h
  have hA0_1 : st1.data.regs.get .a0 = -BitVec.ofNat 32 13 := by
    have h := (hM1.2.1 .a0).1; simpa [cr1, CryptoRegsV2.get_set, RVal.eval] using h
  have hA2_1 : st1.data.regs.get .a2 = pA + 44#32 := by
    have h := (hM1.2.1 .a2).1; simpa [cr1, cr0b, cr0a, CryptoRegsV2.get_set, RVal.eval] using h
  have hA1_1 : st1.data.regs.get .a1 = pB + 44#32 := by
    have h := (hM1.2.1 .a1).1; simpa [cr1, cr0b, CryptoRegsV2.get_set, RVal.eval] using h
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := by
    intro r hr; have h := (hM1.2.1 r).1
    dsimp only [cr1, cr0b, cr0a, cr0] at h
    repeat rw [p384Regs_get_set_callee rfl hr] at h
    rw [p384Get_ofRegFile] at h
    exact h
  obtain ⟨nRec, stEnd, hRecSt, hPcE, hRaE, hA0E, hAbiE, hMemE⟩ :=
    hRec 12 st1 (Nat.le_refl 12) hM1.1 hRa1 hA0_1
      (fun _ => hA2_1) (fun _ => hA1_1) hAbi1 hM1.2.2
  exact ⟨3 + nRec, stEnd, hP1.trans hRecSt, hPcE, hRaE, hA0E, hAbiE, p384Mem2_unmatch hMemE⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
