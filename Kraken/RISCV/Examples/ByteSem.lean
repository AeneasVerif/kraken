module

public import Kraken.RISCV.ByteSem

/-!
# Machine-code byte-fetching verification example (`ByteSem`)

Verifies a raw 8-byte RV32IM machine-code image encoding:
```asm
  addi a0, a0, 1   # 0x00150513
  ret              # 0x00008067 (jalr x0, 0(x1))
```
using `byteStep1_of_fetch32` to step through the fetched bytes and `byte_eventually_sound_at_ra`
to conclude that every operational `ByteSteps` trace reaching return address `ra` returns
`a0 + 1#32` with `dmem` preserved.
-/

open Kraken.RISCV

public section

namespace Examples.RISCV.ByteSem

/-- Raw little-endian RV32IM machine code for `addi a0, a0, 1; jalr x0, 0(x1)`. -/
def incImg : ByteArray :=
  ByteArray.mk #[
    0x13, 0x05, 0x15, 0x00, -- 0x00150513: addi x10, x10, 1
    0x67, 0x80, 0x00, 0x00  -- 0x00008067: jalr x0, 0(x1)
  ]

/-- Base address at which `incImg` is loaded. -/
def incBase : BitVec 32 := 0x1000#32

/-- Omnisemantic `Eventually` proof over `byteStep1` for `incImg`. -/
theorem incImg_eventually (d : MachineData 32) (ra : Int64)
    (hra : d.regs.X1 = ra.toBitVec.setWidth 32)
    (hra_bounds : ra.toUInt64.toNat < 2 ^ 32)
    (hra_align : ra.toUInt64.toNat % 4 = 0) :
    Eventually (byteStep1 .rv32im incImg incBase)
      (fun st' => st'.pc = ra ∧ st'.data.regs.X10 = d.regs.X10 + 1#32 ∧ st'.data.dmem = d.dmem)
      ⟨d, 0x1000⟩ := by
  refine Eventually.step _
    (fun st1 : MachineState 32 => st1 = ⟨{ d with regs := d.regs.set .x10 (d.regs.X10 + 1#32) }, 0x1004⟩)
    ?_ ?_
  · refine byteStep1_of_fetch32 (ins := ⟨.ADDI .x10 .x10 1⟩)
      (by dsimp [incImg, incBase]; decide)
      (by dsimp; decide)
      (by dsimp [incImg, incBase]; decide)
      (by dsimp [incImg, incBase]; decide) ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    simp only [Kraken.Effects.All, ConstExpr.interp!, RegFile.get, RegFile.set]
    rfl
  · rintro st1 rfl
    refine Eventually.step _
      (fun st2 : MachineState 32 =>
        st2.pc = ra ∧ st2.data.regs.X10 = d.regs.X10 + 1#32 ∧ st2.data.dmem = d.dmem)
      ?_ ?_
    · refine byteStep1_of_fetch32 (ins := ⟨.JALR .x0 .x1 0⟩)
        (by dsimp [incImg, incBase]; decide)
        (by dsimp; decide)
        (by dsimp [incImg, incBase]; decide)
        (by dsimp [incImg, incBase]; decide) ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      have hrv : ra.toBitVec.toNat = ra.toUInt64.toNat := rfl
      have hra_val : d.regs.X1.toNat = ra.toUInt64.toNat := by
        rw [hra, BitVec.toNat_setWidth, hrv, Nat.mod_eq_of_lt hra_bounds]
      have hbit0 : (d.regs.X1 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = d.regs.X1 := by
        have h0 : BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 := rfl
        rw [h0, BitVec.add_zero]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
        cases i with
        | zero =>
          have hlsb0 : d.regs.X1.getLsbD 0 = false := by
            rw [BitVec.getLsbD, Nat.testBit_zero, hra_val]
            simp only [decide_eq_false_iff_not]
            omega
          simpa [BitVec.getLsbD] using hlsb0
        | succ j =>
          have h1 : (1#32).getLsbD (j + 1) = false := by
            rw [BitVec.getLsbD, Nat.testBit_succ]
            simp
          simp [h1]
      have hlsb1 : d.regs.X1.getLsbD 1 = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hra_val]
        simp only [decide_eq_false_iff_not]
        omega
      have hpc : Int64.ofBitVec (BitVec.zeroExtend 64 d.regs.X1) = ra := by
        cases ra with
        | ofUInt64 u =>
          cases u with
          | ofBitVec bv =>
            congr 2
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hra_val]
            exact Nat.mod_eq_of_lt bv.isLt
      simp only [Config.rv32im, Config.bits, Config.ialign, Kraken.Effects.All, ConstExpr.interp!,
        RegFile.get, RegFile.set, hbit0, hlsb1, Bool.false_eq_true, ↓reduceIte, hpc]
      rw [← hra, hpc, hra_val, hra_align]
      simp only [↓reduceIte, Kraken.Effects.All, and_self]
    · intro st2 hst2
      exact Eventually.done _ hst2

/-- Operational soundness via `byte_eventually_sound_at_ra`: any `ByteSteps` execution of `incImg`
reaching an out-of-image return address `ra` produces `a0 + 1#32` and preserves `dmem`. -/
theorem incImg_sound_at_ra (d : MachineData 32) (ra : Int64)
    (hra : d.regs.X1 = ra.toBitVec.setWidth 32)
    (hra_bounds : ra.toUInt64.toNat < 2 ^ 32)
    (hra_align : ra.toUInt64.toNat % 4 = 0)
    (hout : ¬ pcInImage incBase incImg.size ra)
    (st' : MachineState 32)
    (hsteps : ByteSteps .rv32im incImg incBase ⟨d, 0x1000⟩ st')
    (hpc : st'.pc = ra) :
    st'.data.regs.X10 = d.regs.X10 + 1#32 ∧ st'.data.dmem = d.dmem :=
  byte_eventually_sound_at_ra hout (incImg_eventually d ra hra hra_bounds hra_align) hsteps hpc

/-- info: 'Examples.RISCV.ByteSem.incImg_sound_at_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incImg_sound_at_ra

end Examples.RISCV.ByteSem
