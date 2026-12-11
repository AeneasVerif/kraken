module

public import Kraken.RISCV.Stack

/-!
# Procedures under the RISC-V integer calling convention (ILP32 / LP64)

Polymorphic over register width `w` (`32` for ILP32, `64` for LP64).

Reference: RISC-V Calling Convention (RISC-V ELF psABI Specification),
https://github.com/riscv-non-isa/riscv-elf-psabi-doc
-/

@[expose] public section

open Std.ExtHashMap
open Kraken.RISCV.Stack

namespace Kraken.RISCV.RVABI

/-- Unallocatable platform registers `gp` (`x3`) and `tp` (`x4`).
Under the RISC-V ELF psABI, procedures must not clobber `gp` or `tp`. -/
abbrev PlatformRegs {w : Nat} (t s : MachineData w) : Prop :=
  s.regs.X3 = t.regs.X3 ∧ s.regs.X4 = t.regs.X4

/-- Callee-saved general-purpose registers `s0`–`s11` (`x8`, `x9`, `x18`–`x27`).
`sp` (`x2`) and platform registers `gp` (`x3`), `tp` (`x4`) are tracked explicitly in `Ret`;
`ra` (`x1`), `t0`–`t6`, and `a0`–`a7` are caller-saved. -/
abbrev SavedRegs {w : Nat} (t s : MachineData w) : Prop :=
  s.regs.X8  = t.regs.X8  ∧ s.regs.X9  = t.regs.X9
  ∧ s.regs.X18 = t.regs.X18 ∧ s.regs.X19 = t.regs.X19
  ∧ s.regs.X20 = t.regs.X20 ∧ s.regs.X21 = t.regs.X21
  ∧ s.regs.X22 = t.regs.X22 ∧ s.regs.X23 = t.regs.X23
  ∧ s.regs.X24 = t.regs.X24 ∧ s.regs.X25 = t.regs.X25
  ∧ s.regs.X26 = t.regs.X26 ∧ s.regs.X27 = t.regs.X27

/-- A valid return address for `jalr` under `cfg`: bit 0 is clear, the address fits in `cfg.bits`
bits so `jalr`'s target calculation recovers `ra`, and bit 1 is also clear when `cfg.hasC = false`
(`IALIGN = 4`). -/
abbrev ValidRetAddr (cfg : Config) (ra : Int64) : Prop :=
  Int64.ofBitVec ((ra.toBitVec.setWidth cfg.bits &&& ~~~1#cfg.bits).zeroExtend 64) = ra
  ∧ (cfg.hasC = false → !ra.toBitVec.getLsbD 1)

theorem ValidRetAddr.tgt_getLsbD_one_eq_false {ra : Int64}
    (h : (!ra.toBitVec.getLsbD 1) = true) {w : Nat} (hw : 1 < w) (m : BitVec w) :
    (ra.toBitVec.setWidth w &&& m).getLsbD 1 = false := by
  have h1 : ra.toBitVec.getLsbD 1 = false := by simpa using h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hw, decide_true,
    Bool.true_and, h1, Bool.false_and]

/-- Conditions that hold on procedure entry directly after a `jal`/`jalr` call
(with `d` bytes of reserved stack). -/
abbrev Call (cfg : Config) (d : Nat) (R : Mem cfg.bits → Prop) (ra : Int64)
    (t : MachineData cfg.bits) : Prop :=
  EntryAligned t
  ∧ t.regs.get .ra = ra.toBitVec.setWidth cfg.bits
  ∧ ValidRetAddr cfg ra
  ∧ (t.dmem =⋆ Reserve d (t.regs.get .sp) ⋆ R)

/-- Conditions that hold immediately after returning to `ra` (where `t` was the state in `Call`).
Preserves `sp` (`x2`), platform registers `gp`/`tp` (`x3`/`x4`), callee-saved registers `s0`–`s11`,
and the caller's stack/memory frame. -/
abbrev Ret {w : Nat} (d : Nat) (R : Mem w → Prop) (_ra : Int64) (t s : MachineData w) : Prop :=
  s.regs.get .sp = t.regs.get .sp
  ∧ PlatformRegs t s
  ∧ SavedRegs t s
  ∧ (s.dmem =⋆ Reserve d (t.regs.get .sp) ⋆ R)

/-- Convenience definition for the first integer argument in `a0` (`x10`). The rest are `a1`–`a7`. -/
abbrev Arg0 {w : Nat} (t : MachineData w) (n : BitVec w) : Prop := t.regs.get .a0 = n

/-- Convenience definition for the first integer return value in `a0` (`x10`). The second is `a1`. -/
abbrev Ret0 {w : Nat} (s : MachineData w) (v : BitVec w) : Prop := s.regs.get .a0 = v

end Kraken.RISCV.RVABI
