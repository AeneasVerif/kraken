module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Semantics

open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser

private def kprologueTestProgram : Program := []
private def kprologueOtherProgram : Program := ⸨prog| mov $1, %rax ⸩
private def kstepLabelProgram : Program := ⸨prog|
start:
  mov $1, %rax
  mov $2, %rax
⸩
private def kstepJumpProgram : Program := ⸨prog|
  mov $1, %rax
  jmp done
  mov $99, %rax
done:
  mov $42, %rax
⸩
private def kstepShiftImmProgram : Program := ⸨prog|
  rol $13, %rax
  ror $7, %rax
  shl $3, %rax
  shr $5, %rax
  sar $2, %rax
  shld $11, %rbx, %rax
  shrd $17, %rbx, %rax
⸩
private def kstepShiftMaskedZeroProgram : Program := ⸨prog| shl $64, %rax ⸩
private def kstepShiftOneProgram : Program := ⸨prog| shl $1, %rax ⸩

-- The hygienic state alias must not capture an existing `ss`.
example [layout : Layout kprologueTestProgram] (P : Prop) (ss : Nat) (s : MachineData) (hP : P) :
    Eventually (step1 kprologueTestProgram.toExecutable) (fun _ => P) ⟨s, layout.start⟩ := by
  kprologue kprologueTestProgram with s
  have _ : Nat := ss
  have _ : UInt64 := r15
  have _ : RegZmms := zmms
  have _ : StatusFlags := flags
  have _ : DataMem := mem
  exact .done _ hP

/--
error: kprologue: refusing to shadow existing locals: rax
-/
#guard_msgs in
example [layout : Layout kprologueTestProgram] (rax : UInt64) (s : MachineData) :
    Eventually (step1 kprologueTestProgram.toExecutable) (fun _ => True) ⟨s, layout.start⟩ := by
  kprologue kprologueTestProgram with s

#guard_msgs (substring := true) in
/--
error: 'change' tactic failed
-/
example [layout : Layout kprologueTestProgram] [Layout kprologueOtherProgram] (s : MachineData) :
    Eventually (step1 kprologueTestProgram.toExecutable) (fun _ => True) ⟨s, layout.start⟩ := by
  kprologue kprologueOtherProgram with s

-- `kstep 1` skips leading zero-size `.label` directives and steps one instruction.
example [layout : WellFormedLayout kstepLabelProgram] (s : MachineData) :
    Eventually (step1 kstepLabelProgram.toExecutable)
      (fun s' => s'.pc = kstepLabelProgram.toExecutable.addrOf 2 ∧ s'.1.regs.rax = 1)
      ⟨s, layout.start⟩ := by
  kprologue kstepLabelProgram with s
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl⟩

-- `kstep` follows unconditional jumps to internal labels.
example [layout : WellFormedLayout kstepJumpProgram] (s : MachineData) :
    Eventually (step1 kstepJumpProgram.toExecutable)
      (fun s' => s'.pc = kstepJumpProgram.toExecutable.addrOf kstepJumpProgram.length ∧ s'.1.regs.rax = 42)
      ⟨s, layout.start⟩ := by
  kprologue kstepJumpProgram with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

-- `kstep` decides the zero-count and count-dependent flag conditions of shifts and rotates
-- with an immediate count.
example [layout : WellFormedLayout kstepShiftImmProgram] (s : MachineData) :
    Eventually (step1 kstepShiftImmProgram.toExecutable)
      (fun s' => s'.pc = kstepShiftImmProgram.toExecutable.addrOf kstepShiftImmProgram.length)
      ⟨s, layout.start⟩ := by
  kprologue kstepShiftImmProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

-- A 64-bit shift count of 64 is masked to 0, which leaves the register and the flags unchanged.
example [layout : WellFormedLayout kstepShiftMaskedZeroProgram] (s : MachineData) :
    Eventually (step1 kstepShiftMaskedZeroProgram.toExecutable)
      (fun s' => s'.pc = kstepShiftMaskedZeroProgram.toExecutable.addrOf 1 ∧
        s'.1.regs.rax = s.regs.rax ∧ s'.1.status = s.status)
      ⟨s, layout.start⟩ := by
  kprologue kstepShiftMaskedZeroProgram with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl, rfl⟩

-- A shift count of 1 defines the overflow flag.
example [layout : WellFormedLayout kstepShiftOneProgram] (s : MachineData) :
    Eventually (step1 kstepShiftOneProgram.toExecutable)
      (fun s' => s'.pc = kstepShiftOneProgram.toExecutable.addrOf 1 ∧
        s'.1.regs.rax.toBitVec = s.regs.rax.toBitVec <<< 1 ∧
        s'.1.status.of = (s'.1.regs.rax.toBitVec.msb != s.regs.rax.toBitVec.msb))
      ⟨s, layout.start⟩ := by
  kprologue kstepShiftOneProgram with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl, rfl⟩
