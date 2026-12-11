module

public import Kraken.RISCV.OmniSemantics
import Kraken.RISCV.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser

public section

namespace Examples.RISCV.Straightline

def swap : Program := ⸨prog|
  xor a0, a0, a1
  xor a1, a0, a1
  xor a0, a0, a1⸩

theorem swap_correct_rv32 [WellFormedLayout swap] :
    FragmentSpec .rv32im swap (fun _ => True) fun s s' =>
      s'.regs.X10 = s.regs.X11 ∧ s'.regs.X11 = s.regs.X10 := by
  intro s _
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩
  · dsimp only
    rw [BitVec.xor_assoc X10 X11 X11, BitVec.xor_self, BitVec.xor_zero,
        BitVec.xor_comm X10 X11, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · dsimp only
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem swap_correct_rv64 [WellFormedLayout swap] :
    FragmentSpec .rv64im swap (fun _ => True) fun s s' =>
      s'.regs.X10 = s.regs.X11 ∧ s'.regs.X11 = s.regs.X10 := by
  intro s _
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩
  · dsimp only
    rw [BitVec.xor_assoc X10 X11 X11, BitVec.xor_self, BitVec.xor_zero,
        BitVec.xor_comm X10 X11, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · dsimp only
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def arithShift : Program := ⸨prog|
  addi a0, a1, 42
  slli a2, a0, 2
  sub a3, a2, a0⸩

theorem arithShift_correct_rv32 [WellFormedLayout arithShift] :
    FragmentSpec .rv32im arithShift (fun _ => True) fun s s' =>
      s'.regs.X13 = 3#32 * (s.regs.X11 + 42#32) := by
  intro s _
  kprologue arithShift with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_omega

theorem arithShift_correct_rv64 [WellFormedLayout arithShift] :
    FragmentSpec .rv64im arithShift (fun _ => True) fun s s' =>
      s'.regs.X13 = 3#64 * (s.regs.X11 + 42#64) := by
  intro s _
  kprologue arithShift with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_omega

/-- info: 'Examples.RISCV.Straightline.swap_correct_rv32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swap_correct_rv32

/-- info: 'Examples.RISCV.Straightline.swap_correct_rv64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swap_correct_rv64

/-- info: 'Examples.RISCV.Straightline.arithShift_correct_rv32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arithShift_correct_rv32

/-- info: 'Examples.RISCV.Straightline.arithShift_correct_rv64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arithShift_correct_rv64

end Examples.RISCV.Straightline
