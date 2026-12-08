module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

public section

namespace Examples.X64.ControlFlow

def jnzNotTaken : Program := ⸨prog|
start:
  mov $1, %rax
  xor %rax, %rax
  jnz start
  mov $2, %rax⸩

theorem jnzNotTaken_correct [layout : WellFormedLayout jnzNotTaken] (s : MachineData) :
    Eventually (step1 jnzNotTaken.toExecutable)
      (fun s' =>
        s'.pc = jnzNotTaken.toExecutable.addrOf jnzNotTaken.length ∧ s'.data.regs.rax = 2)
      ⟨s, layout.start⟩ := by
  kprologue jnzNotTaken with s
  sym => kstep; tactic =>
  rename_i v _
  simp only [show (!(v == BitVec.zero 64)) = false by grind, Bool.false_eq_true, ↓reduceIte]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def jnzTaken : Program := ⸨prog|
  mov $2, %rax
loop:
  sub $1, %rax
  jnz loop
  mov $42, %rax⸩

theorem jnzTaken_correct [layout : WellFormedLayout jnzTaken] (s : MachineData) :
    Eventually (step1 jnzTaken.toExecutable)
      (fun s' => s'.pc = jnzTaken.toExecutable.addrOf jnzTaken.length ∧ s'.data.regs.rax = 42)
      ⟨s, layout.start⟩ := by
  kprologue jnzTaken with s
  sym => kstep; tactic =>
  rename_i v _
  simp only [show (!(v == BitVec.zero 64)) = true by grind, ↓reduceIte]
  sym => kstep; tactic =>
  rename_i v' _
  simp only [show (!(v' == BitVec.zero 64)) = false by grind, Bool.false_eq_true, ↓reduceIte]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end Examples.X64.ControlFlow
