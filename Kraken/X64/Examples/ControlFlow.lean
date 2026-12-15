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

theorem jnzNotTaken_correct (wf : WellFormedLayout jnzNotTaken := by unique) :
    FragmentSpec jnzNotTaken (fun _ => True) fun _ s' => s'.regs.rax = 2 := by
  intro s _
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

theorem jnzTaken_correct (wf : WellFormedLayout jnzTaken := by unique) :
    FragmentSpec jnzTaken (fun _ => True) fun _ s' => s'.regs.rax = 42 := by
  intro s _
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
