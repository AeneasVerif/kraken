module

import Kraken.Eval
import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Std.Tactic.BVDecide

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

public section

namespace Examples.X64.Straightline

def swap : Program := ⸨prog|
  xor %rbx, %rax
  xor %rax, %rbx
  xor %rbx, %rax⸩

theorem swap_correct (wf : WellFormedLayout swap := by unique) :
    FragmentSpec swap (fun _ => True) fun s s' =>
      s'.regs.rax = s.regs.rbx ∧ s'.regs.rbx = s.regs.rax := by
  intro s _
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat]
  bv_decide

def evalProg : Program := eval% ⸨prog|
start:
  mov $2, %rax
  dec %rax⸩

theorem evalProg_correct (wf : WellFormedLayout evalProg := by unique) :
    FragmentSpec evalProg (fun _ => True) fun _ s' => s'.regs.rax = 1 := by
  intro s _
  kprologue evalProg with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def leaSib : Program := ⸨prog|
  leaq -8(%rsp, %r9, 8), %rax⸩

theorem leaSib_correct (wf : WellFormedLayout leaSib := by unique) :
    FragmentSpec leaSib (fun _ => True) fun s s' =>
      s'.regs.rax = s.regs.rsp + s.regs.r9 * 8 - 8 := by
  intro s _
  kprologue leaSib with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [BitVec.ofInt_mul]
  grind

end Examples.X64.Straightline
