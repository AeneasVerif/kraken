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

theorem swap_correct [layout : WellFormedLayout swap] (s : MachineData) :
    Eventually (step1 swap.toExecutable)
      (fun s' =>
        s'.pc = swap.toExecutable.addrOf swap.length ∧
        s'.data.regs.rax = s.regs.rbx ∧
        s'.data.regs.rbx = s.regs.rax)
      ⟨s, layout.start⟩ := by
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat]
  bv_decide

def evalProg : Program := eval% ⸨prog|
start:
  mov $2, %rax
  dec %rax⸩

theorem evalProg_correct [layout : WellFormedLayout evalProg] (s : MachineData) :
    Eventually (step1 evalProg.toExecutable)
      (fun s' => s'.pc = evalProg.toExecutable.addrOf evalProg.length ∧ s'.data.regs.rax = 1)
      ⟨s, layout.start⟩ := by
  kprologue evalProg with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def leaSib : Program := ⸨prog|
  leaq -8(%rsp, %r9, 8), %rax⸩

theorem leaSib_correct [layout : WellFormedLayout leaSib] (s : MachineData) :
    Eventually (step1 leaSib.toExecutable)
      (fun s' =>
        s'.pc = leaSib.toExecutable.addrOf leaSib.length ∧
        s'.data.regs.rax = s.regs.rsp + s.regs.r9 * 8 - 8)
      ⟨s, layout.start⟩ := by
  kprologue leaSib with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [BitVec.ofInt_mul]
  grind

end Examples.X64.Straightline
