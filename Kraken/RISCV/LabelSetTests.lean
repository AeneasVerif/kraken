module

import Kraken.Tactics
import Kraken.RISCV.OmniSemantics
import Kraken.RISCV.Parser

open Kraken (Layout WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser

def jumpProgram : Program := ⸨prog|
  li a0, 1
  j done
  li a0, 99
done:
  li a0, 42
⸩
def otherProgram : Program := ⸨prog| li a1, 7 ⸩
def danglingProgram : Program := ⸨prog| j elsewhere ⸩

-- `usedLabels` collects the labels a program refers to, not the ones it defines.
example : jumpProgram.usedLabels = ["done"] := rfl

-- A program that branches to a label it does not define has an unbound label.
example : ¬ danglingProgram.usedLabels ⊆ Kraken.Program.labels danglingProgram := by decide

-- A proof about a program with no unbound labels lifts to that program followed by more code.
example [layout : WellFormedLayout (jumpProgram ++ otherProgram)] (s : MachineData Config.rv32im.bits) :
    Eventually (step1 .rv32im (jumpProgram ++ otherProgram).toExecutable)
      (fun s' => s'.1.regs.X10 = 42#32) ⟨s, layout.start⟩ := by
  refine Eventually.append_left .rv32im jumpProgram otherProgram (by decide) _ _ ?_
  letI := layout.take jumpProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

-- A proof about a program with no unbound labels lifts to that program preceded by more code.
example [layout : WellFormedLayout (otherProgram ++ jumpProgram)] (s : MachineData Config.rv32im.bits) :
    Eventually (step1 .rv32im (otherProgram ++ jumpProgram).toExecutable)
      (fun s' => s'.1.regs.X10 = 42#32) ⟨s, (layout.drop otherProgram).start⟩ := by
  refine Eventually.append_right .rv32im otherProgram jumpProgram (by decide) _ _ ?_
  letI := layout.drop otherProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

example : Program.usedLabels ⸨prog|
  lui a0, %hi(sym)
  addi a0, a0, %lo(sym)
⸩ = ["sym", "sym"] := rfl

example : Program.usedLabels ⸨prog| lw a0, %lo(sym)(a1) ⸩ = ["sym"] := rfl
example : Program.usedLabels ⸨prog| lw a0, 8(sp) ⸩ = [] := rfl
