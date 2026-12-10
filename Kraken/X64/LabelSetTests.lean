module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser

open Kraken (Layout WellFormedLayout)
open Kraken.X64.Parser

def jumpProgram : Program := ⸨prog|
  mov $1, %rax
  jmp done
  mov $99, %rax
done:
  mov $42, %rax
⸩
def otherProgram : Program := ⸨prog| mov $7, %rbx ⸩
def danglingProgram : Program := ⸨prog| jmp elsewhere ⸩

-- `usedLabels` collects the labels a program refers to, not the ones it defines.
example : jumpProgram.usedLabels = ["done"] := rfl
example : Program.usedLabels ⸨prog| prefetchnta tbl(%rip) ⸩ = ["tbl"] := rfl

-- A program that jumps to a label it does not define has an unbound label.
example : ¬ danglingProgram.usedLabels ⊆ Kraken.Program.labels danglingProgram := by decide

-- A proof about a program with no unbound labels lifts to that program followed by more code.
example [layout : WellFormedLayout (jumpProgram ++ otherProgram)] (s : MachineData) :
    Eventually (step1 (jumpProgram ++ otherProgram).toExecutable)
      (fun s' => s'.1.regs.rax = 42) ⟨s, layout.start⟩ := by
  refine Eventually.append_left jumpProgram otherProgram _ _ ?_
  letI := layout.take jumpProgram
  refine Eventually.mono_labels (Kraken.labels_append_left_subset _ _) (by decide) ?_
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

-- A proof about a program with no unbound labels lifts to that program preceded by more code.
example [layout : WellFormedLayout (otherProgram ++ jumpProgram)] (s : MachineData) :
    Eventually (step1 (otherProgram ++ jumpProgram).toExecutable)
      (fun s' => s'.1.regs.rax = 42) ⟨s, (layout.drop otherProgram).start⟩ := by
  refine Eventually.append_right otherProgram jumpProgram _ _ ?_
  letI := layout.drop otherProgram
  refine Eventually.mono_labels (Kraken.labels_append_right_subset _ _) (by decide) ?_
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl
