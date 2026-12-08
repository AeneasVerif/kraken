module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

public section

namespace Examples.AArch64.ControlFlow

def cbnzNotTaken : Program := ⸨prog|
start:
  mov x0, #1
  eor x0, x0, x0
  cbnz x0, start
  mov x1, #42⸩

theorem cbnzNotTaken_correct [layout : WellFormedLayout cbnzNotTaken] (s : MachineData) :
    Eventually (step1 cbnzNotTaken.toExecutable)
      (fun s' =>
        s'.pc = cbnzNotTaken.toExecutable.addrOf cbnzNotTaken.length ∧ s'.data.regs.X1 = 42)
      ⟨s, layout.start⟩ := by
  kprologue cbnzNotTaken with s
  sym => kstep; tactic =>
  rw [ite_eq_right_iff.mpr (by grind)]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def cbnzTaken : Program := ⸨prog|
  mov x0, #2
loop:
  sub x0, x0, #1
  cbnz x0, loop
  mov x1, #42⸩

theorem cbnzTaken_correct [layout : WellFormedLayout cbnzTaken] (s : MachineData) :
    Eventually (step1 cbnzTaken.toExecutable)
      (fun s' => s'.pc = cbnzTaken.toExecutable.addrOf cbnzTaken.length ∧ s'.data.regs.X1 = 42)
      ⟨s, layout.start⟩ := by
  kprologue cbnzTaken with s
  sym => kstep; tactic =>
  rw [ite_eq_left_iff.mpr (by grind)]
  sym => kstep; tactic =>
  rw [ite_eq_right_iff.mpr (by grind)]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end Examples.AArch64.ControlFlow
