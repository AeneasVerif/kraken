module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

public section

namespace Examples.AArch64.ControlFlow

variable [PACFunction] [SymbolResolver]

def cbnzNotTaken : Program := ⸨prog|
start:
  mov x0, #1
  eor x0, x0, x0
  cbnz x0, start
  mov x1, #42⸩

theorem cbnzNotTaken_correct [WellFormedLayout cbnzNotTaken] :
    FragmentSpec cbnzNotTaken (fun _ => True) fun _ s' => s'.regs.X1 = 42 := by
  intro s _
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

theorem cbnzTaken_correct [WellFormedLayout cbnzTaken] :
    FragmentSpec cbnzTaken (fun _ => True) fun _ s' => s'.regs.X1 = 42 := by
  intro s _
  kprologue cbnzTaken with s
  sym => kstep; tactic =>
  rw [ite_eq_left_iff.mpr (by grind)]
  sym => kstep; tactic =>
  rw [ite_eq_right_iff.mpr (by grind)]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end Examples.AArch64.ControlFlow
