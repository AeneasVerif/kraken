module

import Kraken.Tactics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

def jumpProgram : Program := ⸨prog|
  mov x0, #1
  b done
  mov x0, #99
done:
  mov x0, #42
⸩
def otherProgram : Program := ⸨prog| mov x1, #7 ⸩
def danglingProgram : Program := ⸨prog| b elsewhere ⸩

-- `usedLabels` collects the labels a program refers to, not the ones it defines.
example : jumpProgram.usedLabels = ["done"] := rfl

-- A program that branches to a label it does not define has an unbound label.
example : ¬ danglingProgram.usedLabels ⊆ Kraken.Program.labels danglingProgram := by decide

-- A proof about a program with no unbound labels lifts to that program followed by more code.
example [PACFunction] [SymbolResolver] [layout : WellFormedLayout (jumpProgram ++ otherProgram)] (s : MachineData) :
    Eventually (step1 (jumpProgram ++ otherProgram).toExecutable)
      (fun s' => s'.1.regs.X0 = 42) ⟨s, layout.start⟩ := by
  refine Eventually.append_left jumpProgram otherProgram (by decide) _ _ ?_
  letI := layout.take jumpProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

-- A proof about a program with no unbound labels lifts to that program preceded by more code.
example [PACFunction] [SymbolResolver] [layout : WellFormedLayout (otherProgram ++ jumpProgram)] (s : MachineData) :
    Eventually (step1 (otherProgram ++ jumpProgram).toExecutable)
      (fun s' => s'.1.regs.X0 = 42) ⟨s, (layout.drop otherProgram).start⟩ := by
  refine Eventually.append_right otherProgram jumpProgram (by decide) _ _ ?_
  letI := layout.drop otherProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

example : Program.usedLabels ⸨prog| prfm plil1keep, [x0, :lo12:sym] ⸩ = ["sym"] := rfl
-- The symbols of the GOT and TLS operators get their values from the `SymbolResolver`, not the
-- program layout.
example : Program.usedLabels ⸨prog|
    adrp x0, :tlsdesc:tv
    ldr x1, [x0, :tlsdesc_lo12:tv]
    add x0, x0, :tlsdesc_lo12:tv
    ldr x2, :got:g
    add x3, x3, :tprel_hi12:tv
    blr x1 ⸩ = [] := rfl
example : Program.usedSymbols ⸨prog|
    adrp x0, :tlsdesc:tv
    ldr x1, [x0, :tlsdesc_lo12:tv]
    ldr x2, :got:g
    add x3, x3, :tprel_hi12:tv+8
    add x3, x3, :lo12:sym ⸩ =
    [(.gotEntry .tlsdesc, "tv"), (.gotEntry .tlsdesc, "tv"), (.gotEntry .got, "g"), (.tprel, "tv")] := rfl
example : Program.usedLabels ⸨prog| prfm pldl1keep, [sp, #64] ⸩ = [] := rfl
