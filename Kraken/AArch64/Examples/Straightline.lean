module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics
import Std.Tactic.BVDecide

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

public section

namespace Examples.AArch64.Straightline

def swap : Program := ⸨prog|
  eor x0, x0, x1
  eor x1, x0, x1
  eor x0, x0, x1⸩

theorem swap_correct [layout : WellFormedLayout swap] (s : MachineData) :
    Eventually (step1 swap.toExecutable)
      (fun s' =>
        s'.pc = swap.toExecutable.addrOf swap.length ∧
        s'.data.regs.X0 = s.regs.X1 ∧
        s'.data.regs.X1 = s.regs.X0)
      ⟨s, layout.start⟩ := by
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [show (Int64.toInt 0).toNat = 0 from rfl]
  bv_decide

def arithShift : Program := ⸨prog|
  add x0, x1, #42
  lsl x2, x0, #2
  sub x3, x2, x0⸩

theorem arithShift_correct [layout : WellFormedLayout arithShift] (s : MachineData) :
    Eventually (step1 arithShift.toExecutable)
      (fun s' =>
        s'.pc = arithShift.toExecutable.addrOf arithShift.length ∧
        s'.data.regs.X3 = 3 * (s.regs.X1 + 42))
      ⟨s, layout.start⟩ := by
  kprologue arithShift with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, by grind⟩

end Examples.AArch64.Straightline
