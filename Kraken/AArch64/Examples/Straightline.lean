module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics
import Std.Tactic.BVDecide

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

public section

namespace Examples.AArch64.Straightline

variable [PACFunction] [SymbolResolver]

def swap : Program := ⸨prog|
  eor x0, x0, x1
  eor x1, x0, x1
  eor x0, x0, x1⸩

theorem swap_correct [WellFormedLayout swap] :
    FragmentSpec swap (fun _ => True) fun s s' =>
      s'.regs.X0 = s.regs.X1 ∧ s'.regs.X1 = s.regs.X0 := by
  intro s _
  kprologue swap with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [show (Int64.toInt 0).toNat = 0 from rfl]
  bv_decide

def arithShift : Program := ⸨prog|
  add x0, x1, #42
  lsl x2, x0, #2
  sub x3, x2, x0⸩

theorem arithShift_correct [WellFormedLayout arithShift] :
    FragmentSpec arithShift (fun _ => True) fun s s' =>
      s'.regs.X3 = 3 * (s.regs.X1 + 42) := by
  intro s _
  kprologue arithShift with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, by grind⟩

end Examples.AArch64.Straightline
