module

import Kraken
import KrakenAArch64

/-!
The x86-64 and AArch64 libraries can be imported together: their declarations live in the
`Kraken.X64` and `Kraken.AArch64` namespaces, so they do not clash.
-/

open Kraken (WellFormedLayout)
open Kraken.X64.Parser Kraken.AArch64.Parser

def x64Prog : Kraken.X64.Program := ⸨prog| mov $42, %rax ⸩

section
open Kraken.X64

example [WellFormedLayout x64Prog] :
    Kraken.X64.FragmentSpec x64Prog (fun _ => True) fun _ s' => s'.regs.rax = 42 := by
  intro s _
  kprologue x64Prog with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end

def aarch64Prog : Kraken.AArch64.Program := ⸨prog| mov x0, #42 ⸩

section
open Kraken.AArch64
variable [PACFunction] [SymbolResolver]

example [WellFormedLayout aarch64Prog] :
    Kraken.AArch64.FragmentSpec aarch64Prog (fun _ => True) fun _ s' => s'.regs.X0 = 42 := by
  intro s _
  kprologue aarch64Prog with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end
