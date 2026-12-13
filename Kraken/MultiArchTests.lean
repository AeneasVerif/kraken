module

import Kraken
import KrakenAArch64

/-!
The x86-64 and AArch64 libraries can be imported together: the AArch64 declarations live in the
`Kraken.AArch64` namespace, so they do not clash with the x86-64 ones in the root namespace.
-/

open Kraken (WellFormedLayout)
open Kraken.X64.Parser Kraken.AArch64.Parser

def x64Prog : Program := ⸨prog| mov $42, %rax ⸩

example [WellFormedLayout x64Prog] :
    FragmentSpec x64Prog (fun _ => True) fun _ s' => s'.regs.rax = 42 := by
  intro s _
  kprologue x64Prog with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def aarch64Prog : Kraken.AArch64.Program := ⸨prog| mov x0, #42 ⸩

section
open Kraken.AArch64

example [WellFormedLayout aarch64Prog] :
    Kraken.AArch64.FragmentSpec aarch64Prog (fun _ => True) fun _ s' => s'.regs.X0 = 42 := by
  intro s _
  kprologue aarch64Prog with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end
