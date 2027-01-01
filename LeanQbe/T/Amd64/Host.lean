module

public import Kraken.X64.Semantics
public import LeanQbe.T.CodeHost

/-!
# x86-64 `Host` Specialization of `LeanQbe.T.CodeHost`

Thin adapter instantiating `LeanQbe.T.CodeHost Instr ConstExpr` as `_root_.Host` and exposing the
`Host.*` / `Program.definedLabels` surface expected by x86-64 proofs and `AsmV2.Sound`.
-/

set_option autoImplicit false

open Kraken.X64

@[expose] public section

/-- Ambient x86-64 laid-out host program (`LeanQbe.T.CodeHost Instr ConstExpr`). -/
abbrev _root_.Host := LeanQbe.T.CodeHost Instr ConstExpr

abbrev _root_.Host.prog [h : Host] : Program :=
  @LeanQbe.T.CodeHost.prog Instr ConstExpr h

abbrev _root_.Host.layout [h : Host] : Kraken.Layout (@LeanQbe.T.CodeHost.prog Instr ConstExpr h) :=
  @LeanQbe.T.CodeHost.layout Instr ConstExpr h

def _root_.Host.exe [h : Host] : Executable :=
  @LeanQbe.T.CodeHost.exe Instr ConstExpr h

abbrev _root_.Host.addrOf [h : Host] (k : Nat) : Int64 :=
  (@_root_.Host.exe h).addrOf k

abbrev _root_.Host.size [h : Host] (i : Nat) : Nat :=
  @LeanQbe.T.CodeHost.size Instr ConstExpr h i

instance [h : Host] : Kraken.Labels :=
  Kraken.Executable.labels (@LeanQbe.T.CodeHost.exe Instr ConstExpr h)

/-- Concrete x86-64 `Host` from a program and `LayoutSpec` keeping total size `< 2 ^ 64` bytes. -/
abbrev _root_.Host.ofLayout (prog : Program) (layout : Kraken.LayoutSpec Instr ConstExpr)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) : Host :=
  LeanQbe.T.CodeHost.ofLayout prog layout hsmall

/-- Lift an upstream x86-64 `Kraken.WellFormedLayout` into a `Host`. -/
abbrev _root_.Host.ofWellFormedLayout (prog : Program) [Kraken.WellFormedLayout prog] : Host :=
  LeanQbe.T.CodeHost.ofWellFormedLayout prog

abbrev _root_.Host.LabelsUnique [h : Host] : Prop :=
  @LeanQbe.T.CodeHost.LabelsUnique Instr ConstExpr h

def _root_.Program.definedLabels (p : Program) : List Label :=
  p.filterMap fun | .label l => some l | _ => none

end

public section

theorem _root_.Host.sizeBefore_eq_of_addrOf_eq [h : Host] {j k : Nat}
    (heq : Host.addrOf j = Host.addrOf k) :
    Host.exe.sizeBefore j = Host.exe.sizeBefore k :=
  @LeanQbe.T.CodeHost.sizeBefore_eq_of_addrOf_eq Instr ConstExpr h j k heq

theorem _root_.Host.exe_getElem? [h : Host] (i : Nat) :
    Host.exe.program[i]? =
      Host.prog[i]?.map (fun d => { directive := d, size := Host.layout.size i }) :=
  @LeanQbe.T.CodeHost.exe_getElem? Instr ConstExpr h i

theorem _root_.Host.addrOf_succ [h : Host] {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) :
    Host.addrOf (k + 1) = Host.addrOf k + .ofNat (Host.layout.size k) :=
  @LeanQbe.T.CodeHost.addrOf_succ Instr ConstExpr h k d hd

theorem _root_.Host.directivesAtAddress_addrOf [h : Host] {k : Nat}
    {c : Kraken.Sized Directive} (hc : Host.exe.program[k]? = some c) (hz : 0 < c.size) :
    ∃ pre : List (Kraken.Sized Directive),
      Host.exe.directivesAtAddress (Host.addrOf k) = pre ++ [c] ∧
      ∀ c ∈ pre, c.size = 0 :=
  @LeanQbe.T.CodeHost.directivesAtAddress_addrOf Instr ConstExpr h k c hc hz

theorem _root_.Host.label?_eq_some_of_addrOf [h : Host] {l : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label l))
    (hfirst : ∀ j, j < k → Host.prog[j]? ≠ some (.label l)) :
    Kraken.Labels.label? l = some (Host.addrOf k) :=
  @LeanQbe.T.CodeHost.label?_eq_some_of_addrOf Instr ConstExpr h l k hk hfirst

theorem _root_.Host.label!_eq_addrOf [h : Host] {l : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label l))
    (hfirst : ∀ j, j < k → Host.prog[j]? ≠ some (.label l)) :
    Kraken.Labels.label! l = Host.addrOf k :=
  @LeanQbe.T.CodeHost.label!_eq_addrOf Instr ConstExpr h _ Kraken.Labels.label!_of_label? l k hk
    hfirst

theorem _root_.Host.label?_eq_none [h : Host] {l : Label}
    (hnone : ∀ i : Nat, Host.prog[i]? ≠ some (.label l)) :
    Kraken.Labels.label? l = none :=
  @LeanQbe.T.CodeHost.label?_eq_none Instr ConstExpr h l hnone

theorem _root_.Host.LabelsUnique.first [h : Host] (hu : Host.LabelsUnique) {l : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label l)) :
    ∀ j, j < k → Host.prog[j]? ≠ some (.label l) :=
  @LeanQbe.T.CodeHost.LabelsUnique.first Instr ConstExpr h hu l k hk

theorem _root_.Host.label!_eq_addrOf_of_unique [h : Host] (hu : Host.LabelsUnique) {l : Label}
    {k : Nat} (hk : Host.prog[k]? = some (.label l)) :
    Kraken.Labels.label! l = Host.addrOf k :=
  @LeanQbe.T.CodeHost.label!_eq_addrOf_of_unique Instr ConstExpr h _
    Kraken.Labels.label!_of_label? hu l k hk

theorem _root_.Host.labelsUnique_of_nodup [h : Host]
    (hnd : (Program.definedLabels Host.prog).Nodup) : Host.LabelsUnique :=
  @LeanQbe.T.CodeHost.labelsUnique_of_nodup Instr ConstExpr h (by
    have heq : LeanQbe.T.definedLabels Host.prog = Program.definedLabels Host.prog := by
      dsimp only [LeanQbe.T.definedLabels, Program.definedLabels]
      congr 1; funext d; cases d <;> rfl
    exact heq ▸ hnd)

end
