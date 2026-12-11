module

public import LeanQbe.T.Main
public import LeanQbe.T.Rega

/-!
# Stack-Budget Core Data and Executable Checkers (`LinkBudgetCore`)

Pure, proof-free executable definitions extracted from `LinkBudgetLfp` and `MainLinkScc`
(`BudgetFn`, `BudgetModule`, `checkBudgetCallees`, `checkAndBoundBudgetRecExt`, `budgetBound`) so
cert elaborators like `MainCertScc` can `meta import` them without dragging verification proof
modules into `metaTransTrace`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- A typed IR function paired with per-function `maxFrame` and entry headroom `minEntry`. -/
structure BudgetFn where
  toFn : Fn
  maxFrame : Nat
  minEntry : Nat := maxFrame

/-- A target-independent module of stack-budgeted functions, externs, and exit symbols. -/
structure BudgetModule where
  fns : List BudgetFn
  externs : List Extern := []
  exits : List Sym := []
  rodata : List RodataDef := []

@[expose] def BudgetModule.toModule (M : BudgetModule) : Module :=
  { fns := M.fns.map BudgetFn.toFn, externs := M.externs, exits := M.exits, rodata := M.rodata }

@[expose] def BudgetModule.fnSigs (M : BudgetModule) : List SigEntry := M.fns.map (·.toFn.sig)
@[expose] def BudgetModule.extSigs (M : BudgetModule) : List SigEntry := M.externs.map Extern.sig

@[expose] def BudgetModule.ofModule (frame : Fn → Nat) (M : Module) : BudgetModule :=
  { fns := M.fns.map (fun fn => { toFn := fn, maxFrame := frame fn }),
    externs := M.externs, exits := M.exits, rodata := M.rodata }

@[expose] def checkBudgetCallees (F raBytes minEntry : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (gs : List SigEntry) : Bool :=
  gs.all fun g =>
    if recSigs.any (SigEntry.beq g) then true
    else match lookupBound extCallees g with
      | some bg => Nat.ble (F + raBytes + bg) minEntry | none => false

@[expose] def checkAndBoundBudgetRecExt (I : Isa) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (h : I.Hints) (ext : Rega.Ext) (bfn : BudgetFn) : Bool :=
  let F := Rega.effFrame I h ext
  Nat.ble (F + raBytes) bfn.maxFrame &&
  checkBudgetCallees F raBytes bfn.minEntry recSigs extCallees ext.callees &&
  ext.exits.all (fun g => exits.contains g) && (ext.exits.isEmpty || Nat.ble nX bfn.minEntry)

/-- Table-aware `checkAndBoundBudgetRecExt` accounting for `fnTables` in `Rega.effFrame`
(Pitfall 5: non-empty `fnTables` disables 0-leaf frame elision even when `ext.callees = []`). -/
@[expose] def checkAndBoundBudgetRecExtTables (I : Isa) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (h : I.Hints) (ext : Rega.Ext) (fnTables : List CallTable) (bfn : BudgetFn) : Bool :=
  let F := Rega.effFrame I h ext fnTables
  Nat.ble (F + raBytes) bfn.maxFrame &&
  checkBudgetCallees F raBytes bfn.minEntry recSigs extCallees ext.callees &&
  ext.exits.all (fun g => exits.contains g) && (ext.exits.isEmpty || Nat.ble nX bfn.minEntry)

@[expose] def budgetBound (exportBounds : List (Sym × Nat)) (maxBound : Nat) (nm : Sym) : Nat :=
  (lookupFnBound exportBounds nm).getD maxBound

end LeanQbe.T
