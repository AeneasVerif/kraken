module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.FlatInterpRo
public import LeanQbeTest.T.Common.EmitKit
public import LeanQbeTest.T.Common.ProcessUtil

/-!
# Shared C0 / C++0 Frontend & Interpreter Test Helpers (`Common.C0TestKit`)

Shared arch-free helpers for parsing/lowering untrusted C0 strings, topologically ordering
functions (`topoSortFns`), filtering stackalloc-free sub-modules (`filterNoStackAllocMod`),
signature parameter checks (`fnLastParamIs*`), and running `FlatInterp` / `FlatInterpRo`
(`runFlatCall`, `runFlatOn`, `runFlatRoOn`), alongside re-exports from `Common.EmitKit` and
`Common.ProcessUtil`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.C0TestKit

open LeanQbe.T LeanQbe.T.Frontend.C0

export LeanQbeTest.T.Common.EmitKit
  (strContains countSub emitNamespace writeCheckedFile emitCppSuiteHeader)

export LeanQbeTest.T.Common.ProcessUtil
  (strHas errHas isErr assertEqIO zeroMemRegion runCmdChecked runCmdTrimmed runCmdTimeout
    withTempDir findClangAndInc formatHexArray assertNoArchImports)

/-- Parse and lower a standalone C0 translation unit string. -/
def lowerC0Str (src : String) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) : Except String LModule := do
  let tu ← parseC0 src
  lowerTranslationUnit tu (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

/-- True iff lowering `src` fails with an error message containing `needle`. -/
def errHasC0 (src needle : String) : Bool :=
  match lowerC0Str src with
  | .ok _ => false
  | .error e => strContains e needle

/-- Topologically sort QBE functions by direct call dependencies (allowing `"c0_abort"` exit). -/
def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

/-- Retain the closed stackalloc-free sub-module of `m`, optionally skipping named functions. -/
def filterNoStackAllocMod (m : LeanQbe.T.Module) (skip : List Sym := []) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && !skip.contains f.name && f.checkCallsOk sigs m.exits then
      acc ++ [f]
    else acc) []
  { m with fns := kept }

/-- True iff function `nm` in `fns` has last parameter type `ty`. -/
def fnLastParamIs (fns : List Fn) (nm : String) (ty : Ty) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as.getLast? == some ty
  | none => false

/-- True iff function `nm` in `fns` has last parameter type `i32`. -/
def fnLastParamIsI32 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i32

/-- True iff function `nm` in `fns` has last parameter type `i64`. -/
def fnLastParamIsI64 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i64

/-- Execute `fn` in `m` via `interpModule`, throwing `IO.userError` on UB / OOF / exit. -/
def runFlatCall (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 600000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

/-- Execute `fn` in `m` via `interpModuleStack`, throwing `IO.userError` on UB / OOF / exit. -/
def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

/-- Execute `fn` in `m` via `interpModuleRoFullAuto`, throwing `IO.userError` on UB/OOF/exit. -/
def runFlatRoOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000)
    (base : BitVec 64 := 0x1000_0000#64) : IO (Tup Val retTys × Mem 64) :=
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := base) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

end LeanQbeTest.T.Common.C0TestKit
