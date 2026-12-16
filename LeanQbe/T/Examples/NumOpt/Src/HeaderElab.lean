/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Src.HeaderElab`: Dual-Compiled C0++ Header Registration & Elaboration

Registers on-disk dual-compiled C0++/C++17 headers (`Interval/iv64.h`, verified Stage-2 headers
under `Src/c0/`, and untrusted Stage-1 headers under `Src/Stage1Untrusted/c0/`) into `c0HeaderExt`
(leaving host-shim `c0.h` unregistered so C0 uses its built-in types and `f64` intrinsics) and
elaborates translation units via `elabProjectC0` (`pruneInline := true`, `postlude := true`,
`exits := []`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem numopt_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

/-- Canonical include search directories for dual-compiled NumOpt C0++/C++17 headers. -/
def numoptIncludeDirs : List System.FilePath :=
  [ "LeanQbe/T/Examples/NumOpt/Interval"
  , "LeanQbe/T/Examples/NumOpt/Src/c0"
  , "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0"
  ]

/-- Resolve a direct path or search `numoptIncludeDirs` for a NumOpt C0 header file. -/
def resolveNumoptHeaderPath (spec : String) : IO System.FilePath := do
  for root in ([".", "..", "../.."] : List System.FilePath) do
    let direct := if root == "." then (spec : System.FilePath) else root / spec
    if ← direct.pathExists then
      return direct
    for dir in numoptIncludeDirs do
      let cand := if root == "." then dir / spec else root / dir / spec
      if ← cand.pathExists then
        return cand
  throw <| IO.userError s!"NumOpt.Src.HeaderElab: header not found: {spec}"

/-- Register an on-disk C0 header file under `hdrName` in `c0HeaderExt`. -/
scoped elab "numopt_c0_header_file! " hdrName:str path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  modifyEnv fun env => c0HeaderExt.addEntry env (hdrName.getString, content)

/-- Elaborate an on-disk C0 translation unit into `@[expose] public` functions, `fns`,
`<fn>_wf`, and `fns_wf` (`pruneInline := true`, `postlude := true`). -/
scoped elab "numopt_c0_file! " pfx:ident path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  elabProjectC0 pfx.getId content (postlude := true) (tag := "numopt_src_postlude!")
    (wfOfReifyName := ``numopt_wf_of_reify) (pruneInline := true)

end

end

end LeanQbe.T.Examples.NumOpt.Src
