module

public import LeanQbe.T.PrintCpp

/-!
# Shared C++20 Differential Codegen & String Test Helpers (`Common.EmitKit`)

Helpers shared across `PrintCppTest`, `LratBytesTest`, `C0Test`, and C0 prototype suites to
inspect diagnostic substrings and emit namespaced C++20 differential headers.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.EmitKit

open LeanQbe.T LeanQbe.T.PrintCpp

/-- True iff `needle` occurs as a substring of `hay`. -/
def strContains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Count non-overlapping occurrences of `needle` in `hay`. -/
def countSub (hay needle : String) : Nat :=
  (hay.splitOn needle).length - 1

/-- Emit a namespaced group of C++20 declarations and definitions for `fns`. -/
def emitNamespace (ns : String) (fns : List Fn) : Except String String := do
  let symMap ← buildSymMap fns
  let decls := String.join (fns.map (ppFnDecl symMap))
  let defs := String.intercalate "\n" (fns.map (ppFn symMap))
  let body := s!"namespace {ns} " ++ "{\n" ++ decls ++ "\n" ++ defs
  pure (body ++ "\n} // namespace " ++ ns ++ "\n")

/-- Write generated output `res` to `outDir/fname`, throwing an `IO.userError` on failure. -/
def writeCheckedFile (outDir fname : String) (res : Except String String) : IO Unit := do
  match res with
  | .ok s => IO.FS.writeFile s!"{outDir}/{fname}" s
  | .error e => throw (IO.userError s!"emit {fname} failed: {e}")

/-- Render and write a `#pragma once` header concatenating `emitNamespace ns fns` blocks. -/
def emitCppSuiteHeader (outDir headerName : String)
    (groups : List (String × List Fn)) : IO Unit := do
  let blocks ← groups.mapM fun (ns, fns) =>
    match emitNamespace ns fns with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"emitNamespace {ns}: {e}")
  let header := "#pragma once\n#include \"tqbe_rt.hpp\"\n\n" ++ String.intercalate "\n" blocks
  IO.FS.writeFile s!"{outDir}/{headerName}" header

end LeanQbeTest.T.Common.EmitKit
