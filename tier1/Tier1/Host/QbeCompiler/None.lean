module

public import LeanQbe.T.Native.ExecConfig
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.ExecConfig

/-! Zero-ISA static compiler facade (`qbe_realize` no-op; execution uses `.interp`/`.kernel`). -/

set_option autoImplicit false

public section

/-- No-op `qbe_realize` on unsupported platforms or `LEANQBE_NATIVE_HOST=none`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]" ("(" ident " := " term ")")* : command

end

public meta section

open Lean Elab Command in
@[command_elab qbeRealizeCmd] public def elabQbeRealizeNone : CommandElab := fun _ => pure ()

namespace QbeCompiler

open LeanQbe.Native LeanQbe.T.Native

/-- No native host realization is compiled under `Tier1.Host.QbeCompiler.None`. -/
public def hostPin? : Arch → Option (NativeArch × Lean.Name × Lean.Name × Lean.Name) :=
  fun _ => none

end QbeCompiler

end
