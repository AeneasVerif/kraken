module

public import LeanQbe.T.Amd64.Native.RealizeElab
public import LeanQbe.T.Native.ExecConfig
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Amd64.Native.RealizeElab
public meta import LeanQbe.T.Native.ExecConfig

/-! Static x86-64 compiler facade exporting `qbe_realize` and `QbeCompiler.hostPin?`. -/

set_option autoImplicit false

public meta section

namespace QbeCompiler

open LeanQbe.Native LeanQbe.T.Native

/-- Pinned x86-64 host semantics `(nativeArch, pinSemConst, pinModule, nativeArchConst)`. -/
public def hostPin? : Arch → Option (NativeArch × Lean.Name × Lean.Name × Lean.Name)
  | .x86_64 =>
    some (.x86_64, ``LeanQbe.T.Amd64.Native.byteSem, `LeanQbe.T.Amd64.Native.ByteSem,
      ``NativeArch.x86_64)
  | _ => none

end QbeCompiler

end
