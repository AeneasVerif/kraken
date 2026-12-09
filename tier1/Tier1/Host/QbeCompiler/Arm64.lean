module

public import LeanQbe.T.Arm64.Native.RealizeElab
public import LeanQbe.T.Native.ExecConfig
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Arm64.Native.RealizeElab
public meta import LeanQbe.T.Native.ExecConfig

/-! Static AArch64 compiler facade exporting `qbe_realize` and `QbeCompiler.hostPin?`. -/

set_option autoImplicit false

public meta section

namespace QbeCompiler

open LeanQbe.Native LeanQbe.T.Native

/-- Pinned AArch64 host semantics `(nativeArch, pinSemConst, pinModule, nativeArchConst)`. -/
public def hostPin? : Arch → Option (NativeArch × Lean.Name × Lean.Name × Lean.Name)
  | .aarch64 =>
    some (.aarch64, ``LeanQbe.T.Arm64.Native.byteSem, `LeanQbe.T.Arm64.Native.ByteSem,
      ``NativeArch.aarch64)
  | _ => none

end QbeCompiler

end
