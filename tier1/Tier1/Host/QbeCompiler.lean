module

public import Tier1.Host
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.ExecConfig
public meta import Tier1.Host

/-!
# Arch-Agnostic Pinned Host Semantics Table (`Tier1.Host.QbeCompiler`)

ISA-free `(nativeArch, pinSemConst, pinModule, nativeArchConst)` table matching
`examples/_common` `QbeCompiler.hostPin?` while honoring `LEANQBE_NATIVE_HOST`.
For the `qbe_realize` command macro, import `Tier1.Host.QbeCompiler.{X64,Arm64,None}`.
-/

set_option autoImplicit false

public meta section

namespace Tier1.Host.QbeCompiler

open LeanQbe.Native LeanQbe.T.Native

/-- Canonical `(nativeArch, pinSemConst, pinModule, nativeArchConst)` for `arch`. -/
public def pinForArch : Arch → NativeArch × Lean.Name × Lean.Name × Lean.Name
  | .x86_64 =>
    (.x86_64, `LeanQbe.T.Amd64.Native.byteSem, `LeanQbe.T.Amd64.Native.ByteSem,
      ``NativeArch.x86_64)
  | .aarch64 =>
    (.aarch64, `LeanQbe.T.Arm64.Native.byteSem, `LeanQbe.T.Arm64.Native.ByteSem,
      ``NativeArch.aarch64)

/-- Resolve pinned host semantics for `arch` iff `effectiveHostArch?` matches `arch`. -/
public def effectiveHostPin? (arch : Arch) :
    IO (Option (NativeArch × Lean.Name × Lean.Name × Lean.Name)) := do
  match ← Tier1.Host.effectiveHostArch? with
  | some active => return if active == arch then some (pinForArch arch) else none
  | none => return none

end Tier1.Host.QbeCompiler

namespace QbeCompiler

open LeanQbe.Native LeanQbe.T.Native

/-- Pure pinned semantics lookup for `arch` (`x86_64` or `aarch64`). -/
public def hostPin? (arch : Arch) : Option (NativeArch × Lean.Name × Lean.Name × Lean.Name) :=
  some (Tier1.Host.QbeCompiler.pinForArch arch)

end QbeCompiler

end
