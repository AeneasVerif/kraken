module

public import LeanQbe.T.Native.ExecConfig
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.ExecConfig

/-!
# Arch-Agnostic Host & `@[native_realization]` Query Helpers (`Tier1.Host`)

ISA-free Tier-1 host inspection (`0` `Amd64`/`Arm64` imports, so safe to combine with any
architecture-specific `Tier1.Host.{X64,Arm64,None}` realization module).
-/

set_option autoImplicit false

namespace Tier1.Host

public meta section

open Lean Meta LeanQbe.Native LeanQbe.T.Native

/-- Map `LeanQbe.Native.Arch` to `LeanQbe.T.Native.NativeArch`. -/
public def toNativeArch : Arch → NativeArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Resolve the active host architecture, honoring `LEANQBE_NATIVE_HOST` (`none|x64|arm64`). -/
public def effectiveHostArch? : IO (Option Arch) := do
  match ← IO.getEnv "LEANQBE_NATIVE_HOST" with
  | some "none" => return none
  | some "x64" | some "x86_64" => return some .x86_64
  | some "arm64" | some "aarch64" => return some .aarch64
  | _ => return LeanQbe.Native.hostArch?

/-- Resolve the active `NativeArch`, honoring `LEANQBE_NATIVE_HOST`. -/
public def effectiveNativeArch? : IO (Option NativeArch) :=
  (·.map toNativeArch) <$> effectiveHostArch?

/-- Return `true` iff the physical host (`LeanQbe.Native.hostArch?`) has a registered
`@[native_realization]` for `unitConst` in the current Lean environment. -/
public def hostHasNativeRealization (unitConst : Name)
    (overrides : Array Name := #[]) : MetaM Bool := do
  match LeanQbe.Native.hostArch? with
  | none => return false
  | some a => return (findNativeRealization? (← getEnv) unitConst (toNativeArch a) overrides).isSome

end

end Tier1.Host
