module

public import LeanQbe.T.Native.ExecConfigElab

/-!
# Mechanism-Agnostic Native Execution Config & Registries (`LeanQbe.T.Native.ExecConfig`)

Public arch-free (`0` ISA imports, `0` `LeanQbeNative` imports, `<= std3` where non-meta) entry
point re-exporting:
- `ExecPolicy`, `ExecMechanism`, `ExecResult`, `ExecConfig`
- `leanqbe.exec.policy`, `leanqbe.exec.interpFuel`, `resolvePolicy`, `resolveFuel`
- `@[native_realization]`, `@[interp_realization]`
- `findNativeRealization?`, `findInterpRealization?`, `unitConst?`
-/

set_option autoImplicit false
