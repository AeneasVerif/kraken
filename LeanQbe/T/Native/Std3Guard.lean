module

public import LeanQbe.T.Native.Std3GuardElab

/-!
# Reusable `std3`-Only Environment Guard (`LeanQbe.T.Native.Std3Guard`)

Public entry point re-exporting `LeanQbe.T.Native.Std3Guard`:
- `ensureStd3Closed (h : Expr) : MetaM Unit`
- `ensureStd3ClosedOfType (h expectedType : Expr) : MetaM Unit`
- `checkDeclStd3 (declName : Name) : CoreM Unit`
- `auditExprStd3` / `auditDeclStd3` (`Std3Report`, `Std3Config`)
- Tactic `assert_std3 <term>`
- Commands `#assert_std3 <term/ident>` and `assert_std3 <ident>`
-/

set_option autoImplicit false
