module

public import LeanQbe.T.Native.Std3GuardElab
public import LeanQbe.T.Native.Std3GuardSyntax

/-!
# Reusable `std3`-Only Environment Guard (`LeanQbe.T.Native.Std3Guard`)

Public entry point re-exporting `LeanQbe.T.Native.Std3GuardElab` and
`LeanQbe.T.Native.Std3GuardSyntax` outside the TCB-capped `Std3GuardElab.lean` core:
- `ensureStd3Closed (h : Expr) : MetaM Unit`
- `ensureStd3ClosedOfType (h expectedType : Expr) : MetaM Unit`
- `checkDeclStd3 (declName : Name) : CoreM Unit`
- `auditExprStd3` / `auditDeclStd3` (`Std3Report`, `Std3Config`)
- Tactic `assert_std3 <term>`
- Commands `#assert_std3 <term/ident>` and `assert_std3 <ident>`
-/

set_option autoImplicit false
