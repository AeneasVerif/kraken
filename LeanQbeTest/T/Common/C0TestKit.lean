module

public import LeanQbe.T.Frontend.C0
public import LeanQbeTest.T.Common.EmitKit

/-!
# Shared C0 Frontend Test Helpers (`Common.C0TestKit`)

Shared helpers for parsing/lowering untrusted C0 strings in positive and negative diagnostic tests
alongside re-exports from `Common.EmitKit`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.C0TestKit

open LeanQbe.T LeanQbe.T.Frontend.C0

export LeanQbeTest.T.Common.EmitKit
  (strContains countSub emitNamespace writeCheckedFile emitCppSuiteHeader)

/-- Parse and lower a standalone C0 translation unit string. -/
def lowerC0Str (src : String) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) : Except String LModule := do
  let tu ← parseC0 src
  lowerTranslationUnit tu (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

/-- True iff lowering `src` fails with an error message containing `needle`. -/
def errHasC0 (src needle : String) : Bool :=
  match lowerC0Str src with
  | .ok _ => false
  | .error e => strContains e needle

end LeanQbeTest.T.Common.C0TestKit
