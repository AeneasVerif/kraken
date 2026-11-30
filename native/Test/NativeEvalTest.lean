module

public import LeanQbeNative
public import Test.NativeTest
meta import LeanQbeNative
meta import Test.NativeTest

/-!
# Live `#eval` Interpreter Verification for `LeanQbe.Native` (`Test.NativeEvalTest`)

Runs the full `Test.NativeTest.runAll` suite inside `#eval` (loading the precompiled
`LeanQbeNative` shared library via `lake lean Test/NativeEvalTest.lean`).
-/

set_option autoImplicit false

#eval Test.NativeTest.runAll
