module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Examples.Native.Collatz

/-! # Closed AArch64 Realization of `Collatz` (`LeanQbe.T.Arm64.Examples.NativeCollatz`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCollatz

open LeanQbe.T.Examples.Native.Collatz LeanQbe.T.Examples.Native.NativeRealizationCommon
open LeanQbe.T.Arm64.Native

qbe_realize collatzUnit exports ["collatz_check"] (name := collatz)

native_u64_2_suite! collatz_arm64_spec collatz_arm64_consistent collatz_arm64_exists_returns n fuel
  collatzUnit collatzImg.image byteSem collatzReal "collatz_check" collatzDom collatzAbi collatzPost
  collatzProc

end LeanQbe.T.Arm64.Examples.NativeCollatz
