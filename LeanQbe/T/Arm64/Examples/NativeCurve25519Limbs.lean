module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Examples.Native.Curve25519Limbs

/-! # Closed AArch64 Realization of Curve25519 Limb Kernels (`NativeCurve25519Limbs`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs

open LeanQbe.T.Examples.Native.Curve25519Limbs LeanQbe.T.Examples.Native.NativeRealizationCommon
open LeanQbe.T.Arm64.Native

qbe_realize curve25519Unit exports ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]
  (name := curve25519)

native_sized_bin_suite! mul4x4_arm64_spec mul4x4_arm64_consistent mul4x4_arm64_exists_returns 32
  curve25519Unit curve25519Img.image byteSem curve25519Real "mul4x4_limbs"
  (curve25519Dom 64) (curve25519Abi 64) mul4x4Post mul4x4Proc (curve25519Dom_sized32 64)

native_sized_bin_suite! addMod25519_arm64_spec addMod25519_arm64_consistent
  addMod25519_arm64_exists_returns 32 curve25519Unit curve25519Img.image byteSem curve25519Real
  "addMod25519_limbs" (curve25519Dom 32) (curve25519Abi 32) addMod25519Post addMod25519Proc
  (curve25519Dom_sized32 32)

native_sized_bin_suite! subMod25519_arm64_spec subMod25519_arm64_consistent
  subMod25519_arm64_exists_returns 32 curve25519Unit curve25519Img.image byteSem curve25519Real
  "subMod25519_limbs" (curve25519Dom 32) (curve25519Abi 32) subMod25519Post subMod25519Proc
  (curve25519Dom_sized32 32)

end LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
