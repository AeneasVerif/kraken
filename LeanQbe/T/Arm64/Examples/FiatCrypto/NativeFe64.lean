module

public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.DebugAsm
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! fe64Cert armTarget armLayout armLegalTarget armLabelClean fe64Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe64Img := fe64Cert.code exports ["fe64_mul", "fe64_sqr", "fe64_add", "fe64_sub",
  "fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_doit_audit! fe64_arm64_abiClean_raw fe64_arm64_doit_raw fe64_arm64_core_fns_eq
  fe64_arm64_core_branchless_raw fe64Arm64AbiClean fe64Arm64DoitSafe fe64Arm64CoreBranchless
  fe64_arm64_abiClean fe64_arm64_doit_syntactic fe64_arm64_core_branchless
  fe64Cert fe64Unit fe64Module 4 abiClean armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def fe64RealRaw : Realization arm64ByteSem fe64Unit :=
  realizeLinked fe64Unit fe64Cert (by decide) fe64Img.image fe64_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe64Img.core))
    (imageHostOf fe64Img.core) fe64Img.hosts fe64_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! fe64CodeImage fe64Real_lift fe64Real fe64Real_exports fe64Real_image
  arm64ByteSem fe64Unit fe64Img.image fe64RealRaw fe64_limbs_exports!

fiat_fe4_suite! fe64_mul_arm64_spec fe64_sqr_arm64_spec fe64_add_arm64_spec fe64_sub_arm64_spec
  fe64_mul_arm64_exists_returns fe64_sqr_arm64_exists_returns fe64_add_arm64_exists_returns
  fe64_sub_arm64_exists_returns 32 fe64CodeImage arm64ByteSem fe64Real fe64Real_lift
  fe64Real_exports fe64Real_image fe64Abi fe64UnaryAbi fe64Dom fe64UnaryDom fe64Dom_sized32
  fe64UnaryDom_sized32 "fe64_mul_limbs" "fe64_sqr_limbs" "fe64_add_limbs" "fe64_sub_limbs"
  fe64MulPost fe64SqrPost fe64AddPost fe64SubPost fe64Mul_callSpec fe64Sqr_callSpec
  fe64Add_callSpec fe64Sub_callSpec fe64MulProc fe64SqrProc fe64AddProc fe64SubProc

public def emitArm64Fe64Asm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget fe64Module.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

fiat_assert_std3_suite! [arm64ByteSem, fe64_arm64_abiClean_raw, fe64_arm64_doit_raw,
  fe64_arm64_core_fns_eq, fe64_arm64_core_branchless_raw, fe64Real, fe64_mul_arm64_spec,
  fe64_sqr_arm64_spec, fe64_add_arm64_spec, fe64_sub_arm64_spec, fe64_mul_arm64_exists_returns,
  fe64_sqr_arm64_exists_returns, fe64_add_arm64_exists_returns, fe64_sub_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64
