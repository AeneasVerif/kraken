module

public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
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
meta import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P384Curve448
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! p384C448Cert armTarget armLayout armLegalTarget armLabelClean p384C448Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p384C448Img := p384C448Cert.code exports ["p384_mul", "p384_add", "p384_sub",
  "c448_mul", "c448_add", "c448_sub", "p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
  "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_doit_audit! p384C448_arm64_abiClean_raw p384C448_arm64_doit_raw p384C448_arm64_core_fns_eq
  p384C448_arm64_core_branchless_raw p384C448Arm64AbiClean p384C448Arm64DoitSafe
  p384C448Arm64CoreBranchless p384C448_arm64_abiClean p384C448_arm64_doit_syntactic
  p384C448_arm64_core_branchless p384C448Cert p384C448Unit p384C448Module 6 abiClean
  armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def p384C448RealRaw : Realization arm64ByteSem p384C448Unit :=
  realizeLinked p384C448Unit p384C448Cert (by decide) p384C448Img.image p384c448_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat p384C448Img.core))
    (imageHostOf p384C448Img.core) p384C448Img.hosts p384C448_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! p384C448CodeImage p384C448Real_lift p384C448Real
  p384C448Real_exports p384C448Real_image
  arm64ByteSem p384C448Unit p384C448Img.image p384C448RealRaw p384c448_limbs_exports!

fiat_p384c448_suite! p384_mul_arm64_spec p384_add_arm64_spec p384_sub_arm64_spec c448_mul_arm64_spec
  c448_add_arm64_spec c448_sub_arm64_spec p384_mul_arm64_exists_returns
  p384_add_arm64_exists_returns p384_sub_arm64_exists_returns c448_mul_arm64_exists_returns
  c448_add_arm64_exists_returns c448_sub_arm64_exists_returns p384C448CodeImage arm64ByteSem
  p384C448Real p384C448Real_lift p384C448Real_exports p384C448Real_image p384Abi p384Dom
  p384Dom_sized48 c448Abi c448Dom
  c448Dom_sized64 p384MulPost p384AddPost p384SubPost c448MulPost c448AddPost c448SubPost
  p384Mul_callSpec p384Add_callSpec p384Sub_callSpec c448Mul_callSpec c448Add_callSpec
  c448Sub_callSpec p384MulProc p384AddProc p384SubProc c448MulProc c448AddProc c448SubProc

public def emitArm64P384C448Asm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget p384C448Module.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [arm64ByteSem, p384C448_arm64_abiClean_raw, p384C448_arm64_doit_raw,
  p384C448_arm64_core_fns_eq, p384C448_arm64_core_branchless_raw, p384C448Real,
  p384_mul_arm64_spec, p384_add_arm64_spec, p384_sub_arm64_spec, c448_mul_arm64_spec,
  c448_add_arm64_spec, c448_sub_arm64_spec, p384_mul_arm64_exists_returns,
  c448_mul_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448
