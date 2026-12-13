module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.DebugAsm
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! p256EccCert armTarget armLayout armLegalTarget armLabelClean p256EccUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256EccImg := p256EccCert.code exports ["p256_mul", "p256_sqr", "p256_add",
  "p256_sub", "p256_opp", "p256_selectznz", "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg",
  "p256_point_double", "p256_point_add", "p256_scalarmult", "p256_scalarmult_bytes"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_ecc_doit_audit! p256Ecc_arm64_abiClean_raw p256Ecc_arm64_ctOpClean_raw p256Ecc_arm64_doit_raw
  p256Ecc_arm64_field_branchless_raw p256EccArm64AbiClean p256EccArm64CtOpClean
  p256EccArm64DoitSafe p256EccArm64FieldBranchless p256Ecc_arm64_abiClean p256Ecc_arm64_ctOpClean
  p256Ecc_arm64_doit_syntactic p256Ecc_arm64_field_branchless p256EccCert 6 abiClean ctOpCleanProg
  armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def p256EccRealRaw : Realization arm64ByteSem p256EccUnit :=
  realizeLinked p256EccUnit p256EccCert (by decide) p256EccImg.image p256ecc_entry_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256EccImg.core))
    (imageHostOf p256EccImg.core) p256EccImg.hosts p256Ecc_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! p256EccCodeImage p256EccReal_lift p256EccReal
  p256EccReal_exports p256EccReal_image
  arm64ByteSem p256EccUnit p256EccImg.image p256EccRealRaw p256ecc_entry_exports!

fiat_p256ecc_suite! p256Ecc_arm64_spec p256Ecc_arm64_exists_returns p256EccCodeImage arm64ByteSem
  p256EccReal p256EccReal_lift p256EccReal_exports p256EccReal_image p256ScalarmultDom
  p256ScalarmultAbi p256ScalarmultPost p256Scalarmult_callSpec p256ScalarmultProc p256
  littleEndian p256ScalarMulBytes p256Ecc_exists_returns_of_realization

public def emitArm64P256EccAsm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget p256EccMod.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [arm64ByteSem, p256Ecc_arm64_abiClean_raw, p256Ecc_arm64_ctOpClean_raw,
  p256Ecc_arm64_doit_raw, p256Ecc_arm64_field_branchless_raw, p256EccReal,
  p256Ecc_arm64_spec, p256Ecc_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc
