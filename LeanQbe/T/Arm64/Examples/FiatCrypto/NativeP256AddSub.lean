module

public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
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
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! p256ASCert armTarget armLayout armLegalTarget armLabelClean p256AddSubUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256ASImg := p256ASCert.code exports ["p256_add", "p256_sub", "p256_opp",
  "p256_selectznz", "p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_doit_audit! p256AS_arm64_abiClean_raw p256AS_arm64_doit_raw p256AS_arm64_core_fns_eq
  p256AS_arm64_core_branchless_raw p256ASArm64AbiClean p256ASArm64DoitSafe
  p256ASArm64CoreBranchless p256AS_arm64_abiClean p256AS_arm64_doit_syntactic
  p256AS_arm64_core_branchless p256ASCert p256AddSubUnit p256AddSubModule 4 abiClean
  armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def p256ASRealRaw : Realization arm64ByteSem p256AddSubUnit :=
  realizeLinked p256AddSubUnit p256ASCert (by decide) p256ASImg.image p256as_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256ASImg.core))
    (imageHostOf p256ASImg.core) p256ASImg.hosts p256AS_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! p256AddSubCodeImage p256AddSubReal_lift p256AddSubReal
  p256AddSubReal_exports p256AddSubReal_image
  arm64ByteSem p256AddSubUnit p256ASImg.image p256ASRealRaw p256as_limbs_exports!

fiat_p256as_suite! p256_add_arm64_spec p256_sub_arm64_spec p256_opp_arm64_spec
  p256_selectznz_arm64_spec p256_add_arm64_exists_returns p256_sub_arm64_exists_returns
  p256_opp_arm64_exists_returns p256_selectznz_arm64_exists_returns p256AddSubCodeImage arm64ByteSem
  p256AddSubReal p256AddSubReal_lift p256AddSubReal_exports p256AddSubReal_image p256ASBinAbi
  p256ASUnaryAbi p256SelectznzAbi p256ASBinDom p256ASUnaryDom p256SelectznzDom p256ASBinDom_sized32
  p256ASUnaryDom_sized32 p256SelectznzDom_sized p256AddPost p256SubPost p256OppPost
  p256SelectznzPost p256Add_callSpec p256Sub_callSpec p256Opp_callSpec p256Selectznz_callSpec
  p256AddProc p256SubProc p256OppProc p256SelectznzProc

public def emitArm64P256AddSubAsm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget p256AddSubModule.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

fiat_assert_std3_suite! [arm64ByteSem, p256AS_arm64_abiClean_raw, p256AS_arm64_doit_raw,
  p256AS_arm64_core_fns_eq, p256AS_arm64_core_branchless_raw, p256AddSubReal,
  p256_add_arm64_spec, p256_sub_arm64_spec, p256_opp_arm64_spec, p256_selectznz_arm64_spec,
  p256_add_arm64_exists_returns, p256_sub_arm64_exists_returns, p256_opp_arm64_exists_returns,
  p256_selectznz_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub
