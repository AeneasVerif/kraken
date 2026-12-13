module

public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Poly1305
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! fe44Cert armTarget armLayout armLegalTarget armLabelClean fe44Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe44Img := fe44Cert.code exports ["fe44_mul", "fe44_sqr", "fe44_add", "fe44_sub",
  "fe44_carry", "fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs",
  "fe44_carry_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_doit_audit! fe44_arm64_abiClean_raw fe44_arm64_doit_raw fe44_arm64_core_fns_eq
  fe44_arm64_core_branchless_raw fe44Arm64AbiClean fe44Arm64DoitSafe fe44Arm64CoreBranchless
  fe44_arm64_abiClean fe44_arm64_doit_syntactic fe44_arm64_core_branchless
  fe44Cert fe44Unit fe44Module 5 abiClean armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def fe44RealRaw : Realization arm64ByteSem fe44Unit :=
  realizeLinked fe44Unit fe44Cert (by decide) fe44Img.image fe44_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe44Img.core))
    (imageHostOf fe44Img.core) fe44Img.hosts fe44_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! fe44CodeImage fe44Real_lift fe44Real fe44Real_exports fe44Real_image
  arm64ByteSem fe44Unit fe44Img.image fe44RealRaw fe44_limbs_exports!

fiat_fe5_suite! fe44_mul_arm64_spec fe44_sqr_arm64_spec fe44_add_arm64_spec fe44_sub_arm64_spec
  fe44_carry_arm64_spec fe44_mul_arm64_consistent fe44_sqr_arm64_consistent
  fe44_mul_arm64_exists_returns fe44_sqr_arm64_exists_returns fe44_add_arm64_exists_returns
  fe44_sub_arm64_exists_returns fe44_carry_arm64_exists_returns 24 fe44Unit fe44CodeImage
  arm64ByteSem fe44Real fe44Real_lift fe44Real_exports fe44Real_image fe44Abi fe44UnaryAbi fe44Dom
  fe44UnaryDom fe44Dom_sized24 fe44UnaryDom_sized24 "fe44_mul_limbs" "fe44_sqr_limbs"
  "fe44_add_limbs" "fe44_sub_limbs" "fe44_carry_limbs" fe44MulPost fe44SqrPost fe44AddPost
  fe44SubPost fe44CarryPost fe44Mul_callSpec fe44Sqr_callSpec fe44Add_callSpec fe44Sub_callSpec
  fe44Carry_callSpec fe44MulProc fe44SqrProc fe44AddProc fe44SubProc fe44CarryProc

public def emitArm64Fe44Asm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget fe44Module.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

fiat_assert_std3_suite! [arm64ByteSem, fe44_arm64_abiClean_raw, fe44_arm64_doit_raw,
  fe44_arm64_core_fns_eq, fe44_arm64_core_branchless_raw, fe44Real, fe44_mul_arm64_spec,
  fe44_sqr_arm64_spec, fe44_add_arm64_spec, fe44_sub_arm64_spec, fe44_carry_arm64_spec,
  fe44_mul_arm64_consistent, fe44_sqr_arm64_consistent, fe44_mul_arm64_exists_returns,
  fe44_sqr_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44
