module

public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

fiat_arch_bytesem! arm64ByteSem arm64ByteSem_arch byteSem .aarch64

open scoped LeanQbe.T in
linked_seg_cert! fe52Cert armTarget armLayout armLegalTarget armLabelClean fe52Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe52Img := fe52Cert.code exports ["fe52_mul", "fe52_sqr", "fe52_add", "fe52_sub",
  "fe52_carry", "fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
  "fe52_carry_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

fiat_doit_audit! fe52_arm64_abiClean_raw fe52_arm64_doit_raw fe52_arm64_core_fns_eq
  fe52_arm64_core_branchless_raw fe52Arm64AbiClean fe52Arm64DoitSafe fe52Arm64CoreBranchless
  fe52_arm64_abiClean fe52_arm64_doit_syntactic fe52_arm64_core_branchless
  fe52Cert fe52Unit fe52Module 5 abiClean armProgIsDoit armProgNoCtl isArm64RetDir

private noncomputable def fe52RealRaw : Realization arm64ByteSem fe52Unit :=
  realizeLinked fe52Unit fe52Cert (by decide) fe52Img.image fe52_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe52Img.core))
    (imageHostOf fe52Img.core) fe52Img.hosts fe52_arm64_abiClean_raw
    fun base _ => by rw [imageHostOf_prog]; t_kernel_rfl

fiat_realization_defs! fe52CodeImage fe52Real_lift fe52Real fe52Real_exports fe52Real_image
  arm64ByteSem fe52Unit fe52Img.image fe52RealRaw fe52_limbs_exports!

fiat_fe5_suite! fe52_mul_arm64_spec fe52_sqr_arm64_spec fe52_add_arm64_spec fe52_sub_arm64_spec
  fe52_carry_arm64_spec fe52_mul_arm64_consistent fe52_sqr_arm64_consistent
  fe52_mul_arm64_exists_returns fe52_sqr_arm64_exists_returns fe52_add_arm64_exists_returns
  fe52_sub_arm64_exists_returns fe52_carry_arm64_exists_returns 40 fe52Unit fe52CodeImage
  arm64ByteSem fe52Real fe52Real_lift fe52Real_exports fe52Real_image fe52Abi fe52UnaryAbi fe52Dom
  fe52UnaryDom fe52Dom_sized40 fe52UnaryDom_sized40 "fe52_mul_limbs" "fe52_sqr_limbs"
  "fe52_add_limbs" "fe52_sub_limbs" "fe52_carry_limbs" fe52MulPost fe52SqrPost fe52AddPost
  fe52SubPost fe52CarryPost fe52Mul_callSpec fe52Sqr_callSpec fe52Add_callSpec fe52Sub_callSpec
  fe52Carry_callSpec fe52MulProc fe52SqrProc fe52AddProc fe52SubProc fe52CarryProc

public def emitArm64Fe52Asm : Except String String :=
  emitLiveDebugAsm armTarget.toIsa armLegalTarget fe52Module.fns fun fs c _ =>
    emitArm64DebugAsmChecked fs c none

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [arm64ByteSem, fe52_arm64_abiClean_raw, fe52_arm64_doit_raw,
  fe52_arm64_core_fns_eq, fe52_arm64_core_branchless_raw, fe52Real, fe52_mul_arm64_spec,
  fe52_sqr_arm64_spec, fe52_add_arm64_spec, fe52_sub_arm64_spec, fe52_carry_arm64_spec,
  fe52_mul_arm64_consistent, fe52_sqr_arm64_consistent, fe52_mul_arm64_exists_returns,
  fe52_sqr_arm64_exists_returns]

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52
