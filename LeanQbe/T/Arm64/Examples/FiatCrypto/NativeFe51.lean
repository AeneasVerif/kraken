module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe51

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

public section

open scoped LeanQbe.T in
linked_seg_cert! fe51Cert armTarget armLayout armLegalTarget armLabelClean fe51Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe51Img := fe51Cert.code exports ["fe51_mul_limbs", "fe51_sqr_limbs",
  "fe51_add_limbs", "fe51_sub_limbs", "fe51_carry_limbs"]

theorem fe51_arm64_abiClean : abiClean fe51Cert.code = true := by t_kernel_rfl
theorem fe51_arm64_doit_syntactic : armProgIsDoit fe51Cert.code = true := by t_kernel_rfl

theorem fe51_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + fe51Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf fe51Img.core base).prog = true := fun base _ => by
  rw [imageHostOf_prog]; t_kernel_rfl

@[expose, native_realization] noncomputable def fe51Real : Realization byteSem fe51Unit :=
  realizeLinked fe51Unit fe51Cert (by decide) fe51Img.image fe51_limbs_exports!
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe51Img.core))
    (imageHostOf fe51Img.core) fe51Img.hosts fe51_arm64_abiClean fe51_noLitAddr

end

fiat_fe51_suite! fe51_mul_arm64_spec fe51_sqr_arm64_spec fe51_add_arm64_spec fe51_sub_arm64_spec
  fe51_carry_arm64_spec fe51_mul_arm64_consistent fe51_sqr_arm64_consistent
  fe51_add_arm64_consistent fe51_sub_arm64_consistent fe51_carry_arm64_consistent
  fe51_mul_arm64_exists_returns fe51_sqr_arm64_exists_returns fe51_add_arm64_exists_returns
  fe51_sub_arm64_exists_returns fe51_carry_arm64_exists_returns fe51Unit fe51Img.image byteSem
  fe51Real fe51Abi fe51UnaryAbi fe51Dom fe51UnaryDom fe51Dom_sized40 fe51UnaryDom_sized40
  fe51MulPost fe51SqrPost fe51AddPost fe51SubPost fe51CarryPost fe51Mul_callSpec fe51Sqr_callSpec
  fe51Add_callSpec fe51Sub_callSpec fe51Carry_callSpec fe51MulProc fe51SqrProc fe51AddProc
  fe51SubProc fe51CarryProc

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe51
