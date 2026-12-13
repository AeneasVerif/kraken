module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T in
linked_seg_cert! fe51Cert x64Target x64Layout x64LegalTarget x64LabelClean fe51Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe51Img := fe51Cert.code exports ["fe51_mul_limbs", "fe51_sqr_limbs",
  "fe51_add_limbs", "fe51_sub_limbs", "fe51_carry_limbs"]

theorem fe51_x64_abiClean : abiClean fe51Cert.code = true := by t_kernel_rfl
theorem fe51_x64_doit_syntactic : x64ProgIsDoit fe51Cert.code = true := by t_kernel_rfl

theorem fe51_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fe51Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (fe51Img.hostOf base).prog = true := fun base hfit => by
  change noBareRelLabelProg (x64V2HostOfCheck fe51Img.check base).prog = true
  rw [(checkImage_loaded fe51Img.check base hfit).1]; t_kernel_rfl

@[expose, native_realization] noncomputable def fe51Real : Realization byteSem fe51Unit :=
  realizeLinked fe51Unit fe51Cert (by decide) fe51Img fe51_limbs_exports!
    (ImageOk.of_checkValidNat fe51Img.valid)
    fe51Img.hostOf fe51Img.loaded fe51_x64_abiClean fe51_noBareRelLabel

end

fiat_fe51_suite! fe51_mul_x64_spec fe51_sqr_x64_spec fe51_add_x64_spec fe51_sub_x64_spec
  fe51_carry_x64_spec fe51_mul_x64_consistent fe51_sqr_x64_consistent fe51_add_x64_consistent
  fe51_sub_x64_consistent fe51_carry_x64_consistent fe51_mul_x64_exists_returns
  fe51_sqr_x64_exists_returns fe51_add_x64_exists_returns fe51_sub_x64_exists_returns
  fe51_carry_x64_exists_returns fe51Unit fe51Img byteSem fe51Real fe51Abi fe51UnaryAbi fe51Dom
  fe51UnaryDom fe51Dom_sized40 fe51UnaryDom_sized40 fe51MulPost fe51SqrPost fe51AddPost fe51SubPost
  fe51CarryPost fe51Mul_callSpec fe51Sqr_callSpec fe51Add_callSpec fe51Sub_callSpec
  fe51Carry_callSpec fe51MulProc fe51SqrProc fe51AddProc fe51SubProc fe51CarryProc

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51
