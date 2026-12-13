module

public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! fe64Cert x64Target x64Layout x64LegalTarget x64LabelClean fe64Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe64Img := fe64Cert.code exports ["fe64_mul", "fe64_sqr", "fe64_add", "fe64_sub",
  "fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_doit_audit! fe64_x64_abiClean_raw fe64_x64_doit_raw fe64_x64_core_fns_eq
  fe64_x64_core_branchless_raw fe64X64AbiClean fe64X64DoitSafe fe64X64CoreBranchless
  fe64_x64_abiClean fe64_x64_doit_syntactic fe64_x64_core_branchless
  fe64Cert fe64Unit fe64Module 4 abiClean x64ProgIsDoit x64ProgNoCtl isX64RetDir

private noncomputable def fe64RealRaw : Realization x64ByteSem fe64Unit :=
  realizeLinked fe64Unit fe64Cert (by decide) fe64Img fe64_limbs_exports!
    (ImageOk.of_checkValidNat fe64Img.valid) fe64Img.hostOf fe64Img.loaded fe64_x64_abiClean_raw
    fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck fe64Img.check base).prog = true
      rw [(checkImage_loaded fe64Img.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! fe64CodeImage fe64Real_lift fe64Real fe64Real_exports fe64Real_image
  x64ByteSem fe64Unit fe64Img fe64RealRaw fe64_limbs_exports!

fiat_fe4_suite! fe64_mul_x64_spec fe64_sqr_x64_spec fe64_add_x64_spec fe64_sub_x64_spec
  fe64_mul_x64_exists_returns fe64_sqr_x64_exists_returns fe64_add_x64_exists_returns
  fe64_sub_x64_exists_returns 32 fe64CodeImage x64ByteSem fe64Real fe64Real_lift fe64Real_exports
  fe64Real_image fe64Abi fe64UnaryAbi fe64Dom fe64UnaryDom fe64Dom_sized32 fe64UnaryDom_sized32
  "fe64_mul_limbs" "fe64_sqr_limbs" "fe64_add_limbs" "fe64_sub_limbs"
  fe64MulPost fe64SqrPost fe64AddPost fe64SubPost fe64Mul_callSpec fe64Sqr_callSpec
  fe64Add_callSpec fe64Sub_callSpec fe64MulProc fe64SqrProc fe64AddProc fe64SubProc

public def emitX64Fe64Asm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget fe64Module.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

fiat_assert_std3_suite! [x64ByteSem, fe64_x64_abiClean_raw, fe64_x64_doit_raw,
  fe64_x64_core_fns_eq, fe64_x64_core_branchless_raw, fe64Real, fe64_mul_x64_spec,
  fe64_sqr_x64_spec, fe64_add_x64_spec, fe64_sub_x64_spec, fe64_mul_x64_exists_returns,
  fe64_sqr_x64_exists_returns, fe64_add_x64_exists_returns, fe64_sub_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64
