module

public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Poly1305
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! fe44Cert x64Target x64Layout x64LegalTarget x64LabelClean fe44Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe44Img := fe44Cert.code exports ["fe44_mul", "fe44_sqr", "fe44_add", "fe44_sub",
  "fe44_carry", "fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs",
  "fe44_carry_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_doit_audit! fe44_x64_abiClean_raw fe44_x64_doit_raw fe44_x64_core_fns_eq
  fe44_x64_core_branchless_raw fe44X64AbiClean fe44X64DoitSafe fe44X64CoreBranchless
  fe44_x64_abiClean fe44_x64_doit_syntactic fe44_x64_core_branchless
  fe44Cert fe44Unit fe44Module 5 abiClean x64ProgIsDoit x64ProgNoCtl isX64RetDir

private noncomputable def fe44RealRaw : Realization x64ByteSem fe44Unit :=
  realizeLinked fe44Unit fe44Cert (by decide) fe44Img fe44_limbs_exports!
    (ImageOk.of_checkValidNat fe44Img.valid) fe44Img.hostOf fe44Img.loaded fe44_x64_abiClean_raw
    fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck fe44Img.check base).prog = true
      rw [(checkImage_loaded fe44Img.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! fe44CodeImage fe44Real_lift fe44Real fe44Real_exports fe44Real_image
  x64ByteSem fe44Unit fe44Img fe44RealRaw fe44_limbs_exports!

fiat_fe5_suite! fe44_mul_x64_spec fe44_sqr_x64_spec fe44_add_x64_spec fe44_sub_x64_spec
  fe44_carry_x64_spec fe44_mul_x64_consistent fe44_sqr_x64_consistent fe44_mul_x64_exists_returns
  fe44_sqr_x64_exists_returns fe44_add_x64_exists_returns fe44_sub_x64_exists_returns
  fe44_carry_x64_exists_returns 24 fe44Unit fe44CodeImage x64ByteSem fe44Real fe44Real_lift
  fe44Real_exports fe44Real_image fe44Abi fe44UnaryAbi fe44Dom fe44UnaryDom fe44Dom_sized24
  fe44UnaryDom_sized24 "fe44_mul_limbs" "fe44_sqr_limbs" "fe44_add_limbs" "fe44_sub_limbs"
  "fe44_carry_limbs" fe44MulPost fe44SqrPost fe44AddPost fe44SubPost fe44CarryPost
  fe44Mul_callSpec fe44Sqr_callSpec fe44Add_callSpec fe44Sub_callSpec fe44Carry_callSpec
  fe44MulProc fe44SqrProc fe44AddProc fe44SubProc fe44CarryProc

public def emitX64Fe44Asm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget fe44Module.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

fiat_assert_std3_suite! [x64ByteSem, fe44_x64_abiClean_raw, fe44_x64_doit_raw,
  fe44_x64_core_fns_eq, fe44_x64_core_branchless_raw, fe44Real, fe44_mul_x64_spec,
  fe44_sqr_x64_spec, fe44_add_x64_spec, fe44_sub_x64_spec, fe44_carry_x64_spec,
  fe44_mul_x64_consistent, fe44_sqr_x64_consistent, fe44_mul_x64_exists_returns,
  fe44_sqr_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44
