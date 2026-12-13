module

public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! fe52Cert x64Target x64Layout x64LegalTarget x64LabelClean fe52Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe52Img := fe52Cert.code exports ["fe52_mul", "fe52_sqr", "fe52_add", "fe52_sub",
  "fe52_carry", "fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
  "fe52_carry_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_doit_audit! fe52_x64_abiClean_raw fe52_x64_doit_raw fe52_x64_core_fns_eq
  fe52_x64_core_branchless_raw fe52X64AbiClean fe52X64DoitSafe fe52X64CoreBranchless
  fe52_x64_abiClean fe52_x64_doit_syntactic fe52_x64_core_branchless
  fe52Cert fe52Unit fe52Module 5 abiClean x64ProgIsDoit x64ProgNoCtl isX64RetDir

private noncomputable def fe52RealRaw : Realization x64ByteSem fe52Unit :=
  realizeLinked fe52Unit fe52Cert (by decide) fe52Img fe52_limbs_exports!
    (ImageOk.of_checkValidNat fe52Img.valid) fe52Img.hostOf fe52Img.loaded fe52_x64_abiClean_raw
    fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck fe52Img.check base).prog = true
      rw [(checkImage_loaded fe52Img.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! fe52CodeImage fe52Real_lift fe52Real fe52Real_exports fe52Real_image
  x64ByteSem fe52Unit fe52Img fe52RealRaw fe52_limbs_exports!

fiat_fe5_suite! fe52_mul_x64_spec fe52_sqr_x64_spec fe52_add_x64_spec fe52_sub_x64_spec
  fe52_carry_x64_spec fe52_mul_x64_consistent fe52_sqr_x64_consistent fe52_mul_x64_exists_returns
  fe52_sqr_x64_exists_returns fe52_add_x64_exists_returns fe52_sub_x64_exists_returns
  fe52_carry_x64_exists_returns 40 fe52Unit fe52CodeImage x64ByteSem fe52Real fe52Real_lift
  fe52Real_exports fe52Real_image fe52Abi fe52UnaryAbi fe52Dom fe52UnaryDom fe52Dom_sized40
  fe52UnaryDom_sized40 "fe52_mul_limbs" "fe52_sqr_limbs" "fe52_add_limbs" "fe52_sub_limbs"
  "fe52_carry_limbs" fe52MulPost fe52SqrPost fe52AddPost fe52SubPost fe52CarryPost
  fe52Mul_callSpec fe52Sqr_callSpec fe52Add_callSpec fe52Sub_callSpec fe52Carry_callSpec
  fe52MulProc fe52SqrProc fe52AddProc fe52SubProc fe52CarryProc

public def emitX64Fe52Asm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget fe52Module.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [x64ByteSem, fe52_x64_abiClean_raw, fe52_x64_doit_raw,
  fe52_x64_core_fns_eq, fe52_x64_core_branchless_raw, fe52Real, fe52_mul_x64_spec,
  fe52_sqr_x64_spec, fe52_add_x64_spec, fe52_sub_x64_spec, fe52_carry_x64_spec,
  fe52_mul_x64_consistent, fe52_sqr_x64_consistent, fe52_mul_x64_exists_returns,
  fe52_sqr_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52
