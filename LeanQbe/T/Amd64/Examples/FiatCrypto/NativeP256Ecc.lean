module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
import LeanQbe.T.Examples.FiatCrypto.NativeCommon
meta import LeanQbe.T.Examples.FiatCrypto.NativeCommon
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! p256EccCert x64Target x64Layout x64LegalTarget x64LabelClean p256EccUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256EccImg := p256EccCert.code exports ["p256_mul", "p256_sqr", "p256_add",
  "p256_sub", "p256_opp", "p256_selectznz", "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg",
  "p256_point_double", "p256_point_add", "p256_scalarmult", "p256_scalarmult_bytes"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_ecc_doit_audit! p256Ecc_x64_abiClean_raw p256Ecc_x64_ctOpClean_raw p256Ecc_x64_doit_raw
  p256Ecc_x64_field_branchless_raw p256EccX64AbiClean p256EccX64CtOpClean p256EccX64DoitSafe
  p256EccX64FieldBranchless p256Ecc_x64_abiClean p256Ecc_x64_ctOpClean
  p256Ecc_x64_doit_syntactic p256Ecc_x64_field_branchless p256EccCert 6 abiClean ctOpCleanProg
  x64ProgIsDoit x64ProgNoCtl isX64RetDir

private noncomputable def p256EccRealRaw : Realization x64ByteSem p256EccUnit :=
  realizeLinked p256EccUnit p256EccCert (by decide) p256EccImg p256ecc_entry_exports!
    (ImageOk.of_checkValidNat p256EccImg.valid) p256EccImg.hostOf p256EccImg.loaded
    p256Ecc_x64_abiClean_raw fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck p256EccImg.check base).prog = true
      rw [(checkImage_loaded p256EccImg.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! p256EccCodeImage p256EccReal_lift p256EccReal
  p256EccReal_exports p256EccReal_image
  x64ByteSem p256EccUnit p256EccImg p256EccRealRaw p256ecc_entry_exports!

fiat_p256ecc_suite! p256Ecc_x64_spec p256Ecc_x64_exists_returns p256EccCodeImage x64ByteSem
  p256EccReal p256EccReal_lift p256EccReal_exports p256EccReal_image p256ScalarmultDom
  p256ScalarmultAbi p256ScalarmultPost p256Scalarmult_callSpec p256ScalarmultProc p256
  littleEndian p256ScalarMulBytes p256Ecc_exists_returns_of_realization

public def emitX64P256EccAsm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget p256EccMod.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [x64ByteSem, p256Ecc_x64_abiClean_raw, p256Ecc_x64_ctOpClean_raw,
  p256Ecc_x64_doit_raw, p256Ecc_x64_field_branchless_raw, p256EccReal,
  p256Ecc_x64_spec, p256Ecc_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc
