module

public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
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
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! p256ASCert x64Target x64Layout x64LegalTarget x64LabelClean p256AddSubUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256ASImg := p256ASCert.code exports ["p256_add", "p256_sub", "p256_opp",
  "p256_selectznz", "p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_doit_audit! p256AS_x64_abiClean_raw p256AS_x64_doit_raw p256AS_x64_core_fns_eq
  p256AS_x64_core_branchless_raw p256ASX64AbiClean p256ASX64DoitSafe p256ASX64CoreBranchless
  p256AS_x64_abiClean p256AS_x64_doit_syntactic p256AS_x64_core_branchless
  p256ASCert p256AddSubUnit p256AddSubModule 4 abiClean x64ProgIsDoit x64ProgNoCtl isX64RetDir

private noncomputable def p256ASRealRaw : Realization x64ByteSem p256AddSubUnit :=
  realizeLinked p256AddSubUnit p256ASCert (by decide) p256ASImg p256as_limbs_exports!
    (ImageOk.of_checkValidNat p256ASImg.valid) p256ASImg.hostOf p256ASImg.loaded
    p256AS_x64_abiClean_raw fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck p256ASImg.check base).prog = true
      rw [(checkImage_loaded p256ASImg.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! p256AddSubCodeImage p256AddSubReal_lift p256AddSubReal
  p256AddSubReal_exports p256AddSubReal_image
  x64ByteSem p256AddSubUnit p256ASImg p256ASRealRaw p256as_limbs_exports!

fiat_p256as_suite! p256_add_x64_spec p256_sub_x64_spec p256_opp_x64_spec p256_selectznz_x64_spec
  p256_add_x64_exists_returns p256_sub_x64_exists_returns p256_opp_x64_exists_returns
  p256_selectznz_x64_exists_returns p256AddSubCodeImage x64ByteSem p256AddSubReal
  p256AddSubReal_lift p256AddSubReal_exports p256AddSubReal_image p256ASBinAbi p256ASUnaryAbi
  p256SelectznzAbi p256ASBinDom p256ASUnaryDom p256SelectznzDom p256ASBinDom_sized32
  p256ASUnaryDom_sized32 p256SelectznzDom_sized p256AddPost p256SubPost p256OppPost
  p256SelectznzPost p256Add_callSpec p256Sub_callSpec p256Opp_callSpec p256Selectznz_callSpec
  p256AddProc p256SubProc p256OppProc p256SelectznzProc

public def emitX64P256AddSubAsm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget p256AddSubModule.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

fiat_assert_std3_suite! [x64ByteSem, p256AS_x64_abiClean_raw, p256AS_x64_doit_raw,
  p256AS_x64_core_fns_eq, p256AS_x64_core_branchless_raw, p256AddSubReal,
  p256_add_x64_spec, p256_sub_x64_spec, p256_opp_x64_spec, p256_selectznz_x64_spec,
  p256_add_x64_exists_returns, p256_sub_x64_exists_returns, p256_opp_x64_exists_returns,
  p256_selectznz_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub
