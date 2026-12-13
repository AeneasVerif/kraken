module

public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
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
meta import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
meta import LeanQbe.T.MainHints

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P384Curve448
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit LeanQbe.T.Examples.FiatCrypto.NativeCommon
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

fiat_arch_bytesem! x64ByteSem x64ByteSem_arch byteSem .x86_64

open scoped LeanQbe.T in
linked_seg_cert! p384C448Cert x64Target x64Layout x64LegalTarget x64LabelClean p384C448Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p384C448Img := p384C448Cert.code exports ["p384_mul", "p384_add", "p384_sub",
  "c448_mul", "c448_add", "c448_sub", "p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
  "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

fiat_doit_audit! p384C448_x64_abiClean_raw p384C448_x64_doit_raw p384C448_x64_core_fns_eq
  p384C448_x64_core_branchless_raw p384C448X64AbiClean p384C448X64DoitSafe
  p384C448X64CoreBranchless p384C448_x64_abiClean p384C448_x64_doit_syntactic
  p384C448_x64_core_branchless p384C448Cert p384C448Unit p384C448Module 6 abiClean x64ProgIsDoit
  x64ProgNoCtl isX64RetDir

private noncomputable def p384C448RealRaw : Realization x64ByteSem p384C448Unit :=
  realizeLinked p384C448Unit p384C448Cert (by decide) p384C448Img p384c448_limbs_exports!
    (ImageOk.of_checkValidNat p384C448Img.valid) p384C448Img.hostOf p384C448Img.loaded
    p384C448_x64_abiClean_raw fun base hfit => by
      change noBareRelLabelProg (x64V2HostOfCheck p384C448Img.check base).prog = true
      rw [(checkImage_loaded p384C448Img.check base hfit).1]; t_kernel_rfl

fiat_realization_defs! p384C448CodeImage p384C448Real_lift p384C448Real
  p384C448Real_exports p384C448Real_image
  x64ByteSem p384C448Unit p384C448Img p384C448RealRaw p384c448_limbs_exports!

fiat_p384c448_suite! p384_mul_x64_spec p384_add_x64_spec p384_sub_x64_spec c448_mul_x64_spec
  c448_add_x64_spec c448_sub_x64_spec p384_mul_x64_exists_returns p384_add_x64_exists_returns
  p384_sub_x64_exists_returns c448_mul_x64_exists_returns c448_add_x64_exists_returns
  c448_sub_x64_exists_returns p384C448CodeImage x64ByteSem p384C448Real p384C448Real_lift
  p384C448Real_exports p384C448Real_image p384Abi p384Dom p384Dom_sized48 c448Abi c448Dom
  c448Dom_sized64 p384MulPost p384AddPost p384SubPost c448MulPost c448AddPost c448SubPost
  p384Mul_callSpec p384Add_callSpec p384Sub_callSpec c448Mul_callSpec c448Add_callSpec
  c448Sub_callSpec p384MulProc p384AddProc p384SubProc c448MulProc c448AddProc c448SubProc

public def emitX64P384C448Asm : Except String String :=
  emitLiveDebugAsm x64Target.toIsa x64LegalTarget p384C448Module.fns fun fs c hs =>
    pure (emitX64DebugAsm fs c (some hs))

set_option maxHeartbeats 10000000 in
fiat_assert_std3_suite! [x64ByteSem, p384C448_x64_abiClean_raw, p384C448_x64_doit_raw,
  p384C448_x64_core_fns_eq, p384C448_x64_core_branchless_raw, p384C448Real,
  p384_mul_x64_spec, p384_add_x64_spec, p384_sub_x64_spec, c448_mul_x64_spec, c448_add_x64_spec,
  c448_sub_x64_spec, p384_mul_x64_exists_returns, c448_mul_x64_exists_returns]

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448
