module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 `byteSem` Realization & Intel DOIT Audit for NIST P-256 ECC (`NativeP256Ecc`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary:
1. `p256EccReal : Realization x64ByteSem p256EccUnit`: closed host-free x86-64 `byteSem`
   realization for all 13 functions of `p256EccUnit.mod`.
2. Kernel-checked `abiClean`, syntactic Intel DOIT (`x64ProgIsDoit`) across all 13 functions,
   and branchless straight-line certification (`x64ProgNoCtl`) on the 6 core field kernels.
3. Computable AT&T x86-64 `.s` emitter (`emitX64P256EccAsm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem; rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `x64_native_image` -/

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `p256EccFlatMod `p256EccFlatFns
    ``LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256EccMod
    p256EccMod

end

private theorem p256EccFlatMod_eq : p256EccFlatMod = p256EccUnit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) p256EccFlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! p256EccFlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean p256EccFlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def p256EccCert :=
  p256EccFlatCert.castModule (mod₂ := p256EccUnit.mod) p256EccFlatMod_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256EccImg := p256EccCert.code
  exports ["p256_mul", "p256_sqr", "p256_add", "p256_sub", "p256_opp", "p256_selectznz",
    "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg", "p256_point_double", "p256_point_add",
    "p256_scalarmult", "p256_scalarmult_bytes"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

private theorem p256Ecc_x64_abiClean_raw : abiClean p256EccCert.code = true := by
  t_kernel_rfl

private theorem p256Ecc_x64_doit_raw : x64ProgIsDoit p256EccCert.code = true := by
  t_kernel_rfl

private theorem p256Ecc_x64_field_branchless_raw :
    x64ProgNoCtl ((chunksCode (p256EccCert.chunks.take 6)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem p256Ecc_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + p256EccImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (p256EccImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck p256EccImg.check base).prog = true
  rw [(checkImage_loaded p256EccImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def p256EccRealRaw : Realization x64ByteSem p256EccUnit :=
  realizeLinked p256EccUnit p256EccCert (by decide)
    p256EccImg ["p256_scalarmult_bytes"]
    (ImageOk.of_checkValidNat p256EccImg.valid)
    p256EccImg.hostOf p256EccImg.loaded p256Ecc_x64_abiClean_raw p256Ecc_noBareRelLabel

/-! ## 3. Public Arch-Free Realization, DOIT Witnesses, & Assembly Emitter -/

public def p256EccCodeImage : CodeImage := p256EccImg

public theorem p256EccReal_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_scalarmult_bytes"] : List Sym) →
      QbeCallSpec p256EccUnit fn abi dom post →
      p256EccCodeImage.Spec x64ByteSem dom fn abi post := by
  unfold p256EccCodeImage
  exact p256EccRealRaw.lift

@[native_realization] public def p256EccReal : Realization x64ByteSem p256EccUnit :=
  Realization.mk p256EccCodeImage ["p256_scalarmult_bytes"] p256EccReal_lift

public theorem p256EccReal_exports :
    p256EccReal.exports = ["p256_scalarmult_bytes"] := by
  unfold p256EccReal; rfl

public theorem p256EccReal_image : p256EccReal.image = p256EccCodeImage := by
  unfold p256EccReal; rfl

public noncomputable def p256EccX64AbiClean : Bool := abiClean p256EccCert.code
public noncomputable def p256EccX64DoitSafe : Bool := x64ProgIsDoit p256EccCert.code
public noncomputable def p256EccX64FieldBranchless : Bool :=
  x64ProgNoCtl ((chunksCode (p256EccCert.chunks.take 6)).filter (fun d => !isX64RetDir d))

public theorem p256Ecc_x64_abiClean : p256EccX64AbiClean = true := p256Ecc_x64_abiClean_raw
public theorem p256Ecc_x64_doit_syntactic : p256EccX64DoitSafe = true := p256Ecc_x64_doit_raw
public theorem p256Ecc_x64_field_branchless : p256EccX64FieldBranchless = true :=
  p256Ecc_x64_field_branchless_raw

public theorem p256Ecc_x64_spec :
    p256EccCodeImage.Spec x64ByteSem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  p256EccReal_lift (by decide) p256Scalarmult_callSpec

public theorem p256Ecc_x64_exists_returns (s pt : List UInt8)
    (hs : s.length = 32) (hpt : pt.length = 64)
    (hx : littleEndian (pt.take 32) < p256) (hy : littleEndian (pt.drop 32) < p256) :
    ∃ obs, p256EccCodeImage.Returns x64ByteSem "p256_scalarmult_bytes"
        p256ScalarmultAbi #[s, pt] obs ∧
      p256ScalarmultProc.Returns #[s, pt] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[p256ScalarMulBytes s pt] := by
  have h := p256Ecc_exists_returns_of_realization p256EccReal
    (by rw [p256EccReal_exports]; decide) s pt hs hpt hx hy
  rwa [p256EccReal_image] at h

public def emitX64P256EccAsm : Except String String := do
  let hs := p256EccMod.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget p256EccMod.fns hs
  pure (emitX64DebugAsm p256EccMod.fns code (some hs))

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 p256Ecc_x64_abiClean_raw
#assert_std3 p256Ecc_x64_doit_raw
#assert_std3 p256Ecc_x64_field_branchless_raw
#assert_std3 p256EccReal
#assert_std3 p256Ecc_x64_spec
#assert_std3 p256Ecc_x64_exists_returns

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc
