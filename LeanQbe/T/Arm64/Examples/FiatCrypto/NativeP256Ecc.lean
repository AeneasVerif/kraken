module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.DebugAsm
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realization & `FEAT_DIT` Audit for NIST P-256 ECC (`NativeP256Ecc`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary:
1. `p256EccReal : Realization arm64ByteSem p256EccUnit`: closed host-free AArch64 `byteSem`
   realization for all 13 functions of `p256EccUnit.mod`.
2. Kernel-checked `abiClean`, syntactic `FEAT_DIT` (`armProgIsDoit`) across all 13 functions,
   and branchless straight-line certification (`armProgNoCtl`) on the 6 core field kernels.
3. Computable AAPCS64 `.s` emitter (`emitArm64P256EccAsm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Opaque Host-Free AArch64 `byteSem` Handle -/

public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem; rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `arm64_image_check` -/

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
  armTarget armLayout armLegalTarget armLabelClean p256EccFlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def p256EccCert :=
  p256EccFlatCert.castModule (mod₂ := p256EccUnit.mod) p256EccFlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256EccImg := p256EccCert.code
  exports ["p256_mul", "p256_sqr", "p256_add", "p256_sub", "p256_opp", "p256_selectznz",
    "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg", "p256_point_double", "p256_point_add",
    "p256_scalarmult", "p256_scalarmult_bytes"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

private theorem p256Ecc_arm64_abiClean_raw : abiClean p256EccCert.code = true := by
  t_kernel_rfl

private theorem p256Ecc_arm64_doit_raw : armProgIsDoit p256EccCert.code = true := by
  t_kernel_rfl

private theorem p256Ecc_arm64_field_branchless_raw :
    armProgNoCtl ((chunksCode (p256EccCert.chunks.take 6)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem p256Ecc_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + p256EccImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf p256EccImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def p256EccRealRaw : Realization arm64ByteSem p256EccUnit :=
  realizeLinked p256EccUnit p256EccCert (by decide)
    p256EccImg.image ["p256_scalarmult_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256EccImg.core))
    (imageHostOf p256EccImg.core) p256EccImg.hosts p256Ecc_arm64_abiClean_raw p256Ecc_noLitAddr

/-! ## 3. Public Arch-Free Realization, `FEAT_DIT` Witnesses, & Assembly Emitter -/

public def p256EccCodeImage : CodeImage := p256EccImg.image

public theorem p256EccReal_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_scalarmult_bytes"] : List Sym) →
      QbeCallSpec p256EccUnit fn abi dom post →
      p256EccCodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold p256EccCodeImage
  exact p256EccRealRaw.lift

@[native_realization] public def p256EccReal : Realization arm64ByteSem p256EccUnit :=
  Realization.mk p256EccCodeImage ["p256_scalarmult_bytes"] p256EccReal_lift

public theorem p256EccReal_exports :
    p256EccReal.exports = ["p256_scalarmult_bytes"] := by
  unfold p256EccReal; rfl

public theorem p256EccReal_image : p256EccReal.image = p256EccCodeImage := by
  unfold p256EccReal; rfl

public noncomputable def p256EccArm64AbiClean : Bool := abiClean p256EccCert.code
public noncomputable def p256EccArm64DoitSafe : Bool := armProgIsDoit p256EccCert.code
public noncomputable def p256EccArm64FieldBranchless : Bool :=
  armProgNoCtl ((chunksCode (p256EccCert.chunks.take 6)).filter (fun d => !isArm64RetDir d))

public theorem p256Ecc_arm64_abiClean : p256EccArm64AbiClean = true :=
  p256Ecc_arm64_abiClean_raw
public theorem p256Ecc_arm64_doit_syntactic : p256EccArm64DoitSafe = true :=
  p256Ecc_arm64_doit_raw
public theorem p256Ecc_arm64_field_branchless : p256EccArm64FieldBranchless = true :=
  p256Ecc_arm64_field_branchless_raw

public theorem p256Ecc_arm64_spec :
    p256EccCodeImage.Spec arm64ByteSem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  p256EccReal_lift (by decide) p256Scalarmult_callSpec

public theorem p256Ecc_arm64_exists_returns (s pt : List UInt8)
    (hs : s.length = 32) (hpt : pt.length = 64)
    (hx : littleEndian (pt.take 32) < p256) (hy : littleEndian (pt.drop 32) < p256) :
    ∃ obs, p256EccCodeImage.Returns arm64ByteSem "p256_scalarmult_bytes"
        p256ScalarmultAbi #[s, pt] obs ∧
      p256ScalarmultProc.Returns #[s, pt] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[p256ScalarMulBytes s pt] := by
  have h := p256Ecc_exists_returns_of_realization p256EccReal
    (by rw [p256EccReal_exports]; decide) s pt hs hpt hx hy
  rwa [p256EccReal_image] at h

public def emitArm64P256EccAsm : Except String String := do
  let hs := p256EccMod.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget p256EccMod.fns hs
  emitArm64DebugAsmChecked p256EccMod.fns code none

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 p256Ecc_arm64_abiClean_raw
#assert_std3 p256Ecc_arm64_doit_raw
#assert_std3 p256Ecc_arm64_field_branchless_raw
#assert_std3 p256EccReal
#assert_std3 p256Ecc_arm64_spec
#assert_std3 p256Ecc_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc
