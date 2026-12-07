module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.DebugAsm
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization & `FEAT_DIT` Audit for P-256 Add/Sub/Opp/Select (`NativeP256AddSub`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary:
1. `p256AddSubReal : Realization arm64ByteSem p256AddSubUnit`: closed host-free AArch64 `byteSem`
   realization for all 8 functions of `p256AddSubUnit.mod`.
2. Kernel-checked `abiClean`, syntactic `armProgIsDoit`, and branchless straight-line
   certification (`armProgNoCtl`) on the 4 core C-ABI kernels.
3. Computable AAPCS64 `.s` emitter (`emitArm64P256AddSubAsm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256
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
    `p256ASFlatMod `p256ASFlatFns
    ``LeanQbe.T.Examples.FiatCrypto.P256.p256AddSubNativeMod
    p256AddSubNativeMod

end

private theorem p256ASFlatMod_eq : p256ASFlatMod = p256AddSubUnit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) p256ASFlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! p256ASFlatCert
  armTarget armLayout armLegalTarget armLabelClean p256ASFlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def p256ASCert :=
  p256ASFlatCert.castModule (mod₂ := p256AddSubUnit.mod) p256ASFlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256ASImg := p256ASCert.code
  exports ["p256_add", "p256_sub", "p256_opp", "p256_selectznz",
    "p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

private theorem p256AS_arm64_abiClean_raw : abiClean p256ASCert.code = true := by
  t_kernel_rfl

private theorem p256AS_arm64_doit_raw : armProgIsDoit p256ASCert.code = true := by
  t_kernel_rfl

private theorem p256AS_arm64_core_fns_eq :
    chunksFns (p256ASCert.chunks.take 4) = p256AddSubModule.fns :=
  calc
    chunksFns (p256ASCert.chunks.take 4) = (chunksFns p256ASCert.chunks).take 4 := rfl
    _ = p256AddSubUnit.mod.fns.take 4 := congrArg (List.take 4) p256ASCert.fns_eq.symm
    _ = p256AddSubModule.fns := rfl

private theorem p256AS_arm64_core_branchless_raw :
    armProgNoCtl ((chunksCode (p256ASCert.chunks.take 4)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem p256AS_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + p256ASImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf p256ASImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def p256ASRealRaw : Realization arm64ByteSem p256AddSubUnit :=
  realizeLinked p256AddSubUnit p256ASCert (by decide)
    p256ASImg.image
    ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256ASImg.core))
    (imageHostOf p256ASImg.core) p256ASImg.hosts p256AS_arm64_abiClean_raw p256AS_noLitAddr

/-! ## 3. Public Arch-Free Realization, `FEAT_DIT` Witnesses, & Assembly Emitter -/

public def p256AddSubCodeImage : CodeImage := p256ASImg.image

public theorem p256AddSubReal_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs",
        "p256_selectznz_limbs"] : List Sym) →
      QbeCallSpec p256AddSubUnit fn abi dom post →
      p256AddSubCodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold p256AddSubCodeImage
  exact p256ASRealRaw.lift

@[native_realization] public def p256AddSubReal : Realization arm64ByteSem p256AddSubUnit :=
  Realization.mk p256AddSubCodeImage
    ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]
    p256AddSubReal_lift

public theorem p256AddSubReal_exports :
    p256AddSubReal.exports =
      ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"] := by
  unfold p256AddSubReal; rfl

public theorem p256AddSubReal_image : p256AddSubReal.image = p256AddSubCodeImage := by
  unfold p256AddSubReal; rfl

public noncomputable def p256ASArm64AbiClean : Bool := abiClean p256ASCert.code
public noncomputable def p256ASArm64DoitSafe : Bool := armProgIsDoit p256ASCert.code
public noncomputable def p256ASArm64CoreBranchless : Bool :=
  armProgNoCtl ((chunksCode (p256ASCert.chunks.take 4)).filter (fun d => !isArm64RetDir d))

public theorem p256AS_arm64_abiClean : p256ASArm64AbiClean = true := p256AS_arm64_abiClean_raw
public theorem p256AS_arm64_doit_syntactic : p256ASArm64DoitSafe = true := p256AS_arm64_doit_raw
public theorem p256AS_arm64_core_branchless : p256ASArm64CoreBranchless = true :=
  p256AS_arm64_core_branchless_raw

public theorem p256_add_arm64_spec :
    p256AddSubCodeImage.Spec arm64ByteSem p256ASBinDom "p256_add_limbs"
      p256ASBinAbi p256AddPost :=
  p256AddSubReal_lift (by decide) p256Add_callSpec

public theorem p256_sub_arm64_spec :
    p256AddSubCodeImage.Spec arm64ByteSem p256ASBinDom "p256_sub_limbs"
      p256ASBinAbi p256SubPost :=
  p256AddSubReal_lift (by decide) p256Sub_callSpec

public theorem p256_opp_arm64_spec :
    p256AddSubCodeImage.Spec arm64ByteSem p256ASUnaryDom "p256_opp_limbs"
      p256ASUnaryAbi p256OppPost :=
  p256AddSubReal_lift (by decide) p256Opp_callSpec

public theorem p256_selectznz_arm64_spec :
    p256AddSubCodeImage.Spec arm64ByteSem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost :=
  p256AddSubReal_lift (by decide) p256Selectznz_callSpec

public theorem p256_add_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns arm64ByteSem "p256_add_limbs" p256ASBinAbi ins obs ∧
      p256AddProc.Returns ins obs ∧ p256AddPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256AddProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASBinDom_sized32 a b)
  rwa [p256AddSubReal_image] at h

public theorem p256_sub_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns arm64ByteSem "p256_sub_limbs" p256ASBinAbi ins obs ∧
      p256SubProc.Returns ins obs ∧ p256SubPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256SubProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASBinDom_sized32 a b)
  rwa [p256AddSubReal_image] at h

public theorem p256_opp_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256AddSubCodeImage.Returns arm64ByteSem "p256_opp_limbs" p256ASUnaryAbi ins obs ∧
      p256OppProc.Returns ins obs ∧ p256OppPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256OppProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASUnaryDom_sized32 a)
  rwa [p256AddSubReal_image] at h

public theorem p256_selectznz_arm64_exists_returns (cond a b : Nat) :
    let ins := sizedInputs
      #[SizedBytes.ofNat 8 cond, SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns arm64ByteSem "p256_selectznz_limbs"
        p256SelectznzAbi ins obs ∧
      p256SelectznzProc.Returns ins obs ∧ p256SelectznzPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256SelectznzProc)
    (by rw [p256AddSubReal_exports]; decide) (p256SelectznzDom_sized cond a b)
  rwa [p256AddSubReal_image] at h

public def emitArm64P256AddSubAsm : Except String String := do
  let hs := p256AddSubModule.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget p256AddSubModule.fns hs
  emitArm64DebugAsmChecked p256AddSubModule.fns code none

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 p256AS_arm64_abiClean_raw
#assert_std3 p256AS_arm64_doit_raw
#assert_std3 p256AS_arm64_core_fns_eq
#assert_std3 p256AS_arm64_core_branchless_raw
#assert_std3 p256AddSubReal
#assert_std3 p256_add_arm64_spec
#assert_std3 p256_sub_arm64_spec
#assert_std3 p256_opp_arm64_spec
#assert_std3 p256_selectznz_arm64_spec
#assert_std3 p256_add_arm64_exists_returns
#assert_std3 p256_sub_arm64_exists_returns
#assert_std3 p256_opp_arm64_exists_returns
#assert_std3 p256_selectznz_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub
