module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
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
meta import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization & `FEAT_DIT` Audit for P-384 & Curve448 (`NativeP384C448`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary:
1. `p384C448Real : Realization arm64ByteSem p384C448Unit`: closed host-free AArch64 `byteSem`
   realization for all 12 functions of `p384C448Unit.mod`.
2. Kernel-checked `abiClean`, syntactic `armProgIsDoit`, and branchless straight-line
   certification (`armProgNoCtl`) on the 6 core C-ABI kernels.
3. Computable AAPCS64 `.s` emitter (`emitArm64P384C448Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P384Curve448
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
    `p384C448FlatMod `p384C448FlatFns
    ``LeanQbe.T.Examples.FiatCrypto.P384Curve448.p384C448NativeMod
    p384C448NativeMod

end

private theorem p384C448FlatMod_eq : p384C448FlatMod = p384C448Unit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    p384C448FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! p384C448FlatCert
  armTarget armLayout armLegalTarget armLabelClean p384C448FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def p384C448Cert :=
  p384C448FlatCert.castModule (mod₂ := p384C448Unit.mod) p384C448FlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p384C448Img := p384C448Cert.code
  exports ["p384_mul", "p384_add", "p384_sub", "c448_mul", "c448_add", "c448_sub",
    "p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
    "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

private theorem p384C448_arm64_abiClean_raw : abiClean p384C448Cert.code = true := by
  t_kernel_rfl

private theorem p384C448_arm64_doit_raw : armProgIsDoit p384C448Cert.code = true := by
  t_kernel_rfl

private theorem p384C448_arm64_core_fns_eq :
    chunksFns (p384C448Cert.chunks.take 6) = p384C448Module.fns :=
  calc
    chunksFns (p384C448Cert.chunks.take 6) = (chunksFns p384C448Cert.chunks).take 6 := rfl
    _ = p384C448Unit.mod.fns.take 6 := congrArg (List.take 6) p384C448Cert.fns_eq.symm
    _ = p384C448Module.fns := rfl

private theorem p384C448_arm64_core_branchless_raw :
    armProgNoCtl ((chunksCode (p384C448Cert.chunks.take 6)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem p384C448_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + p384C448Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf p384C448Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def p384C448RealRaw : Realization arm64ByteSem p384C448Unit :=
  realizeLinked p384C448Unit p384C448Cert (by decide)
    p384C448Img.image
    ["p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
     "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat p384C448Img.core))
    (imageHostOf p384C448Img.core) p384C448Img.hosts p384C448_arm64_abiClean_raw
    p384C448_noLitAddr

/-! ## 3. Public Arch-Free Realization, `FEAT_DIT` Witnesses, & Assembly Emitter -/

public def p384C448CodeImage : CodeImage := p384C448Img.image

public theorem p384C448Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
        "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"] : List Sym) →
      QbeCallSpec p384C448Unit fn abi dom post →
      p384C448CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold p384C448CodeImage
  exact p384C448RealRaw.lift

@[native_realization] public def p384C448Real : Realization arm64ByteSem p384C448Unit :=
  Realization.mk p384C448CodeImage
    ["p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
     "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"]
    p384C448Real_lift

public theorem p384C448Real_exports :
    p384C448Real.exports =
      ["p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
       "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"] := by
  unfold p384C448Real; rfl

public theorem p384C448Real_image : p384C448Real.image = p384C448CodeImage := by
  unfold p384C448Real; rfl

public noncomputable def p384C448Arm64AbiClean : Bool := abiClean p384C448Cert.code
public noncomputable def p384C448Arm64DoitSafe : Bool := armProgIsDoit p384C448Cert.code
public noncomputable def p384C448Arm64CoreBranchless : Bool :=
  armProgNoCtl ((chunksCode (p384C448Cert.chunks.take 6)).filter (fun d => !isArm64RetDir d))

public theorem p384C448_arm64_abiClean : p384C448Arm64AbiClean = true :=
  p384C448_arm64_abiClean_raw
public theorem p384C448_arm64_doit_syntactic : p384C448Arm64DoitSafe = true :=
  p384C448_arm64_doit_raw
public theorem p384C448_arm64_core_branchless : p384C448Arm64CoreBranchless = true :=
  p384C448_arm64_core_branchless_raw

public theorem p384_mul_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem p384Dom "p384_mul_limbs" p384Abi p384MulPost :=
  p384C448Real_lift (by decide) p384Mul_callSpec

public theorem p384_add_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem p384Dom "p384_add_limbs" p384Abi p384AddPost :=
  p384C448Real_lift (by decide) p384Add_callSpec

public theorem p384_sub_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem p384Dom "p384_sub_limbs" p384Abi p384SubPost :=
  p384C448Real_lift (by decide) p384Sub_callSpec

public theorem c448_mul_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem c448Dom "c448_mul_limbs" c448Abi c448MulPost :=
  p384C448Real_lift (by decide) c448Mul_callSpec

public theorem c448_add_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem c448Dom "c448_add_limbs" c448Abi c448AddPost :=
  p384C448Real_lift (by decide) c448Add_callSpec

public theorem c448_sub_arm64_spec :
    p384C448CodeImage.Spec arm64ByteSem c448Dom "c448_sub_limbs" c448Abi c448SubPost :=
  p384C448Real_lift (by decide) c448Sub_callSpec

public theorem p384_mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 48 a, SizedBytes.ofNat 48 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "p384_mul_limbs" p384Abi ins obs ∧
      p384MulProc.Returns ins obs ∧ p384MulPost ins obs := by
  have h := p384C448Real.exists_returns (P := p384MulProc)
    (by rw [p384C448Real_exports]; decide) (p384Dom_sized48 a b)
  rwa [p384C448Real_image] at h

public theorem p384_add_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 48 a, SizedBytes.ofNat 48 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "p384_add_limbs" p384Abi ins obs ∧
      p384AddProc.Returns ins obs ∧ p384AddPost ins obs := by
  have h := p384C448Real.exists_returns (P := p384AddProc)
    (by rw [p384C448Real_exports]; decide) (p384Dom_sized48 a b)
  rwa [p384C448Real_image] at h

public theorem p384_sub_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 48 a, SizedBytes.ofNat 48 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "p384_sub_limbs" p384Abi ins obs ∧
      p384SubProc.Returns ins obs ∧ p384SubPost ins obs := by
  have h := p384C448Real.exists_returns (P := p384SubProc)
    (by rw [p384C448Real_exports]; decide) (p384Dom_sized48 a b)
  rwa [p384C448Real_image] at h

public theorem c448_mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 64 a, SizedBytes.ofNat 64 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "c448_mul_limbs" c448Abi ins obs ∧
      c448MulProc.Returns ins obs ∧ c448MulPost ins obs := by
  have h := p384C448Real.exists_returns (P := c448MulProc)
    (by rw [p384C448Real_exports]; decide) (c448Dom_sized64 a b)
  rwa [p384C448Real_image] at h

public theorem c448_add_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 64 a, SizedBytes.ofNat 64 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "c448_add_limbs" c448Abi ins obs ∧
      c448AddProc.Returns ins obs ∧ c448AddPost ins obs := by
  have h := p384C448Real.exists_returns (P := c448AddProc)
    (by rw [p384C448Real_exports]; decide) (c448Dom_sized64 a b)
  rwa [p384C448Real_image] at h

public theorem c448_sub_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 64 a, SizedBytes.ofNat 64 b]
    ∃ obs, p384C448CodeImage.Returns arm64ByteSem "c448_sub_limbs" c448Abi ins obs ∧
      c448SubProc.Returns ins obs ∧ c448SubPost ins obs := by
  have h := p384C448Real.exists_returns (P := c448SubProc)
    (by rw [p384C448Real_exports]; decide) (c448Dom_sized64 a b)
  rwa [p384C448Real_image] at h

public def emitArm64P384C448Asm : Except String String := do
  let hs := p384C448Module.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget p384C448Module.fns hs
  emitArm64DebugAsmChecked p384C448Module.fns code none

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 p384C448_arm64_abiClean_raw
#assert_std3 p384C448_arm64_doit_raw
#assert_std3 p384C448_arm64_core_fns_eq
#assert_std3 p384C448_arm64_core_branchless_raw
#assert_std3 p384C448Real
#assert_std3 p384_mul_arm64_spec
#assert_std3 p384_add_arm64_spec
#assert_std3 p384_sub_arm64_spec
#assert_std3 c448_mul_arm64_spec
#assert_std3 c448_add_arm64_spec
#assert_std3 c448_sub_arm64_spec
#assert_std3 p384_mul_arm64_exists_returns
#assert_std3 c448_mul_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448
