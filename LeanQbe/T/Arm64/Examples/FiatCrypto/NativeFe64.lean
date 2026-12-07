module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization & `FEAT_DIT` Audit for Curve25519 `4×64` (`NativeFe64`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary so
downstream dual-arch tests can simultaneously import both `Amd64/.../NativeFe64` and
`Arm64/.../NativeFe64` with zero `_root_.Host` collision:
1. `fe64Cert` / `fe64CodeImage` / `fe64Real : Realization arm64ByteSem fe64Unit`:
   closed host-free AArch64 `byteSem` realization for all 8 functions of `fe64Unit.mod`.
2. Kernel-checked `abiClean`, syntactic `armProgIsDoit` (`0` `.UDIV`/`.SDIV`), and branchless
   straight-line certification (`armProgNoCtl`) on the 4 core C-ABI kernels.
3. Computable AAPCS64 `.s` emitter (`emitArm64Fe64Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Opaque Host-Free AArch64 `byteSem` Handle -/

/-- Host-free AArch64 byte-fetching machine semantics (`Arm64.Native.byteSem`), kept opaque across
module boundaries so x86-64 and AArch64 realizations compose in one downstream module. -/
public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `arm64_image_check` -/

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `fe64FlatMod `fe64FlatFns ``LeanQbe.T.Examples.FiatCrypto.Curve25519.fe64NativeMod
    fe64NativeMod

end

private theorem fe64FlatMod_eq : fe64FlatMod = fe64Unit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) fe64FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! fe64FlatCert
  armTarget armLayout armLegalTarget armLabelClean fe64FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def fe64Cert :=
  fe64FlatCert.castModule (mod₂ := fe64Unit.mod) fe64FlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe64Img := fe64Cert.code
  exports ["fe64_mul", "fe64_sqr", "fe64_add", "fe64_sub",
    "fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

private theorem fe64_arm64_abiClean_raw : abiClean fe64Cert.code = true := by
  t_kernel_rfl

private theorem fe64_arm64_doit_raw : armProgIsDoit fe64Cert.code = true := by
  t_kernel_rfl

private theorem fe64_arm64_core_fns_eq : chunksFns (fe64Cert.chunks.take 4) = fe64Module.fns :=
  calc
    chunksFns (fe64Cert.chunks.take 4) = (chunksFns fe64Cert.chunks).take 4 := rfl
    _ = fe64Unit.mod.fns.take 4 := congrArg (List.take 4) fe64Cert.fns_eq.symm
    _ = fe64Module.fns := rfl

private theorem fe64_arm64_core_branchless_raw :
    armProgNoCtl ((chunksCode (fe64Cert.chunks.take 4)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem fe64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + fe64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf fe64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def fe64RealRaw : Realization arm64ByteSem fe64Unit :=
  realizeLinked fe64Unit fe64Cert (by decide)
    fe64Img.image ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe64Img.core))
    (imageHostOf fe64Img.core) fe64Img.hosts fe64_arm64_abiClean_raw fe64_noLitAddr

/-! ## 3. Public Arch-Free Realization, `FEAT_DIT` Witnesses, & Assembly Emitter -/

/-- Verified AArch64 `CodeImage` for `fe64Unit` (exports raw `fe64_*` and `fe64_*_limbs`). -/
public def fe64CodeImage : CodeImage := fe64Img.image

public theorem fe64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"] : List Sym) →
      QbeCallSpec fe64Unit fn abi dom post →
      fe64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold fe64CodeImage
  exact fe64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `fe64Unit` (`<= std3`). -/
@[native_realization] public def fe64Real : Realization arm64ByteSem fe64Unit :=
  Realization.mk fe64CodeImage
    ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]
    fe64Real_lift

public theorem fe64Real_exports :
    fe64Real.exports =
      ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"] := by
  unfold fe64Real; rfl

public theorem fe64Real_image : fe64Real.image = fe64CodeImage := by
  unfold fe64Real; rfl

/-- Opaque AArch64 `abiClean` boolean witness for `fe64Cert.code`. -/
public noncomputable def fe64Arm64AbiClean : Bool := abiClean fe64Cert.code

/-- Opaque syntactic AArch64 `FEAT_DIT` boolean witness (`0` `.UDIV`/`.SDIV`). -/
public noncomputable def fe64Arm64DoitSafe : Bool := armProgIsDoit fe64Cert.code

/-- Opaque branchless witness (`0` branches/calls excluding `ret`) for `fe64Module`. -/
public noncomputable def fe64Arm64CoreBranchless : Bool :=
  armProgNoCtl ((chunksCode (fe64Cert.chunks.take 4)).filter (fun d => !isArm64RetDir d))

public theorem fe64_arm64_abiClean : fe64Arm64AbiClean = true := fe64_arm64_abiClean_raw
public theorem fe64_arm64_doit_syntactic : fe64Arm64DoitSafe = true := fe64_arm64_doit_raw
public theorem fe64_arm64_core_branchless : fe64Arm64CoreBranchless = true :=
  fe64_arm64_core_branchless_raw

public theorem fe64_mul_arm64_spec :
    fe64CodeImage.Spec arm64ByteSem fe64Dom "fe64_mul_limbs" fe64Abi fe64MulPost :=
  fe64Real_lift (by decide) fe64Mul_callSpec

public theorem fe64_sqr_arm64_spec :
    fe64CodeImage.Spec arm64ByteSem fe64UnaryDom "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost :=
  fe64Real_lift (by decide) fe64Sqr_callSpec

public theorem fe64_add_arm64_spec :
    fe64CodeImage.Spec arm64ByteSem fe64Dom "fe64_add_limbs" fe64Abi fe64AddPost :=
  fe64Real_lift (by decide) fe64Add_callSpec

public theorem fe64_sub_arm64_spec :
    fe64CodeImage.Spec arm64ByteSem fe64Dom "fe64_sub_limbs" fe64Abi fe64SubPost :=
  fe64Real_lift (by decide) fe64Sub_callSpec

public theorem fe64_mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns arm64ByteSem "fe64_mul_limbs" fe64Abi ins obs ∧
      fe64MulProc.Returns ins obs ∧ fe64MulPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64MulProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

public theorem fe64_sqr_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, fe64CodeImage.Returns arm64ByteSem "fe64_sqr_limbs" fe64UnaryAbi ins obs ∧
      fe64SqrProc.Returns ins obs ∧ fe64SqrPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64SqrProc) (by rw [fe64Real_exports]; decide)
    (fe64UnaryDom_sized32 a)
  rwa [fe64Real_image] at h

public theorem fe64_add_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns arm64ByteSem "fe64_add_limbs" fe64Abi ins obs ∧
      fe64AddProc.Returns ins obs ∧ fe64AddPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64AddProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

public theorem fe64_sub_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns arm64ByteSem "fe64_sub_limbs" fe64Abi ins obs ∧
      fe64SubProc.Returns ins obs ∧ fe64SubPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64SubProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

/-- Computable AAPCS64 assembly emitter for `fe64Module` using live hints. -/
public def emitArm64Fe64Asm : Except String String := do
  let hs := fe64Module.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget fe64Module.fns hs
  emitArm64DebugAsmChecked fe64Module.fns code none

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 fe64_arm64_abiClean_raw
#assert_std3 fe64_arm64_doit_raw
#assert_std3 fe64_arm64_core_fns_eq
#assert_std3 fe64_arm64_core_branchless_raw
#assert_std3 fe64Real
#assert_std3 fe64_mul_arm64_spec
#assert_std3 fe64_sqr_arm64_spec
#assert_std3 fe64_add_arm64_spec
#assert_std3 fe64_sub_arm64_spec
#assert_std3 fe64_mul_arm64_exists_returns
#assert_std3 fe64_sqr_arm64_exists_returns
#assert_std3 fe64_add_arm64_exists_returns
#assert_std3 fe64_sub_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64
