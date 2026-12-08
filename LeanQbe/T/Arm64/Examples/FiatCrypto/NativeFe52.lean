module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization & `FEAT_DIT` Audit for Secp256k1 5×52 (`NativeFe52`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary so
downstream dual-arch tests can simultaneously import both `Amd64/.../NativeFe52` and
`Arm64/.../NativeFe52` with zero `_root_.Host` collision:
1. `fe52Cert` / `fe52CodeImage` / `fe52Real : Realization arm64ByteSem fe52Unit`:
   single closed host-free AArch64 `byteSem` realization for all 10 functions of `fe52Unit.mod`
   exporting both raw C-ABI entries (`fe52_{mul,sqr,add,sub,carry}`) and `fe52_*_limbs` wrappers.
2. Kernel-checked `abiClean`, syntactic `armProgIsDoit` (`0` `.UDIV`/`.SDIV`), and branchless
   straight-line certification (`armProgNoCtl`) on the 5 core C-ABI kernels.
3. Computable AAPCS64 `.s` emitter (`emitArm64Fe52Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Secp256k1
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
    `fe52FlatMod `fe52FlatFns ``LeanQbe.T.Examples.FiatCrypto.Secp256k1.fe52NativeMod
    fe52NativeMod

end

private theorem fe52FlatMod_eq : fe52FlatMod = fe52Unit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) fe52FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! fe52FlatCert
  armTarget armLayout armLegalTarget armLabelClean fe52FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def fe52Cert :=
  fe52FlatCert.castModule (mod₂ := fe52Unit.mod) fe52FlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check fe52Img := fe52Cert.code
  exports ["fe52_mul", "fe52_sqr", "fe52_add", "fe52_sub", "fe52_carry",
    "fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"]

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

private theorem fe52_arm64_abiClean_raw : abiClean fe52Cert.code = true := by
  t_kernel_rfl

private theorem fe52_arm64_doit_raw : armProgIsDoit fe52Cert.code = true := by
  t_kernel_rfl

private theorem fe52_arm64_core_fns_eq : chunksFns (fe52Cert.chunks.take 5) = fe52Module.fns :=
  calc
    chunksFns (fe52Cert.chunks.take 5) = (chunksFns fe52Cert.chunks).take 5 := rfl
    _ = fe52Unit.mod.fns.take 5 := congrArg (List.take 5) fe52Cert.fns_eq.symm
    _ = fe52Module.fns := rfl

private theorem fe52_arm64_core_branchless_raw :
    armProgNoCtl ((chunksCode (fe52Cert.chunks.take 5)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem fe52_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + fe52Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf fe52Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def fe52RealRaw : Realization arm64ByteSem fe52Unit :=
  realizeLinked fe52Unit fe52Cert (by decide)
    fe52Img.image ["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
      "fe52_carry_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat fe52Img.core))
    (imageHostOf fe52Img.core) fe52Img.hosts fe52_arm64_abiClean_raw fe52_noLitAddr

/-! ## 3. Public Arch-Free Realization, `FEAT_DIT` Witnesses, & Assembly Emitter -/

/-- Verified AArch64 `CodeImage` for `fe52Unit` (exports raw `fe52_*` and `fe52_*_limbs`). -/
public def fe52CodeImage : CodeImage := fe52Img.image

public theorem fe52Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
        "fe52_carry_limbs"] : List Sym) →
      QbeCallSpec fe52Unit fn abi dom post →
      fe52CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold fe52CodeImage
  exact fe52RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `fe52Unit` (`<= std3`). -/
@[native_realization] public def fe52Real : Realization arm64ByteSem fe52Unit :=
  Realization.mk fe52CodeImage
    ["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"]
    fe52Real_lift

public theorem fe52Real_exports :
    fe52Real.exports =
      ["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
        "fe52_carry_limbs"] := by
  unfold fe52Real; rfl

public theorem fe52Real_image : fe52Real.image = fe52CodeImage := by
  unfold fe52Real; rfl

/-- Opaque AArch64 `abiClean` boolean witness for `fe52Cert.code`. -/
public noncomputable def fe52Arm64AbiClean : Bool := abiClean fe52Cert.code

/-- Opaque syntactic AArch64 `FEAT_DIT` boolean witness (`0` `.UDIV`/`.SDIV`). -/
public noncomputable def fe52Arm64DoitSafe : Bool := armProgIsDoit fe52Cert.code

/-- Opaque branchless witness (`0` branches/calls excluding `ret`) for `fe52Module`. -/
public noncomputable def fe52Arm64CoreBranchless : Bool :=
  armProgNoCtl ((chunksCode (fe52Cert.chunks.take 5)).filter (fun d => !isArm64RetDir d))

public theorem fe52_arm64_abiClean : fe52Arm64AbiClean = true := fe52_arm64_abiClean_raw
public theorem fe52_arm64_doit_syntactic : fe52Arm64DoitSafe = true := fe52_arm64_doit_raw
public theorem fe52_arm64_core_branchless : fe52Arm64CoreBranchless = true :=
  fe52_arm64_core_branchless_raw

public theorem fe52_mul_arm64_spec :
    fe52CodeImage.Spec arm64ByteSem fe52Dom "fe52_mul_limbs" fe52Abi fe52MulPost :=
  fe52Real_lift (by decide) fe52Mul_callSpec

public theorem fe52_sqr_arm64_spec :
    fe52CodeImage.Spec arm64ByteSem fe52UnaryDom "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost :=
  fe52Real_lift (by decide) fe52Sqr_callSpec

public theorem fe52_add_arm64_spec :
    fe52CodeImage.Spec arm64ByteSem fe52Dom "fe52_add_limbs" fe52Abi fe52AddPost :=
  fe52Real_lift (by decide) fe52Add_callSpec

public theorem fe52_sub_arm64_spec :
    fe52CodeImage.Spec arm64ByteSem fe52Dom "fe52_sub_limbs" fe52Abi fe52SubPost :=
  fe52Real_lift (by decide) fe52Sub_callSpec

public theorem fe52_carry_arm64_spec :
    fe52CodeImage.Spec arm64ByteSem fe52UnaryDom "fe52_carry_limbs" fe52UnaryAbi fe52CarryPost :=
  fe52Real_lift (by decide) fe52Carry_callSpec

public theorem fe52_mul_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec fe52Unit "fe52_mul_limbs" fe52Abi fe52Dom (fun _ _ => False) :=
  fe52Real.consistent (P := fe52MulProc) (by rw [fe52Real_exports]; decide) (fe52Dom_sized40 a b)

public theorem fe52_sqr_arm64_consistent (a : Nat) :
    ¬ QbeCallSpec fe52Unit "fe52_sqr_limbs" fe52UnaryAbi fe52UnaryDom (fun _ _ => False) :=
  fe52Real.consistent (P := fe52SqrProc) (by rw [fe52Real_exports]; decide)
    (fe52UnaryDom_sized40 a)

public theorem fe52_mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe52CodeImage.Returns arm64ByteSem "fe52_mul_limbs" fe52Abi ins obs ∧
      fe52MulProc.Returns ins obs ∧ fe52MulPost ins obs := by
  have h := fe52Real.exists_returns (P := fe52MulProc) (by rw [fe52Real_exports]; decide)
    (fe52Dom_sized40 a b)
  rwa [fe52Real_image] at h

public theorem fe52_sqr_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a]
    ∃ obs, fe52CodeImage.Returns arm64ByteSem "fe52_sqr_limbs" fe52UnaryAbi ins obs ∧
      fe52SqrProc.Returns ins obs ∧ fe52SqrPost ins obs := by
  have h := fe52Real.exists_returns (P := fe52SqrProc) (by rw [fe52Real_exports]; decide)
    (fe52UnaryDom_sized40 a)
  rwa [fe52Real_image] at h

public theorem fe52_add_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe52CodeImage.Returns arm64ByteSem "fe52_add_limbs" fe52Abi ins obs ∧
      fe52AddProc.Returns ins obs ∧ fe52AddPost ins obs := by
  have h := fe52Real.exists_returns (P := fe52AddProc) (by rw [fe52Real_exports]; decide)
    (fe52Dom_sized40 a b)
  rwa [fe52Real_image] at h

public theorem fe52_sub_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe52CodeImage.Returns arm64ByteSem "fe52_sub_limbs" fe52Abi ins obs ∧
      fe52SubProc.Returns ins obs ∧ fe52SubPost ins obs := by
  have h := fe52Real.exists_returns (P := fe52SubProc) (by rw [fe52Real_exports]; decide)
    (fe52Dom_sized40 a b)
  rwa [fe52Real_image] at h

public theorem fe52_carry_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a]
    ∃ obs, fe52CodeImage.Returns arm64ByteSem "fe52_carry_limbs" fe52UnaryAbi ins obs ∧
      fe52CarryProc.Returns ins obs ∧ fe52CarryPost ins obs := by
  have h := fe52Real.exists_returns (P := fe52CarryProc) (by rw [fe52Real_exports]; decide)
    (fe52UnaryDom_sized40 a)
  rwa [fe52Real_image] at h

/-- Computable AAPCS64 assembly emitter for `fe52Module` using live hints. -/
public def emitArm64Fe52Asm : Except String String := do
  let hs := fe52Module.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget fe52Module.fns hs
  emitArm64DebugAsmChecked fe52Module.fns code none

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 fe52_arm64_abiClean_raw
#assert_std3 fe52_arm64_doit_raw
#assert_std3 fe52_arm64_core_fns_eq
#assert_std3 fe52_arm64_core_branchless_raw
#assert_std3 fe52Real
#assert_std3 fe52_mul_arm64_spec
#assert_std3 fe52_sqr_arm64_spec
#assert_std3 fe52_add_arm64_spec
#assert_std3 fe52_sub_arm64_spec
#assert_std3 fe52_carry_arm64_spec
#assert_std3 fe52_mul_arm64_consistent
#assert_std3 fe52_sqr_arm64_consistent
#assert_std3 fe52_mul_arm64_exists_returns
#assert_std3 fe52_sqr_arm64_exists_returns

end LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52
