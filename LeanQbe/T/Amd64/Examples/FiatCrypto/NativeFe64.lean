module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization & DOIT Audit for Curve25519 `4×64` (`NativeFe64`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
downstream dual-arch tests can simultaneously import both `Amd64/.../NativeFe64` and
`Arm64/.../NativeFe64` with zero `_root_.Host` collision:
1. `fe64Cert` / `fe64CodeImage` / `fe64Real : Realization x64ByteSem fe64Unit`:
   closed host-free x86-64 `byteSem` realization for all 8 functions of `fe64Unit.mod`.
2. Kernel-checked `abiClean`, syntactic `x64ProgIsDoit` (`0` `.div`/`.idiv`/FP), and branchless
   straight-line certification (`x64ProgNoCtl`) on the 4 core C-ABI kernels.
3. Computable AT&T x86-64 `.s` emitter (`emitX64Fe64Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

/-- Host-free x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`), kept opaque across
module boundaries so x86-64 and AArch64 realizations compose in one downstream module. -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `x64_native_image` -/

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
  x64Target x64Layout x64LegalTarget x64LabelClean fe64FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def fe64Cert :=
  fe64FlatCert.castModule (mod₂ := fe64Unit.mod) fe64FlatMod_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe64Img := fe64Cert.code
  exports ["fe64_mul", "fe64_sqr", "fe64_add", "fe64_sub",
    "fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

private theorem fe64_x64_abiClean_raw : abiClean fe64Cert.code = true := by
  t_kernel_rfl

private theorem fe64_x64_doit_raw : x64ProgIsDoit fe64Cert.code = true := by
  t_kernel_rfl

private theorem fe64_x64_core_fns_eq : chunksFns (fe64Cert.chunks.take 4) = fe64Module.fns :=
  calc
    chunksFns (fe64Cert.chunks.take 4) = (chunksFns fe64Cert.chunks).take 4 := rfl
    _ = fe64Unit.mod.fns.take 4 := congrArg (List.take 4) fe64Cert.fns_eq.symm
    _ = fe64Module.fns := rfl

private theorem fe64_x64_core_branchless_raw :
    x64ProgNoCtl ((chunksCode (fe64Cert.chunks.take 4)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem fe64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fe64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (fe64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck fe64Img.check base).prog = true
  rw [(checkImage_loaded fe64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def fe64RealRaw : Realization x64ByteSem fe64Unit :=
  realizeLinked fe64Unit fe64Cert (by decide)
    fe64Img ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]
    (ImageOk.of_checkValidNat fe64Img.valid)
    fe64Img.hostOf fe64Img.loaded fe64_x64_abiClean_raw fe64_noBareRelLabel

/-! ## 3. Public Arch-Free Realization, DOIT Witnesses, & Assembly Emitter -/

/-- Verified x86-64 `CodeImage` for `fe64Unit` (exports raw `fe64_*` and `fe64_*_limbs`). -/
public def fe64CodeImage : CodeImage := fe64Img

public theorem fe64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"] : List Sym) →
      QbeCallSpec fe64Unit fn abi dom post →
      fe64CodeImage.Spec x64ByteSem dom fn abi post := by
  unfold fe64CodeImage
  exact fe64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `fe64Unit` (`<= std3`). -/
@[native_realization] public def fe64Real : Realization x64ByteSem fe64Unit :=
  Realization.mk fe64CodeImage
    ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"]
    fe64Real_lift

public theorem fe64Real_exports :
    fe64Real.exports =
      ["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"] := by
  unfold fe64Real; rfl

public theorem fe64Real_image : fe64Real.image = fe64CodeImage := by
  unfold fe64Real; rfl

/-- Opaque x86-64 `abiClean` boolean witness for `fe64Cert.code`. -/
public noncomputable def fe64X64AbiClean : Bool := abiClean fe64Cert.code

/-- Opaque syntactic x86-64 DOIT boolean witness (`0` `.div`/`.idiv`/FP) for `fe64Cert.code`. -/
public noncomputable def fe64X64DoitSafe : Bool := x64ProgIsDoit fe64Cert.code

/-- Opaque branchless witness (`0` branches/jumps/calls excluding `ret`) for `fe64Module`. -/
public noncomputable def fe64X64CoreBranchless : Bool :=
  x64ProgNoCtl ((chunksCode (fe64Cert.chunks.take 4)).filter (fun d => !isX64RetDir d))

public theorem fe64_x64_abiClean : fe64X64AbiClean = true := fe64_x64_abiClean_raw
public theorem fe64_x64_doit_syntactic : fe64X64DoitSafe = true := fe64_x64_doit_raw
public theorem fe64_x64_core_branchless : fe64X64CoreBranchless = true :=
  fe64_x64_core_branchless_raw

public theorem fe64_mul_x64_spec :
    fe64CodeImage.Spec x64ByteSem fe64Dom "fe64_mul_limbs" fe64Abi fe64MulPost :=
  fe64Real_lift (by decide) fe64Mul_callSpec

public theorem fe64_sqr_x64_spec :
    fe64CodeImage.Spec x64ByteSem fe64UnaryDom "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost :=
  fe64Real_lift (by decide) fe64Sqr_callSpec

public theorem fe64_add_x64_spec :
    fe64CodeImage.Spec x64ByteSem fe64Dom "fe64_add_limbs" fe64Abi fe64AddPost :=
  fe64Real_lift (by decide) fe64Add_callSpec

public theorem fe64_sub_x64_spec :
    fe64CodeImage.Spec x64ByteSem fe64Dom "fe64_sub_limbs" fe64Abi fe64SubPost :=
  fe64Real_lift (by decide) fe64Sub_callSpec

public theorem fe64_mul_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns x64ByteSem "fe64_mul_limbs" fe64Abi ins obs ∧
      fe64MulProc.Returns ins obs ∧ fe64MulPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64MulProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

public theorem fe64_sqr_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, fe64CodeImage.Returns x64ByteSem "fe64_sqr_limbs" fe64UnaryAbi ins obs ∧
      fe64SqrProc.Returns ins obs ∧ fe64SqrPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64SqrProc) (by rw [fe64Real_exports]; decide)
    (fe64UnaryDom_sized32 a)
  rwa [fe64Real_image] at h

public theorem fe64_add_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns x64ByteSem "fe64_add_limbs" fe64Abi ins obs ∧
      fe64AddProc.Returns ins obs ∧ fe64AddPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64AddProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

public theorem fe64_sub_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, fe64CodeImage.Returns x64ByteSem "fe64_sub_limbs" fe64Abi ins obs ∧
      fe64SubProc.Returns ins obs ∧ fe64SubPost ins obs := by
  have h := fe64Real.exists_returns (P := fe64SubProc) (by rw [fe64Real_exports]; decide)
    (fe64Dom_sized32 a b)
  rwa [fe64Real_image] at h

/-- Computable AT&T x86-64 assembly emitter for `fe64Module` using live hints. -/
public def emitX64Fe64Asm : Except String String := do
  let hs := fe64Module.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget fe64Module.fns hs
  pure (emitX64DebugAsm fe64Module.fns code (some hs))

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 fe64_x64_abiClean_raw
#assert_std3 fe64_x64_doit_raw
#assert_std3 fe64_x64_core_fns_eq
#assert_std3 fe64_x64_core_branchless_raw
#assert_std3 fe64Real
#assert_std3 fe64_mul_x64_spec
#assert_std3 fe64_sqr_x64_spec
#assert_std3 fe64_add_x64_spec
#assert_std3 fe64_sub_x64_spec
#assert_std3 fe64_mul_x64_exists_returns
#assert_std3 fe64_sqr_x64_exists_returns
#assert_std3 fe64_add_x64_exists_returns
#assert_std3 fe64_sub_x64_exists_returns

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64
