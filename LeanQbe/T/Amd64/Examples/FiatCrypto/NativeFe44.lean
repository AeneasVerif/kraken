module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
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
meta import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization & DOIT Audit for Poly1305 3×44 (`Amd64.Examples.FiatCrypto.NativeFe44`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
downstream dual-arch tests can simultaneously import both `Amd64/.../NativeFe44` and
`Arm64/.../NativeFe44` with zero `_root_.Host` collision:
1. `fe44Cert` / `fe44CodeImage` / `fe44Real : Realization x64ByteSem fe44Unit`:
   single closed host-free x86-64 `byteSem` realization for all 10 functions of `fe44Unit.mod`
   exporting both raw C-ABI entries (`fe44_{mul,sqr,add,sub,carry}`) and `fe44_*_limbs` wrappers.
2. Kernel-checked `abiClean`, syntactic `x64ProgIsDoit` (`0` `.div`/`.idiv`/FP), and branchless
   straight-line certification (`x64ProgNoCtl`) on the 5 core C-ABI kernels.
3. Computable AT&T x86-64 `.s` emitter (`emitX64Fe44Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Poly1305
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
    `fe44FlatMod `fe44FlatFns ``LeanQbe.T.Examples.FiatCrypto.Poly1305.fe44NativeMod
    fe44NativeMod

end

private theorem fe44FlatMod_eq : fe44FlatMod = fe44Unit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) fe44FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! fe44FlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean fe44FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def fe44Cert :=
  fe44FlatCert.castModule (mod₂ := fe44Unit.mod) fe44FlatMod_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe44Img := fe44Cert.code
  exports ["fe44_mul", "fe44_sqr", "fe44_add", "fe44_sub", "fe44_carry",
    "fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs", "fe44_carry_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

private theorem fe44_x64_abiClean_raw : abiClean fe44Cert.code = true := by
  t_kernel_rfl

private theorem fe44_x64_doit_raw : x64ProgIsDoit fe44Cert.code = true := by
  t_kernel_rfl

private theorem fe44_x64_core_fns_eq : chunksFns (fe44Cert.chunks.take 5) = fe44Module.fns :=
  calc
    chunksFns (fe44Cert.chunks.take 5) = (chunksFns fe44Cert.chunks).take 5 := rfl
    _ = fe44Unit.mod.fns.take 5 := congrArg (List.take 5) fe44Cert.fns_eq.symm
    _ = fe44Module.fns := rfl

private theorem fe44_x64_core_branchless_raw :
    x64ProgNoCtl ((chunksCode (fe44Cert.chunks.take 5)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem fe44_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fe44Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (fe44Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck fe44Img.check base).prog = true
  rw [(checkImage_loaded fe44Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def fe44RealRaw : Realization x64ByteSem fe44Unit :=
  realizeLinked fe44Unit fe44Cert (by decide)
    fe44Img ["fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs",
      "fe44_carry_limbs"]
    (ImageOk.of_checkValidNat fe44Img.valid)
    fe44Img.hostOf fe44Img.loaded fe44_x64_abiClean_raw fe44_noBareRelLabel

/-! ## 3. Public Arch-Free Realization, DOIT Witnesses, & Assembly Emitter -/

/-- Verified x86-64 `CodeImage` for `fe44Unit` (exports raw `fe44_*` and `fe44_*_limbs`). -/
public def fe44CodeImage : CodeImage := fe44Img

public theorem fe44Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs",
        "fe44_carry_limbs"] : List Sym) →
      QbeCallSpec fe44Unit fn abi dom post →
      fe44CodeImage.Spec x64ByteSem dom fn abi post := by
  unfold fe44CodeImage
  exact fe44RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `fe44Unit` (`<= std3`). -/
@[native_realization] public def fe44Real : Realization x64ByteSem fe44Unit :=
  Realization.mk fe44CodeImage
    ["fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs", "fe44_carry_limbs"]
    fe44Real_lift

public theorem fe44Real_exports :
    fe44Real.exports =
      ["fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs",
        "fe44_carry_limbs"] := by
  unfold fe44Real; rfl

public theorem fe44Real_image : fe44Real.image = fe44CodeImage := by
  unfold fe44Real; rfl

/-- Opaque x86-64 `abiClean` boolean witness for `fe44Cert.code`. -/
public noncomputable def fe44X64AbiClean : Bool := abiClean fe44Cert.code

/-- Opaque syntactic x86-64 DOIT boolean witness (`0` `.div`/`.idiv`/FP) for `fe44Cert.code`. -/
public noncomputable def fe44X64DoitSafe : Bool := x64ProgIsDoit fe44Cert.code

/-- Opaque branchless witness (`0` branches/jumps/calls excluding `ret`) for `fe44Module`. -/
public noncomputable def fe44X64CoreBranchless : Bool :=
  x64ProgNoCtl ((chunksCode (fe44Cert.chunks.take 5)).filter (fun d => !isX64RetDir d))

public theorem fe44_x64_abiClean : fe44X64AbiClean = true := fe44_x64_abiClean_raw
public theorem fe44_x64_doit_syntactic : fe44X64DoitSafe = true := fe44_x64_doit_raw
public theorem fe44_x64_core_branchless : fe44X64CoreBranchless = true :=
  fe44_x64_core_branchless_raw

public theorem fe44_mul_x64_spec :
    fe44CodeImage.Spec x64ByteSem fe44Dom "fe44_mul_limbs" fe44Abi fe44MulPost :=
  fe44Real_lift (by decide) fe44Mul_callSpec

public theorem fe44_sqr_x64_spec :
    fe44CodeImage.Spec x64ByteSem fe44UnaryDom "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost :=
  fe44Real_lift (by decide) fe44Sqr_callSpec

public theorem fe44_add_x64_spec :
    fe44CodeImage.Spec x64ByteSem fe44Dom "fe44_add_limbs" fe44Abi fe44AddPost :=
  fe44Real_lift (by decide) fe44Add_callSpec

public theorem fe44_sub_x64_spec :
    fe44CodeImage.Spec x64ByteSem fe44Dom "fe44_sub_limbs" fe44Abi fe44SubPost :=
  fe44Real_lift (by decide) fe44Sub_callSpec

public theorem fe44_carry_x64_spec :
    fe44CodeImage.Spec x64ByteSem fe44UnaryDom "fe44_carry_limbs" fe44UnaryAbi fe44CarryPost :=
  fe44Real_lift (by decide) fe44Carry_callSpec

public theorem fe44_mul_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec fe44Unit "fe44_mul_limbs" fe44Abi fe44Dom (fun _ _ => False) :=
  fe44Real.consistent (P := fe44MulProc) (by rw [fe44Real_exports]; decide) (fe44Dom_sized24 a b)

public theorem fe44_sqr_x64_consistent (a : Nat) :
    ¬ QbeCallSpec fe44Unit "fe44_sqr_limbs" fe44UnaryAbi fe44UnaryDom (fun _ _ => False) :=
  fe44Real.consistent (P := fe44SqrProc) (by rw [fe44Real_exports]; decide)
    (fe44UnaryDom_sized24 a)

public theorem fe44_mul_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 24 a, SizedBytes.ofNat 24 b]
    ∃ obs, fe44CodeImage.Returns x64ByteSem "fe44_mul_limbs" fe44Abi ins obs ∧
      fe44MulProc.Returns ins obs ∧ fe44MulPost ins obs := by
  have h := fe44Real.exists_returns (P := fe44MulProc) (by rw [fe44Real_exports]; decide)
    (fe44Dom_sized24 a b)
  rwa [fe44Real_image] at h

public theorem fe44_sqr_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 24 a]
    ∃ obs, fe44CodeImage.Returns x64ByteSem "fe44_sqr_limbs" fe44UnaryAbi ins obs ∧
      fe44SqrProc.Returns ins obs ∧ fe44SqrPost ins obs := by
  have h := fe44Real.exists_returns (P := fe44SqrProc) (by rw [fe44Real_exports]; decide)
    (fe44UnaryDom_sized24 a)
  rwa [fe44Real_image] at h

public theorem fe44_add_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 24 a, SizedBytes.ofNat 24 b]
    ∃ obs, fe44CodeImage.Returns x64ByteSem "fe44_add_limbs" fe44Abi ins obs ∧
      fe44AddProc.Returns ins obs ∧ fe44AddPost ins obs := by
  have h := fe44Real.exists_returns (P := fe44AddProc) (by rw [fe44Real_exports]; decide)
    (fe44Dom_sized24 a b)
  rwa [fe44Real_image] at h

public theorem fe44_sub_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 24 a, SizedBytes.ofNat 24 b]
    ∃ obs, fe44CodeImage.Returns x64ByteSem "fe44_sub_limbs" fe44Abi ins obs ∧
      fe44SubProc.Returns ins obs ∧ fe44SubPost ins obs := by
  have h := fe44Real.exists_returns (P := fe44SubProc) (by rw [fe44Real_exports]; decide)
    (fe44Dom_sized24 a b)
  rwa [fe44Real_image] at h

public theorem fe44_carry_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 24 a]
    ∃ obs, fe44CodeImage.Returns x64ByteSem "fe44_carry_limbs" fe44UnaryAbi ins obs ∧
      fe44CarryProc.Returns ins obs ∧ fe44CarryPost ins obs := by
  have h := fe44Real.exists_returns (P := fe44CarryProc) (by rw [fe44Real_exports]; decide)
    (fe44UnaryDom_sized24 a)
  rwa [fe44Real_image] at h

/-- Computable AT&T x86-64 assembly emitter for `fe44Module` using live hints. -/
public def emitX64Fe44Asm : Except String String := do
  let hs := fe44Module.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget fe44Module.fns hs
  pure (emitX64DebugAsm fe44Module.fns code (some hs))

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 fe44_x64_abiClean_raw
#assert_std3 fe44_x64_doit_raw
#assert_std3 fe44_x64_core_fns_eq
#assert_std3 fe44_x64_core_branchless_raw
#assert_std3 fe44Real
#assert_std3 fe44_mul_x64_spec
#assert_std3 fe44_sqr_x64_spec
#assert_std3 fe44_add_x64_spec
#assert_std3 fe44_sub_x64_spec
#assert_std3 fe44_carry_x64_spec
#assert_std3 fe44_mul_x64_consistent
#assert_std3 fe44_sqr_x64_consistent
#assert_std3 fe44_mul_x64_exists_returns
#assert_std3 fe44_sqr_x64_exists_returns

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44
