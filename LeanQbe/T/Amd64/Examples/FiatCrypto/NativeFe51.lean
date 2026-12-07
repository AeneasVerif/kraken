module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization of Curve25519 5×51 Kernels (`Amd64.Examples.FiatCrypto.NativeFe51`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `fe51Cert`: verified x86-64 compiler certificate for all `10` functions of `fe51Unit.mod`
  (`fe51_{mul,sqr,add,sub,carry}` and their five `fe51_*_limbs` byte-buffer C-ABI entries).
- `fe51Img`: kernel-validated `Nat`-literal image exporting all five entry points
  (`["fe51_mul_limbs", "fe51_sqr_limbs", "fe51_add_limbs", "fe51_sub_limbs", "fe51_carry_limbs"]`).
- `fe51_x64_abiClean` and `fe51_x64_doit_syntactic`: kernel-checked ABI cleanliness and syntactic
  DOIT constant-time safety (`0` `.div`/`.idiv`/FP).
- `fe51Real : Realization byteSem fe51Unit`: single closed host-free realization serving all five
  Curve25519 5×51 procs (`fe51_*_x64_spec`, `fe51_*_x64_consistent`, `fe51_*_x64_exists_returns`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `fe51FlatMod `fe51FlatFns ``LeanQbe.T.Examples.FiatCrypto.Curve25519.fe51NativeMod
    fe51NativeMod

end

open scoped LeanQbe.T in
linked_seg_cert! fe51FlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean fe51FlatMod
  (hints := live) (chunkSize := 1)

/-- Transport a `LinkedCert` across `mod₁.fns = mod₂.fns` without unfolding either module,
preserving `chunks` (and hence `code`) definitionally. -/
@[expose] noncomputable def castFe51Cert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod₁ mod₂ : Module} {nX maxBound : Nat}
    (c : LinkedCert T L lt hcl mod₁ [] [] nX maxBound) (h : mod₁.fns = mod₂.fns) :
    LinkedCert T L lt hcl mod₂ [] [] nX maxBound :=
  { chunks := c.chunks
    linkCheck := c.linkCheck
    fns_eq := h.symm.trans c.fns_eq
    supportsAll := fun f hf => c.supportsAll f (h.symm ▸ hf)
    maxBound_le := c.maxBound_le }

/-- Linked x86-64 compiler certificate transported to `fe51Unit.mod` with definitionally
identical machine code (`fe51Cert.code = fe51FlatCert.code`). -/
@[expose] noncomputable def fe51Cert :=
  castFe51Cert (mod₂ := fe51Unit.mod) fe51FlatCert fe51FlatMod_fns_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe51Img := fe51Cert.code
  exports ["fe51_mul_limbs", "fe51_sqr_limbs", "fe51_add_limbs", "fe51_sub_limbs",
    "fe51_carry_limbs"]

theorem fe51_x64_abiClean : abiClean fe51Cert.code = true := by
  t_kernel_rfl

/-- Syntactic x86-64 DOIT constant-time safety (`0` `.div`/`.idiv`/FP instructions). -/
theorem fe51_x64_doit_syntactic : x64ProgIsDoit fe51Cert.code = true := by
  t_kernel_rfl

theorem fe51_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fe51Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (fe51Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck fe51Img.check base).prog = true
  rw [(checkImage_loaded fe51Img.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `fe51Unit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction), shared across all five 5×51 entries. -/
@[expose, native_realization] noncomputable def fe51Real :
    Realization byteSem fe51Unit :=
  realizeLinked fe51Unit fe51Cert (by decide)
    fe51Img ["fe51_mul_limbs", "fe51_sqr_limbs", "fe51_add_limbs", "fe51_sub_limbs",
      "fe51_carry_limbs"]
    (ImageOk.of_checkValidNat fe51Img.valid)
    fe51Img.hostOf fe51Img.loaded fe51_x64_abiClean fe51_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` for `fe51_mul_limbs`. -/
theorem fe51_mul_x64_spec :
    fe51Img.Spec byteSem fe51Dom "fe51_mul_limbs" fe51Abi fe51MulPost :=
  fe51Real.lift (by decide) fe51Mul_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `fe51_sqr_limbs`. -/
theorem fe51_sqr_x64_spec :
    fe51Img.Spec byteSem fe51UnaryDom "fe51_sqr_limbs" fe51UnaryAbi fe51SqrPost :=
  fe51Real.lift (by decide) fe51Sqr_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `fe51_add_limbs`. -/
theorem fe51_add_x64_spec :
    fe51Img.Spec byteSem fe51Dom "fe51_add_limbs" fe51Abi fe51AddPost :=
  fe51Real.lift (by decide) fe51Add_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `fe51_sub_limbs`. -/
theorem fe51_sub_x64_spec :
    fe51Img.Spec byteSem fe51Dom "fe51_sub_limbs" fe51Abi fe51SubPost :=
  fe51Real.lift (by decide) fe51Sub_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `fe51_carry_limbs`. -/
theorem fe51_carry_x64_spec :
    fe51Img.Spec byteSem fe51UnaryDom "fe51_carry_limbs" fe51UnaryAbi fe51CarryPost :=
  fe51Real.lift (by decide) fe51Carry_callSpec

/-- Consistency of `fe51_mul_limbs` on any 40-byte inputs. -/
theorem fe51_mul_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom (fun _ _ => False) :=
  fe51Real.consistent (P := fe51MulProc) (by decide) (fe51Dom_sized40 a b)

/-- Consistency of `fe51_sqr_limbs` on any 40-byte input. -/
theorem fe51_sqr_x64_consistent (a : Nat) :
    ¬ QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False) :=
  fe51Real.consistent (P := fe51SqrProc) (by decide) (fe51UnaryDom_sized40 a)

/-- Consistency of `fe51_add_limbs` on any 40-byte inputs. -/
theorem fe51_add_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom (fun _ _ => False) :=
  fe51Real.consistent (P := fe51AddProc) (by decide) (fe51Dom_sized40 a b)

/-- Consistency of `fe51_sub_limbs` on any 40-byte inputs. -/
theorem fe51_sub_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom (fun _ _ => False) :=
  fe51Real.consistent (P := fe51SubProc) (by decide) (fe51Dom_sized40 a b)

/-- Consistency of `fe51_carry_limbs` on any 40-byte input. -/
theorem fe51_carry_x64_consistent (a : Nat) :
    ¬ QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False) :=
  fe51Real.consistent (P := fe51CarryProc) (by decide) (fe51UnaryDom_sized40 a)

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `fe51MulPost`. -/
theorem fe51_mul_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe51Img.Returns byteSem "fe51_mul_limbs" fe51Abi ins obs ∧
      fe51MulProc.Returns ins obs ∧ fe51MulPost ins obs :=
  fe51Real.exists_returns (P := fe51MulProc) (by decide) (fe51Dom_sized40 a b)

/-- Totality on x86-64: every `a` has a `byteSem` observation satisfying `fe51SqrPost`. -/
theorem fe51_sqr_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a]
    ∃ obs, fe51Img.Returns byteSem "fe51_sqr_limbs" fe51UnaryAbi ins obs ∧
      fe51SqrProc.Returns ins obs ∧ fe51SqrPost ins obs :=
  fe51Real.exists_returns (P := fe51SqrProc) (by decide) (fe51UnaryDom_sized40 a)

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `fe51AddPost`. -/
theorem fe51_add_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe51Img.Returns byteSem "fe51_add_limbs" fe51Abi ins obs ∧
      fe51AddProc.Returns ins obs ∧ fe51AddPost ins obs :=
  fe51Real.exists_returns (P := fe51AddProc) (by decide) (fe51Dom_sized40 a b)

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `fe51SubPost`. -/
theorem fe51_sub_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]
    ∃ obs, fe51Img.Returns byteSem "fe51_sub_limbs" fe51Abi ins obs ∧
      fe51SubProc.Returns ins obs ∧ fe51SubPost ins obs :=
  fe51Real.exists_returns (P := fe51SubProc) (by decide) (fe51Dom_sized40 a b)

/-- Totality on x86-64: every `a` has a `byteSem` observation satisfying `fe51CarryPost`. -/
theorem fe51_carry_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 40 a]
    ∃ obs, fe51Img.Returns byteSem "fe51_carry_limbs" fe51UnaryAbi ins obs ∧
      fe51CarryProc.Returns ins obs ∧ fe51CarryPost ins obs :=
  fe51Real.exists_returns (P := fe51CarryProc) (by decide) (fe51UnaryDom_sized40 a)

end

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51
