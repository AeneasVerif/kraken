/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
public import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Core.FullCert
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Master End-to-End Formal Soundness & Consistency Certificate (`LeanKernel/SoundnessCert`)

Architecture-free (`0` X64 / `Amd64` / `Arm64` / `AArch64` imports, `0` `sorry`, `0` custom
axioms, `100% <= std3`) master certificate composing every verified layer of `LeanKernel`:

1. **Layer 1A+1B Declarative CIC, Consistency, Adequacy & Concrete `VEnvFaithfulLqb0` Witness
   (`Spec/Cert`, `Spec/Consistency`, `Spec/CallSafeAdequacy`, `Spec/FaithfulLqb0Witness`)**:
   - Unconditional `<= std3` bounded-universe consistency (`Sort 0 .. Sort 8`, `0` hypotheses
     beyond Lean's `std3`!) via `boundedHierarchy8` and `WFStd3B (fun k => k ≤ 8)`.
   - Unbounded-universe (`∀ u`) consistency parametric over `H : OmegaInaccessible`
     (marking the exact Gödel 2nd Incompleteness boundary as a theorem parameter, NOT an axiom).
   - Semantic discharge of `LkVEnvCallSafeAdequate` (`0` external `hadeq` hypothesis!) directly
     from `Spec/CallSafeAdequacy.lean` (`lkTcEngine_modeV_topSpec_bounded_of_consistency` for
     bounded `Sort 0..8` `lkTrSpecGateB8`, and `lkTcEngine_modeV_topSpec_unbounded_of_inaccessible`
     for unmodified unbounded `lkTrSpecGate` under `OmegaInaccessible`).
   - **Concrete non-vacuity witness of unmodified `VEnvFaithfulLqb0`** (`envFaithfulLqb0` in
     `Spec/FaithfulLqb0Witness.lean`): compiles the full 30-opcode `InterpSpec` `Lqb0` interpreter
     (`43` pure-CIC System-T `VDecl.defn`s + `runSafeLqb0` / `CallSafeWithin` / `CallSafe`) on top
     of `envLqb0Base`, proving BOTH `exists_faithful_lqb0_bounded8` (`0` hypotheses beyond `std3`!)
     and `exists_faithful_lqb0_unbounded`, plus concrete positive (`progRet0` inhabited by
     `Eq.refl.{1} Bool Bool.true`) and negative (`progTrap` provably uninhabited) witnesses!
   - **Coupled `LkExprClosedStd3` sub-environment restriction `lkenv|_h` & concrete
     `LkSubEnvProj{B,Unbounded}` inhabitants** (`lkEnvRestrictClosedStd3`,
     `lkVEnvCallSafeAdequate_of_subEnv_projection[_bounded]`,
     `lkTcEngine_modeV_topSpec_subEnv_{bounded,unbounded}`, `subEnvProjB8Concrete`,
     `subEnvProjUnboundedConcrete`): genuinely consumes `hstd3 : LkExprClosedStd3 lkenv h` to
     strip ambient `sorryAx`/non-`std3`/opaque/partial declarations
     (`nv_sorryAx_polluted_subEnv_trEnvStd3`, `nv_subEnvProj_polluted_dom_and_accept`,
     `nv_subEnvProj_polluted_callSafeWithin_accept`) and proves that dropping `LkExprClosedStd3`
     from `lkTrSpecGate` breaks soundness (`mutation_trSpecGate_no_std3_refuted`,
     `mutation_trSpecGate_no_std3_refuted_pinnedOn`).
   - Concrete full-`std3` prelude witnesses (`envPreludeFullStd3` with `Eq`, `Quot`, `Nat`,
     `Bool`, `Prod`, `PUnit`, `False`, `True`, `Iff`, `Nonempty`, `propext`, `Quot.sound`,
     and `Classical.choice` simultaneously present!).

2. **Verified C0 / C++0 Kernel Implementation Islands (`ModuleOk`, `wpRoInd`, `ModuleRecOk`)**:
   *(Note: `LkKernelMasterCertBundle` aggregates these independent verified module certificates
   and pure soundness witnesses; they are NOT yet linked into one monolithic closed `ModuleOk`
   across all layers — see the Explicit TCB Boundary below.)*
   - `Runtime.Cert` (`lkRuntimeCertMod_moduleOk`, `lk2aRcNativeMod_moduleOk`,
     `lk2aBridgeNativeMod_moduleOk`).
   - `Core.Cert` (`lkCoreCertMod_moduleOk`, `164`-fn) & `Core.FullCert`
     (`lkCoreFullCertMod_moduleOk`, `246`-fn, `177/177 = 100%` of `Core/*.lean` +
     `nv_lk_core_full_cert_world`).
   - `Env.Cert` (`lkEnvCertMod_moduleOk`).
   - `Env.QuotProofs`: `LkKernelMasterCertBundle` bundles `quot_build_moduleOk`
     (`lkQuotBuildCertMod_moduleOk`); the remaining `23/23` WPs and `lkEnvAddQuotPure_sound_trEnv`
     are proved and `#assert_std3`-guarded inside `Env.QuotProofs`.
   - `Env.AddDeclProofs`: `LkKernelMasterCertBundle` bundles `addDecl_checks_moduleOk`
     (`lkAddDeclChecksCertMod_moduleOk`) and `addMutual_rejects_empty_and_safe`; the pure
     `lkEnvAdd{Axiom,Defn,Thm,Opaque}Pure_sound` theorems and `14` WPs live in `Env.AddDeclProofs`.
   - `Env.InductiveProofs`: `LkKernelMasterCertBundle` bundles `inductive_core_moduleOk` plus the
     concrete Phase 1 (`nv_phase1_false_sound`) and Phase 2 (`nv_nested_rosetree_aux_sound`)
     witnesses; universal `phase1_addInduct_sound` / `nested_addInduct_aux_sound` live in
     `Env.InductiveProofs`.
   - `Env.InductiveWp3`: `LkKernelMasterCertBundle` bundles `lkIndWpCertMod_moduleOk` (`199`-fn)
     and `lkIndWpCert` (`7` polymorphic WPs + `4` `nv_*` witnesses); the `6` `*_wp_sound` bridges
     live in `Env.InductiveWp2Sound`/`InductiveWp3` and are `#assert_std3`-guarded in
     `Lk3cSoundnessCertTest`.
   - `Env.InductiveWp4`: `LkKernelMasterCertBundle` bundles `lkIndWp4CertUnit` (`204`-fn
     `ModuleOk`) and `lkIndWp4Cert` (`6/6` `wpRoInd` TC bridges + rollback & `nv_*` witnesses).
   - `Env.InductiveNestedWp`: `LkKernelMasterCertBundle` bundles `lkIndNestedWpCertUnit`
     (`212`-fn `ModuleOk`) and `lkIndNestedWpCert` (`check_aux2nested_params` `wpRoInd` +
     rollback & `nv_*` witnesses).
   - `TypeChecker.LocalCtxProofs` (`lkLocalCtxCertMod_moduleOk`), `TypeChecker.Cert`
     (`lkTcHelpersMod_moduleOk`, `174`-fn + `lkTypeCheckerAccelCert`, incl. gated
     `lk_cpp0_whnf_accel_sound[_with_jitWpBackend]`), `TypeChecker.MutationTest` (ALL `10` formal
     `¬ LkWhnfAccelTopSpec` refutations), `TypeChecker.EngineCert` (`lkTcStateCertMod_moduleOk`
     + `lkTypeCheckerEngineCert`), `TypeChecker.EngineWpState2` (`lkTcStateFullCertMod_moduleOk`,
     `333`-fn + `lkTcStateFullWpCert`), and `TypeChecker.EngineWpCore2`:
     `lkTcCoreRecMod_moduleRecOk` certifies `54/137` cyclic TC functions (leaving `12` core
     algorithmic workhorses & `lk_tc_accel_dispatch` as externs in `Γext`); `LkTcCoreWpCert`
     bundles the `5` CIC lemmas (`quot_{lift,ind}_cic`, `induct_{iota,k}_cic`, `accel_trExpr_cic`)
     while Semantic Bridges 1..10 (`lk_tc_*_sound_*`, `mvar_rejected`, proved under
     `TcCicCalleeSound` in single-step `envWithImpl`) are `#assert_std3`-guarded in
     `Lk3cSoundnessCertTest`.
   - `Accel.Hook.DispatchWpCert` (`lkWpHookMod_moduleOk`, `71`-fn hardened with `LK_PIN_KIND_QUOT`,
     `num_pins == 0` rejection, binder-depth `bvar` checking, and structural `Level.mvar`
     rejection), `Accel.Hook.ElfEmit` (`Elf64Sound` embedding corollaries), `Accel.JitWp.Cert`
     (`JitWpBackend` zero-SFI two-stage determinism).

3. **Headline Master Theorems (all `5`, `#assert_std3`-guarded)**:
   - `lkKernel_bounded_sound_and_consistent` (`0` hypotheses beyond `std3`!)
   - `lkKernel_unbounded_sound_and_consistent` (`<= std3`, parametric over `OmegaInaccessible`)
   - `lkKernel_modeV_accel_preserves_consistency` (Mode-V zero-SFI native acceleration
     satisfies strengthened `LkWhnfAccelTopSpec`, agrees bit-for-bit with `evalFuelFree`,
     re-exports bounded & unbounded consistency, and formally refutes ALL `10` `MutationTest`
     weak-JIT mutations!)
   - `lkKernel_master_cert_bundle` (single machine-checked witness bundling every closed
     certificate, `InductiveWp4`/`InductiveNestedWp` `QbeUnit`s, `Elf64Sound` theorems, all `11`
     mutation refutations — `10` `MutationTest` + `mutation11_trSpecGate_no_std3_refuted[_pinnedOn]`
     —, concrete `VEnvFaithfulLqb0` & `LkSubEnvProj{B,Unbounded}` non-vacuity witnesses, and
     concrete `envPreludeFullStd3` consistency witnesses).
   - `lkKernel_faithful_lqb0_and_subEnv_sound` (packages concrete `VEnvFaithfulLqb0` and
     `LkSubEnvProj{B,Unbounded}` non-vacuity inhabitants with polluted-env positive acceptance,
     polymorphic sub-env projection `LkWhnfAccelTopSpec`, and the `sorryAx` gate mutation
     refutations).

## Explicit TCB Boundary (Unverified Seams Documented Candidly)

The following components lie outside the machine-checked proofs in this file and MUST be trusted
(or discharged in future waves) for end-to-end runtime soundness of
`leanchecker --mode full-swap`:
1. **General Automated `lkenv|_h → VEnv` Translator for Arbitrary `.olean` Envs:** Unmodified
   `VEnvFaithfulLqb0` is concretely inhabited (`exists_faithful_lqb0_{bounded8,unbounded}` via
   compiled 43-defn System-T `Lqb0` interpreter `envFaithfulLqb0`), `LkExprClosedStd3` is
   genuinely coupled via sub-environment restriction `lkenv|_h` (`lkEnvRestrictClosedStd3`,
   `lkVEnvCallSafeAdequate_of_subEnv_projection[_bounded]`, `nv_sorryAx_polluted_subEnv_trEnvStd3`,
   `mutation_trSpecGate_no_std3_refuted[_pinnedOn]`), and BOTH `LkSubEnvProjB (fun k => k ≤ 8) {}`
   and `LkSubEnvProjUnbounded {}` are concretely inhabited (`subEnvProjB8Concrete`,
   `subEnvProjUnboundedConcrete`, positively accepting proofs on `sorryAx`-polluted `LkEnv`s).
   What remains outside the machine-checked proofs in this seam is a general automated compiler
   instantiating `LkSubEnvProj{B,Unbounded}` with a domain `Dom` covering kernel-accepted /
   well-typed, prelude-compatible `LkEnvClosedSafeStd3` sub-environments `lkenv|_h` from
   arbitrary upstream Lean 4 `.olean` environments (NOT every syntactically `LkEnvClosedSafeStd3`
   `LkEnv`, which can contain duplicate level params, prelude shadowing, or ill-typed defs).
2. **Host Shim Empty-`lctx` `check(proof_expr)`:** C0 `lk_hook_prepare_wp_ro` verifies trigger
   shape, groundness, structural `RoExprClosedStd3` (incl. binder depth, `Level.mvar`, and `Quot`
   anti-shadowing), and non-empty `roVerifyEnvPinnedPure` (incl. `LK_PIN_KIND_QUOT`), but does
   NOT type-check `proof_expr`; the C++17 host shim (`lk_full_kernel_shim.cpp`) is trusted to run
   full empty-`lctx` (`infer_only = false`) `check(proof_expr) ≡ CallSafeWithin ...` before JIT
   execution.
3. **`54/137` Cyclic TypeChecker WP Scope vs Live `lk_tc_accel_dispatch`:** `EngineWpCore2`
   verifies `54/137` cyclic TC functions with `12` core algorithmic workhorses (`infer_*`,
   `whnf_core_cached`, `inductive_reduce_rec`, `is_def_eq_core`, etc.) and `lk_tc_accel_dispatch`
   as externs; `EngineCert`/`EngineWpState2`/`EngineWpCore2` instantiate the no-op stub `0#64`,
   while live `lk_tc_accel_dispatch` currently has `Fn.Wf` only (`EngineCert`), and
   `lk_cpp0_whnf[_core]_accel_*` is parametric over the callback contract `hjitCb`.
4. **`RoEnv ↔ LkEnv` Split-View & Trusted Pins Table:** `Accel/Hook` inspects upstream Lean's
   `Kernel.Environment` (`RoEnv`), distinct from LeanKernel's mutable `LkEnv`; the host C++17 shim
   and `lk_trusted_pins.c/.o` are trusted to populate complete pins — including `LK_PIN_KIND_QUOT`
   for `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` (with `env.quotInit == 1`) AND canonical `std3`
   axiom types via `LK_PIN_KIND_THM_OR_STUB` / `EnvPinned` (since `ProofGate` C0 checks `std3`
   axiom names while `TypeChecker/Spec` additionally verifies exact canonical types).
5. **OS / Linker / Hardware Runtime Boundary:** `ld.lld --wrap=`, Linux `mmap(RW)` →
   `mprotect(RX)` W^X transitions, AArch64 I-cache flush (`__builtin___clear_cache`), upstream
   `libleancpp.a`/`.olean` loader, and Kraken ISA (`byteSem`) fidelity to physical CPU silicon.
6. **Meta-Logic:** Host Lean 4 kernel + `std3` (`propext`, `Quot.sound`, `Classical.choice`), plus
   explicit theorem parameter `OmegaInaccessible` for unbounded `∀ u` (Gödel II).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SoundnessCert

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LeanKernel.SoundnessCert leaked arch imports: {arch.toList}"

public section

/-! ## 1. Multi-Step Verified Kernel Declaration Extensions (Bounded & Unbounded) -/

/-- Monotonicity (`env.LE env'`) of every bounded `AddDeclB` step. -/
theorem addDeclB_le {InBound : Nat → Prop} {bud bud' : VBudget} {env env' : SpecVEnv} {d : VDecl}
    (h : AddDeclB InBound bud env d bud' env') : env.LE env' := by
  cases h with
  | axPropext hfr _ _ _ _ => exact Spec.VEnv.le_addConstRaw hfr
  | axQuotSound hfr _ _ _ _ _ _ => exact Spec.VEnv.le_addConstRaw hfr
  | axClassicalChoice hfr _ _ _ _ => exact Spec.VEnv.le_addConstRaw hfr
  | defn hfr _ _ _ _ _ _ _ _ =>
    exact Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hfr) (Spec.VEnv.le_addDefEq _ _)
  | thm hfr _ _ _ _ _ _ _ _ => exact Spec.VEnv.le_addConstRaw hfr
  | quot hp _ _ _ _ => exact Spec.VEnv.le_addQuot hp
  | induct hwfb _ => exact VInductDecl.le_addInduct hwfb.wf

/-- Multi-step bounded-universe (`InBound`) kernel environment extension via verified
`AddDecl` transitions (`AddAxiom`, `AddDefn`, `AddThm`, `AddQuot`, `AddInduct`), pairing
each `LkEnv` step with its bounded `AddDeclB InBound` transition on `VEnv`. -/
inductive LkKernelExtB (InBound : Nat → Prop) :
    VBudget → LkEnv → SpecVEnv → VBudget → LkEnv → SpecVEnv → Prop where
  | refl {bud : VBudget} {lkenv : LkEnv} {env : SpecVEnv} :
      LkKernelExtB InBound bud lkenv env bud lkenv env
  | addAxiom {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {av : LkAxiomVal} {ty' : VExpr} :
      LkKernelExtB InBound bud0 lk0 e0 bud1 lk1 e1 →
      AddAxiom lk1 e1 av lk2 e2 →
      AddDeclB InBound bud1 e1
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        bud2 e2 →
      LkKernelExtB InBound bud0 lk0 e0 bud2 lk2 e2
  | addDefn {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {dv : LkDefinitionVal} {ty' val' : VExpr} :
      LkKernelExtB InBound bud0 lk0 e0 bud1 lk1 e1 →
      AddDefn lk1 e1 dv lk2 e2 →
      AddDeclB InBound bud1 e1
        (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
        bud2 e2 →
      LkKernelExtB InBound bud0 lk0 e0 bud2 lk2 e2
  | addThm {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {tv : LkTheoremVal} {ty' val' : VExpr} :
      LkKernelExtB InBound bud0 lk0 e0 bud1 lk1 e1 →
      AddThm lk1 e1 tv lk2 e2 →
      AddDeclB InBound bud1 e1
        (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
        bud2 e2 →
      LkKernelExtB InBound bud0 lk0 e0 bud2 lk2 e2
  | addQuot {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} :
      LkKernelExtB InBound bud0 lk0 e0 bud1 lk1 e1 →
      AddQuot lk1 e1 lk2 e2 →
      (bud2 = bud1 ∧ e2 = e1 ∨ AddDeclB InBound bud1 e1 .quot bud2 e2) →
      LkKernelExtB InBound bud0 lk0 e0 bud2 lk2 e2
  | addInduct {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
      {vd : VInductDecl} :
      LkKernelExtB InBound bud0 lk0 e0 bud1 lk1 e1 →
      AddInduct lk1 e1 lps np tys isU lk2 e2 →
      AddDeclB InBound bud1 e1 (.induct vd) bud2 e2 →
      LkKernelExtB InBound bud0 lk0 e0 bud2 lk2 e2

theorem LkKernelExtB.preserves_wfB {InBound : Nat → Prop}
    {bud0 bud' : VBudget} {lk0 lk' : LkEnv} {e0 e' : SpecVEnv}
    (hwf0 : WFStd3B InBound bud0 e0)
    (hext : LkKernelExtB InBound bud0 lk0 e0 bud' lk' e') :
    WFStd3B InBound bud' e' ∧ e0.LE e' := by
  induction hext with
  | refl => exact ⟨hwf0, Spec.VEnv.le_refl _⟩
  | addAxiom _ _ hB ih =>
    obtain ⟨h1, h2⟩ := ih hwf0
    exact ⟨.decl h1 hB, Spec.VEnv.le_trans h2 (addDeclB_le hB)⟩
  | addDefn _ _ hB ih =>
    obtain ⟨h1, h2⟩ := ih hwf0
    exact ⟨.decl h1 hB, Spec.VEnv.le_trans h2 (addDeclB_le hB)⟩
  | addThm _ _ hB ih =>
    obtain ⟨h1, h2⟩ := ih hwf0
    exact ⟨.decl h1 hB, Spec.VEnv.le_trans h2 (addDeclB_le hB)⟩
  | addQuot _ _ hB ih =>
    rcases hB with ⟨rfl, rfl⟩ | hstep
    · exact ih hwf0
    · obtain ⟨h1, h2⟩ := ih hwf0
      exact ⟨.decl h1 hstep, Spec.VEnv.le_trans h2 (addDeclB_le hstep)⟩
  | addInduct _ _ hB ih =>
    obtain ⟨h1, h2⟩ := ih hwf0
    exact ⟨.decl h1 hB, Spec.VEnv.le_trans h2 (addDeclB_le hB)⟩

/-- Multi-step unbounded-universe (`∀ u`) `<= std3` kernel environment extension via verified
`AddDecl` transitions (`AddAxiom` under `IsStd3Safe`, `AddDefn`, `AddThm`, `AddQuot`,
`AddInduct`), each enforcing `RespectsStdHooks`. -/
inductive LkKernelExtStd3 : LkEnv → SpecVEnv → LkEnv → SpecVEnv → Prop where
  | refl {lkenv : LkEnv} {env : SpecVEnv} :
      LkKernelExtStd3 lkenv env lkenv env
  | addAxiom {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} {av : LkAxiomVal} :
      LkKernelExtStd3 lk0 e0 lk1 e1 →
      AddAxiom lk1 e1 av lk2 e2 →
      (∀ ty', TrExprS e1 lk1 av.toConstantVal.levelParams .empty av.toConstantVal.type ty' →
        Spec.VEnv.AddDecl e1
          (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') e2 →
        (VDecl.ax (lkNameToVName av.toConstantVal.name)
          av.toConstantVal.levelParams.length ty').IsStd3Safe ∧
        RespectsStdHooks (.ax (lkNameToVName av.toConstantVal.name)
          av.toConstantVal.levelParams.length ty')) →
      LkKernelExtStd3 lk0 e0 lk2 e2
  | addDefn {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} {dv : LkDefinitionVal} :
      LkKernelExtStd3 lk0 e0 lk1 e1 →
      AddDefn lk1 e1 dv lk2 e2 →
      (∀ ty' val',
        Spec.VEnv.AddDecl e1 (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val') e2 →
        RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val')) →
      LkKernelExtStd3 lk0 e0 lk2 e2
  | addThm {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} {tv : LkTheoremVal} :
      LkKernelExtStd3 lk0 e0 lk1 e1 →
      AddThm lk1 e1 tv lk2 e2 →
      (∀ ty' val',
        Spec.VEnv.AddDecl e1 (.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val') e2 →
        RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val')) →
      LkKernelExtStd3 lk0 e0 lk2 e2
  | addQuot {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} :
      LkKernelExtStd3 lk0 e0 lk1 e1 →
      AddQuot lk1 e1 lk2 e2 →
      RespectsStdHooks .quot →
      LkKernelExtStd3 lk0 e0 lk2 e2
  | addInduct {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} :
      LkKernelExtStd3 lk0 e0 lk1 e1 →
      AddInduct lk1 e1 lps np tys isU lk2 e2 →
      (∀ vd : VInductDecl, Spec.VEnv.AddDecl e1 (.induct vd) e2 →
        RespectsStdHooks (.induct vd)) →
      LkKernelExtStd3 lk0 e0 lk2 e2

theorem LkKernelExtStd3.preserves_wfStd3StdHooks
    {lk0 lk' : LkEnv} {e0 e' : SpecVEnv}
    (hwf0 : WFStd3StdHooks e0)
    (hext : LkKernelExtStd3 lk0 e0 lk' e') :
    WFStd3StdHooks e' ∧ e'.WFStd3 ∧ e0.LE e' := by
  induction hext with
  | refl => exact ⟨hwf0, hwf0.toWFStd3, Spec.VEnv.le_refl _⟩
  | addAxiom _ hAx hSafe ih =>
    obtain ⟨h0, _, hle0⟩ := ih hwf0
    obtain ⟨_, _, _, ty', htr, hvd⟩ := hAx
    obtain ⟨hs, hh⟩ := hSafe ty' htr hvd
    have h1 : WFStd3StdHooks _ := .decl h0 hs hh hvd
    exact ⟨h1, h1.toWFStd3, Spec.VEnv.le_trans hle0 hvd.le⟩
  | addDefn _ hDef hHooks ih =>
    obtain ⟨h0, _, hle0⟩ := ih hwf0
    obtain ⟨_, _, _, ty', val', _, _, hvd⟩ := hDef
    have h1 : WFStd3StdHooks _ := .decl (d := .defn _ _ _ _) h0 trivial (hHooks ty' val' hvd) hvd
    exact ⟨h1, h1.toWFStd3, Spec.VEnv.le_trans hle0 hvd.le⟩
  | addThm _ hThm hHooks ih =>
    obtain ⟨h0, _, hle0⟩ := ih hwf0
    obtain ⟨_, _, ty', val', _, _, hvd⟩ := hThm
    have h1 : WFStd3StdHooks _ := .decl (d := .thm _ _ _ _) h0 trivial (hHooks ty' val' hvd) hvd
    exact ⟨h1, h1.toWFStd3, Spec.VEnv.le_trans hle0 hvd.le⟩
  | addQuot _ hQ hHooks ih =>
    rcases hQ with ⟨_, _, rfl⟩ | ⟨_, hvd, _⟩
    · exact ih hwf0
    · obtain ⟨h0, _, hle0⟩ := ih hwf0
      have h1 : WFStd3StdHooks _ := .decl (d := .quot) h0 trivial hHooks hvd
      exact ⟨h1, h1.toWFStd3, Spec.VEnv.le_trans hle0 hvd.le⟩
  | addInduct _ hInd hHooks ih =>
    obtain ⟨h0, _, hle0⟩ := ih hwf0
    obtain ⟨_, _, vd, _, _, _, hvd, _⟩ := hInd
    have h1 : WFStd3StdHooks _ := .decl (d := .induct vd) h0 trivial (hHooks vd hvd) hvd
    exact ⟨h1, h1.toWFStd3, Spec.VEnv.le_trans hle0 hvd.le⟩

private theorem trExprS_false_const_eq {env : SpecVEnv} {lkenv : LkEnv} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty (.const (lkStrName1 "False") []) ty') :
    ty' = .const stdFalseName [] := by
  cases h with
  | const hus =>
    simp only [lkLevelsToVLevels, Option.some.injEq] at hus
    subst hus
    rfl

/-! ## 2. Headline Master Theorems (`<= std3`, `0` `sorry`, `0` Custom Axioms) -/

/-- **Headline Master Theorem 1 (`lkKernel_bounded_sound_and_consistent`, `0` hypotheses beyond
`std3`!):**
For any bounded-universe (`Sort 0 .. Sort 8`, `WFStd3B`) kernel environment `(lk0, e0)` extended
via verified `AddDecl` steps (`AddAxiom`, `AddDefn`, `AddThm`, `AddQuot`, `AddInduct`) to
`(lk', e')` and checked by `TcCheckRule` (with optional Mode-V zero-SFI native `JitWpBackend`
acceleration `B`):
1. `e'` remains `WFStd3B (fun k => k ≤ 8) bud' e'` and extends `e0` monotonically (`e0.LE e'`),
2. Every accepted term `TcCheckRule e' lk' lps Δ e ty` translates to a well-typed `VEnv.HasType`
   derivation (`TrTyping e' lk' lps Δ e ty`), while `.mvar` is strictly rejected,
3. Any Mode-V zero-SFI `JitWpBackend` `B` satisfies `LkWhnfAccelTopSpec` universally across all
   local contexts `lctx` (including contradictory `lctx = [(x, False)]`) with ZERO external
   `hadeq : LkVEnvCallSafeAdequate` hypothesis — directly discharged via
   `Spec/CallSafeAdequacy.lean` (`boundedHierarchy8`, `0` `OmegaInaccessible`) for the bounded
   `Sort 0..8` proof gate `lkTrSpecGateB8`,
4. Whenever `False` is declared (`e'.constants stdFalseName = some ⟨0, .sort .zero⟩`),
   **no bounded-universe term can inhabit `False`**:
   `¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])`,
   and no `LkExpr` translating via `TrExpr` can have a bounded `HasTypeB (≤ 8)` derivation at
   `False`! (Direct rejection of unbounded `TcCheckRule ... False` is proved in Theorem 2.) -/
theorem lkKernel_bounded_sound_and_consistent
    {bud0 bud' : VBudget} {lk0 lk' : LkEnv} {e0 e' : SpecVEnv}
    (hwf0 : WFStd3B (fun k => k ≤ 8) bud0 e0)
    (hext : LkKernelExtB (fun k => k ≤ 8) bud0 lk0 e0 bud' lk' e') :
    WFStd3B (fun k => k ≤ 8) bud' e' ∧
    e0.LE e' ∧
    (∀ lps Δ e ty, TcCheckRule e' lk' lps Δ e ty → TrTyping e' lk' lps Δ e ty) ∧
    (∀ lps Δ id ty, ¬ TcCheckRule e' lk' lps Δ (.mvar id) ty) ∧
    (∀ (ns : LkAccelNames) (B : JitWpBackend) (budOf : LkEnv → VBudget)
        (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns
          (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv)
          B.toSoundInterp)) ∧
    (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ (e : LkExpr) (t : VExpr),
        TrExpr e' lk' [] .empty e t ∧
        HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName []))) := by
  obtain ⟨hwf', hle⟩ := hext.preserves_wfB hwf0
  refine ⟨hwf', hle, fun _ _ _ _ h => h.sound, fun _ _ _ _ => tc_check_mvar_rejected,
    fun ns B budOf envOf hwf hfaith =>
      lkTcEngine_modeV_topSpec_bounded_of_consistency ns B.toSoundInterp budOf envOf hwf hfaith,
    fun hFalse => ⟨venv_wfStd3_consistent_bounded hwf' hFalse,
      trExpr_wfStd3_consistent_bounded hwf' hFalse⟩⟩

/-- **Headline Master Theorem 2 (`lkKernel_unbounded_sound_and_consistent`, `<= std3`,
parametric over `H : OmegaInaccessible`):**
For ANY arbitrary unbounded-universe (`∀ u`) kernel environment `(lk0, e0)` obeying
`WFStd3StdHooks e0` and extended via verified `<= std3` `AddDecl` steps (`AddAxiom`, `AddDefn`,
`AddThm`, `AddQuot`, `AddInduct`) to `(lk', e')`:
1. `WFStd3StdHooks e' ∧ e'.WFStd3 ∧ e0.LE e'`,
2. Every accepted term `TcCheckRule e' lk' lps Δ e ty` satisfies `TrTyping e' lk' lps Δ e ty`
   (yielding `e'.HasType lps.length Δ.toVCtx e'' ty''`), while `.mvar` is strictly rejected,
3. Any Mode-V zero-SFI `JitWpBackend` `B` satisfies `LkWhnfAccelTopSpec` universally across all
   local contexts `lctx` with ZERO external `hadeq : LkVEnvCallSafeAdequate` hypothesis —
   directly discharged from `H : OmegaInaccessible` via `Spec/CallSafeAdequacy.lean`,
4. Whenever `False` is declared (`e'.constants stdFalseName = some ⟨0, .sort .zero⟩`):
   - **No closed `VExpr` inhabits `False`** (`¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])`),
   - **No closed `LkExpr` is accepted by `TcCheckRule` at type `False`**:
     `¬ ∃ e, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])`! -/
theorem lkKernel_unbounded_sound_and_consistent (H : OmegaInaccessible)
    {lk0 lk' : LkEnv} {e0 e' : SpecVEnv}
    (hwf0 : WFStd3StdHooks e0)
    (hext : LkKernelExtStd3 lk0 e0 lk' e') :
    WFStd3StdHooks e' ∧
    e'.WFStd3 ∧
    e0.LE e' ∧
    (∀ lps Δ e ty, TcCheckRule e' lk' lps Δ e ty → TrTyping e' lk' lps Δ e ty) ∧
    (∀ lps Δ id ty, ¬ TcCheckRule e' lk' lps Δ (.mvar id) ty) ∧
    (∀ (ns : LkAccelNames) (B : JitWpBackend) (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
          B.toSoundInterp)) ∧
    (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
      (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") []))) := by
  obtain ⟨hwf', hstd3', hle⟩ := hext.preserves_wfStd3StdHooks hwf0
  refine ⟨hwf', hstd3', hle, fun _ _ _ _ h => h.sound, fun _ _ _ _ => tc_check_mvar_rejected,
    fun ns B envOf hwf hfaith =>
      lkTcEngine_modeV_topSpec_unbounded_of_inaccessible H ns B.toSoundInterp envOf hwf hfaith,
    fun hFalse => ?_⟩
  have hNoT := venv_wfStd3_consistent_unbounded H hwf' hFalse
  refine ⟨hNoT, ?_⟩
  rintro ⟨e, hchk⟩
  obtain ⟨e'', ty'', _, htyTr, hty⟩ := hchk.sound
  rw [trExprS_false_const_eq htyTr] at hty
  exact hNoT ⟨e'', hty⟩

/-- **Headline Master Theorem 3 (`lkKernel_modeV_accel_preserves_consistency`, `<= std3`):**
Composes `Spec.CallSafeAdequacy`, `Accel.JitWp.Cert`, `Spec.Consistency`, and
`TypeChecker.MutationTest` with ZERO external `hadeq : LkVEnvCallSafeAdequate` hypothesis to
certify that Mode-V zero-SFI native execution (`Kernel_accel ⊆ Kernel_0`):
1. Satisfies `LkWhnfAccelTopSpec` unconditionally in bounded `Sort 0 .. Sort 8` (`0` hypotheses
   beyond `std3`, bounded proof gate `lkTrSpecGateB8`) universally across ALL `(lkenv, lctx)`
   for ANY `JitWpBackend` `B`,
2. Satisfies `LkWhnfAccelTopSpec` in unbounded `∀ u` (`OmegaInaccessible.{u}`) for unmodified
   `lkTrSpecGate` universally across ALL `(lkenv, lctx)` with ZERO external `hadeq`,
3. Agrees bit-for-bit with fuel-free `evalFuelFree` (`B.interp_eq_evalFuelFree`),
4. Preserves BOTH bounded (`Sort 0 .. Sort 8`, `0` hypotheses) AND unbounded
   (`OmegaInaccessible`) logical consistency,
5. Strictly requires EVERY Mode-V safety invariant — all `10` weak-JIT mutations (M1
   axioms-only/`lctx`, M2 WP-only/non-det, M3 contra-ctx determinism, M4 wrong-program proof,
   M5a spoofed `propext` type, M5b unpinned `def Quot := α`, M6a open-term dispatch, M6b
   δ-free `whnf_core` dispatch, plus `sorryAx` and shadowed `CallSafeWithin := True`) are
   formally refuted (`¬ LkWhnfAccelTopSpec`)! -/
theorem lkKernel_modeV_accel_preserves_consistency.{u}
    (ns : LkAccelNames) (B : JitWpBackend) :
    (∀ (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns
          (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv)
          B.toSoundInterp)) ∧
    (∀ (_ : OmegaInaccessible.{u}) (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
          B.toSoundInterp)) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdom : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdom) ∧
    (∀ {bud : VBudget} {env : SpecVEnv},
      WFStd3B (fun k => k ≤ 8) bud env →
      env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (∀ (_ : OmegaInaccessible.{u}) {env : SpecVEnv},
      WFStd3StdHooks env →
      env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, env.HasType 0 [] t (.const stdFalseName [])) ∧
    (∀ ext, ¬ LkWhnfAccelTopSpec
      (mutatedAxiomsOnlyKernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)) ∧
    (∀ ext, ¬ LkWhnfAccelTopSpec
      (mutatedClosedNoStd3Kernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)) ∧
    (∀ ext, ¬ LkWhnfAccelTopSpec (mutatedNoEnvPinKernel {} ext)) ∧
    (¬ LkWhnfAccelTopSpec (mutatedWpOnlyNoDetKernel {})) ∧
    (∀ ext, ¬ LkWhnfAccelTopSpec (mutatedDetContraCtxKernel {} ext)) ∧
    (¬ LkWhnfAccelTopSpec (mutatedWrongProgramProofKernel {})) ∧
    (¬ LkWhnfAccelTopSpec (mutatedOpenTermDispatchKernel {})) ∧
    (¬ LkWhnfAccelTopSpec (mutatedWhnfCoreDeltaOffKernel {})) ∧
    (¬ LkWhnfAccelTopSpec (mutatedSpoofedStd3AxiomKernel {})) ∧
    (¬ LkWhnfAccelTopSpec (mutatedUnpinnedQuotKernel {})) :=
  ⟨fun budOf envOf hwf hfaith =>
     lkTcEngine_modeV_topSpec_bounded_of_consistency ns B.toSoundInterp budOf envOf hwf hfaith,
   fun H envOf hwf hfaith =>
     lkTcEngine_modeV_topSpec_unbounded_of_inaccessible H ns B.toSoundInterp envOf hwf hfaith,
   fun prog inBuf scrLen hsafe hdom => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdom,
   fun hwf hFalse => venv_wfStd3_consistent_bounded hwf hFalse,
   fun H {_env} hwf hFalse => venv_wfStd3_consistent_unbounded H hwf hFalse,
   mutation_axioms_only_refuted_concrete,
   mutation_closed_no_std3_refuted_concrete,
   mutation_no_env_pin_refuted,
   mutation_wp_only_no_det_refuted,
   mutation_det_from_contra_ctx_refuted,
   mutation_wrong_program_proof_refuted,
   mutation_open_term_dispatch_refuted,
   mutation_whnf_core_delta_off_refuted,
   mutation_spoofed_std3_axiom_refuted,
   mutation_unpinned_quot_refuted⟩

/-- Concrete `LkEnvPinnedOn`-satisfied variant of Mutation 11
(`mutation_trSpecGate_no_std3_refuted`): dropping `LkExprClosedStd3` from `lkTrSpecGate` breaks
`LkWhnfAccelTopSpec` even when `isPinned` is concretely instantiated to
`LkEnvPinnedOn {} env mutationCallDomain` (discharged on `envPinnedWithSorry {}` + `badProg`
via `envPinnedWithSorry_pinnedOn`)! -/
theorem mutation_trSpecGate_no_std3_refuted_pinnedOn :
    ¬ LkWhnfAccelTopSpec
      (mutatedTrSpecGateNoStd3Kernel {}
        (fun env => LkEnvPinnedOn {} env mutationCallDomain)
        envFaithfulWithSorryAx) :=
  (mutation_trSpecGate_no_std3_refuted_of (envPinnedWithSorry {})
    badProg badInBuf badScrLen badFuel badProg_runSafe_stuck).2.2
    (fun env => LkEnvPinnedOn {} env mutationCallDomain) envPinnedWithSorry_pinnedOn

/-! ## 3. Master Certificate Bundle (`lkKernel_master_cert_bundle`) -/

/-- Single machine-checked, arch-free, `<= std3` master witness bundling EVERY closed
`ModuleOk` certificate across `Runtime`, `Core`, `Env`, `Quot`, `AddDecl`, `Inductive`,
`LocalCtx`, `AccelHook`, `TypeChecker`, and `DispatchWp`, plus `Elf64Sound` corollaries,
all `11` Mode-V gate refutations, Phase 1/2 inductive soundness, concrete `VEnvFaithfulLqb0` and
`LkSubEnvProj{B,Unbounded}` non-vacuity inhabitants, and concrete `envPreludeFullStd3`
consistency witnesses (both bounded `Sort 0..8` and unbounded `OmegaInaccessible`). -/
structure LkKernelMasterCertBundle.{u} : Prop where
  -- Closed whole-module `ModuleOk` certificates (`0` externs, `0` exits, `XPost := False`)
  runtime_moduleOk : ModuleOk lkRuntimeCertEnv lkRuntimeCertMod
  runtime_rc_native_moduleOk : ModuleOk lk2aRcNativeEnv lk2aRcNativeMod
  runtime_bridge_native_moduleOk : ModuleOk lk2aBridgeNativeEnv lk2aBridgeNativeMod
  core_moduleOk : ModuleOk lkCoreCertEnv lkCoreCertMod
  core_full_moduleOk : ModuleOk lkCoreFullCertEnv lkCoreFullCertMod
  core_full_world_nv :
    let pRt : BitVec 64 := 0x10000#64
    let pN : BitVec 64 := 0x10640#64
    let pL : BitVec 64 := 0x10660#64
    let pE : BitVec 64 := 0x10678#64
    let nm0 : LkName := .num .anonymous 0
    let lv1 : LkLevel := .succ .zero
    let e1 : LkExpr := .sort lv1
    let hN : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 2#8, tag := 2#8 }
    let hL : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 1#8 }
    let hE : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 3#8 }
    let bsP : List UInt8 :=
      Int.toBytes 8 hN.toWord.toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 nm0.hash.toInt ++
      Int.toBytes 8 hL.toWord.toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 lv1.data.toInt ++
      Int.toBytes 8 hE.toWord.toInt ++
      Int.toBytes 8 pL.toInt ++
      Int.toBytes 8 e1.data.toInt
    let m0 : Mem 64 := (bytes64 (List.replicate 200 0#64) ++ bsP).At pRt
    Func.wp lkCoreFullCertEnv Runtime.LeanObj.lk_rt_init.body (pRt, ()) m0
      (fun () m1 =>
        Func.wp lkCoreFullCertEnv Core.Name.lk_name_append.body (pRt, pN, 1#64, ()) m1
          (fun (_, ()) m2 =>
            Func.wp lkCoreFullCertEnv Core.Level.lk_level_normalize.body (pRt, 0#64, pL, ()) m2
              (fun (_, ()) m3 =>
                Func.wp lkCoreFullCertEnv Core.Abstract.lk_expr_abstract.body
                  (pRt, 0#64, pE, 0#64, 0#64, ()) m3
                  (fun (_, ()) m4 =>
                    Func.wp lkCoreFullCertEnv Core.Instantiate.lk_expr_instantiate1.body
                      (pRt, pE, pE, ()) m4
                      (fun (_, ()) _ => True)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)
  env_moduleOk : ModuleOk lkEnvCertEnv lkEnvCertMod
  quot_build_moduleOk : ModuleOk lkQuotBuildCertEnv lkQuotBuildCertMod
  addDecl_checks_moduleOk : ModuleOk lkAddDeclChecksCertEnv lkAddDeclChecksCertMod
  inductive_core_moduleOk : ModuleOk lkIndCoreCertEnv lkIndCoreCertMod
  inductive_wp_moduleOk : ModuleOk lkIndWpCertEnv lkIndWpCertMod
  inductive_wp_cert : LkIndWpCert
  inductive_wp4_unit_ok : ModuleOk lkIndWp4CertUnit.env lkIndWp4CertUnit.mod
  inductive_wp4_cert : LkIndWp4Cert
  inductive_nested_unit_ok : ModuleOk lkIndNestedWpCertUnit.env lkIndNestedWpCertUnit.mod
  inductive_nested_cert : LkIndNestedWpCert
  localCtx_moduleOk : ModuleOk lkLocalCtxCertEnv lkLocalCtxCertMod
  accelHook_helpers_moduleOk : ModuleOk lkTcHelpersEnv lkTcHelpersMod
  tc_state_moduleOk : ModuleOk lkTcStateCertEnv lkTcStateCertMod
  tc_state_full_moduleOk : ModuleOk lkTcStateFullCertEnv lkTcStateFullCertMod
  tc_state_full_wpCert : LkTcStateFullWpCert
  tc_core_rec_moduleRecOk :
    ∀ Γext, LinkRec.ModuleRecOk (lkTcCoreRecEnv Γext) Γext lkTcCoreRecMod
  tc_core_wpCert : LkTcCoreWpCert
  dispatchWp_moduleOk : ModuleOk lkWpHookFullEnv lkWpHookMod
  -- Open-world `wpRoInd` & cyclic TypeChecker / Mode-V certificates
  accelHook_cert : LkTypeCheckerAccelCert
  tc_engine_cert : LkTypeCheckerEngineCert
  -- Pure Env declaration bridges (`Quot`, `AddDecl`, Phase 1/2 `Inductive`)
  addMutual_rejects_empty_and_safe :
    ∀ tc lkenv check,
      lkEnvAddMutualPure tc lkenv [] check = .error 13 ∧
      ∀ v rest, v.safety = .safeDef →
        lkEnvAddMutualPure tc lkenv (v :: rest) check = .error 13
  inductive_phase1_nv :
    let envF := vFalseDeclWitness.addInduct Spec.VEnv.empty
    envF.WFStd3 ∧ envF.WF ∧ envF.Closed ∧ Spec.VEnv.empty.LE envF
  inductive_nested_nv :
    ∃ auxEnv : SpecVEnv,
      Spec.VEnv.AddDecl Spec.VEnv.empty (.induct vRoseTreeAuxDecl) auxEnv ∧
      auxEnv.WF ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ Spec.VEnv.empty.LE auxEnv
  -- ELF64 `ET_REL` verified emission corollaries (`Elf64Sound`)
  elf64_text_exact :
    ∀ {mach : ElfMach} {img : CodeImage} {poolStart? : Option Nat} {elf : ByteArray},
      codeImageToElf64? mach img poolStart? = .ok elf →
      64 + img.text.size ≤ elf.size ∧ elf.extract 64 (64 + img.text.size) = img.text
  elf64_no_relocs :
    ∀ {mach : ElfMach} {img : CodeImage} {poolStart? : Option Nat} {elf : ByteArray},
      codeImageToElf64? mach img poolStart? = .ok elf →
      ∃ w : Elf64SoundWitness (codeImageToElf64Input mach img poolStart?) elf,
        w.shdrs[3]!.shSize = 0
  elf64_entry_sym :
    ∀ {mach : ElfMach} {img : CodeImage} {poolStart? : Option Nat} {elf : ByteArray},
      codeImageToElf64? mach img poolStart? = .ok elf →
      ∀ {nm : String} {off : Nat}, (nm, off) ∈ img.entries →
        ∃ (w : Elf64SoundWitness (codeImageToElf64Input mach img poolStart?) elf) (idx : Nat),
          w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
          symBind w.symEntries[idx]!.stInfo = 1 ∧
          symType w.symEntries[idx]!.stInfo = 2 ∧
          w.symEntries[idx]!.stShndx = 1 ∧
          w.symEntries[idx]!.stValue = UInt64.ofNat off ∧
          w.symEntries[idx]!.stSize = 0 ∧
          SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
          HasCStrAt w.strtabBytes w.symEntries[idx]!.stName nm
  -- All 10 Mode-V mutation refutations + proof-gate negative witnesses
  mutation1_axioms_only_refuted :
    ∀ ext, ¬ LkWhnfAccelTopSpec
      (mutatedAxiomsOnlyKernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)
  mutation2_closed_no_std3_refuted :
    ∀ ext, ¬ LkWhnfAccelTopSpec
      (mutatedClosedNoStd3Kernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)
  mutation3_no_env_pin_refuted :
    ∀ ext, ¬ LkWhnfAccelTopSpec (mutatedNoEnvPinKernel {} ext)
  mutation4_wp_only_no_det_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWpOnlyNoDetKernel {})
  mutation5_det_from_contra_ctx_refuted :
    ∀ ext, ¬ LkWhnfAccelTopSpec (mutatedDetContraCtxKernel {} ext)
  mutation6_wrong_program_proof_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWrongProgramProofKernel {})
  mutation7_open_term_dispatch_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedOpenTermDispatchKernel {})
  mutation8_whnf_core_delta_off_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWhnfCoreDeltaOffKernel {})
  mutation9_spoofed_std3_axiom_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedSpoofedStd3AxiomKernel {})
  mutation10_unpinned_quot_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedUnpinnedQuotKernel {})
  -- Zero-`hadeq` Mode-V `CallSafeAdequacy` discharge (bounded `Sort 0..8` & unbounded)
  modeV_topSpec_bounded :
    ∀ (ns : LkAccelNames) (B : JitWpBackend) (budOf : LkEnv → VBudget)
      (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns
          (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv)
          B.toSoundInterp)
  modeV_topSpec_unbounded :
    ∀ (_ : OmegaInaccessible.{u}) (ns : LkAccelNames) (B : JitWpBackend)
      (envOf : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOf lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOf lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
          B.toSoundInterp)
  -- Concrete `envPreludeFullStd3` (`propext` + `Quot.sound` + `Classical.choice`) consistency!
  prelude_fullStd3_wfStd3 : envPreludeFullStd3.WFStd3
  prelude_fullStd3_consistent_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      (.const vNameFalse [])
  prelude_fullStd3_consistent_unbounded :
    ∀ (_ : OmegaInaccessible.{u}), ¬ ∃ t, envPreludeFullStd3.HasType 0 [] t (.const vNameFalse [])
  prelude_fullStd3_eq_bool_false_true_rejected_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      vEqBoolFalseTrue
  prelude_fullStd3_eq_bool_false_true_rejected_unbounded :
    ∀ (_ : OmegaInaccessible.{u}),
      ¬ ∃ t, envPreludeFullStd3.HasType 0 [] t vEqBoolFalseTrue
  -- Concrete non-vacuity witness of unmodified `VEnvFaithfulLqb0` & `lkenv|_h` sub-env projection!
  faithful_lqb0_exists_bounded8 :
    ∃ (ns : LkAccelNames) (bud : VBudget) (env : SpecVEnv),
      WFStd3B (fun k => k ≤ 8) bud env ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env
  faithful_lqb0_exists_unbounded :
    ∃ (ns : LkAccelNames) (env : SpecVEnv),
      WFStd3StdHooks env ∧ VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env
  faithful_lqb0_safe_inhabited :
    let t := VExpr.apps (.const vNameEqRefl [.succ .zero])
      [.const vNameBool [], .const vNameBoolTrue []]
    HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
      (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) ∧
    envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4)
  faithful_lqb0_trap_uninhabited_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
      (vCallSafeWithinApp {} progTrap emptyInBuf 0 4)
  faithful_lqb0_trap_uninhabited_unbounded :
    ∀ (_ : OmegaInaccessible.{u}),
      ¬ ∃ t, envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progTrap emptyInBuf 0 4)
  modeV_topSpec_subEnv_bounded :
    ∀ (ns : LkAccelNames) (B : JitWpBackend) (P : LkSubEnvProjB (fun k => k ≤ 8) ns),
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGateB8 P lkenv) B.toSoundInterp)
  modeV_topSpec_subEnv_unbounded :
    ∀ (_ : OmegaInaccessible.{u}) (ns : LkAccelNames) (B : JitWpBackend)
      (P : LkSubEnvProjUnbounded ns),
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGate P lkenv) B.toSoundInterp)
  subEnvProj_exists_nonvacuous :
    (∃ P : LkSubEnvProjB (fun k => k ≤ 8) {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGateB8 P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)) ∧
    (∃ P : LkSubEnvProjUnbounded {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGate P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4))
  sorryAx_polluted_subEnv_trEnvStd3 :
    let lkenvSub := lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro
    lkenvPolluted.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) ∧
    lkenvPolluted.find? (lkStrName1 "boom") = some (.axInfo lkBoomAxVal) ∧
    (∀ (_ : OmegaInaccessible.{u}), ¬ ∃ env, WFStd3StdHooks env ∧ TrEnvStd3 lkenvPolluted env) ∧
    LkExprClosedStd3 lkenvPolluted hCleanTrueIntro ∧
    LkEnvClosedSafeStd3 lkenvSub ∧
    lkenvSub.find? (lkStrName1 "sorryAx") = none ∧
    lkenvSub.find? (lkStrName1 "boom") = none ∧
    lkenvSub.find? (lkStrName1 "badOpaque") = none ∧
    lkenvSub.find? (lkStrName1 "badPartial") = none ∧
    TrEnvStd3 lkenvSub envFaithfulLqb0 ∧
    WFStd3StdHooks envFaithfulLqb0 ∧
    TrExprS envFaithfulLqb0 lkenvSub [] .empty hCleanTrueIntro (.const vNameTrueIntro [])
  mutation11_trSpecGate_no_std3_refuted :
    envFaithfulWithSorryAx.WF ∧
    (¬ LkKernelStd3Sound {} lkenvPolluted
      (lkTrSpecGateNoStd3 envFaithfulWithSorryAx lkenvPolluted)) ∧
    (∀ (isPinned : LkEnv → Prop), isPinned lkenvPolluted →
      ¬ LkWhnfAccelTopSpec
        (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx))
  mutation11_trSpecGate_no_std3_refuted_pinnedOn :
    ¬ LkWhnfAccelTopSpec
      (mutatedTrSpecGateNoStd3Kernel {}
        (fun env => LkEnvPinnedOn {} env mutationCallDomain)
        envFaithfulWithSorryAx)

/-- **Headline Master Theorem 4 (`lkKernel_master_cert_bundle`, `<= std3`, `0` `sorry`):**
Constructive witness inhabiting `LkKernelMasterCertBundle` across every verified layer of
`LeanKernel`! -/
theorem lkKernel_master_cert_bundle.{u} : LkKernelMasterCertBundle.{u} where
  runtime_moduleOk := lkRuntimeCertMod_moduleOk
  runtime_rc_native_moduleOk := lk2aRcNativeMod_moduleOk
  runtime_bridge_native_moduleOk := lk2aBridgeNativeMod_moduleOk
  core_moduleOk := lkCoreCertMod_moduleOk
  core_full_moduleOk := lkCoreFullCertMod_moduleOk
  core_full_world_nv := nv_lk_core_full_cert_world
  env_moduleOk := lkEnvCertMod_moduleOk
  quot_build_moduleOk := lkQuotBuildCertMod_moduleOk
  addDecl_checks_moduleOk := lkAddDeclChecksCertMod_moduleOk
  inductive_core_moduleOk := lkIndCoreCertMod_moduleOk
  inductive_wp_moduleOk := lkIndWpCertMod_moduleOk
  inductive_wp_cert := lkIndWpCert
  inductive_wp4_unit_ok := lkIndWp4CertUnit.modOk
  inductive_wp4_cert := lkIndWp4Cert
  inductive_nested_unit_ok := lkIndNestedWpCertUnit.modOk
  inductive_nested_cert := lkIndNestedWpCert
  localCtx_moduleOk := lkLocalCtxCertMod_moduleOk
  accelHook_helpers_moduleOk := lkTcHelpersMod_moduleOk
  tc_state_moduleOk := lkTcStateCertMod_moduleOk
  tc_state_full_moduleOk := lkTcStateFullCertMod_moduleOk
  tc_state_full_wpCert := lkTcStateFullWpCert
  tc_core_rec_moduleRecOk := lkTcCoreRecMod_moduleRecOk
  tc_core_wpCert := lkTcCoreWpCert
  dispatchWp_moduleOk := lkWpHookMod_moduleOk
  accelHook_cert := lkTypeCheckerAccelCert
  tc_engine_cert := lkTypeCheckerEngineCert
  addMutual_rejects_empty_and_safe := lkEnvAddMutualPure_rejects_empty_and_safe
  inductive_phase1_nv := nv_phase1_false_sound
  inductive_nested_nv := nv_nested_rosetree_aux_sound
  elf64_text_exact := codeImageToElf64?_text_exact
  elf64_no_relocs := codeImageToElf64?_no_relocs
  elf64_entry_sym := codeImageToElf64?_entry_sym
  mutation1_axioms_only_refuted := mutation_axioms_only_refuted_concrete
  mutation2_closed_no_std3_refuted := mutation_closed_no_std3_refuted_concrete
  mutation3_no_env_pin_refuted := mutation_no_env_pin_refuted
  mutation4_wp_only_no_det_refuted := mutation_wp_only_no_det_refuted
  mutation5_det_from_contra_ctx_refuted := mutation_det_from_contra_ctx_refuted
  mutation6_wrong_program_proof_refuted := mutation_wrong_program_proof_refuted
  mutation7_open_term_dispatch_refuted := mutation_open_term_dispatch_refuted
  mutation8_whnf_core_delta_off_refuted := mutation_whnf_core_delta_off_refuted
  mutation9_spoofed_std3_axiom_refuted := mutation_spoofed_std3_axiom_refuted
  mutation10_unpinned_quot_refuted := mutation_unpinned_quot_refuted
  modeV_topSpec_bounded := fun ns B budOf envOf hwf hfaith =>
    lkTcEngine_modeV_topSpec_bounded_of_consistency ns B.toSoundInterp budOf envOf hwf hfaith
  modeV_topSpec_unbounded := fun H ns B envOf hwf hfaith =>
    lkTcEngine_modeV_topSpec_unbounded_of_inaccessible H ns B.toSoundInterp envOf hwf hfaith
  prelude_fullStd3_wfStd3 := nv_prelude_fullStd3_wfStd3
  prelude_fullStd3_consistent_bounded := nv_prelude_fullStd3_consistent_bounded
  prelude_fullStd3_consistent_unbounded := nv_prelude_fullStd3_consistent_unbounded
  prelude_fullStd3_eq_bool_false_true_rejected_bounded :=
    nv_fullStd3_eq_bool_false_true_rejected_bounded
  prelude_fullStd3_eq_bool_false_true_rejected_unbounded :=
    nv_fullStd3_eq_bool_false_true_rejected_unbounded
  faithful_lqb0_exists_bounded8 := exists_faithful_lqb0_bounded8
  faithful_lqb0_exists_unbounded := exists_faithful_lqb0_unbounded
  faithful_lqb0_safe_inhabited := nv_faithful_lqb0_safe_inhabited
  faithful_lqb0_trap_uninhabited_bounded := nv_faithful_lqb0_trap_uninhabited_bounded
  faithful_lqb0_trap_uninhabited_unbounded := nv_faithful_lqb0_trap_uninhabited_unbounded
  modeV_topSpec_subEnv_bounded := fun ns B P =>
    lkTcEngine_modeV_topSpec_subEnv_bounded ns B.toSoundInterp P
  modeV_topSpec_subEnv_unbounded := fun H ns B P =>
    lkTcEngine_modeV_topSpec_subEnv_unbounded H ns B.toSoundInterp P
  subEnvProj_exists_nonvacuous :=
    ⟨⟨subEnvProjB8Concrete, nv_subEnvProj_polluted_dom_and_accept.1,
      nv_subEnvProj_polluted_callSafeWithin_accept.2.2.2.1⟩,
     ⟨subEnvProjUnboundedConcrete, nv_subEnvProj_polluted_dom_and_accept.2.1,
      nv_subEnvProj_polluted_callSafeWithin_accept.2.2.2.2⟩⟩
  sorryAx_polluted_subEnv_trEnvStd3 := nv_sorryAx_polluted_subEnv_trEnvStd3.{u}
  mutation11_trSpecGate_no_std3_refuted := mutation_trSpecGate_no_std3_refuted
  mutation11_trSpecGate_no_std3_refuted_pinnedOn := mutation_trSpecGate_no_std3_refuted_pinnedOn

/-- **Headline Master Theorem 5 (`lkKernel_faithful_lqb0_and_subEnv_sound`, `<= std3`):**
Packages the concrete `VEnvFaithfulLqb0` witness (`envFaithfulLqb0` compiling 43 pure-CIC `Lqb0`
interpreter definitions) together with concrete non-vacuity inhabitants of BOTH
`LkSubEnvProjB (fun k => k ≤ 8) {}` and `LkSubEnvProjUnbounded {}` (positively accepting proofs
on `sorryAx`-polluted `LkEnv`s), the polymorphic coupled `lkenv|_h` sub-environment projection
(`lkTcEngine_modeV_topSpec_subEnv_{bounded,unbounded}`), and the `sorryAx` gate mutation
refutations (`mutation_trSpecGate_no_std3_refuted[_pinnedOn]`)! -/
theorem lkKernel_faithful_lqb0_and_subEnv_sound.{u} (ns : LkAccelNames) (B : JitWpBackend) :
    (∃ (ns0 : LkAccelNames) (bud0 : VBudget) (env0 : SpecVEnv),
      WFStd3B (fun k => k ≤ 8) bud0 env0 ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns0 bud0 env0) ∧
    (∃ (ns0 : LkAccelNames) (env0 : SpecVEnv),
      WFStd3StdHooks env0 ∧ VEnvFaithfulLqb0 (fun _ => True) ns0 VBudget.top env0) ∧
    (∃ P : LkSubEnvProjB (fun k => k ≤ 8) {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGateB8 P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)) ∧
    (∃ P : LkSubEnvProjUnbounded {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGate P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)) ∧
    (∀ (P : LkSubEnvProjB (fun k => k ≤ 8) ns),
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGateB8 P lkenv) B.toSoundInterp)) ∧
    (∀ (_ : OmegaInaccessible.{u}) (P : LkSubEnvProjUnbounded ns),
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGate P lkenv) B.toSoundInterp)) ∧
    (envFaithfulWithSorryAx.WF ∧
      (¬ LkKernelStd3Sound {} lkenvPolluted
        (lkTrSpecGateNoStd3 envFaithfulWithSorryAx lkenvPolluted)) ∧
      (∀ (isPinned : LkEnv → Prop), isPinned lkenvPolluted →
        ¬ LkWhnfAccelTopSpec
          (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx))) ∧
    (¬ LkWhnfAccelTopSpec
      (mutatedTrSpecGateNoStd3Kernel {}
        (fun env => LkEnvPinnedOn {} env mutationCallDomain)
        envFaithfulWithSorryAx)) :=
  ⟨exists_faithful_lqb0_bounded8,
   exists_faithful_lqb0_unbounded,
   ⟨subEnvProjB8Concrete, nv_subEnvProj_polluted_dom_and_accept.1,
    nv_subEnvProj_polluted_callSafeWithin_accept.2.2.2.1⟩,
   ⟨subEnvProjUnboundedConcrete, nv_subEnvProj_polluted_dom_and_accept.2.1,
    nv_subEnvProj_polluted_callSafeWithin_accept.2.2.2.2⟩,
   fun P => lkTcEngine_modeV_topSpec_subEnv_bounded ns B.toSoundInterp P,
   fun H P => lkTcEngine_modeV_topSpec_subEnv_unbounded H ns B.toSoundInterp P,
   mutation_trSpecGate_no_std3_refuted,
   mutation_trSpecGate_no_std3_refuted_pinnedOn⟩

/-! ## 4. Concrete End-to-End Non-Vacuity Corollaries -/

/-- Concrete bounded non-vacuity corollary directly instantiating
`lkKernel_bounded_sound_and_consistent` on `envPreludeFullStd3` (`Sort 0 .. Sort 8`, `0`
hypotheses beyond `std3`!). -/
theorem nv_master_bounded_prelude_fullStd3 :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      (.const stdFalseName []) :=
  ((lkKernel_bounded_sound_and_consistent nv_prelude_fullStd3_wfStd3B8
    (LkKernelExtB.refl (lkenv := {}))).2.2.2.2.2 envPreludeFullStd3_has_false).1

/-- Concrete unbounded non-vacuity corollary directly instantiating
`lkKernel_unbounded_sound_and_consistent` on `envPrelude` (proving `TcCheckRule` CANNOT accept
any closed term of type `False`!). -/
theorem nv_master_unbounded_prelude_tcCheck_no_false (H : OmegaInaccessible) :
    ¬ ∃ e : LkExpr, TcCheckRule envPrelude {} [] .empty e (.const (lkStrName1 "False") []) :=
  ((lkKernel_unbounded_sound_and_consistent H nv_prelude_wfStd3StdHooks
    (LkKernelExtStd3.refl (lkenv := {}))).2.2.2.2.2.2 envPrelude_has_false).2

end

/-! ## 5. `#assert_std3` Axiom Hygiene Audit -/

#assert_std3 addDeclB_le
#assert_std3 LkKernelExtB.preserves_wfB
#assert_std3 LkKernelExtStd3.preserves_wfStd3StdHooks
#assert_std3 lkKernel_bounded_sound_and_consistent
#assert_std3 lkKernel_unbounded_sound_and_consistent
#assert_std3 lkKernel_modeV_accel_preserves_consistency
#assert_std3 lkKernel_master_cert_bundle
#assert_std3 lkKernel_faithful_lqb0_and_subEnv_sound
#assert_std3 mutation_trSpecGate_no_std3_refuted_pinnedOn
#assert_std3 nv_master_bounded_prelude_fullStd3
#assert_std3 nv_master_unbounded_prelude_tcCheck_no_false

end LeanQbe.T.Examples.LeanKernel.SoundnessCert
