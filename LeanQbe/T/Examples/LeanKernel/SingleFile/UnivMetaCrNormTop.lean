/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepthInd
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Universal `CtxWfCastB`-Guarded CR & Normalization Discharges
(`SingleFile/UnivMetaCrNormTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) universal discharges of the
`CtxWfCastB`-guarded Church-Rosser & normalization obligations from `UnivMetaIndPreserveCrWf`,
derived purely from `GEnvModel` + `DefEqsSynInvB` (`UnivMetaCrNormCastBase`):

1. **`isDefEqCastB_to_env_isDefEq_wf`** & **`castBTypeTo13Wf_of_gEnvModel`**:
   - Full 16-to-13 embedding on `CtxWfCastB` for EVERY type `T` (including `Sort 8` and
     `A → Sort 8`), unconditionally discharging `CastBTypeTo13Wf`!
2. **`piDomTransferCastBWf_of_gEnvModel`**:
   - Unconditional discharge of `PiDomTransferCastBWf` via 13-rule Type Uniqueness (`SpineTyEq`)
     and `isDefEqB_pi_inj_wf`!
3. **`betaOneSoundCastBWf_of_gEnvModel`**:
   - Unconditional discharge of `BetaOneSoundCastBWf` via `isDefEqB_gTypeEq_inv` +
     `PiDomTransferCastBWf`!
4. **`pi_sort_disj_castB_wf_of_gEnvModel`** & **`head_cr_pi_sort_of_gEnvModel`**:
   - Unconditional discharge of `∀ ≠ Sort` disjointness on `CtxWfCastB` for ALL `w` (including
     `w.eval v = 0`, closing `CrMetaBaseWf.head_cr.1` directly!).
5. **`ctx_strengthen_isDefEqB_wf`**, **`ctx_strengthen_same_type_isDefEqB_wf`**,
   **`ctx_strengthen_castB_wf_of_gEnvModel`**, **`strengthenLcUninhWf_noLetProj_of_gEnvModel`**,
   & **`ctx_strengthen_env_hasType_unbounded_of_gEnvModel`**:
   - Full semantic strengthening across arbitrary `CtxLift k n Γ Γ'` — **even when the dropped
     binder `A` is uninhabited** (e.g., `False`), via `gEffPt` + `gEval_liftN` +
     `spineTyEq_of_gEval_eq_id` + `gPiSyn`!
   - Discharges `CrMetaBaseWf.ctx_strengthen.1` unconditionally, discharges `StrengthenLcUninhWf`
     on all `lkExprNoLetProj` expressions unconditionally, and discharges unbounded 13-rule
     `env.HasType` strengthening on `CtxWf13` in Regime B (`SemHierarchy (fun _ => True)`)!
6. **`crMetaBaseWf_of_gEnvModel_and_str2`** & **`whnfRecSpineMetaCastBWf_of_gEnvModel`**:
   - Direct assembly of `WhnfRecSpineMetaCastBWf` and `CrMetaBaseWf` from `GEnvModel` +
     `DefEqsSynInvB`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. 13-to-16 Embedding & `CastBTypeTo13Wf` / `PiDomTransferCastBWf` / `BetaOneSoundCastBWf` -/

theorem isDefEqB_to_isDefEqCastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hBs => exact .sortDF h1 h2 heq hBs
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hBu _ _ ih1 ih2 => exact .lamDF hBu ih1 ih2
  | forallEDF hBu hBw _ _ ih1 ih2 => exact .forallEDF hBu hBw ih1 ih2
  | defeq hBu _ _ ih1 ih2 => exact .defeq hBu ih1 ih2
  | beta hBu _ _ _ ih1 ih2 ih3 => exact .beta hBu ih1 ih2 ih3
  | eta hBu _ _ ih1 ih2 => exact .eta hBu ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

theorem tyEqGen_transfer_isDefEqCastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {l : VLevel} {Γ : List VExpr} {A1 A2 e1 e2 : VExpr}
    (hBl : InBound (l.eval v))
    (h : TyEqGen InBound bud env U v l Γ A1 A2)
    (he : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A1) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A2 := by
  have hboth : ∀ {X Y}, TyEqGen InBound bud env U v l Γ X Y →
      (IsDefEqCastB InBound bud env oc U v Γ e1 e2 X →
        IsDefEqCastB InBound bud env oc U v Γ e1 e2 Y) ∧
      (IsDefEqCastB InBound bud env oc U v Γ e1 e2 Y →
        IsDefEqCastB InBound bud env oc U v Γ e1 e2 X) := by
    intro X Y hxy; induction hxy with
    | base hb =>
      obtain ⟨l', _, heq, hd⟩ := hb
      exact ⟨fun h1 => .defeq (heq v ▸ hBl) (isDefEqB_to_isDefEqCastB hd) h1,
             fun h2 => .defeq (heq v ▸ hBl) (.symm (isDefEqB_to_isDefEqCastB hd)) h2⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 => exact ⟨fun h1 => ih2.1 (ih1.1 h1), fun h2 => ih1.2 (ih2.2 h2)⟩
  exact (hboth h).1 he

/-- **Full 16-to-13 Embedding on `CtxWfCastB` (`oc = False`, ALL types `T`, including `Sort 8`!).**
-/
theorem isDefEqCastB_to_env_isDefEq_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    env.IsDefEq U Γ e1 e2 T :=
  (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h).to_env_isDefEq

/-- **Unconditional Discharge of `CastBTypeTo13Wf`** from `GEnvModel` + `DefEqsSynInvB`! -/
theorem castBTypeTo13Wf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  intro U Γ A1 A2 u hwf _ h
  obtain ⟨M, hMU⟩ := hM U
  exact isDefEqCastB_to_env_isDefEq_wf H hcl (fun i _ => hvPos i) hMU hSyn hwf h

/-- **Unconditional Discharge of `PiDomTransferCastBWf`** (fixed `U`) from `GEnvModel` +
`DefEqsSynInvB`! -/
theorem piDomTransferCastBWf_at_U {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {f A1 B1 A2 B2 a : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hf1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (.forallE A1 B1))
    (hf2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (.forallE A2 B2))
    (ha : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a A1) :
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a A2 := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hf1).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hf2).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
  have hSPi : SpineTyEq InBound bud env U v Γ (.forallE A1 B1) (.forallE A2 B2) :=
    (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
      (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  cases hSPi with
  | ofTy hBu ht =>
    obtain ⟨u1, _, _, _, hBu1, _, hA12, _⟩ :=
      isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB ht
    exact tyEqGen_transfer_isDefEqCastB hBu1 hA12 ha
  | forallE hBu hA12 _ =>
    exact tyEqGen_transfer_isDefEqCastB hBu hA12 ha

/-- **Unconditional Discharge of `PiDomTransferCastBWf`** from `GEnvModel` + `DefEqsSynInvB`! -/
theorem piDomTransferCastBWf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  intro U Γ f A1 B1 A2 B2 a hwf hf1 hf2 ha
  obtain ⟨M, hMU⟩ := hM U
  exact piDomTransferCastBWf_at_U H hcl (fun i _ => hvPos i) hMU hSyn hwf hf1 hf2 ha

/-- **Unconditional Discharge of `BetaOneSoundCastBWf`** (fixed `U`) from `GEnvModel` +
`DefEqsSynInvB`! -/
theorem betaOneSoundCastBWf_at_U {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {D body a A : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hApp : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.app (.lam D body) a) A) :
    IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.app (.lam D body) a) (body.inst a 0) A := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, _⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hApp).hasTypeB_l
  obtain ⟨A', B', hf', ha', _⟩ :=
    (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1 (.lam D body) a rfl
  obtain ⟨uD, B0, _, hBuD, hD, hbody, _⟩ :=
    (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf' hS0.to_envRel).2.2.1 D body rfl
  have hf'C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hf'
  have ha'C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) ha'
  have hDC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hD
  have hbodyC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hbody
  have haD := piDomTransferCastBWf_at_U H hcl hvPos hM hSyn hwf hf'C (.lamDF hBuD hDC hbodyC) ha'C
  exact .defeq_cast (.beta hBuD hDC hbodyC haD) hApp

/-- **Unconditional Discharge of `BetaOneSoundCastBWf`** from `GEnvModel` + `DefEqsSynInvB`! -/
theorem betaOneSoundCastBWf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  intro lps Δ D body a A hwf hApp
  obtain ⟨M, hMU⟩ := hM lps.length
  exact betaOneSoundCastBWf_at_U H hcl (fun i _ => hvPos i) hMU hSyn hwf hApp

/-- **Unconditional `∀ ≠ Sort` Disjointness on `CtxWfCastB` for ALL `w` (`w.eval v = 0` included!)**
from `GEnvModel` + `DefEqsSynInvB`! -/
theorem pi_sort_disj_castB_wf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e A B : VExpr} {w : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hS : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) :
    False := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hPi).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hS).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
  have hSPiS : SpineTyEq InBound bud env U v Γ (.forallE A B) (.sort w) :=
    (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
      (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  cases hSPiS with
  | ofTy _ ht =>
    exact isDefEqB_pi_sort_disj_wf H bud env U v hcl hvPos hM hwfB ht

/-! ## 2. Semantic Context Strengthening (Even Across Uninhabited Binders!) -/

section StrengthenSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

private theorem ctxLift_length {k n : Nat} {Γ Γ' : List VExpr} (hl : CtxLift k n Γ Γ') :
    Γ'.length = Γ.length + n := by
  induction hl with
  | zero hlen => simp [hlen, Nat.add_comm]
  | succ _ ih => simp [ih]; omega

private theorem ctxLift_k_le {k n : Nat} {Γ Γ' : List VExpr} (hl : CtxLift k n Γ Γ') :
    k ≤ Γ.length := by
  induction hl with
  | zero _ => exact Nat.zero_le _
  | succ _ ih => simp only [List.length_cons]; omega

private theorem ctxLift_lookup_inv {k n : Nat} {Γ Γ' : List VExpr} (hl : CtxLift k n Γ Γ') :
    ∀ {i : Nat}, (if k ≤ i then i + n else i) < Γ'.length →
      ∃ A, VLookup Γ i A := by
  intro i hlt
  have hlen := ctxLift_length hl
  have hkle := ctxLift_k_le hl
  have hi : i < Γ.length := by split at hlt <;> omega
  have haux : ∀ (Δ : List VExpr) (j : Nat), j < Δ.length → ∃ A, VLookup Δ j A := by
    intro Δ; induction Δ with
    | nil => intro _ h; cases h
    | cons B Δ0 ih =>
      intro j hj; cases j with
      | zero => exact ⟨B.liftN 1 0, .zero⟩
      | succ j' =>
        obtain ⟨A, hA⟩ := ih j' (Nat.lt_of_succ_lt_succ hj)
        exact ⟨A.liftN 1 0, .succ hA⟩
  exact haux Γ i hi

/-- Lift ANY `GEnvRel Γ ρ` across `CtxLift k n Γ Γ'` using `gEffPt` (works EVEN when the inserted
binders are uninhabited, e.g. `False`!). -/
theorem gEnvRel_ctxLift {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M) :
    ∀ {k n : Nat} {Γ Γ' : List VExpr},
      CtxLift k n Γ Γ' →
      CtxWfB InBound bud env U v Γ' →
      ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      ∃ pre mid suf,
        pre.length = k ∧ mid.length = n ∧ ρ = pre ++ suf ∧
        GEnvRel H bud env U v M Γ' (pre ++ mid ++ suf) := by
  intro k n Γ Γ' hl
  induction hl with
  | @zero n0 Γ0 Δ hlen =>
    intro hwf' ρ hG
    have haux : ∀ (Δ0 : List VExpr), CtxWfB InBound bud env U v (Δ0 ++ Γ0) →
        ∃ mid, mid.length = Δ0.length ∧ GEnvRel H bud env U v M (Δ0 ++ Γ0) (mid ++ ρ) := by
      intro Δ0; induction Δ0 with
      | nil => intro _; exact ⟨[], rfl, hG⟩
      | cons B Δ1 ih =>
        intro hw; cases hw with
        | cons hw1 hBu hB =>
          obtain ⟨mid1, hml1, hG1⟩ := ih hw1
          obtain ⟨_, _, hmemB, hTyB⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB hG1
          have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG1.ctxLevelWF hB
          simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemB
          let xB := gEffPt H bud env U v (gEval H bud env U v M (mid1 ++ ρ) B)
          refine ⟨xB :: mid1, by simp [hml1], .cons hG1 (isDefEqB_closedN hcl hB).1
            (isDefEqB_levelWF hcl hB).1 hwu hBu hmemB (hTyB _ hwu hBu hmemB).1
            (gEffPt_mem H bud env U v hcl hvPos _)⟩
    obtain ⟨mid, hml, hGm⟩ := haux Δ hwf'
    exact ⟨[], mid, ρ, rfl, hml.trans hlen, rfl, hGm⟩
  | @succ k0 n0 Γ0 Γ0' A hl' ih =>
    intro hwf' ρ hG
    cases hwf' with
    | cons hwf0' hBu' hA' =>
      cases hG with
      | @cons _ ρ0 _ _ x hG0 _ _ _ _ _ _ hx =>
        obtain ⟨pre0, mid, suf, hpre, hmid, hρ0, hG'⟩ := ih hwf0' hG0
        have hwu' := isDefEqB_levelWF_type InBound bud env U v hcl hG'.ctxLevelWF hA'
        obtain ⟨_, _, hmem', hTy'⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA' hG'
        simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu' hBu'] at hmem'
        have hEv : gEval H bud env U v M (pre0 ++ mid ++ suf) (A.liftN n0 k0) =
            gEval H bud env U v M (pre0 ++ suf) A := by
          rw [← hmid, ← hpre]; exact gEval_liftN H bud env U v M A pre0 mid suf
        have hx' : H.mem x (gEffCar H bud env U v
            (gEval H bud env U v M (pre0 ++ mid ++ suf) (A.liftN n0 k0))) := by
          rw [hEv, ← hρ0]; exact hx
        refine ⟨x :: pre0, mid, suf, by simp [hpre], hmid, by simp [hρ0],
          .cons hG' (isDefEqB_closedN hcl hA').1 (isDefEqB_levelWF hcl hA').1
            hwu' hBu' hmem' (hTy' _ hwu' hBu' hmem').1 hx'⟩

/-- **Unconditional Semantic Strengthening for 13-Rule `HasTypeB` across ANY `CtxLift k n Γ Γ'`
(EVEN WHEN THE DROPPED BINDERS ARE UNINHABITED!)** -/
theorem ctx_strengthen_isDefEqB_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    ∀ (e0 : VExpr) {k n : Nat} {Γ Γ' : List VExpr} {T : VExpr},
      CtxWfB InBound bud env U v Γ →
      CtxWfB InBound bud env U v Γ' →
      CtxLift k n Γ Γ' →
      HasTypeB InBound bud env U v Γ' (e0.liftN n k) T →
      ∃ T0, HasTypeB InBound bud env U v Γ e0 T0 := by
  intro e0; induction e0 with
  | bvar i =>
    intro k n Γ Γ' T _ _ hl h
    have hclE := (isDefEqB_closedN hcl h).1
    simp only [VExpr.liftN] at hclE
    have hlt : (if k ≤ i then i + n else i) < Γ'.length := by
      by_cases hk : k ≤ i <;> simp only [hk, ↓reduceIte] at hclE ⊢ <;> exact hclE
    obtain ⟨A, hlu⟩ := ctxLift_lookup_inv hl hlt
    exact ⟨A, .bvar hlu⟩
  | sort l =>
    intro k n Γ Γ' T _ hwf' _ h
    simp only [VExpr.liftN] at h
    have hwl : l.WF U := (isDefEqB_levelWF hcl h).1
    obtain ⟨ρ', hS'⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf'
    have hEq := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h hS'.to_envRel).1.2.1 l rfl
    have hGT := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h hS'.to_envRel).2.1
    have hBs : InBound ((VLevel.succ l).eval v) := by
      cases T with
      | sort l' =>
        have hlEq := gSort_inj_lvl H bud env U v hEq
        rw [← hlEq v]; exact hGT.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) hEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hmem⟩ := hGT
        rw [hEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
        have hLvl : decLvlSet H (gLvl H (gSort H bud env U v (.succ l))) u := by
          rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        unfold gSort at hLvl; dsimp only at hLvl
        rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
        have hev : (VLevel.succ l).eval v + 1 = u.eval v := hLvl v
        exact H.inBound_down (by omega) hBu
    exact ⟨.sort (.succ l), .sortDF hwl hwl (VLevel.equiv_refl l) hBs⟩
  | const c ls =>
    intro k n Γ Γ' T _ _ _ h
    simp only [VExpr.liftN] at h
    have haux : ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud env U v Γ0 e1 e2 A0 →
        (e1 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) ∧
        (e2 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) := by
      intro Γ0 e1 e2 A0 hd; induction hd with
      | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
        exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
      | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
        refine ⟨fun heq => by
          injection heq with hcc hll; subst hcc; subst hll
          exact ⟨ci'.type.instL ls1, .constDF hc' hl1 hl1 hw1 hw1 (VLevel.listEquiv_refl _) hok⟩,
          fun heq => by
          injection heq with hcc hll; subst hcc; subst hll
          have hmeq : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
            have ha : ∀ {a b}, VLevel.ListEquiv a b →
                a.map (VLevel.eval v) = b.map (VLevel.eval v) := by
              intro a b hab; induction hab with
              | nil => rfl
              | cons he _ ih => simp only [List.map_cons, he v, ih]
            exact ha hleq
          exact ⟨ci'.type.instL ls2,
            .constDF hc' hl2 hl2 hw2 hw2 (VLevel.listEquiv_refl _) (hmeq ▸ hok)⟩⟩
      | defeq _ _ _ _ ihe => exact ihe
      | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
        refine ⟨(fun hc => nomatch hc), fun heq => ?_⟩
        cases b with
        | bvar j =>
          cases j with
          | zero => simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at heq
                    exact iha.1 heq
          | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at heq
                      cases heq
        | const _ _ => simp only [VExpr.inst] at heq; exact ihb.1 heq
        | sort _ | app _ _ | lam _ _ | forallE _ _ => cases heq
      | eta _ _ _ ihf _ => exact ⟨(fun hc => nomatch hc), ihf.1⟩
      | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | @extra _ df ls' hdf hlen hwf' hok =>
        refine ⟨fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_l (.extra hdf hlen hwf' hok)⟩,
                fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_r (.extra hdf hlen hwf' hok)⟩⟩
    exact (haux h).1 rfl
  | app f a ihf iha =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨A', B', hf', ha', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h hG').1 (f.liftN n k) (a.liftN n k) rfl
    obtain ⟨Tf, hf0⟩ := ihf hwf hwf' hl hf'
    obtain ⟨Ta, ha0⟩ := iha hwf hwf' hl ha'
    have hSf := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
      (IsDefEqB.liftN hcl hl hf0) hf'
    have hSa := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
      (IsDefEqB.liftN hcl hl ha0) ha'
    have hEvTf : gEval H bud env U v M ρ0 Tf =
        gEval H bud env U v M (pre ++ mid ++ suf) (.forallE A' B') := by
      have h1 := hSf.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [gEval_liftN H bud env U v M Tf pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hEvTa : gEval H bud env U v M ρ0 Ta = gEval H bud env U v M (pre ++ mid ++ suf) A' := by
      have h1 := hSa.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [gEval_liftN H bud env U v M Ta pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hGTf0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf0 hS0.to_envRel).2.1
    have hSynf0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf0 hS0).1
    have hGTa0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha0 hS0.to_envRel).2.1
    have hSyna0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha0 hS0).1
    have hIdTf : vExprInstSub (idSub Γ.length) 0 Tf = Tf :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0)
    have hIdTa : vExprInstSub (idSub Γ.length) 0 Ta = Ta :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed ha0)
    have hGTPi' := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf' hG').2.1
    obtain ⟨uA', _, hBuA', hAuA', _⟩ := hGTPi'
    have hIsA' := isGType_of_mem_gSortCar H bud env U v hBuA' hAuA'
    have hSyna' : decKSet H (gSyn H (gEval H bud env U v M (pre ++ mid ++ suf) A')) Γ Ta := by
      have hs := gSpineSyn_of_isGType H bud env U v M (hEvTa.symm ▸ hIsA') hSyna0
      rwa [hIdTa, hEvTa] at hs
    obtain ⟨_, _, _, synA', _, _, _, _, hA'eq, _, _, hTyA', _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hAuA'
    by_cases hIsTf : IsGType H bud env U v (gEval H bud env U v M ρ0 Tf)
    · have hSynPi := gSpineSyn_of_isGType H bud env U v M hIsTf hSynf0
      rw [hIdTf, hEvTf] at hSynPi
      simp only [gEval, gSyn_gPi] at hSynPi
      unfold gPiSyn at hSynPi; rw [decKSet_encKSet] at hSynPi
      obtain ⟨A0, B0, lPi, hA0syn, _, hLvlPi, hTfPi⟩ := hSynPi
      have hBlPi : InBound (lPi.eval v) := by
        rw [hEvTf] at hIsTf
        rcases hIsTf with ⟨uPi, hBuPi, hGtPi⟩ | ⟨uPi, _, _, hSortEq⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hPeq, _⟩ := hGtPi
          have hL : decLvlSet H (gLvl H (gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE A' B'))) lPi := by
            simp only [gEval, gLvl_gPi]; exact hLvlPi
          rw [hPeq, gLvl_gType, decLvlSet_encLvlSet] at hL
          exact hL v ▸ hBuPi
        · exact False.elim (gPi_ne_gSort H bud env U v _ _ uPi hSortEq)
      have hfPi : HasTypeB InBound bud env U v Γ f (.forallE A0 B0) :=
        hTfPi.transfer_isDefEqB hBlPi hf0
      rw [hA'eq, gSyn_gType] at hA0syn hSyna'
      have hTaA0 : TyEqGen InBound bud env U v uA' Γ Ta A0 := hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn
      exact ⟨B0.inst a 0, .appDF hfPi (hTaA0.transfer_isDefEqB hBuA' ha0)⟩
    · cases Tf with
      | forallE A0 B0 =>
        have hIdA0 : vExprInstSub (idSub Γ.length) 0 A0 = A0 :=
          instSub_idSub (k := 0) (by
            simpa using
              (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0).1)
        have hA0syn0 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A0)) Γ A0 := by
          simpa only [hIdA0] using hSynf0.2.1
        have hGTEq := hSf.to_gTypeEq H bud env U v hcl hvPos hM hG'
        simp only [VExpr.liftN] at hGTEq
        have hNotIs' : ¬ IsGType H bud env U v
            (gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE (A0.liftN n k) (B0.liftN n (k + 1)))) := by
          have h1 : gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE (A0.liftN n k) (B0.liftN n (k + 1))) =
              gEval H bud env U v M ρ0 (.forallE A0 B0) := by
            rw [← hmid, ← hpre, hρ0]
            exact gEval_liftN H bud env U v M (.forallE A0 B0) pre mid suf
          rwa [h1]
        have hEqA0 : gEval H bud env U v M ρ0 A0 =
            gEval H bud env U v M (pre ++ mid ++ suf) A' := by
          have h2 := (hGTEq.2 hNotIs').1
          rw [← hmid, ← hpre] at h2
          rw [gEval_liftN H bud env U v M A0 pre mid suf] at h2
          simpa only [← hρ0] using h2
        rw [hEqA0, hA'eq, gSyn_gType] at hA0syn0
        rw [hA'eq, gSyn_gType] at hSyna'
        have hTaA0 : TyEqGen InBound bud env U v uA' Γ Ta A0 :=
          hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn0
        exact ⟨B0.inst a 0, .appDF hf0 (hTaA0.transfer_isDefEqB hBuA' ha0)⟩
      | sort _ => exact False.elim (hIsTf (isGType_gSort H bud env U v hGTf0.1 hGTf0.2))
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hm⟩ := hGTf0
        exact False.elim (hIsTf (isGType_of_mem_gSortCar H bud env U v hBu hm))
  | lam D b ihD ihb =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, B', hwu, hBu, hD', hb', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h hG').2.2.1
        (D.liftN n k) (b.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
      (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0)
        trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1
        ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    have htD : TyEqGen InBound bud env U v u Γ D D :=
      (IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hD1⟩ := htD.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    obtain ⟨B0, hb0⟩ := ihb (.cons hwf hBu1 hD1) (.cons hwf' hBu hD') (.succ hl) hb'
    exact ⟨.forallE D B0, .lamDF hBu1 hD1 hb0⟩
  | forallE D B ihD ihB =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, w, hwu, hww, hBu, hBw, hD', hB', _⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h hG').1.2.2.2.2.2
        (D.liftN n k) (B.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
      (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0)
        trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1
        ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    have htD := (IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hD1⟩ := htD.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have hwf1 : CtxWfB InBound bud env U v (D :: Γ) := .cons hwf hBu1 hD1
    have hwf1' : CtxWfB InBound bud env U v (D.liftN n k :: Γ') := .cons hwf' hBu hD'
    obtain ⟨TB, hB0⟩ := ihB hwf1 hwf1' (.succ hl) hB'
    obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf1
    obtain ⟨pre1, mid1, suf1, hpre1, hmid1, hρ1, hG1'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM (.succ hl) hwf1' hS1.to_envRel
    have hSB := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf1'
      (IsDefEqB.liftN hcl (.succ hl) hB0) hB'
    have hEvTB : gEval H bud env U v M ρ1 TB = gSort H bud env U v w := by
      have h1 := hSB.gEval_eq H bud env U v hcl hvPos hM hG1'
      rw [← hmid1, ← hpre1] at h1
      rw [gEval_liftN H bud env U v M TB pre1 mid1 suf1] at h1
      simpa only [← hρ1, gEval] using h1
    have hSB0 : SpineTyEq InBound bud env U v (D :: Γ) TB (.sort w) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS1.to_envRel.ctxClosed hB0)
        trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB0 hS1.to_envRel).2.1
        ⟨hww, hBw⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hB0 hS1).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hww (D :: Γ))
        (hEvTB.symm ▸ isGType_gSort H bud env U v hww hBw) hEvTB
    have htB := (IsDefEqTopB.ofB hB0 hSB0).to_tyEqGen_sort hcl
    obtain ⟨w1, _, heqW1, hB1⟩ := htB.hasType_l
    have hBw1 : InBound (w1.eval v) := heqW1 v ▸ hBw
    exact ⟨.sort (.imax u1 w1), .forallEDF hBu1 hBw1 hD1 hB1⟩

/-- **Same-Type Semantic Strengthening for `HasTypeB`** whenever `T0` is an in-bound type in `Γ`! -/
theorem ctx_strengthen_same_type_isDefEqB_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr} {u : VLevel}
    (hwf : CtxWfB InBound bud env U v Γ)
    (hwf' : CtxWfB InBound bud env U v Γ')
    (hl : CtxLift k n Γ Γ')
    (hBu : InBound (u.eval v))
    (hT0 : HasTypeB InBound bud env U v Γ T0 (.sort u))
    (h : HasTypeB InBound bud env U v Γ' (e0.liftN n k) (T0.liftN n k)) :
    HasTypeB InBound bud env U v Γ e0 T0 := by
  obtain ⟨T1, he0⟩ := ctx_strengthen_isDefEqB_wf H bud env U v hcl hvPos hM hSyn e0 hwf hwf' hl h
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
  have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
    (IsDefEqB.liftN hcl hl he0) h
  have hEv : gEval H bud env U v M ρ0 T1 = gEval H bud env U v M ρ0 T0 := by
    have h1 := hS.gEval_eq H bud env U v hcl hvPos hM hG'
    rw [← hmid, ← hpre] at h1
    rw [gEval_liftN H bud env U v M T1 pre mid suf,
      gEval_liftN H bud env U v M T0 pre mid suf] at h1
    simpa only [← hρ0] using h1
  have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS0.to_envRel.ctxLevelWF hT0
  obtain ⟨_, _, hmemT0, hTyT0⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hT0 hS0.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemT0
  have hGT0 := (hTyT0 u hwu hBu hmemT0).1
  have hSynT0 : gSpineSyn H bud env U v M ρ0 T0 Γ (idSub Γ.length) := by
    have hRel := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hT0 hS0
    cases T0 with
    | forallE _ _ => exact hRel.2.2.2.1 u hwu hBu hmemT0 _ _ rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      have hr : gEffRel H bud env U v (gSort H bud env U v u)
          (gEval H bud env U v M ρ0 _) Γ (vExprInstSub (idSub Γ.length) 0 _) := hRel.2.1
      rw [gEffRel_gSort H bud env U v hwu hBu hmemT0] at hr
      exact hr
  have hS0' : SpineTyEq InBound bud env U v Γ T1 T0 :=
    spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed he0)
      (isDefEqB_closedN hcl hT0).1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM he0 hS0.to_envRel).2.1
      hGT0
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM he0 hS0).1
      hSynT0 (hEv.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu hmemT0) hEv
  exact (IsDefEqTopB.ofB he0 hS0').to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn
    hwf hBu hT0

/-- **Unconditional Discharge of `CrMetaBaseWf.ctx_strengthen.1`** (EVEN WHEN `A` IS UNINHABITED!)
from `GEnvModel` + `DefEqsSynInvB`! -/
theorem ctx_strengthen_castB_wf_of_gEnvModel {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {A e0 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ))
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) (e0.liftN 1 0) T) :
    ∃ T0, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e0 T0 := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  have hwfB0 : CtxWfB InBound bud env U v Γ := by cases hwfB with | cons h0 _ _ => exact h0
  obtain ⟨T1, h1, _⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h).hasTypeB_l
  obtain ⟨T0, hT0⟩ := ctx_strengthen_isDefEqB_wf H bud env U v hcl hvPos hM hSyn e0 hwfB0 hwfB
    (CtxLift.zero (Δ := [A]) rfl) h1
  exact ⟨T0, isDefEqB_to_isDefEqCastB hT0⟩

/-- **Unconditional `StrengthenLcUninhWf` Discharge on ALL `lkExprNoLetProj` Expressions**
(EVEN WHEN `A` IS UNINHABITED!) from `GEnvModel` + `DefEqsSynInvB`! -/
theorem strengthenLcUninhWf_noLetProj_of_gEnvModel {lkenv : LkEnv}
    (hcl : env.Closed) (hvPosAll : ∀ i, 1 ≤ v i)
    (hM : ∀ U', ∃ M, GEnvModel H bud env U' v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnlp : lkExprNoLetProj e) (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T := by
  obtain ⟨e0', htr0, rfl⟩ := trExprS_drop_pushLam_noLetProj hnlp hlc htr
  obtain ⟨M, hMU⟩ := hM lps.length
  obtain ⟨T0, hT0⟩ :=
    ctx_strengthen_castB_wf_of_gEnvModel H bud env lps.length v hcl (fun i _ => hvPosAll i)
      hMU hSyn hwf hT
  exact ⟨e0', T0, htr0, hT0, hT⟩

end StrengthenSec

/-! ## 3. Regime B Unbounded Strengthening & `WhnfRecSpineMetaCastBWf` / `CrMetaBaseWf` Assembly -/

/-- **Regime B Unbounded 13-Rule Strengthening (`SemHierarchy (fun _ => True)`)**:
over ANY unbounded Grothendieck hierarchy `H : SemHierarchy (fun _ => True)`, `env.HasType`
strengthens across ANY `CtxLift k n Γ Γ'` between well-formed contexts `CtxWf13 env U Γ` and
`CtxWf13 env U Γ'` (EVEN when the dropped binders are uninhabited and even when `T0` is a `Sort`!)
-/
theorem ctx_strengthen_env_hasType_unbounded_of_gEnvModel
    (H : SemHierarchy (fun _ => True)) {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H VBudget.top env U v M)
    (hSyn : DefEqsSynInvB (fun _ => True) VBudget.top env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr}
    (hwf : CtxWf13 env U Γ) (hwf' : CtxWf13 env U Γ')
    (hl : CtxLift k n Γ Γ')
    (h : env.HasType U Γ' (e0.liftN n k) (T0.liftN n k)) :
    env.HasType U Γ e0 T0 := by
  have hToWfB : ∀ {Δ : List VExpr}, CtxWf13 env U Δ →
      CtxWfB (fun _ => True) VBudget.top env U v Δ := by
    intro Δ hw; induction hw with
    | nil => exact .nil
    | cons _ hA ih => exact .cons ih trivial (isDefEq_to_isDefEqB_unbounded hA)
  have hwfB := hToWfB hwf
  have hwfB' := hToWfB hwf'
  have hB : HasTypeB (fun _ => True) VBudget.top env U v Γ' (e0.liftN n k) (T0.liftN n k) :=
    isDefEq_to_isDefEqB_unbounded h
  obtain ⟨T1, he0⟩ := ctx_strengthen_isDefEqB_wf H VBudget.top env U v hcl hvPos hM hSyn e0
    hwfB hwfB' hl hB
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H VBudget.top env U v hcl hvPos hM hwfB
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift H VBudget.top env U v hcl hvPos hM hl hwfB' hS0.to_envRel
  have hS := isDefEqB_type_uniq_wf H VBudget.top env U v hcl hvPos hM hSyn hwfB'
    (IsDefEqB.liftN hcl hl he0) hB
  have hStrTy : ∀ {k0 n0 : Nat} {Δ Δ' : List VExpr} {X Y : VExpr},
      CtxWfB (fun _ => True) VBudget.top env U v Δ →
      CtxWfB (fun _ => True) VBudget.top env U v Δ' →
      CtxLift k0 n0 Δ Δ' →
      SpineTyEq (fun _ => True) VBudget.top env U v Δ' (X.liftN n0 k0) (Y.liftN n0 k0) →
      ∃ u, env.IsDefEq U Δ X Y (.sort u) := by
    have hTyEqStr : ∀ {k0 n0 : Nat} {Δ Δ' : List VExpr} {X Y : VExpr} {u : VLevel},
        CtxWfB (fun _ => True) VBudget.top env U v Δ →
        CtxWfB (fun _ => True) VBudget.top env U v Δ' →
        CtxLift k0 n0 Δ Δ' →
        TyEqGen (fun _ => True) VBudget.top env U v u Δ' (X.liftN n0 k0) (Y.liftN n0 k0) →
        ∃ u0, HasTypeB (fun _ => True) VBudget.top env U v Δ X (.sort u0) ∧
          env.IsDefEq U Δ X Y (.sort u0) := by
      intro k0 n0 Δ Δ' X Y u hw hw' hl0 ht
      obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H VBudget.top env U v hcl hvPos hM hw
      obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
        gEnvRel_ctxLift H VBudget.top env U v hcl hvPos hM hl0 hw' hS0.to_envRel
      have hLiftTy : ∀ (Z : VExpr) {w' : VLevel},
          HasTypeB (fun _ => True) VBudget.top env U v Δ' (Z.liftN n0 k0) (.sort w') →
          ∃ w1, HasTypeB (fun _ => True) VBudget.top env U v Δ Z (.sort w1) := by
        intro Z w' hZ'
        obtain ⟨TZ, hZ0⟩ := ctx_strengthen_isDefEqB_wf H VBudget.top env U v hcl hvPos hM
          hSyn Z hw hw' hl0 hZ'
        have hSZ := isDefEqB_type_uniq_wf H VBudget.top env U v hcl hvPos hM hSyn hw'
          (IsDefEqB.liftN hcl hl0 hZ0) hZ'
        have hEvZ : gEval H VBudget.top env U v M ρ0 TZ =
            gSort H VBudget.top env U v w' := by
          have h1 := hSZ.gEval_eq H VBudget.top env U v hcl hvPos hM hG'
          rw [← hmid, ← hpre] at h1
          rw [gEval_liftN H VBudget.top env U v M TZ pre mid suf] at h1
          simpa only [← hρ0, gEval] using h1
        have hww' := isDefEqB_levelWF_type (fun _ => True) VBudget.top env U v hcl
          hG'.ctxLevelWF hZ'
        have hSZ0 : SpineTyEq (fun _ => True) VBudget.top env U v Δ TZ (.sort w') :=
          spineTyEq_of_gEval_eq_id H VBudget.top env U v hcl hvPos
            (isDefEqB_closedN_type (fun _ => True) VBudget.top env U v hcl
              hS0.to_envRel.ctxClosed hZ0)
            trivial
            (gEval_sound_sem_isDefEqB H VBudget.top env U v hcl hvPos hM hZ0
              hS0.to_envRel).2.1
            ⟨hww', trivial⟩
            (gEval_sound_rel_isDefEqB H VBudget.top env U v hcl hvPos hM hZ0 hS0).1
            (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
                rw [gSyn_gType, decKSet_encKSet]
                exact gSortSyn_self (fun _ => True) VBudget.top env U v hww' Δ)
            (hEvZ.symm ▸ isGType_gSort H VBudget.top env U v hww' trivial) hEvZ
        obtain ⟨w1, _, _, hZw1⟩ := (IsDefEqTopB.ofB hZ0 hSZ0).to_tyEqGen_sort hcl |>.hasType_l
        exact ⟨w1, hZw1⟩
      obtain ⟨uX', _, _, hX'⟩ := ht.hasType_l
      obtain ⟨uY', _, _, hY'⟩ := ht.symm.hasType_l
      obtain ⟨uX, hX0⟩ := hLiftTy X hX'
      obtain ⟨uY, hY0⟩ := hLiftTy Y hY'
      have hEvXY : gEval H VBudget.top env U v M ρ0 X =
          gEval H VBudget.top env U v M ρ0 Y := by
        have h1 := tyEqGen_gEval_eq H VBudget.top env U v hcl hvPos hM hG' ht
        rw [← hmid, ← hpre] at h1
        rw [gEval_liftN H VBudget.top env U v M X pre mid suf,
          gEval_liftN H VBudget.top env U v M Y pre mid suf] at h1
        simpa only [← hρ0] using h1
      have hwuX := isDefEqB_levelWF_type (fun _ => True) VBudget.top env U v hcl
        hS0.to_envRel.ctxLevelWF hX0
      have hwuY := isDefEqB_levelWF_type (fun _ => True) VBudget.top env U v hcl
        hS0.to_envRel.ctxLevelWF hY0
      obtain ⟨_, _, hmemX, hTyX⟩ :=
        gEval_sound_sem_isDefEqB H VBudget.top env U v hcl hvPos hM hX0 hS0.to_envRel
      obtain ⟨_, _, hmemY, hTyY⟩ :=
        gEval_sound_sem_isDefEqB H VBudget.top env U v hcl hvPos hM hY0 hS0.to_envRel
      simp only [gSpineCar, gEval, gEffCar_gSort H VBudget.top env U v hwuX trivial] at hmemX
      simp only [gSpineCar, gEval, gEffCar_gSort H VBudget.top env U v hwuY trivial] at hmemY
      have hSynOf : ∀ {Z : VExpr} {w : VLevel} (hww : w.WF U),
          HasTypeB (fun _ => True) VBudget.top env U v Δ Z (.sort w) →
          H.mem (gEval H VBudget.top env U v M ρ0 Z)
            (gSortCar H VBudget.top env U v w) →
          gSpineSyn H VBudget.top env U v M ρ0 Z Δ (idSub Δ.length) := by
        intro Z w hww hZ hmemZ
        have hRel := gEval_sound_rel_isDefEqB H VBudget.top env U v hcl hvPos hM hZ hS0
        cases Z with
        | forallE _ _ => exact hRel.2.2.2.1 w hww trivial hmemZ _ _ rfl
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
          have hr : gEffRel H VBudget.top env U v (gSort H VBudget.top env U v w)
              (gEval H VBudget.top env U v M ρ0 _) Δ (vExprInstSub (idSub Δ.length) 0 _) :=
            hRel.2.1
          rw [gEffRel_gSort H VBudget.top env U v hww trivial hmemZ] at hr
          exact hr
      have hSXY : SpineTyEq (fun _ => True) VBudget.top env U v Δ X Y :=
        spineTyEq_of_gEval_eq_id H VBudget.top env U v hcl hvPos
          (isDefEqB_closedN hcl hX0).1 (isDefEqB_closedN hcl hY0).1
          (hTyX uX hwuX trivial hmemX).1 (hTyY uY hwuY trivial hmemY).1
          (hSynOf hwuX hX0 hmemX) (hSynOf hwuY hY0 hmemY)
          (isGType_of_mem_gSortCar H VBudget.top env U v trivial hmemX) hEvXY
      have htXY := hSXY.to_tyEqGen_of_hasTypeB H VBudget.top env U v hcl hvPos hM hSyn
        hw trivial hX0
      exact ⟨uX, hX0, htXY.to_isDefEq hwuX⟩
    intro k0 n0 Δ Δ' X Y hw hw' hl0 hSp
    generalize hEX : X.liftN n0 k0 = X' at hSp
    generalize hEY : Y.liftN n0 k0 = Y' at hSp
    induction hSp generalizing k0 n0 Δ X Y with
    | ofTy _ ht =>
      subst hEX; subst hEY
      obtain ⟨u0, _, h13⟩ := hTyEqStr hw hw' hl0 ht
      exact ⟨u0, h13⟩
    | sort hw1 hw2 heq _ =>
      cases X with
      | sort l1 =>
        cases Y with
        | sort l2 =>
          simp only [VExpr.liftN] at hEX hEY
          injection hEX with h1; injection hEY with h2; subst h1; subst h2
          exact ⟨.succ l1, .sortDF hw1 hw2 heq⟩
        | bvar _ => simp only [VExpr.liftN] at hEY; split at hEY <;> cases hEY
        | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
          simp only [VExpr.liftN] at hEY; cases hEY
      | bvar _ => simp only [VExpr.liftN] at hEX; split at hEX <;> cases hEX
      | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
        simp only [VExpr.liftN] at hEX; cases hEX
    | @forallE _ _ _ _ _ _ _ hA _ ihB =>
      cases X with
      | forallE A1 B1 =>
        cases Y with
        | forallE A2 B2 =>
          simp only [VExpr.liftN] at hEX hEY
          injection hEX with hA1 hB1; injection hEY with hA2 hB2
          subst hA1; subst hB1; subst hA2; subst hB2
          obtain ⟨uA, hA10, hA13⟩ := hTyEqStr hw hw' hl0 hA
          obtain ⟨uA', _, _, hA1'⟩ := hA.hasType_l
          obtain ⟨wB, hB13⟩ := ihB (.cons hw trivial hA10) (.cons hw' trivial hA1')
            (.succ hl0) rfl rfl
          exact ⟨.imax uA wB, .forallEDF hA13 hB13⟩
        | bvar _ => simp only [VExpr.liftN] at hEY; split at hEY <;> cases hEY
        | sort _ | const _ _ | app _ _ | lam _ _ =>
          simp only [VExpr.liftN] at hEY; cases hEY
      | bvar _ => simp only [VExpr.liftN] at hEX; split at hEX <;> cases hEX
      | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [VExpr.liftN] at hEX; cases hEX
  obtain ⟨_, h13⟩ := hStrTy hwfB hwfB' hl hS
  exact .defeq h13 he0.toIsDefEq

/-- Direct assembly of **`WhnfRecSpineMetaCastBWf`** from `GEnvModel` + `DefEqsSynInvB` +
head disjointness/injectivity + `eta_trProj_bridge` (`0` `CrMetaBaseWf` needed!). -/
theorem whnfRecSpineMetaCastBWf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hPiInd : ∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hNoOneCtor : ∀ (ivVal : LkInductiveVal) (ctorNm : LkName),
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      ivVal.ctors = [ctorNm] → False) :
    WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  pi_dom_transfer := piDomTransferCastBWf_of_gEnvModel H hcl hvPos hM hSyn
  lam_inv := fun h => isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) h
  pi_sort_disj := fun {U _ _ _ _ _} hwf h1 h2 => by
    obtain ⟨M, hMU⟩ := hM U
    exact pi_sort_disj_castB_wf_of_gEnvModel H hcl (fun i _ => hvPos i) hMU hSyn hwf h1 h2
  pi_ind_disj := hPiInd
  sort_ind_disj := hSortInd
  quot_inj := hQuotInj
  ind_inj := hIndInj
  eta_trProj_bridge := fun _ hFind _ _ _ _ _ hCtors =>
    False.elim (hNoOneCtor _ _ hFind hCtors)

/-- Direct assembly of **`CrMetaBaseWf`** from `GEnvModel` + `DefEqsSynInvB` + inductive/quotient
head obligations + `ctx_strengthen.2` (discharging `castB_type_to_13`, `pi_dom_transfer`,
`head_cr.1`, and `ctx_strengthen.1` completely from `GEnvModel`!). -/
theorem crMetaBaseWf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hPiInd : ∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hStr2 : ∀ {U Γ A pre pre' e0 T0},
      CtxWf13 env U (A :: Γ) →
      CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ) →
      env.HasType U (pre' ++ A :: Γ) (e0.liftN 1 pre.length) (T0.liftN 1 pre.length) →
      env.HasType U (pre ++ Γ) e0 T0) :
    CrMetaBaseWf InBound bud env v where
  castB_type_to_13 := castBTypeTo13Wf_of_gEnvModel H hcl hvPos hM hSyn
  pi_dom_transfer := piDomTransferCastBWf_of_gEnvModel H hcl hvPos hM hSyn
  head_cr :=
    ⟨fun {U _ _ _ _ _} hwf _ h1 h2 => by
      obtain ⟨M, hMU⟩ := hM U
      exact False.elim (pi_sort_disj_castB_wf_of_gEnvModel H hcl (fun i _ => hvPos i)
        hMU hSyn hwf h1 h2),
     hPiInd, hSortInd, hQuotInj, hIndInj⟩
  ctx_strengthen :=
    ⟨fun {U _ _ _ _} hwf h => by
      obtain ⟨M, hMU⟩ := hM U
      exact ctx_strengthen_castB_wf_of_gEnvModel H bud env U v hcl (fun i _ => hvPos i)
        hMU hSyn hwf h,
     hStr2⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 isDefEqB_to_isDefEqCastB
#assert_std3 tyEqGen_transfer_isDefEqCastB
#assert_std3 isDefEqCastB_to_env_isDefEq_wf
#assert_std3 castBTypeTo13Wf_of_gEnvModel
#assert_std3 piDomTransferCastBWf_at_U
#assert_std3 piDomTransferCastBWf_of_gEnvModel
#assert_std3 betaOneSoundCastBWf_at_U
#assert_std3 betaOneSoundCastBWf_of_gEnvModel
#assert_std3 pi_sort_disj_castB_wf_of_gEnvModel
#assert_std3 gEnvRel_ctxLift
#assert_std3 ctx_strengthen_isDefEqB_wf
#assert_std3 ctx_strengthen_same_type_isDefEqB_wf
#assert_std3 ctx_strengthen_castB_wf_of_gEnvModel
#assert_std3 strengthenLcUninhWf_noLetProj_of_gEnvModel
#assert_std3 ctx_strengthen_env_hasType_unbounded_of_gEnvModel
#assert_std3 whnfRecSpineMetaCastBWf_of_gEnvModel
#assert_std3 crMetaBaseWf_of_gEnvModel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
