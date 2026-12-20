/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General Glued W-Type Recursive Inductives & Compositional Extensions
(`SingleFile/UnivGEnvRecIndGen`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general recursive-inductive gluing
machinery and compositional `GEnvModelOn` chaining:

1. **General `gIndTag`-Based Head-CR (`pi_ind_disj_of_gIndTag`, `sort_ind_disj_of_gIndTag`,
   `ind_inj_of_gIndTag`, `isDefEqCastB_of_gEffRel_pred_iff`)**:
   - Uniform disjointness (`∀ ≠ I`, `Sort ≠ I`) and full universe/parameter/index injectivity
     (`ind_inj`) for ANY parameterized, indexed, universe-polymorphic inductive family tagged with
     `gIndTag` inside ANY `GEnvModel` + `DefEqsSynInvB`!
2. **General Glued W-Type Recursive Inductive Engine (`gRecWCar`, `gRecWType`, `gRecWElim`)**:
   - For ANY universe level `l` (`1 ≤ l.eval v`, `InBound (l.eval v)`), shape set `S ∈ H.U k`,
     branching family `B : H.Val → H.Val`, and tag `tag ∈ H.U 1`, builds a glued W-type carrier
     hosting canonical constructor trees AND neutral leaves (even for uninhabited inductives!),
     a `gSortCar`-inhabiting glued type `gRecWType`, AND a general dependent eliminator `gRecWElim`
     with exact recursive iota reduction (`gRecWElim_ctor`), exact neutral reflection
     (`gRecWElim_neut`), and glued soundness (`gRecWElim_sound`)!
3. **Compositional Chaining of Recursive `Nat` onto `envBoolId` (`envNatBoolId`)**:
   - Chains `gEnvModelOn_addNat` + `defEqsSynInvB_addNat` directly onto ambient-`env`
     `gEnvModelOn_boolId` (ZERO re-gluing of `Bool` or `myId`!), yielding full `GEnvModel`,
     `DefEqsSynInvB`, `DefEqsLamInvCastB`, `pi_ind_disj`, `sort_ind_disj`, `quot_inj`, `ind_inj`,
     and `WhnfRecSpineMetaCastBWf` for BOTH `envNatOnly` and `envNatBoolId` across BOTH
     `boundedHierarchy8` (`Sort 0..8`) AND Regime B (`SemHierarchy (fun _ => True)`, `VBudget.top`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndGen

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvRecIndGen leaked arch imports: {arch.toList}"

public section

/-! ## 1. General `gIndTag`-Based `pi_ind_disj`, `sort_ind_disj`, & `ind_inj` -/

section GeneralGIndTagCR

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Uniform `pi_ind_disj` for ANY inductive family tagged with `gIndTag`! -/
theorem pi_ind_disj_of_gIndTag {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e A B : VExpr} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hTag : ∀ ρ, GEnvRel H bud env U v M Γ ρ →
      ∃ psP idxsP, gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I ls) args)) =
        gIndTag H I ls psP idxsP)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) : False :=
  pi_ind_disj_of_gTag3 H hcl hvPos hM hSyn hwf
    (fun ρ hρ => let ⟨psP, idxsP, h⟩ := hTag ρ hρ; ⟨gIndTagPayload H I ls psP idxsP, h⟩) hPi hI

/-- Uniform `sort_ind_disj` for ANY inductive family tagged with `gIndTag`! -/
theorem sort_ind_disj_of_gIndTag {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {u' : VLevel} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hTag : ∀ ρ, GEnvRel H bud env U v M Γ ρ →
      ∃ psP idxsP, gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I ls) args)) =
        gIndTag H I ls psP idxsP)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const I ls) args)) : False :=
  sort_ind_disj_of_gTag3 H hcl hvPos hM hSyn hwf
    (fun ρ hρ => let ⟨psP, idxsP, h⟩ := hTag ρ hρ; ⟨gIndTagPayload H I ls psP idxsP, h⟩) hI

/-- **General `ind_inj` for ANY Parameterized, Indexed, Universe-Polymorphic Inductive Family**
tagged with `gIndTag` inside ANY `GEnvModel` + `DefEqsSynInvB`! -/
theorem ind_inj_of_gIndTag {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {x : VExpr} {I : VName}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hP : ps1.length = ps2.length) (hI : idxs1.length = idxs2.length)
    (hTags : ∀ ρ, GEnvRel H bud env U v M Γ ρ →
      ∃ (pP1 pP2 iP1 iP2 : List (List VExpr → VExpr → Prop))
        (_ : pP1.length = ps1.length) (_ : pP2.length = ps2.length)
        (_ : iP1.length = idxs1.length) (_ : iP2.length = idxs2.length),
        gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I us1) (ps1 ++ idxs1))) =
          gIndTag H I us1 pP1 iP1 ∧
        gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I us2) (ps2 ++ idxs2))) =
          gIndTag H I us2 pP2 iP2 ∧
        (∀ (i : Nat) (h1 : i < ps1.length) (h2 : i < ps2.length)
           (hp1 : i < pP1.length) (hp2 : i < pP2.length),
          (∀ Δ e, (pP1[i]'hp1) Δ e ↔ (pP2[i]'hp2) Δ e) →
          ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
            (ps1[i]'h1) (ps2[i]'h2) T) ∧
        (∀ (j : Nat) (h1 : j < idxs1.length) (h2 : j < idxs2.length)
           (hi1 : j < iP1.length) (hi2 : j < iP2.length),
          (∀ Δ e, (iP1[j]'hi1) Δ e ↔ (iP2[j]'hi2) Δ e) →
          ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
            (idxs1[j]'h1) (idxs2[j]'h2) T))
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const I us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const I us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx1).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx2).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
  have hSI := (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
    (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  have hEv := hSI.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
  obtain ⟨pP1, pP2, iP1, iP2, hp1, hp2, hi1, hi2, hT1, hT2, hRecP, hRecI⟩ :=
    hTags ρ0 hS0.to_envRel
  have hTagEq : gIndTag H I us1 pP1 iP1 = gIndTag H I us2 pP2 iP2 := by rw [← hT1, ← hT2, hEv]
  obtain ⟨_, hUsEq, _, hpEq, _, hiEq⟩ := gIndTag_inj H hTagEq
  exact ⟨hUsEq,
    fun i hi => hRecP i hi (by omega) (by omega) (by omega) (hpEq i (by omega) (by omega)),
    fun j hj => hRecI j hj (by omega) (by omega) (by omega) (hiEq j (by omega) (by omega))⟩

/-- Concrete `gEffRel` bridge for `ind_inj_of_gIndTag`: shared `gEffRel` predicates on ANY
`gSortCar`-inhabiting glued type `T` yield `IsDefEqCastB` directly! -/
theorem isDefEqCastB_of_gEffRel_pred_iff {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {T x1 x2 : H.Val} {l : VLevel} {Δ : List VExpr} {e1 e2 A : VExpr}
    (hBl : InBound (l.eval v)) (hT : H.mem T (gSortCar H bud env U v l))
    (hx1 : H.mem x1 (gEffCar H bud env U v T)) (hA : decKSet H (gSyn H T) Δ A)
    (h1 : gEffRel H bud env U v T x1 Δ e1) (h2 : gEffRel H bud env U v T x2 Δ e2)
    (hIff : ∀ Δ' e', gEffRel H bud env U v T x1 Δ' e' ↔ gEffRel H bud env U v T x2 Δ' e') :
    IsDefEqCastB InBound bud env oc U v Δ e1 e2 A :=
  isDefEqB_to_isDefEqCastB (isDefEqB_of_gEffRel_both H hBl hT hx1 hA h1 ((hIff Δ e2).mpr h2))

/-- Uniform `ind_inj` for ANY zero-parameter, zero-index, zero-uvar inductive constant `I : Sort w`
in ANY `GEnvModel` + `DefEqsSynInvB`! -/
theorem ind_inj_zero_ary_sort {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {I : VName} {w : VLevel} (hcI : env.constants I = some ⟨0, .sort w⟩)
    {Γ : List VExpr} {x : VExpr} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hNm : (decl.types[d]'hd).name = I)
    (hc : env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  rw [hNm] at hc hx1 hx2; rw [hcI] at hc; injection hc with hci
  have hTyEq : decl.indTypeExpr (decl.types[d]'hd) = .sort w := congrArg VConstant.type hci.symm
  have hNil : decl.params ++ (decl.types[d]'hd).indices = [] := by
    unfold VInductDecl.indTypeExpr at hTyEq
    cases h : decl.params ++ (decl.types[d]'hd).indices with
    | nil => rfl | cons _ _ => rw [h] at hTyEq; simp [VExpr.foralls] at hTyEq
  have hps1 : ps1 = [] := by
    have := (List.append_eq_nil_iff.mp hNil).1; simp [VInductDecl.numParams, this] at hP1; exact hP1
  have hps2 : ps2 = [] := by
    have := (List.append_eq_nil_iff.mp hNil).1; simp [VInductDecl.numParams, this] at hP2; exact hP2
  have hidx1 : idxs1 = [] := List.eq_nil_of_length_eq_zero (by
    rw [(List.append_eq_nil_iff.mp hNil).2] at hI1; exact hI1)
  have hidx2 : idxs2 = [] := List.eq_nil_of_length_eq_zero (by
    rw [(List.append_eq_nil_iff.mp hNil).2] at hI2; exact hI2)
  subst hps1; subst hps2; subst hidx1; subst hidx2
  simp only [List.append_nil, VExpr.apps, List.foldl_nil] at hx1 hx2
  have hLen0 : ∀ ls, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (.const I ls) → ls = [] := fun ls hx => by
    obtain ⟨_, _, hS⟩ :=
      (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx).hasTypeB_l
    cases hS with
    | ofTy _ ht =>
      obtain ⟨_, _, _, hITy⟩ := ht.symm.hasType_l
      exact List.eq_nil_of_length_eq_zero ((const_ls_length_of_isDefEqB hSyn hcI hITy).1 rfl)
  rw [hLen0 us1 hx1, hLen0 us2 hx2]
  exact ⟨.nil, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

end GeneralGIndTagCR

/-! ## 2. General Glued W-Type Recursive Inductive Engine (`gRecWCar`, `gRecWType`, `gRecWElim`) -/

section GeneralGluedWTypeSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Canonical constructor W-type node `(⟨0, s⟩, λ b ∈ B s, f b)`. -/
@[expose] noncomputable def gRecWCtorNode (s : H.Val) (B f : H.Val → H.Val) : H.Val :=
  H.pair (H.pair (H.natVal 0) s) (H.rawLam (B s) f)

/-- Neutral W-type leaf `(⟨1, φ⟩, ∅)` wrapping syntactic term predicate `φ ∈ P(encBaseW)`. -/
@[expose] def gRecWNeutNode (φ : H.Val) : H.Val :=
  H.pair (H.pair (H.natVal 1) φ) H.empty

theorem gRecWCtorNode_ne_empty (s : H.Val) (B f : H.Val → H.Val) :
    gRecWCtorNode H s B f ≠ H.empty := H.pair_ne_empty _ _

theorem gRecWNeutNode_ne_empty (φ : H.Val) : gRecWNeutNode H φ ≠ H.empty := H.pair_ne_empty _ _

theorem gRecWCtorNode_ne_neutNode (s : H.Val) (B f : H.Val → H.Val) (φ : H.Val) :
    gRecWCtorNode H s B f ≠ gRecWNeutNode H φ := fun h =>
  (by decide : (0 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj (H.pair_inj h).1).1)

theorem gRecWCtorNode_inj {s1 s2 : H.Val} {B f1 f2 : H.Val → H.Val}
    (h : gRecWCtorNode H s1 B f1 = gRecWCtorNode H s2 B f2) :
    s1 = s2 ∧ ∀ b, H.mem b (B s1) → f1 b = f2 b := by
  have h1 := H.pair_inj h; have hs : s1 = s2 := (H.pair_inj h1.1).2
  refine ⟨hs, fun b hb => ?_⟩; subst hs
  have ha := congrArg (fun g => H.rawApp g b) h1.2
  rwa [H.rawApp_rawLam hb, H.rawApp_rawLam hb] at ha

theorem gRecWNeutNode_inj {φ ψ : H.Val} (h : gRecWNeutNode H φ = gRecWNeutNode H ψ) :
    φ = ψ := (H.pair_inj (H.pair_inj h).1).2

/-- Combined shape set `({0} × S) ∪ ({1} × P(encBaseW)) ∈ H.U k` (`k ≥ 1`). -/
@[expose] noncomputable def gRecWShapeSet (S : H.Val) : H.Val :=
  gUnion H (H.image (H.pair (H.natVal 0)) S)
    (H.image (H.pair (H.natVal 1)) (H.powerset (encBaseW H)))

/-- Combined branching family: `B s0` on `⟨0, s0⟩` (`s0 ∈ S`), `∅` on neutral shapes. -/
@[expose] noncomputable def gRecWBranch (S : H.Val) (B : H.Val → H.Val) (sh : H.Val) : H.Val :=
  @dite _ (∃ s0, H.mem s0 S ∧ sh = H.pair (H.natVal 0) s0) (Classical.propDecidable _)
    (fun h => B (Classical.choose h)) (fun _ => H.empty)

theorem gRecWBranch_ctor {S : H.Val} {B : H.Val → H.Val} {s : H.Val} (hs : H.mem s S) :
    gRecWBranch H S B (H.pair (H.natVal 0) s) = B s := by
  unfold gRecWBranch
  have hex : ∃ s0, H.mem s0 S ∧ H.pair (H.natVal 0) s = H.pair (H.natVal 0) s0 := ⟨s, hs, rfl⟩
  rw [dite_eq_left hex]; exact congrArg B (H.pair_inj (Classical.choose_spec hex).2).2.symm

theorem gRecWBranch_neut (S : H.Val) (B : H.Val → H.Val) (φ : H.Val) :
    gRecWBranch H S B (H.pair (H.natVal 1) φ) = H.empty := by
  unfold gRecWBranch
  exact dite_eq_right fun ⟨_, _, h⟩ =>
    (by decide : (1 : Nat) ≠ 0) (H.natVal_inj (H.pair_inj h).1)

theorem gRecWShapeSet_mem_U {k : Nat} (hk : 1 ≤ k) (hb : InBound k) {S : H.Val}
    (hS : H.mem S (H.U k hk hb)) : H.mem (gRecWShapeSet H S) (H.U k hk hb) := by
  have hGk := H.groth_U k hk hb
  have hP1 := (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hPk := H.U_mono (Nat.le_refl 1) hk H.inBound_one hb hP1
  exact gUnion_mem_U H
    (hGk.2.2.2.2.2.2 _ _ hS fun s hs => hGk.pair_mem (hGk.natVal_mem 0) (hGk.1 _ _ hs hS))
    (hGk.2.2.2.2.2.2 _ _ hPk fun φ hφ => hGk.pair_mem (hGk.natVal_mem 1) (hGk.1 _ _ hφ hPk))

theorem gRecWBranch_mem_U {k : Nat} (hk : 1 ≤ k) (hb : InBound k) {S : H.Val} {B : H.Val → H.Val}
    (hB : ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb))
    (sh : H.Val) (_ : H.mem sh (gRecWShapeSet H S)) :
    H.mem (gRecWBranch H S B sh) (H.U k hk hb) := by
  unfold gRecWBranch; split
  · rename_i h; exact hB _ (Classical.choose_spec h).1
  · exact (H.groth_U k hk hb).2.1

/-- Ambient W-type `gRecWAmb ∈ H.U k` hosting ALL canonical + neutral recursive trees! -/
@[expose] noncomputable def gRecWAmb {k : Nat} (hk : 1 ≤ k) (hb : InBound k)
    (S : H.Val) (B : H.Val → H.Val)
    (hS : H.mem S (H.U k hk hb)) (hB : ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb)) : H.Val :=
  gWSet H (H.U k hk hb) (Or.inr ⟨k, hk, hb, rfl⟩)
    (gRecWShapeSet H S) (gRecWBranch H S B)
    (gRecWShapeSet_mem_U H hk hb hS) (gRecWBranch_mem_U H hk hb hB)

/-- Direct child relation on general recursive W-type trees. -/
@[expose] def GRecWChild (S : H.Val) (B : H.Val → H.Val) (y x : H.Val) : Prop :=
  ∃ s f, H.mem s S ∧ x = gRecWCtorNode H s B f ∧ ∃ b, H.mem b (B s) ∧ y = f b

/-- Well-formed glued recursive W-type values: canonical constructor trees + neutral leaves. -/
inductive ValidGRecW (S : H.Val) (B : H.Val → H.Val) (syn : H.Val) : H.Val → Prop where
  | ctor {s : H.Val} {f : H.Val → H.Val} :
      H.mem s S → (∀ b, H.mem b (B s) → ValidGRecW S B syn (f b)) →
      ValidGRecW S B syn (gRecWCtorNode H s B f)
  | neut {φ : H.Val} :
      H.mem φ (H.powerset (encBaseW H)) →
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) →
      ValidGRecW S B syn (gRecWNeutNode H φ)

theorem ValidGRecW.mem_amb {k : Nat} {hk : 1 ≤ k} {hb : InBound k}
    {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    (hS : H.mem S (H.U k hk hb)) (hB : ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb))
    {x : H.Val} (hx : ValidGRecW H bud env U v S B syn x) :
    H.mem x (gRecWAmb H hk hb S B hS hB) := by
  induction hx with
  | @ctor s f hs _ ih =>
    have hsh : H.mem (H.pair (H.natVal 0) s) (gRecWShapeSet H S) :=
      (mem_gUnion_iff H).mpr (Or.inl (H.mem_image.mpr ⟨s, hs, rfl⟩))
    have hEq : H.pair (H.pair (H.natVal 0) s)
        (H.rawLam (gRecWBranch H S B (H.pair (H.natVal 0) s)) f) = gRecWCtorNode H s B f := by
      rw [gRecWBranch_ctor H hs]; rfl
    rw [← hEq]; exact gWSet_intro H _ _ _ hsh fun b hb' => by
      rw [gRecWBranch_ctor H hs] at hb'; exact ih b hb'
  | @neut φ hφ _ =>
    have hsh : H.mem (H.pair (H.natVal 1) φ) (gRecWShapeSet H S) :=
      (mem_gUnion_iff H).mpr (Or.inr (H.mem_image.mpr ⟨φ, hφ, rfl⟩))
    have hRawEmpty : H.rawLam H.empty (fun _ => H.empty) = H.empty := H.ext fun z =>
      ⟨fun h => let ⟨_, hx, _⟩ := H.mem_rawLam.mp h; False.elim (H.not_mem_empty _ hx),
       fun h => False.elim (H.not_mem_empty _ h)⟩
    have hEq : H.pair (H.pair (H.natVal 1) φ)
        (H.rawLam (gRecWBranch H S B (H.pair (H.natVal 1) φ)) fun _ => H.empty) =
        gRecWNeutNode H φ := by rw [gRecWBranch_neut H S B φ, hRawEmpty]; rfl
    rw [← hEq]; exact gWSet_intro H _ _ _ hsh fun b hb' => by
      rw [gRecWBranch_neut H S B φ] at hb'; exact False.elim (H.not_mem_empty _ hb')

theorem ValidGRecW.acc {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    {x : H.Val} (hx : ValidGRecW H bud env U v S B syn x) : Acc (GRecWChild H S B) x := by
  induction hx with
  | @ctor s f _ _ ih =>
    refine Acc.intro _ fun y ⟨s', f', _, hEq, b, hb, hy⟩ => ?_
    obtain ⟨hsEq, hfEq⟩ := gRecWCtorNode_inj H hEq
    subst hsEq; rw [hy, ← hfEq b hb]; exact ih b hb
  | @neut φ _ _ =>
    exact Acc.intro _ fun _ ⟨s', f', _, hEq, _⟩ =>
      False.elim (gRecWCtorNode_ne_neutNode H s' B f' φ hEq.symm)

theorem ValidGRecW.ne_empty {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    {x : H.Val} (hx : ValidGRecW H bud env U v S B syn x) : x ≠ H.empty := by
  cases hx with
  | ctor _ _ => exact gRecWCtorNode_ne_empty H _ _ _
  | neut _ _ => exact gRecWNeutNode_ne_empty H _

/-- Empty neutral leaf (`gRecWNeutNode (encKSet False)`): ALWAYS a valid inhabitant of `gRecWCar`,
even for UNINHABITED inductive types! -/
@[expose] noncomputable def gRecWEmptyNeut : H.Val :=
  gRecWNeutNode H (encKSet H fun _ _ => False)

theorem validGRecW_emptyNeut (S : H.Val) (B : H.Val → H.Val) (syn : H.Val) :
    ValidGRecW H bud env U v S B syn (gRecWEmptyNeut H) :=
  .neut (encKSet_mem_powerset H _)
    ⟨fun _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
     fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
     fun _ _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
     fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
     fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h)⟩

/-- Glued carrier `gRecWCar ∈ H.U k` for ANY recursive W-type `(S, B)`. -/
@[expose] noncomputable def gRecWCar {k : Nat} (hk : 1 ≤ k) (hb : InBound k)
    (S : H.Val) (B : H.Val → H.Val)
    (hS : H.mem S (H.U k hk hb)) (hB : ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb))
    (syn : H.Val) : H.Val :=
  H.sep (ValidGRecW H bud env U v S B syn) (gRecWAmb H hk hb S B hS hB)

theorem mem_gRecWCar_iff {k : Nat} {hk : 1 ≤ k} {hb : InBound k}
    {S : H.Val} {B : H.Val → H.Val}
    {hS : H.mem S (H.U k hk hb)} {hB : ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb)}
    {syn x : H.Val} :
    H.mem x (gRecWCar H bud env U v hk hb S B hS hB syn) ↔
      ValidGRecW H bud env U v S B syn x := by
  unfold gRecWCar; rw [H.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_amb H bud env U v hS hB, h⟩⟩

/-- General `WellFounded.fixF` dependent eliminator on `Acc (GRecWChild H S B)` trees! -/
@[expose] noncomputable def gRecWElimAcc (S : H.Val) (B : H.Val → H.Val)
    (step : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val)
    (neutCase : H.Val → H.Val) (x : H.Val) (hAcc : Acc (GRecWChild H S B) x) : H.Val :=
  WellFounded.fixF (C := fun _ => H.Val)
    (fun y recFn =>
      @dite _ (∃ s f, H.mem s S ∧ y = gRecWCtorNode H s B f) (Classical.propDecidable _)
        (fun h =>
          let s := Classical.choose h; let h1 := Classical.choose_spec h
          let f := Classical.choose h1; let h2 := Classical.choose_spec h1
          step s f fun b =>
            @dite _ (H.mem b (B s)) (Classical.propDecidable _)
              (fun hb => recFn (f b) ⟨s, f, h2.1, h2.2, b, hb, rfl⟩) (fun _ => H.empty))
        (fun _ =>
          @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ y = gRecWNeutNode H φ)
            (Classical.propDecidable _)
            (fun h => neutCase (Classical.choose h)) (fun _ => H.empty)))
    x hAcc

/-- Total general dependent eliminator on ANY recursive W-type carrier! -/
@[expose] noncomputable def gRecWElim (S : H.Val) (B : H.Val → H.Val)
    (step : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val)
    (neutCase : H.Val → H.Val) (x : H.Val) : H.Val :=
  @dite _ (Acc (GRecWChild H S B) x) (Classical.propDecidable _)
    (gRecWElimAcc H S B step neutCase x) (fun _ => H.empty)

/-- **Exact General Recursive Iota Equation**: `gRecWElim` reduces ANY constructor node
`gRecWCtorNode s B f` literally to `step s f (fun b => gRecWElim (f b))`! -/
theorem gRecWElim_ctor {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    {step : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val} {neutCase : H.Val → H.Val}
    (hStepCongr : ∀ s f1 f2 ih1 ih2, H.mem s S →
      (∀ b, H.mem b (B s) → f1 b = f2 b) → (∀ b, H.mem b (B s) → ih1 b = ih2 b) →
      step s f1 ih1 = step s f2 ih2)
    {s : H.Val} {f : H.Val → H.Val} (hs : H.mem s S)
    (hf : ∀ b, H.mem b (B s) → ValidGRecW H bud env U v S B syn (f b)) :
    gRecWElim H S B step neutCase (gRecWCtorNode H s B f) =
      step s f (fun b => gRecWElim H S B step neutCase (f b)) := by
  have hAc : Acc (GRecWChild H S B) (gRecWCtorNode H s B f) :=
    (ValidGRecW.ctor hs hf).acc H bud env U v
  unfold gRecWElim; rw [dite_eq_left hAc]
  unfold gRecWElimAcc; rw [WellFounded.fixF_eq]; dsimp only
  have hex : ∃ s' f', H.mem s' S ∧ gRecWCtorNode H s B f = gRecWCtorNode H s' B f' :=
    ⟨s, f, hs, rfl⟩
  rw [dite_eq_left hex]
  have h1 := Classical.choose_spec hex; have h2 := Classical.choose_spec h1
  obtain ⟨hsEq, hfEq⟩ := gRecWCtorNode_inj H h2.2
  have hC : ∀ (s1 : H.Val) (f1 ih1 : H.Val → H.Val), s = s1 →
      (∀ b, H.mem b (B s) → f1 b = f b) →
      (∀ b, H.mem b (B s) → ih1 b = gRecWElim H S B step neutCase (f b)) →
      step s1 f1 ih1 = step s f (fun b => gRecWElim H S B step neutCase (f b)) :=
    fun s1 f1 ih1 hEq hf1 hih1 => (by subst hEq; exact hStepCongr s f1 f ih1 _ hs hf1 hih1)
  refine hC _ _ _ hsEq (fun b hb => (hfEq b hb).symm) fun b hb => ?_
  have hb' : H.mem b (B (Classical.choose hex)) := hsEq ▸ hb
  rw [dite_eq_left hb']; unfold gRecWElim
  rw [dite_eq_left ((hf b hb).acc H bud env U v)]; unfold gRecWElimAcc
  have hIrr : ∀ (F : ∀ x, (∀ y, GRecWChild H S B y x → H.Val) → H.Val)
      (x y : H.Val) (hx : Acc (GRecWChild H S B) x) (hy : Acc (GRecWChild H S B) y),
      x = y → WellFounded.fixF F x hx = WellFounded.fixF F y hy :=
    fun F x y hx hy hxy => (by subst hxy; rfl)
  exact hIrr _ _ _ _ _ (hfEq b hb).symm

/-- **Exact Neutral Reflection Equation**: `gRecWElim` reduces ANY neutral leaf to `neutCase φ`! -/
theorem gRecWElim_neut {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    {step : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val} {neutCase : H.Val → H.Val}
    {φ : H.Val} (hφ : H.mem φ (H.powerset (encBaseW H)))
    (hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)) :
    gRecWElim H S B step neutCase (gRecWNeutNode H φ) = neutCase φ := by
  have hAn : Acc (GRecWChild H S B) (gRecWNeutNode H φ) :=
    (ValidGRecW.neut hφ hTm).acc H bud env U v
  unfold gRecWElim; rw [dite_eq_left hAn]; unfold gRecWElimAcc; rw [WellFounded.fixF_eq]; dsimp only
  rw [dite_eq_right (fun ⟨s', f', _, hEq⟩ => gRecWCtorNode_ne_neutNode H s' B f' φ hEq.symm)]
  have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gRecWNeutNode H φ = gRecWNeutNode H ψ :=
    ⟨φ, hφ, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg neutCase (gRecWNeutNode_inj H (Classical.choose_spec hex).2).symm

/-- **General Glued W-Type Construction (`gRecWType`)** at ANY positive universe level `l`,
tagged with ANY `tag ∈ H.U 1` (e.g. `gIndTag H I us psPreds idxsPreds`!). -/
@[expose] noncomputable def gRecWType {l : VLevel} (hPos : 1 ≤ l.eval v) (hBl : InBound (l.eval v))
    (tag syn : H.Val) (S : H.Val) (B : H.Val → H.Val)
    (hS : H.mem S (H.U (l.eval v) hPos hBl))
    (hB : ∀ s, H.mem s S → H.mem (B s) (H.U (l.eval v) hPos hBl))
    (ctorSyn : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val) : H.Val :=
  let car := gRecWCar H bud env U v hPos hBl S B hS hB syn
  let rel := H.rawLam car (gRecWElim H S B ctorSyn id)
  let reflFn := H.rawLam (H.powerset (encBaseW H)) fun φ =>
    @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
      (Classical.propDecidable _) (gRecWNeutNode H φ) (gRecWEmptyNeut H)
  gType H false tag (encLvlSet H fun l' => l.Equiv l') syn car rel reflFn (gRecWEmptyNeut H)

/-- General `gRecWType` inhabits `gSortCar H bud env U v l`, with exact `gTag`, `gEffCar`, and
`gEffRel` equations! -/
theorem gRecWType_spec {l : VLevel} (hwl : l.WF U) (hPos : 1 ≤ l.eval v) (hBl : InBound (l.eval v))
    {tag syn S : H.Val} {B : H.Val → H.Val}
    (hS : H.mem S (H.U (l.eval v) hPos hBl))
    (hB : ∀ s, H.mem s S → H.mem (B s) (H.U (l.eval v) hPos hBl))
    {ctorSyn : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val}
    (htag : H.mem tag (H.U 1 (Nat.le_refl 1) H.inBound_one))
    (hsynP : H.mem syn (H.powerset (encBaseW H)))
    (hsynTy : IsTySyn InBound bud env U v l (decKSet H syn))
    (hCtorCongr : ∀ s f1 f2 ih1 ih2, H.mem s S →
      (∀ b, H.mem b (B s) → f1 b = f2 b) → (∀ b, H.mem b (B s) → ih1 b = ih2 b) →
      ctorSyn s f1 ih1 = ctorSyn s f2 ih2)
    (hCtorTm : ∀ s f ih, H.mem s S →
      (∀ b, H.mem b (B s) → ValidGRecW H bud env U v S B syn (f b)) →
      (∀ b, H.mem b (B s) → H.mem (ih b) (H.powerset (encBaseW H)) ∧
        IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H (ih b))) →
      H.mem (ctorSyn s f ih) (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H (ctorSyn s f ih))) :
    let T := gRecWType H bud env U v hPos hBl tag syn S B hS hB ctorSyn
    IsGTypeAt H bud env U v l T ∧ H.mem T (gSortCar H bud env U v l) ∧
    gTag H T = tag ∧ gEffCar H bud env U v T = gRecWCar H bud env U v hPos hBl S B hS hB syn ∧
    (∀ x Δ e, ValidGRecW H bud env U v S B syn x →
      (gEffRel H bud env U v T x Δ e ↔ decKSet H (gRecWElim H S B ctorSyn id x) Δ e)) := by
  intro T
  have hRelSpec : ∀ x, ValidGRecW H bud env U v S B syn x →
      H.mem (gRecWElim H S B ctorSyn id x) (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H (gRecWElim H S B ctorSyn id x)) := by
    intro x hx; induction hx with
    | @ctor s f hs hf ih =>
      rw [gRecWElim_ctor H bud env U v hCtorCongr hs hf]; exact hCtorTm s f _ hs hf ih
    | @neut φ hφ hTm => rw [gRecWElim_neut H bud env U v hφ hTm]; exact ⟨hφ, hTm⟩
  have hGk := H.groth_U (l.eval v) hPos hBl
  have hP1 := (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hPk := H.U_mono (Nat.le_refl 1) hPos H.inBound_one hBl hP1
  have hcarK : H.mem (gRecWCar H bud env U v hPos hBl S B hS hB syn)
      (H.U (l.eval v) hPos hBl) := hGk.2.2.2.2.2.1 _ _ (gWSet_mem H _ _ _)
  have hPtMem : H.mem (gRecWEmptyNeut H) (gRecWCar H bud env U v hPos hBl S B hS hB syn) :=
    (mem_gRecWCar_iff H bud env U v).mpr (validGRecW_emptyNeut H bud env U v S B syn)
  have hPtK := hGk.1 _ _ hPtMem hcarK
  have hrelK : H.mem (H.rawLam (gRecWCar H bud env U v hPos hBl S B hS hB syn)
      (gRecWElim H S B ctorSyn id)) (H.U (l.eval v) hPos hBl) :=
    hGk.rawLam_mem hcarK fun x hx =>
      hGk.1 _ _ (hRelSpec x ((mem_gRecWCar_iff H bud env U v).mp hx)).1 hPk
  have hreflK : H.mem (H.rawLam (H.powerset (encBaseW H)) fun φ =>
      @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
        (Classical.propDecidable _) (gRecWNeutNode H φ) (gRecWEmptyNeut H))
      (H.U (l.eval v) hPos hBl) := by
    refine hGk.rawLam_mem hPk fun φ hφ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
    · rw [ite_eq_left hTm]
      exact hGk.1 _ _ ((mem_gRecWCar_iff H bud env U v).mpr (.neut hφ hTm)) hcarK
    · rw [ite_eq_right hTm]; exact hPtK
  have hGT : IsGTypeAt H bud env U v l T := by
    refine ⟨hwl, false, tag, syn, gRecWCar H bud env U v hPos hBl S B hS hB syn,
      H.rawLam (gRecWCar H bud env U v hPos hBl S B hS hB syn) (gRecWElim H S B ctorSyn id),
      H.rawLam (H.powerset (encBaseW H)) fun φ =>
        @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
          (Classical.propDecidable _) (gRecWNeutNode H φ) (gRecWEmptyNeut H),
      gRecWEmptyNeut H, rfl, htag, hsynP, hsynTy, hPtMem, (fun h => by cases h),
      fun _ => ⟨by omega, fun hem =>
        ((mem_gRecWCar_iff H bud env U v).mp hem).ne_empty H bud env U v rfl⟩,
      fun x hx => by
        rw [H.rawApp_rawLam hx]; exact hRelSpec x ((mem_gRecWCar_iff H bud env U v).mp hx),
      fun φ hφ => by
        rw [H.rawApp_rawLam hφ]
        by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
        · rw [ite_eq_left hTm]
          have hmem : H.mem (gRecWNeutNode H φ)
              (gRecWCar H bud env U v hPos hBl S B hS hB syn) :=
            (mem_gRecWCar_iff H bud env U v).mpr (.neut hφ hTm)
          refine ⟨hmem, fun _ Δ e he => ?_⟩
          rw [H.rawApp_rawLam hmem, gRecWElim_neut H bud env U v hφ hTm]; exact he
        · rw [ite_eq_right hTm]; exact ⟨hPtMem, fun h => False.elim (hTm h)⟩⟩
  have hMemSort : H.mem T (gSortCar H bud env U v l) :=
    (mem_gSortCar_pos_iff H bud env U v (by omega) hBl).mpr
      ⟨hGT, gType_mem_U H (H.U_mono (Nat.le_refl 1) hPos H.inBound_one hBl htag)
        (H.U_mono (Nat.le_refl 1) hPos H.inBound_one hBl (encLvlSet_mem_U1 H _))
        (hGk.1 _ _ hsynP hPk) hcarK hrelK hreflK hPtK, by
        show H.mem (gCar H T) _; unfold T gRecWType; rw [gCar_gType]; exact hcarK⟩
  have hIsT := isGType_of_mem_gSortCar H bud env U v hBl hMemSort
  refine ⟨hGT, hMemSort, by unfold T gRecWType; rw [gTag_gType],
    by rw [gEffCar_of_isGType H bud env U v hIsT]; unfold T gRecWType; rw [gCar_gType],
    fun x Δ e hx => ?_⟩
  rw [gEffRel_of_isGType H bud env U v hIsT]; unfold T gRecWType; rw [gRelMap_gType]
  rw [H.rawApp_rawLam ((mem_gRecWCar_iff H bud env U v).mpr hx)]

/-- **General Glued Dependent Eliminator Soundness (`gRecWElim_sound`)**: preserves `gEffCar` AND
`gEffRel` across ALL recursive canonical + neutral W-type trees! -/
theorem gRecWElim_sound {S : H.Val} {B : H.Val → H.Val} {syn : H.Val}
    {P : H.Val → H.Val} {step : H.Val → (H.Val → H.Val) → (H.Val → H.Val) → H.Val}
    {neutCase : H.Val → H.Val} {elimSyn : VExpr → VExpr}
    (hStepCongr : ∀ s f1 f2 ih1 ih2, H.mem s S →
      (∀ b, H.mem b (B s) → f1 b = f2 b) → (∀ b, H.mem b (B s) → ih1 b = ih2 b) →
      step s f1 ih1 = step s f2 ih2)
    (hCtor : ∀ s f ih, H.mem s S →
      (∀ b, H.mem b (B s) → ValidGRecW H bud env U v S B syn (f b)) →
      (∀ b, H.mem b (B s) → H.mem (ih b) (gEffCar H bud env U v (P (f b)))) →
      H.mem (step s f ih) (gEffCar H bud env U v (P (gRecWCtorNode H s B f))))
    (hNeut : ∀ φ, H.mem φ (H.powerset (encBaseW H)) →
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) →
      H.mem (neutCase φ) (gEffCar H bud env U v (P (gRecWNeutNode H φ))))
    (hCtorRel : ∀ s f ih, H.mem s S →
      (∀ b, H.mem b (B s) → ValidGRecW H bud env U v S B syn (f b)) →
      (∀ b Δ e, H.mem b (B s) → gEffRel H bud env U v (P (f b)) (ih b) Δ (elimSyn e)) →
      ∀ Δ e, gEffRel H bud env U v (P (gRecWCtorNode H s B f)) (step s f ih) Δ (elimSyn e))
    (hNeutRel : ∀ φ, H.mem φ (H.powerset (encBaseW H)) →
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) →
      ∀ Δ e, gEffRel H bud env U v (P (gRecWNeutNode H φ)) (neutCase φ) Δ (elimSyn e))
    {x : H.Val} (hx : ValidGRecW H bud env U v S B syn x) :
    H.mem (gRecWElim H S B step neutCase x) (gEffCar H bud env U v (P x)) ∧
    ∀ Δ e, gEffRel H bud env U v (P x) (gRecWElim H S B step neutCase x) Δ (elimSyn e) := by
  induction hx with
  | @ctor s f hs hf ih =>
    rw [gRecWElim_ctor H bud env U v hStepCongr hs hf]
    exact ⟨hCtor s f _ hs hf (fun b hb => (ih b hb).1),
      hCtorRel s f _ hs hf (fun b Δ e hb => (ih b hb).2 Δ e)⟩
  | @neut φ hφ hTm =>
    rw [gRecWElim_neut H bud env U v hφ hTm]
    exact ⟨hNeut φ hφ hTm, hNeutRel φ hφ hTm⟩

end GeneralGluedWTypeSec

/-! ## 3. Compositional Chaining: Recursive `Nat` + `Bool` + `myId.{u}` (`envNatBoolId`) -/

section CompositionalNatBoolIdSec

/-- Compositional environment combining `myId.{u}` + `Bool` + `Bool.rec.{u}` + recursive `Nat` +
`Nat.rec.{u}` (`vNatDecl.addInduct envBoolId`)! -/
@[expose] def envNatBoolId : Spec.VEnv := vNatDecl.addInduct envBoolId

/-- Headroom-7 budget for `envNatBoolId` (`Sort 0..8` via `budBoolId` + `addInductBudget`). -/
@[expose] def budNatBoolId7 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 7) budBoolId vNatDecl (fun _ => True)

/-- `LkEnv` entries for recursive `Nat` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`). -/
@[expose] def lkNatEntries : List (LkName × LkConstInfo) :=
  let natNm := LkName.str .anonymous "Nat".toUTF8.toList
  let zNm := LkName.str natNm "zero".toUTF8.toList
  let sNm := LkName.str natNm "succ".toUTF8.toList
  let rNm := LkName.str natNm "rec".toUTF8.toList
  let mT : LkExpr := .forallE .anonymous (.const natNm []) (.sort (.param lkNmU)) .default
  let zT : LkExpr := .app (.bvar 0) (.const zNm [])
  let sT : LkExpr := .forallE .anonymous (.const natNm [])
    (.forallE .anonymous (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const sNm []) (.bvar 1))) .default) .default
  [ (natNm, .inductInfo
      { toConstantVal := ⟨natNm, [], .sort (.succ .zero)⟩
        numParams := 0, numIndices := 0, all := [natNm], ctors := [zNm, sNm]
        numNested := 0, isRec := true, isUnsafe := false, isReflexive := false
        hasProjections := false, hasEta := false })
  , (zNm, .ctorInfo
      { toConstantVal := ⟨zNm, [], .const natNm []⟩
        induct := natNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false })
  , (sNm, .ctorInfo
      { toConstantVal := ⟨sNm, [], .forallE .anonymous (.const natNm []) (.const natNm []) .default⟩
        induct := natNm, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false })
  , (rNm, .recInfo
      { toConstantVal := ⟨rNm, [lkNmU], .forallE .anonymous mT (.forallE .anonymous zT
          (.forallE .anonymous sT (.forallE .anonymous (.const natNm [])
            (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .default⟩
        all := [natNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
        rules := [], k := false, isUnsafe := false }) ]

/-- Concrete `LkEnv` for `UnivGEnvRecIndNat.envNatOnly`. -/
@[expose] def lkenvNatOnly : LkEnv := { constants := lkNatEntries }

/-- Concrete `LkEnv` for `envNatBoolId` (`Nat` + `myId` + `Bool`). -/
@[expose] def lkenvNatBoolId : LkEnv := { constants := lkNatEntries ++ lkenvBoolId.constants }

theorem lkenvNatOnly_no_oneCtor (ivVal : LkInductiveVal) (ctorNm : LkName)
    (hFind : lkenvNatOnly.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hCtors : ivVal.ctors = [ctorNm]) : False := by
  simp only [lkenvNatOnly, LkEnv.find?, List.find?, lkNatEntries] at hFind
  split at hFind
  · injection hFind with h1; injection h1 with h2; subst h2; cases hCtors
  · split at hFind
    · cases hFind
    · split at hFind
      · cases hFind
      · split at hFind <;> cases hFind

theorem lkenvNatBoolId_no_oneCtor (ivVal : LkInductiveVal) (ctorNm : LkName)
    (hFind : lkenvNatBoolId.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hCtors : ivVal.ctors = [ctorNm]) : False := by
  simp only [lkenvNatBoolId, LkEnv.find?, List.find?, lkNatEntries, lkenvBoolId, lkMyIdEntry,
    lkBoolEntries, List.cons_append, List.nil_append] at hFind
  repeat
    split at hFind
    · first | (injection hFind with h1; injection h1 with h2; subst h2; cases hCtors) | cases hFind
  cases hFind

private theorem envBoolId_const_eq_gen (c : VName) :
    envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := rfl

private theorem envBoolId_defeqs_iff_gen (df : VDefEq) :
    envBoolId.defeqs df ↔ df = boolIotaFalseDfB ∨ df = boolIotaTrueDfB ∨ df = vMyIdDf := by
  have hAllEq : vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  change ((False ∨ df ∈ vBoolDecl.allDefEqs) ∨ df = vMyIdDf) ↔ _
  rw [hAllEq]; simp [or_assoc]

private theorem vName_str1_ne {s1 s2 : String} (h : s1 ≠ s2) :
    VName.mkStr1 s1 ≠ VName.mkStr1 s2 := fun heq => by
  injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

private theorem vName_str2_ne_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := fun heq => by
  injection heq with h1 _; exact vName_str1_ne h h1

private theorem envBoolId_fresh_nat :
    envBoolId.constants vNameNat = none ∧ envBoolId.constants vNameNatZero = none ∧
    envBoolId.constants vNameNatSucc = none ∧ envBoolId.constants vNameNat.mkRec = none := by
  have hS1 : ∀ s, VName.mkStr2 "Nat" s ≠ vNameMyId ∧ VName.mkStr2 "Nat" s ≠ vNameBool ∧
      VName.mkStr2 "Nat" s ≠ vNameBool.mkRec ∧ VName.mkStr2 "Nat" s ≠ vNameBoolTrue ∧
      VName.mkStr2 "Nat" s ≠ vNameBoolFalse := fun s =>
    ⟨(VName.mkStr1_ne_mkStr2 "myId" "Nat" s).symm, (VName.mkStr1_ne_mkStr2 "Bool" "Nat" s).symm,
     vName_str2_ne_fst (by decide), vName_str2_ne_fst (by decide), vName_str2_ne_fst (by decide)⟩
  have hN1 : vNameNat ≠ vNameMyId := vName_str1_ne (by decide)
  have hN2 : vNameNat ≠ vNameBool := vName_str1_ne (by decide)
  have hN3 : vNameNat ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "rec"
  have hN4 : vNameNat ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true"
  have hN5 : vNameNat ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "false"
  have hRec : vNameNat.mkRec = VName.mkStr2 "Nat" "rec" := rfl
  refine ⟨by rw [envBoolId_const_eq_gen]; simp [hN1, hN2, hN3, hN4, hN5],
    by rw [envBoolId_const_eq_gen]; have := hS1 "zero"; simp [vNameNatZero, this],
    by rw [envBoolId_const_eq_gen]; have := hS1 "succ"; simp [vNameNatSucc, this],
    by rw [envBoolId_const_eq_gen, hRec]; have := hS1 "rec"; simp [this]⟩

private theorem envBoolId_usesOnlyDeclared : EnvUsesOnlyDeclared envBoolId := by
  have hR1 : vNameBool.mkRec ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec").symm
  have hT1 : vNameBoolTrue ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Bool" "true").symm
  have hT2 : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hF1 : vNameBoolFalse ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Bool" "false").symm
  have hF2 : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hF3 : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hB1 : vNameBool ≠ vNameMyId := vName_str1_ne (by decide)
  have hB2 : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hB3 : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hB4 : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hI : (envBoolId.constants vNameMyId).isNone = false := by simp [envBoolId_const_eq_gen]
  have hR : (envBoolId.constants vNameBool.mkRec).isNone = false := by
    rw [envBoolId_const_eq_gen]; simp [hR1]
  have hT : (envBoolId.constants vNameBoolTrue).isNone = false := by
    rw [envBoolId_const_eq_gen]; simp [hT1, hT2]
  have hF : (envBoolId.constants vNameBoolFalse).isNone = false := by
    rw [envBoolId_const_eq_gen]; simp [hF1, hF2, hF3]
  have hB : (envBoolId.constants vNameBool).isNone = false := by
    rw [envBoolId_const_eq_gen]; simp [hB1, hB2, hB3, hB4]
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [envBoolId_const_eq_gen] at hc
    split at hc
    · injection hc with hci; subst hci; simp [vMyIdTy, VExpr.hasConst]
    split at hc
    · injection hc with hci; subst hci; simp [boolRecTyB, VExpr.hasConst, hB, hF, hT]
    split at hc
    · injection hc with hci; subst hci; simp [VExpr.hasConst, hB]
    split at hc
    · injection hc with hci; subst hci; simp [VExpr.hasConst, hB]
    split at hc
    · injection hc with hci; subst hci; simp [VExpr.hasConst]
    cases hc
  · rcases (envBoolId_defeqs_iff_gen df).mp hd with rfl | rfl | rfl
    · exact ⟨by simp [boolIotaFalseDfB, VExpr.hasConst, hB, hF, hT, hR],
        by simp [boolIotaFalseDfB, VExpr.hasConst, hB, hF, hT],
        by simp [boolIotaFalseDfB, VExpr.hasConst, hB, hF, hT]⟩
    · exact ⟨by simp [boolIotaTrueDfB, VExpr.hasConst, hB, hF, hT, hR],
        by simp [boolIotaTrueDfB, VExpr.hasConst, hB, hF, hT],
        by simp [boolIotaTrueDfB, VExpr.hasConst, hB, hF, hT]⟩
    · exact ⟨by simp [vMyIdDf, VExpr.hasConst, hI],
        by simp [vMyIdDf, vMyIdVal, VExpr.hasConst],
        by simp [vMyIdDf, vMyIdTy, VExpr.hasConst]⟩

theorem envNatBoolId_closed : envNatBoolId.Closed := by
  have hN := envNatOnly_closed; have hB := envBoolId_closed
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [envNatBoolId, vNatDecl_addInduct_const_eq] at hc
    by_cases h1 : c = vNameNat.mkRec
    · exact hN.1 c ci (by
        rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]; simpa [h1] using hc)
    · by_cases h2 : c = vNameNatSucc
      · exact hN.1 c ci (by
          rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]; simpa [h1, h2] using hc)
      · by_cases h3 : c = vNameNatZero
        · exact hN.1 c ci (by
            rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]
            simpa [h1, h2, h3] using hc)
        · by_cases h4 : c = vNameNat
          · exact hN.1 c ci (by
              rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]
              simpa [h1, h2, h3, h4] using hc)
          · simp only [h1, h2, h3, h4, ↓reduceIte] at hc; exact hB.1 c ci hc
  · rcases (vNatDecl_addInduct_defeqs_iff envBoolId df).mp hd with h0 | rfl | rfl
    · exact hB.2 df h0
    · exact hN.2 _ ((vNatDecl_addInduct_defeqs_iff Spec.VEnv.empty _).mpr (Or.inr (Or.inl rfl)))
    · exact hN.2 _ ((vNatDecl_addInduct_defeqs_iff Spec.VEnv.empty _).mpr (Or.inr (Or.inr rfl)))

/-- Ambient-`env` glued valuation for `envBoolId`, composable with ANY `GEnvModelOn` extension! -/
@[expose] noncomputable def gBoolIdOnM {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) : VName → List VLevel → H.Val :=
  fun c ls =>
    if c = vNameMyId then gMyIdVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameBool.mkRec then gBoolRecVal H bud env U v (ls.getD 0 .zero)
    else if c = vNameBoolTrue then gBoolTrue H
    else if c = vNameBoolFalse then gBoolFalse H
    else if c = vNameBool then gBoolType H bud env U v
    else H.empty

/-- Compositional `GEnvModelOn` for `envBoolId` inside ANY ambient `(bud, env)` extending it! -/
theorem gEnvModelOn_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud0 : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hB2 : InBound 2) (hle : envBoolId.LE env)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRec : ∀ k, bud0.okConst vNameBool.mkRec [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k] ∧
      bud.okDefEq boolIotaFalseDfB [k] ∧ bud.okDefEq boolIotaTrueDfB [k])
    (hBIdC : ∀ k, bud0.okConst vNameMyId [k] →
      InBound (k + 1) ∧ bud.okConst vNameMyId [k] ∧ bud.okDefEq vMyIdDf [k])
    (hBIdD : ∀ k, bud0.okDefEq vMyIdDf [k] →
      InBound (k + 1) ∧ bud.okConst vNameMyId [k] ∧ bud.okDefEq vMyIdDf [k])
    (hBIotaF : ∀ k, bud0.okDefEq boolIotaFalseDfB [k] →
      InBound (k + 1) ∧ bud.okDefEq boolIotaFalseDfB [k])
    (hBIotaT : ∀ k, bud0.okDefEq boolIotaTrueDfB [k] →
      InBound (k + 1) ∧ bud.okDefEq boolIotaTrueDfB [k]) :
    GEnvModelOn H bud env envBoolId bud0 U v (gBoolIdOnM H bud env U v) := by
  let M := gBoolIdOnM H bud env U v
  change GEnvModelOn H bud env envBoolId bud0 U v M
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneIdT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIdF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIdB : vNameMyId ≠ vNameBool := vName_str1_ne (by decide)
  have hneRT : vNameBool.mkRec ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneRF : vNameBool.mkRec ≠ vNameBoolFalse := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneRB : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneTF : vNameBoolTrue ≠ vNameBoolFalse := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTB : vNameBoolTrue ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true").symm
  have hneFB : vNameBoolFalse ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false").symm
  have hMId : ∀ l, M vNameMyId [l] = gMyIdVal H bud env U v l := fun _ => by simp [M, gBoolIdOnM]
  have hMR : ∀ l, M vNameBool.mkRec [l] = gBoolRecVal H bud env U v l := fun _ => by
    simp [M, gBoolIdOnM, hneIdR.symm]
  have hMT : M vNameBoolTrue [] = gBoolTrue H := by simp [M, gBoolIdOnM, hneIdT.symm, hneRT.symm]
  have hMF : M vNameBoolFalse [] = gBoolFalse H := by
    simp [M, gBoolIdOnM, hneIdF.symm, hneRF.symm, hneTF.symm]
  have hMB : M vNameBool [] = gBoolType H bud env U v := by
    simp [M, gBoolIdOnM, hneIdB.symm, hneRB.symm, hneTB.symm, hneFB.symm]
  have hcId : env.constants vNameMyId = some ⟨1, vMyIdTy⟩ :=
    hle.1 _ _ (by rw [envBoolId_const_eq_gen]; simp)
  have hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩ :=
    hle.1 _ _ (by rw [envBoolId_const_eq_gen]; simp [hneIdR.symm])
  have hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ :=
    hle.1 _ _ (by rw [envBoolId_const_eq_gen]; simp [hneIdT.symm, hneRT.symm])
  have hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ :=
    hle.1 _ _ (by rw [envBoolId_const_eq_gen]; simp [hneIdF.symm, hneRF.symm, hneTF.symm])
  have hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := hle.1 _ _ (by
    rw [envBoolId_const_eq_gen]; simp [hneIdB.symm, hneRB.symm, hneTB.symm, hneFB.symm])
  have hdF : env.defeqs boolIotaFalseDfB := hle.2 _ ((envBoolId_defeqs_iff_gen _).mpr (Or.inl rfl))
  have hdT : env.defeqs boolIotaTrueDfB :=
    hle.2 _ ((envBoolId_defeqs_iff_gen _).mpr (Or.inr (Or.inl rfl)))
  have hdId : env.defeqs vMyIdDf :=
    hle.2 _ ((envBoolId_defeqs_iff_gen _).mpr (Or.inr (Or.inr rfl)))
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hCarB := gEffCar_gBoolType H bud env U v hcl hcB hokB
  refine ⟨fun {c ci ls1 ls2} hc hl1 hl2 hw1 hw2 hleq hok => ?_,
    fun {c ci ls} hc hl hw hok => ?_, fun {df ls} hd hl hw hok => ?_⟩
  · rw [envBoolId_const_eq_gen] at hc
    by_cases h1 : c = vNameMyId
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      match ls1, hl1, ls2, hl2, hleq with
      | [l1], _, [l2], _, .cons heq _ =>
      obtain ⟨hBs, _, _⟩ := hBIdC (l1.eval v) (by simpa using hok)
      rw [hMId, hMId]
      exact gMyIdVal_congr H bud env U v (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq
        (H.inBound_down (Nat.le_succ _) hBs)
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameBool.mkRec
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        match ls1, hl1, ls2, hl2, hleq with
        | [l1], _, [l2], _, .cons heq _ =>
        obtain ⟨hBs, hokR, _, _⟩ := hBRec (l1.eval v) (by simpa using hok)
        rw [hMR, hMR]
        exact gBoolRecVal_congr H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
          (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs hokR
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameBoolTrue
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          match ls1, hl1, ls2, hl2 with | [], _, [], _ => rfl
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameBoolFalse
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            match ls1, hl1, ls2, hl2 with | [], _, [], _ => rfl
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : c = vNameBool
            · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
              match ls1, hl1, ls2, hl2 with | [], _, [], _ => rfl
            · simp only [h5, ↓reduceIte] at hc; cases hc
  · rw [envBoolId_const_eq_gen] at hc
    by_cases h1 : c = vNameMyId
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      match ls, hl with
      | [l], _ =>
      obtain ⟨hBs, hokC, hokD⟩ := hBIdC (l.eval v) (by simpa using hok)
      have hSp := gMyId_spec H bud env U v (M := M) hcl hvPos hcId hdId (hw l (by simp)) hBs
        hokC hokD
      rw [hMId]; exact ⟨hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1, hSp.2.2.2.2.2.1⟩
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameBool.mkRec
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        match ls, hl with
        | [l], _ =>
        obtain ⟨hBs, hokR, hokDF, hokDT⟩ := hBRec (l.eval v) (by simpa using hok)
        rw [hMR]; exact gBoolRec_const_spec H bud env U v hcl hvPos hcB hcF hcT hcR hdF hdT
          hokB hokF hokT hMB hMF hMT (hw l (by simp)) hBs hokR hokDF hokDT
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameBoolTrue
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          match ls, hl with
          | [], _ =>
          simp only [VExpr.instL, List.map_nil, gEval, hMB, hMT, hCarB]
          refine ⟨⟨.succ .zero, trivial, H.inBound_one, hBT⟩,
            ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMB] using hBT⟩,
            (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl)),
            fun Δ => by
              simp only [gSpineSyn, gEval, hMB, vExprInstSub]
              unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ,
            fun Δ => (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr
              (.constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT)⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameBoolFalse
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            match ls, hl with
            | [], _ =>
            simp only [VExpr.instL, List.map_nil, gEval, hMB, hMF, hCarB]
            refine ⟨⟨.succ .zero, trivial, H.inBound_one, hBT⟩,
              ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMB] using hBT⟩,
              (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl),
              fun Δ => by
                simp only [gSpineSyn, gEval, hMB, vExprInstSub]
                unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ,
              fun Δ => (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr
                (.constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)⟩
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : c = vNameBool
            · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
              match ls, hl with
              | [], _ =>
              have hSM := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .succ .zero) trivial hB2).2
              simp only [VExpr.instL, VLevel.inst, gEval, hMB,
                gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]
              refine ⟨⟨.succ (.succ .zero), trivial, hB2, hSM⟩, ⟨trivial, H.inBound_one⟩, hBT,
                fun Δ => by
                  simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
                  rw [gSyn_gType, decKSet_encKSet]
                  exact gSortSyn_self InBound bud env U v (l := .succ .zero) trivial Δ,
                fun Δ => by
                  rw [gEffRel_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one hBT]
                  unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ⟩
            · simp only [h5, ↓reduceIte] at hc; cases hc
  · rcases (envBoolId_defeqs_iff_gen df).mp hd with rfl | rfl | rfl
    · match ls, hl with
      | [l], _ =>
      obtain ⟨hBs, hokDF⟩ := hBIotaF (l.eval v) (by simpa using hok)
      exact gBool_iota_defeq_spec H bud env U v hcl hvPos hcB hcF hcT hokB hokF hokT
        hMB hMF hMT hMR false rfl hdF (hw l (by simp)) hBs hokDF
    · match ls, hl with
      | [l], _ =>
      obtain ⟨hBs, hokDT⟩ := hBIotaT (l.eval v) (by simpa using hok)
      exact gBool_iota_defeq_spec H bud env U v hcl hvPos hcB hcF hcT hokB hokF hokT
        hMB hMF hMT hMR true rfl hdT (hw l (by simp)) hBs hokDT
    · match ls, hl with
      | [l], _ =>
      obtain ⟨hBs, hokC, hokD⟩ := hBIdD (l.eval v) (by simpa using hok)
      have hSp := gMyId_spec H bud env U v (M := M) hcl hvPos hcId hdId (hw l (by simp)) hBs
        hokC hokD
      have hLhsEq : vMyIdDf.lhs.instL [l] = .const vNameMyId [l] := by
        simp [vMyIdDf, VExpr.instL, VLevel.inst]
      have hEvLhs : gEval H bud env U v M [] (vMyIdDf.lhs.instL [l]) = gMyIdVal H bud env U v l :=
        by rw [hLhsEq]; simp [gEval, hMId]
      have hNotSort : ∀ l', l'.WF U → InBound (l'.eval v) →
          H.mem (gMyIdVal H bud env U v l) (gSortCar H bud env U v l') → False := by
        intro l' _ _ hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
        have hmp := hSp.2.2.2.1
        have htyEq : vMyIdTy.instL [l] = .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1)) := by
          simp [vMyIdTy, VExpr.instL, VLevel.inst]
        rw [htyEq] at hmp; simp only [gEval, List.getD_cons_zero, List.getD_cons_succ] at hmp
        have hIsTy := isGType_of_mem_gSortCar H bud env U v hSp.2.1.choose_spec.2.1
          (by simpa only [htyEq, gEval, List.getD_cons_zero, List.getD_cons_succ] using
            hSp.2.1.choose_spec.2.2)
        rw [gEffCar_of_isGType H bud env U v hIsTy] at hmp
        unfold gPi at hmp; dsimp only at hmp
        split at hmp
        · rw [gCar_gType, H.mem_singleton, hEqG] at hmp; exact gType_ne_empty H _ _ _ _ _ _ _ _ hmp
        · rw [gCar_gType, hEqG] at hmp; exact pair_empty_not_mem_rawPi H _ _ _ hmp
      exact ⟨hEvLhs.trans hSp.1.symm, hSp.2.1, hSp.2.2.1, hEvLhs.symm ▸ hSp.2.2.2.1,
        (fun l' hwl' hBl' hm => False.elim (hNotSort l' hwl' hBl' (hEvLhs ▸ hm))),
        (fun _ _ hc => by rw [hLhsEq] at hc; cases hc),
        (fun _ _ hc => by simp [vMyIdDf, vMyIdVal, VExpr.instL] at hc), hSp.2.2.2.2.1,
        (fun Δ => by rw [hEvLhs, hLhsEq]; exact hSp.2.2.2.2.2.1 Δ),
        (fun Δ => by
          change gEffRel H bud env U v (gEval H bud env U v M [] (vMyIdDf.type.instL [l]))
            (gEval H bud env U v M [] (vMyIdDf.rhs.instL [l])) Δ (vMyIdDf.rhs.instL [l])
          rw [show vMyIdDf.rhs = vMyIdVal from rfl, hSp.1]; exact hSp.2.2.2.2.2.2 Δ)⟩

/-- **Compositional `GEnvModel` for `envNatBoolId` (`Nat` + `Bool` + `myId.{u}`):** chains
`gEnvModelOn_addNat` directly onto `gEnvModelOn_boolId`! Works uniformly for BOTH
`(budNatBoolId7, boundedHierarchy8)` AND `(VBudget.top, SemHierarchy (fun _ => True))`! -/
theorem gEnvModel_natBoolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) (hB2 : InBound 2)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRecB : ∀ k, bud.okConst vNameBool.mkRec [k] →
      InBound (k + 1) ∧ bud.okDefEq boolIotaFalseDfB [k] ∧ bud.okDefEq boolIotaTrueDfB [k])
    (hBIdC : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1) ∧ bud.okDefEq vMyIdDf [k])
    (hBIdD : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1) ∧ bud.okConst vNameMyId [k])
    (hBIotaF : ∀ k, bud.okDefEq boolIotaFalseDfB [k] → InBound (k + 1))
    (hBIotaT : ∀ k, bud.okDefEq boolIotaTrueDfB [k] → InBound (k + 1))
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hBRecN : ∀ k, bud.okConst vNameNat.mkRec [k] →
      InBound (k + 1) ∧ bud.okDefEq natIotaZeroDfB [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaZ : ∀ k, bud.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaS : ∀ k, bud.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧ bud.okDefEq natIotaZeroDfB [k]) :
    GEnvModel H bud envNatBoolId U v
      (gNatExtendM H bud envNatBoolId U v (gBoolIdOnM H bud envNatBoolId U v)) := by
  have hFr := envBoolId_fresh_nat
  have hLeB : envBoolId.LE envNatBoolId :=
    ⟨fun c ci hc => by
        rw [envNatBoolId, vNatDecl_addInduct_const_eq]
        have h1 : c ≠ vNameNat.mkRec := fun h => by subst h; simp [hFr.2.2.2] at hc
        have h2 : c ≠ vNameNatSucc := fun h => by subst h; simp [hFr.2.2.1] at hc
        have h3 : c ≠ vNameNatZero := fun h => by subst h; simp [hFr.2.1] at hc
        have h4 : c ≠ vNameNat := fun h => by subst h; simp [hFr.1] at hc
        simp [h1, h2, h3, h4, hc],
     fun df hd => (vNatDecl_addInduct_defeqs_iff envBoolId df).mpr (Or.inl hd)⟩
  have hM0 := gEnvModelOn_boolId H (bud0 := bud) envNatBoolId_closed hvPos hB2 hLeB hokB hokF hokT
    (fun k h => let ⟨b, f, t⟩ := hBRecB k h; ⟨b, h, f, t⟩)
    (fun k h => let ⟨b, d⟩ := hBIdC k h; ⟨b, h, d⟩)
    (fun k h => let ⟨b, c⟩ := hBIdD k h; ⟨b, c, h⟩)
    (fun k h => ⟨hBIotaF k h, h⟩) (fun k h => ⟨hBIotaT k h, h⟩)
  exact (gEnvModelOn_addNat H envNatBoolId_closed hvPos hB2 envBoolId_usesOnlyDeclared hM0
    ⟨fun _ _ h => h, fun _ h => h⟩ hFr.1 hFr.2.1 hFr.2.2.1 hFr.2.2.2
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h) hokN hokZ hokS
    (fun k h => let ⟨b, z, s⟩ := hBRecN k h; ⟨b, h, z, s⟩)
    (fun k h => let ⟨b, r, s⟩ := hBIotaZ k h; ⟨b, r, h, s⟩)
    (fun k h => let ⟨b, r, z⟩ := hBIotaS k h; ⟨b, r, z, h⟩)).to_gEnvModel

/-- Compositional `DefEqsSynInvB` for `envNatBoolId` via `defEqsSynInvB_addNat`! -/
theorem defEqsSynInvB_natBoolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} (hB2 : InBound 2)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRecB : ∀ k, bud.okConst vNameBool.mkRec [k] → InBound (k + 1))
    (hBIdC : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1))
    (hBIdD : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1))
    (hBIotaF : ∀ k, bud.okDefEq boolIotaFalseDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k])
    (hBIotaT : ∀ k, bud.okDefEq boolIotaTrueDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k])
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hBRecN : ∀ k, bud.okConst vNameNat.mkRec [k] → InBound (k + 1))
    (hBIotaZ : ∀ k, bud.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k])
    (hBIotaS : ∀ k, bud.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k]) :
    DefEqsSynInvB InBound bud envNatBoolId :=
  have hFr := envBoolId_fresh_nat
  defEqsSynInvB_addNat H
    (defEqsSynInvB_boolId H hB2 hokB hokF hokT hBRecB hBIdC hBIdD hBIotaF hBIotaT)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    hFr.1 hFr.2.1 hFr.2.2.1 hFr.2.2.2 hB2 hokN hokZ hokS hBRecN hBIotaZ hBIotaS

private theorem envNatBoolId_indConst_cases {decl : VInductDecl} {d : Nat}
    {hd : d < decl.types.length} {I : VName}
    (hc : envNatBoolId.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) :
    I = vNameNat ∨ I = vNameBool := by
  have hPeel : ∀ (tele : List VExpr) (w : VLevel) (e : VExpr),
      VExpr.foralls tele (.sort w) = e →
      (∀ a b, e = .forallE a b → ∃ tele', VExpr.foralls tele' (.sort w) = b) ∧
      (∀ n ls, e ≠ .const n ls) ∧ (∀ f a, e ≠ .app f a) ∧ (∀ j, e ≠ .bvar j) := by
    intro tele w e he; subst he
    cases tele with
    | nil => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons _ t => exact ⟨fun _ _ h => (by injection h with _ hb; exact ⟨t, hb⟩),
        fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have hNoC : ∀ n ls, decl.indTypeExpr (decl.types[d]'hd) ≠ .const n ls := (hPeel _ _ _ rfl).2.1
  have hNo1C : ∀ a n ls, decl.indTypeExpr (decl.types[d]'hd) ≠ .forallE a (.const n ls) := by
    intro a n ls h; obtain ⟨t, ht⟩ := (hPeel _ _ _ h).1 a _ rfl
    exact (hPeel t _ _ ht).2.1 n ls rfl
  have hNo2B : ∀ a b j,
      decl.indTypeExpr (decl.types[d]'hd) ≠ .forallE a (.forallE b (.bvar j)) := by
    intro a b j h; obtain ⟨t1, h1⟩ := (hPeel _ _ _ h).1 a _ rfl
    obtain ⟨t2, h2⟩ := (hPeel t1 _ _ h1).1 b _ rfl; exact (hPeel t2 _ _ h2).2.2.2 j rfl
  have hNo4A : ∀ t1 t2 t3 t4 f a, decl.indTypeExpr (decl.types[d]'hd) ≠
      .forallE t1 (.forallE t2 (.forallE t3 (.forallE t4 (.app f a)))) := by
    intro t1 t2 t3 t4 f a h; obtain ⟨s1, h1⟩ := (hPeel _ _ _ h).1 t1 _ rfl
    obtain ⟨s2, h2⟩ := (hPeel s1 _ _ h1).1 t2 _ rfl
    obtain ⟨s3, h3⟩ := (hPeel s2 _ _ h2).1 t3 _ rfl
    obtain ⟨s4, h4⟩ := (hPeel s3 _ _ h3).1 t4 _ rfl; exact (hPeel s4 _ _ h4).2.2.1 f a rfl
  rw [envNatBoolId, vNatDecl_addInduct_const_eq] at hc
  split at hc
  · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNo4A _ _ _ _ _ _)
  split at hc; · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNo1C _ _ _)
  split at hc; · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNoC _ _)
  split at hc; · exact Or.inl (by assumption)
  rw [envBoolId_const_eq_gen] at hc
  split at hc; · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNo2B _ _ _)
  split at hc
  · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNo4A _ _ _ _ _ _)
  split at hc; · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNoC _ _)
  split at hc; · exact absurd (congrArg VConstant.type (Option.some.inj hc)).symm (hNoC _ _)
  split at hc; · exact Or.inr (by assumption)
  cases hc

/-- Full `WhnfRecSpineMetaCastBWf` assembly for **`UnivGEnvRecIndNat.envNatOnly`** (valid for BOTH
`boundedHierarchy8` at `Sort 0..8` AND Regime B `SemHierarchy (fun _ => True)`!). -/
theorem whnfRecSpineMetaCastBWf_natOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i)
    (hMU : ∀ U, GEnvModel H bud UnivGEnvRecIndNat.envNatOnly U v
      (gNatExtendM H bud UnivGEnvRecIndNat.envNatOnly U v fun _ _ => H.empty))
    (hSyn : DefEqsSynInvB InBound bud UnivGEnvRecIndNat.envNatOnly) :
    WhnfRecSpineMetaCastBWf InBound bud UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) lkenvNatOnly v := by
  have hcN : UnivGEnvRecIndNat.envNatOnly.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]
    simp [vNat_names_ne.1, vNat_names_ne.2.1, vNat_names_ne.2.2.1]
  have hQN : vNameQuot ≠ vNameNat := vName_str1_ne (by decide)
  have hQNR : vNameQuot ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "rec"
  have hQNS : vNameQuot ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "succ"
  have hQNZ : vNameQuot ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "zero"
  have hNoneQ : UnivGEnvRecIndNat.envNatOnly.constants vNameQuot = none := by
    rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]
    simp [hQN, hQNR, hQNS, hQNZ]; rfl
  exact whnfRecSpineMetaCastBWf_of_gEnvModel H envNatOnly_closed hvPos
    (fun U => ⟨_, hMU U⟩) hSyn (defEqsLamInvCastB_of_synInvB hSyn)
    (fun {U _ _ _ _ I _ _} hwf ⟨decl, d, hd, hNm, hc⟩ hPi hI => by
      have hEq := envNatOnly_indConst_eq_nat hNm hc; subst hEq
      exact pi_ind_disj_nat H envNatOnly_closed (fun i _ => hvPos i) (hMU U) hSyn hcN
        (fun _ => by simp [gNatExtendM]) hwf hPi hI)
    (fun {U _ _ I _ _} hwf ⟨decl, d, hd, hNm, hc⟩ hI => by
      have hEq := envNatOnly_indConst_eq_nat hNm hc; subst hEq
      exact sort_ind_disj_nat H envNatOnly_closed (fun i _ => hvPos i) (hMU U) hSyn hcN
        (fun _ => by simp [gNatExtendM]) hwf hI)
    (fun _ hQ _ _ _ _ _ _ => by have hS := hQ.1; rw [hNoneQ] at hS; cases hS)
    (fun {U _ _ decl d hd _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
      ind_inj_nat H envNatOnly_closed (fun i _ => hvPos i) (hMU U) hSyn hcN hwf
        (envNatOnly_indConst_eq_nat rfl hc) hc hP1 hI1 hP2 hI2 hx1 hx2)
    lkenvNatOnly_no_oneCtor

/-- Full `WhnfRecSpineMetaCastBWf` assembly for **`envNatBoolId`** (`Nat` + `Bool` + `myId.{u}`),
covering BOTH inductive families simultaneously across `Sort 0..8` AND Regime B! -/
theorem whnfRecSpineMetaCastBWf_natBoolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i)
    (hMU : ∀ U, GEnvModel H bud envNatBoolId U v
      (gNatExtendM H bud envNatBoolId U v (gBoolIdOnM H bud envNatBoolId U v)))
    (hSyn : DefEqsSynInvB InBound bud envNatBoolId) :
    WhnfRecSpineMetaCastBWf InBound bud envNatBoolId (fun _ _ _ _ _ _ => False)
      lkenvNatBoolId v := by
  have hcN : envNatBoolId.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]
    simp [vNat_names_ne.1, vNat_names_ne.2.1, vNat_names_ne.2.2.1]
  have hneBN : vNameBool ≠ vNameNat := vName_str1_ne (by decide)
  have hneBId : vNameBool ≠ vNameMyId := vName_str1_ne (by decide)
  have hneB1 : vNameBool ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "rec"
  have hneB2 : vNameBool ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "succ"
  have hneB3 : vNameBool ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "zero"
  have hneB4 : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneB5 : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneB6 : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hcB : envNatBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]
    simp [hneBN, hneB1, hneB2, hneB3, envBoolId_const_eq_gen, hneBId, hneB4, hneB5, hneB6]
  have hMB : ∀ U ls, gNatExtendM H bud envNatBoolId U v (gBoolIdOnM H bud envNatBoolId U v)
      vNameBool ls = gBoolType H bud envNatBoolId U v := fun _ _ => by
    simp [gNatExtendM, gBoolIdOnM, hneBN, hneB1, hneB2, hneB3, hneBId, hneB4, hneB5, hneB6]
  have hQN : vNameQuot ≠ vNameNat := vName_str1_ne (by decide)
  have hQI : vNameQuot ≠ vNameMyId := vName_str1_ne (by decide)
  have hQB : vNameQuot ≠ vNameBool := vName_str1_ne (by decide)
  have hQNR : vNameQuot ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "rec"
  have hQNS : vNameQuot ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "succ"
  have hQNZ : vNameQuot ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Quot" "Nat" "zero"
  have hQBR : vNameQuot ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "rec"
  have hQBT : vNameQuot ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "true"
  have hQBF : vNameQuot ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "false"
  have hNoneQ : envNatBoolId.constants vNameQuot = none := by
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]
    simp [hQN, hQNR, hQNS, hQNZ, envBoolId_const_eq_gen, hQI, hQB, hQBR, hQBT, hQBF]
  exact whnfRecSpineMetaCastBWf_of_gEnvModel H envNatBoolId_closed hvPos
    (fun U => ⟨_, hMU U⟩) hSyn (defEqsLamInvCastB_of_synInvB hSyn)
    (fun {U _ _ _ _ I _ _} hwf ⟨decl, d, hd, _, hc⟩ hPi hI => by
      rcases envNatBoolId_indConst_cases hc with rfl | rfl
      · exact pi_ind_disj_nat H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hcN
          (fun _ => by simp [gNatExtendM]) hwf hPi hI
      · have hNil := apps_sort_args_nil H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn
          hcB hwf hI; subst hNil
        exact pi_ind_disj_of_gTag3 H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hwf
          (fun _ _ => ⟨H.empty, by
            simp only [VExpr.apps, List.foldl_nil, gEval, hMB, gBoolType, gTag_gType]⟩) hPi hI)
    (fun {U _ _ I _ _} hwf ⟨decl, d, hd, _, hc⟩ hI => by
      rcases envNatBoolId_indConst_cases hc with rfl | rfl
      · exact sort_ind_disj_nat H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hcN
          (fun _ => by simp [gNatExtendM]) hwf hI
      · have hNil := apps_sort_args_nil H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn
          hcB hwf hI; subst hNil
        exact sort_ind_disj_of_gTag3 H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hwf
          (fun _ _ => ⟨H.empty, by
            simp only [VExpr.apps, List.foldl_nil, gEval, hMB, gBoolType, gTag_gType]⟩) hI)
    (fun _ hQ _ _ _ _ _ _ => by have hS := hQ.1; rw [hNoneQ] at hS; cases hS)
    (fun {U _ _ decl d hd _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 => by
      rcases envNatBoolId_indConst_cases hc with hNm | hNm
      · exact ind_inj_zero_ary_sort H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hcN
          hwf hNm hc hP1 hI1 hP2 hI2 hx1 hx2
      · exact ind_inj_zero_ary_sort H envNatBoolId_closed (fun i _ => hvPos i) (hMU U) hSyn hcB
          hwf hNm hc hP1 hI1 hP2 hI2 hx1 hx2)
    lkenvNatBoolId_no_oneCtor

end CompositionalNatBoolIdSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 pi_ind_disj_of_gIndTag
#assert_std3 sort_ind_disj_of_gIndTag
#assert_std3 ind_inj_of_gIndTag
#assert_std3 isDefEqCastB_of_gEffRel_pred_iff
#assert_std3 ind_inj_zero_ary_sort
#assert_std3 gRecWCtorNode
#assert_std3 gRecWNeutNode
#assert_std3 gRecWCtorNode_ne_empty
#assert_std3 gRecWNeutNode_ne_empty
#assert_std3 gRecWCtorNode_ne_neutNode
#assert_std3 gRecWCtorNode_inj
#assert_std3 gRecWNeutNode_inj
#assert_std3 gRecWShapeSet
#assert_std3 gRecWBranch
#assert_std3 gRecWBranch_ctor
#assert_std3 gRecWBranch_neut
#assert_std3 gRecWShapeSet_mem_U
#assert_std3 gRecWBranch_mem_U
#assert_std3 gRecWAmb
#assert_std3 GRecWChild
#assert_std3 ValidGRecW
#assert_std3 ValidGRecW.mem_amb
#assert_std3 ValidGRecW.acc
#assert_std3 ValidGRecW.ne_empty
#assert_std3 gRecWEmptyNeut
#assert_std3 validGRecW_emptyNeut
#assert_std3 gRecWCar
#assert_std3 mem_gRecWCar_iff
#assert_std3 gRecWElimAcc
#assert_std3 gRecWElim
#assert_std3 gRecWElim_ctor
#assert_std3 gRecWElim_neut
#assert_std3 gRecWType
#assert_std3 gRecWType_spec
#assert_std3 gRecWElim_sound
#assert_std3 envNatBoolId
#assert_std3 budNatBoolId7
#assert_std3 lkNatEntries
#assert_std3 lkenvNatOnly
#assert_std3 lkenvNatBoolId
#assert_std3 lkenvNatOnly_no_oneCtor
#assert_std3 lkenvNatBoolId_no_oneCtor
#assert_std3 envNatBoolId_closed
#assert_std3 gBoolIdOnM
#assert_std3 gEnvModelOn_boolId
#assert_std3 gEnvModel_natBoolId
#assert_std3 defEqsSynInvB_natBoolId
#assert_std3 whnfRecSpineMetaCastBWf_natOnly
#assert_std3 whnfRecSpineMetaCastBWf_natBoolId

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndGen
