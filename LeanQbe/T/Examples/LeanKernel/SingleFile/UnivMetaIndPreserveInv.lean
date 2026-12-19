/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Parametric DefEq Inversion Dischargers (`SingleFile/UnivMetaIndPreserveInv`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) parametric inversion dischargers for BOTH
19-rule `DefEqs{Pi,App,Const,Sort,Lam}InvCastB` (for arbitrary `InBound`, `bud`, `env`, `oc`) AND
13-rule `DefEqsLamInv13` (for arbitrary `env`), driven by a single shared syntactic typing judgment
`SynType` (`bvar`, `sortDF`, `constDF`, `appDF`, `lamDF`, `forallEDF`):

1. **`SynType`** + projections `SynType.to_castB` (arbitrary `oc`) and `SynType.to_13` (0 `bud`, 0
   `InBound`, 0 `CrMetaBase`).
2. **`DefEqAllInvCastB` / `InductDefEqAllInv`** — clean single-bundle contract for `sfMetaIndCore`
   declaration steps.
3. **Parametric arbitrary-`env` dischargers** (working under headroom-7 `Sort 0..8` AND unbounded
   `InBound := fun _ => True`, for ANY `oc`):
   - `Quot` (`vQuotLiftDefEq`, `vQuotIndDefEq`),
   - `vFalseDecl` (`allDefEqs = []`),
   - `vEqDecl` (`iota` + `K`),
   - `vNatDecl` (`iota0` + `iota1`),
   - `vBoolDecl` (`iota0` + `iota1`),
   - 0-param 0-index 1-field non-recursive `Sort 1` structures (`vStringDeclKw`, `vByteArrayDeclKw`,
     covering `iota` + `structEta` + `projRed`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveInv leaked arch imports: {arch.toList}"

private theorem inBound_max_iv {InBound : Nat → Prop} {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (max a b) := by
  by_cases h : a ≤ b
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left (by omega)]

private theorem inBound_imax_iv {InBound : Nat → Prop} (hIB : InBoundWf InBound)
    {a b : Nat} (ha : InBound a) (hb : InBound b) :
    InBound (if b = 0 then 0 else max a b) := by
  split
  · exact hIB.1
  · exact inBound_max_iv ha hb

private theorem lam_inv13_of_eq {env : Spec.VEnv} {U : Nat} {e A0 b0 B : VExpr}
    (he : e = .lam A0 b0) (h : env.HasType U [A0] b0 B) :
    ∀ A b, e = .lam A b → ∃ B', env.HasType U [A] b B' := by
  intro A b hEq; rw [he] at hEq; injection hEq with h1 h2; subst h1; subst h2; exact ⟨B, h⟩

public section

/-! ## 1. Shared Syntactic Typing (`SynType`) → 19-Rule `HasTypeCastB` & 13-Rule `VEnv.HasType` -/

/-- Pure 6-rule syntactic typing judgment (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`).
A single `SynType` derivation simultaneously embeds into 19-rule `HasTypeCastB` (for arbitrary `oc`)
AND into 13-rule `VEnv.HasType` (with ZERO `InBound` / `bud` / `CrMetaBase` assumptions!). -/
inductive SynType (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → VExpr → VExpr → Prop where
  | bvar {Γ : List VExpr} {i : Nat} {A : VExpr} :
      VLookup Γ i A → SynType InBound bud env U v Γ (.bvar i) A
  | sort {Γ : List VExpr} {l : VLevel} :
      l.WF U → InBound (l.eval v + 1) →
      SynType InBound bud env U v Γ (.sort l) (.sort (.succ l))
  | const {Γ : List VExpr} {c : VName} {ci : VConstant} {ls : List VLevel} :
      env.constants c = some ci → ls.length = ci.uvars → (∀ l ∈ ls, l.WF U) →
      bud.okConst c (ls.map (VLevel.eval v)) →
      SynType InBound bud env U v Γ (.const c ls) (ci.type.instL ls)
  | app {Γ : List VExpr} {f a A B : VExpr} :
      SynType InBound bud env U v Γ f (.forallE A B) →
      SynType InBound bud env U v Γ a A →
      SynType InBound bud env U v Γ (.app f a) (B.inst a 0)
  | lam {Γ : List VExpr} {A b B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      SynType InBound bud env U v Γ A (.sort u) →
      SynType InBound bud env U v (A :: Γ) b B →
      SynType InBound bud env U v Γ (.lam A b) (.forallE A B)
  | forallE {Γ : List VExpr} {A B : VExpr} {u w : VLevel} :
      InBound (u.eval v) → InBound (w.eval v) →
      SynType InBound bud env U v Γ A (.sort u) →
      SynType InBound bud env U v (A :: Γ) B (.sort w) →
      SynType InBound bud env U v Γ (.forallE A B) (.sort (.imax u w))

theorem SynType.to_isDefEqB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr}
    (h : SynType InBound bud env U v Γ e T) :
    HasTypeB InBound bud env U v Γ e T := by
  induction h with
  | bvar hl => exact .bvar hl
  | sort hwf hb => exact .sortDF hwf hwf (fun _ => rfl) hb
  | const hc hlen hwf hok =>
    exact .constDF hc hlen hlen hwf hwf (VLevel.listEquiv_refl _) hok
  | app _ _ ihf iha => exact .appDF ihf iha
  | lam hb _ _ ihA ihb => exact .lamDF hb ihA ihb
  | forallE h1 h2 _ _ ihA ihB => exact .forallEDF h1 h2 ihA ihB

/-- Direct forgetful embedding from budget-guarded 13-rule `IsDefEqB` into unrestricted 13-rule
`VEnv.IsDefEq` (0 `CrMetaBase`, 0 `bud`, 0 `InBound`). -/
theorem isDefEqB_to_isDefEq13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    env.IsDefEq U Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq _ => exact .sortDF h1 h2 heq
  | constDF hc h1 h2 hw1 hw2 heq _ => exact .constDF hc h1 h2 hw1 hw2 heq
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF _ _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeq _ _ _ ih1 ih2 => exact .defeq ih1 ih2
  | beta _ _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | eta _ _ _ ih1 ih2 => exact .eta ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hwf _ => exact .extra hd hl hwf

theorem SynType.to_castB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e T : VExpr}
    (h : SynType InBound bud env U v Γ e T) :
    HasTypeCastB InBound bud env oc U v Γ e T :=
  isDefEqB_to_castB h.to_isDefEqB

theorem SynType.to_13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr}
    (h : SynType InBound bud env U v Γ e T) :
    env.HasType U Γ e T :=
  isDefEqB_to_isDefEq13 h.to_isDefEqB

/-! ## 2. Unified Single-DefEq & Inductive DefEq Inversion Bundles -/

/-- All 5 19-rule inversion obligations (`Pi`, `App`, `Const`, `Sort`, `Lam`) on a single
`(df, us)` pair. -/
@[expose] def SingleDefEqAllInvCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (df : VDefEq) (us : List Nat) : Prop :=
  let v := fun i => us.getD i 0
  ((∀ A B, df.lhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] B (.sort uB)) ∧
   (∀ A B, df.rhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] B (.sort uB))) ∧
  ((∀ f a, df.lhs = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc df.uvars v [] f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] a A) ∧
   (∀ f a, df.rhs = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc df.uvars v [] f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] a A)) ∧
  ((∀ c ls, df.lhs = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        bud.okConst c (ls.map (VLevel.eval v))) ∧
   (∀ c ls, df.rhs = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        bud.okConst c (ls.map (VLevel.eval v)))) ∧
  ((∀ u, df.lhs = .sort u → InBound (u.eval v + 1)) ∧
   (∀ u, df.rhs = .sort u → InBound (u.eval v + 1))) ∧
  ((∀ A b, df.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] b B) ∧
   (∀ A b, df.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] b B))

/-- Helper: when BOTH `df.lhs` and `df.rhs` are outer lambdas whose domain & body have `SynType`
derivations, ALL 5 19-rule inversion obligations (`Pi`, `App`, `Const`, `Sort`, `Lam`) follow in
one line! -/
theorem singleDefEqAllInvCastB_of_lam_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {df : VDefEq} {us : List Nat}
    {A1 b1 A2 b2 B1 B2 : VExpr} {uA1 uA2 : VLevel}
    (hl : df.lhs = .lam A1 b1) (hr : df.rhs = .lam A2 b2)
    (hb1 : InBound (uA1.eval (fun i => us.getD i 0)))
    (hA1 : SynType InBound bud env df.uvars (fun i => us.getD i 0) [] A1 (.sort uA1))
    (hB1 : SynType InBound bud env df.uvars (fun i => us.getD i 0) [A1] b1 B1)
    (hb2 : InBound (uA2.eval (fun i => us.getD i 0)))
    (hA2 : SynType InBound bud env df.uvars (fun i => us.getD i 0) [] A2 (.sort uA2))
    (hB2 : SynType InBound bud env df.uvars (fun i => us.getD i 0) [A2] b2 B2) :
    SingleDefEqAllInvCastB InBound bud env oc df us := by
  refine ⟨⟨fun _ _ h => (by rw [hl] at h; cases h), fun _ _ h => (by rw [hr] at h; cases h)⟩,
    ⟨fun _ _ h => (by rw [hl] at h; cases h), fun _ _ h => (by rw [hr] at h; cases h)⟩,
    ⟨fun _ _ h => (by rw [hl] at h; cases h), fun _ _ h => (by rw [hr] at h; cases h)⟩,
    ⟨fun _ h => (by rw [hl] at h; cases h), fun _ h => (by rw [hr] at h; cases h)⟩,
    ⟨fun A b h => by
      rw [hl] at h; injection h with h1 h2; subst h1; subst h2
      exact ⟨uA1, B1, hb1, hA1.to_castB, hB1.to_castB⟩,
     fun A b h => by
      rw [hr] at h; injection h with h1 h2; subst h1; subst h2
      exact ⟨uA2, B2, hb2, hA2.to_castB, hB2.to_castB⟩⟩⟩

/-- Combined 19-rule + 13-rule inversion contract for every `df ∈ decl.allDefEqs` of a newly added
inductive declaration `decl`. -/
@[expose] def InductDefEqAllInv (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : VInductDecl) : Prop :=
  (∀ df us, df ∈ decl.allDefEqs → us.length = df.uvars → bud.okDefEq df us →
    SingleDefEqAllInvCastB InBound bud env oc df us) ∧
  (∀ df, df ∈ decl.allDefEqs →
    (∀ A b, df.lhs = .lam A b → ∃ B, env.HasType df.uvars [A] b B) ∧
    (∀ A b, df.rhs = .lam A b → ∃ B, env.HasType df.uvars [A] b B))

/-! ## 3. Parametric `Quot` Inversion (`vQuotLiftDefEq`, `vQuotIndDefEq`) -/

theorem vQuotLiftDefEq_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hqi : QuotInitialized env)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u w : Nat} (hBu1 : InBound (u + 1)) (hBw1 : InBound (w + 1))
    (hOkEq : bud.okConst vNameEq [w])
    (hOkQMk : bud.okConst vNameQuotMk [u])
    (hOkQL : bud.okConst vNameQuotLift [u, w]) :
    let v := fun i => ([u, w] : List Nat).getD i 0
    ∃ A bL bR uA BL BR,
      vQuotLiftDefEq.lhs = .lam A bL ∧ vQuotLiftDefEq.rhs = .lam A bR ∧
      InBound (uA.eval v) ∧
      SynType InBound bud env 2 v [] A (.sort uA) ∧
      SynType InBound bud env 2 v [A] bL BL ∧
      SynType InBound bud env 2 v [A] bR BR := by
  intro v
  have hBu : InBound u := hIB.2.2 (Nat.le_succ u) hBu1
  have hBw : InBound w := hIB.2.2 (Nat.le_succ w) hBw1
  have hBu1M : InBound (Nat.max u 1) := inBound_max_iv hBu hIB.2.1
  have hBuu1M : InBound (Nat.max u (Nat.max u 1)) := inBound_max_iv hBu hBu1M
  have hBimaxUW : InBound ((VLevel.imax (.param 0) (.param 1)).eval v) := by
    simpa [v, VLevel.eval] using inBound_imax_iv hIB hBu hBw
  have hwf0 : (VLevel.param 0).WF 2 := by change 0 < 2; omega
  have hwf1 : (VLevel.param 1).WF 2 := by change 1 < 2; omega
  have hS0 : SynType InBound bud env 2 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sort hwf0 (by simpa [v, VLevel.eval] using hBu1)
  have hRelTy : SynType InBound bud env 2 v [.sort (.param 0)] vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
    .forallE (by simpa [v, VLevel.eval] using hBu) (by simpa [v, VLevel.eval] using hBu1M)
      (.bvar .zero)
      (.forallE (by simpa [v, VLevel.eval] using hBu) hIB.2.1 (.bvar (.succ .zero))
        (.sort trivial hIB.2.1))
  have hBRel : InBound ((VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))).eval v) := by
    simpa [v, VLevel.eval] using hBuu1M
  have hS1 : SynType InBound bud env 2 v [vQuotRelTy, .sort (.param 0)]
      (.sort (.param 1)) (.sort (.succ (.param 1))) :=
    .sort hwf1 (by simpa [v, VLevel.eval] using hBw1)
  have hFTy : SynType InBound bud env 2 v [.sort (.param 1), vQuotRelTy, .sort (.param 0)]
      (.forallE (.bvar 2) (.bvar 1)) (.sort (.imax (.param 0) (.param 1))) :=
    .forallE (by simpa [v, VLevel.eval] using hBu) (by simpa [v, VLevel.eval] using hBw)
      (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hSanTy : SynType InBound bud env 2 v
      [.forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
      vQuotLiftSanity (.sort (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))) := by
    refine .forallE (by simpa [v, VLevel.eval] using hBu) hIB.1
      (.bvar (.succ (.succ (.succ .zero)))) ?_
    refine .forallE (by simpa [v, VLevel.eval] using hBu) hIB.1
      (.bvar (.succ (.succ (.succ (.succ .zero))))) ?_
    have hrab : SynType InBound bud env 2 v
        [.bvar 4, .bvar 3, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
          .sort (.param 0)]
        (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0]) (.sort .zero) := by
      have hr : SynType InBound bud env 2 v
          [.bvar 4, .bvar 3, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
            .sort (.param 0)]
          (.bvar 4) (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
        .bvar (.succ (.succ (.succ (.succ .zero))))
      exact .app (.app hr (.bvar (.succ .zero))) (.bvar .zero)
    refine .forallE hIB.1 hIB.1 hrab ?_
    let Γ7 : List VExpr :=
      [VExpr.apps (.bvar 4) [.bvar 1, .bvar 0], .bvar 4, .bvar 3,
        .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
    have hEqConst : SynType InBound bud env 2 v Γ7
        (.const vNameEq [.param 1]) (vEqType.instL [.param 1]) :=
      .const hEqC rfl (fun l hl => by simp at hl; subst hl; exact hwf1)
        (by simpa [v, VLevel.eval] using hOkEq)
    have hf7 : SynType InBound bud env 2 v Γ7 (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) :=
      .bvar (.succ (.succ (.succ .zero)))
    have hfa : SynType InBound bud env 2 v Γ7 (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
      simpa [VExpr.inst] using SynType.app hf7 (.bvar (.succ (.succ .zero)))
    have hfb : SynType InBound bud env 2 v Γ7 (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
      simpa [VExpr.inst] using SynType.app hf7 (.bvar (.succ .zero))
    exact .app (.app (.app hEqConst (.bvar (.succ (.succ (.succ (.succ .zero)))))) hfa) hfb
  have hATy : SynType InBound bud env 2 v
      [vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
        .sort (.param 0)]
      (.bvar 4) (.sort (.param 0)) :=
    .bvar (.succ (.succ (.succ (.succ .zero))))
  let Γ6 : List VExpr :=
    [.bvar 4, vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
      .sort (.param 0)]
  have hRhsBody : SynType InBound bud env 2 v Γ6 (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    have hf6 : SynType InBound bud env 2 v Γ6 (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) :=
      .bvar (.succ (.succ .zero))
    simpa [VExpr.inst] using SynType.app hf6 (.bvar .zero)
  have hLhsBody : SynType InBound bud env 2 v Γ6
      (VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]])
      (.bvar 3) := by
    have hQLC : SynType InBound bud env 2 v Γ6
        (.const vNameQuotLift [.param 0, .param 1]) (vQuotLiftType.instL [.param 0, .param 1]) :=
      .const hqi.2.2.1 rfl
        (fun l hl => by simp at hl; rcases hl with rfl | rfl; exact hwf0; exact hwf1)
        (by simpa [v, VLevel.eval] using hOkQL)
    have hMkC : SynType InBound bud env 2 v Γ6
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .const hqi.2.1 rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (by simpa [v, VLevel.eval] using hOkQMk)
    have hMk3 := SynType.app (.app (.app hMkC
      (.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.bvar (.succ (.succ (.succ (.succ .zero)))))) (.bvar .zero)
    exact .app (.app (.app (.app (.app (.app hQLC
      (.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.bvar (.succ (.succ (.succ (.succ .zero))))))
      (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero))) hMk3
  refine ⟨.sort (.param 0), _, _, .succ (.param 0), _, _, rfl, rfl,
    by simpa [v, VLevel.eval] using hBu1, hS0,
    .lam hBRel hRelTy (.lam (by simpa [v, VLevel.eval] using hBw1) hS1
      (.lam hBimaxUW hFTy
        (.lam (by simpa [v, VLevel.eval] using hIB.1) hSanTy
          (.lam (by simpa [v, VLevel.eval] using hBu) hATy hLhsBody)))),
    .lam hBRel hRelTy (.lam (by simpa [v, VLevel.eval] using hBw1) hS1
      (.lam hBimaxUW hFTy
        (.lam (by simpa [v, VLevel.eval] using hIB.1) hSanTy
          (.lam (by simpa [v, VLevel.eval] using hBu) hATy hRhsBody))))⟩

theorem vQuotIndDefEq_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hqi : QuotInitialized env)
    {u : Nat} (hBu1 : InBound (u + 1))
    (hOkQ : bud.okConst vNameQuot [u])
    (hOkQMk : bud.okConst vNameQuotMk [u])
    (hOkQI : bud.okConst vNameQuotInd [u]) :
    let v := fun i => ([u] : List Nat).getD i 0
    ∃ A bL bR uA BL BR,
      vQuotIndDefEq.lhs = .lam A bL ∧ vQuotIndDefEq.rhs = .lam A bR ∧
      InBound (uA.eval v) ∧
      SynType InBound bud env 1 v [] A (.sort uA) ∧
      SynType InBound bud env 1 v [A] bL BL ∧
      SynType InBound bud env 1 v [A] bR BR := by
  intro v
  have hBu : InBound u := hIB.2.2 (Nat.le_succ u) hBu1
  have hB1u : InBound (Nat.max 1 u) := inBound_max_iv hIB.2.1 hBu
  have hBu1M : InBound (Nat.max u 1) := inBound_max_iv hBu hIB.2.1
  have hBuu1M : InBound (Nat.max u (Nat.max u 1)) := inBound_max_iv hBu hBu1M
  have hB1u1M : InBound (Nat.max (Nat.max 1 u) 1) := inBound_max_iv hB1u hIB.2.1
  have hwf0 : (VLevel.param 0).WF 1 := by change 0 < 1; omega
  have hS0 : SynType InBound bud env 1 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sort hwf0 (by simpa [v, VLevel.eval] using hBu1)
  have hRelTy : SynType InBound bud env 1 v [.sort (.param 0)] vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
    .forallE (by simpa [v, VLevel.eval] using hBu) (by simpa [v, VLevel.eval] using hBu1M)
      (.bvar .zero)
      (.forallE (by simpa [v, VLevel.eval] using hBu) hIB.2.1 (.bvar (.succ .zero))
        (.sort trivial hIB.2.1))
  have hBRel : InBound ((VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))).eval v) := by
    simpa [v, VLevel.eval] using hBuu1M
  let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  let betaTy := VExpr.forallE quotApp2 (.sort .zero)
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  have hQuotApp2 : SynType InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
      quotApp2 (.sort (.max (.succ .zero) (.param 0))) :=
    .app (.app (.const hqi.1 rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
      (by simpa [v, VLevel.eval] using hOkQ)) (.bvar (.succ .zero))) (.bvar .zero)
  have hBetaTy : SynType InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
      betaTy (.sort (.imax (.max (.succ .zero) (.param 0)) (.succ .zero))) :=
    .forallE (by simpa [v, VLevel.eval] using hB1u) hIB.2.1 hQuotApp2 (.sort trivial hIB.2.1)
  have hBBeta : InBound ((VLevel.imax (.max (.succ .zero) (.param 0)) (.succ .zero)).eval v) := by
    simpa [v, VLevel.eval] using hB1u1M
  have hAllQuot : SynType InBound bud env 1 v [betaTy, vQuotRelTy, .sort (.param 0)]
      allQuot (.sort (.imax (.param 0) .zero)) := by
    refine .forallE (by simpa [v, VLevel.eval] using hBu) hIB.1 (.bvar (.succ (.succ .zero))) ?_
    have hMkC : SynType InBound bud env 1 v [.bvar 2, betaTy, vQuotRelTy, .sort (.param 0)]
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .const hqi.2.1 rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (by simpa [v, VLevel.eval] using hOkQMk)
    exact .app (.bvar (.succ .zero))
      (.app (.app (.app hMkC (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar .zero))
  have hATy : SynType InBound bud env 1 v [allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
      (.bvar 3) (.sort (.param 0)) :=
    .bvar (.succ (.succ (.succ .zero)))
  let Γ5 : List VExpr := [.bvar 3, allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
  have hRhsBody : SynType InBound bud env 1 v Γ5 (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 2)
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0])) := by
    have hh5 : SynType InBound bud env 1 v Γ5 (.bvar 1)
        (.forallE (.bvar 4) (.app (.bvar 3)
          (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]))) :=
      .bvar (.succ .zero)
    simpa [VExpr.inst, VExpr.apps, VExpr.liftN] using SynType.app hh5 (.bvar .zero)
  have hLhsBody : SynType InBound bud env 1 v Γ5
      (VExpr.apps (.const vNameQuotInd [.param 0])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]])
      (.app (.bvar 2)
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0])) := by
    have hQIC : SynType InBound bud env 1 v Γ5
        (.const vNameQuotInd [.param 0]) (vQuotIndType.instL [.param 0]) :=
      .const hqi.2.2.2.1 rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (by simpa [v, VLevel.eval] using hOkQI)
    have hMkC : SynType InBound bud env 1 v Γ5
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .const hqi.2.1 rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (by simpa [v, VLevel.eval] using hOkQMk)
    have hMk3 := SynType.app (.app (.app hMkC (.bvar (.succ (.succ (.succ (.succ .zero))))))
      (.bvar (.succ (.succ (.succ .zero))))) (.bvar .zero)
    exact .app (.app (.app (.app (.app hQIC (.bvar (.succ (.succ (.succ (.succ .zero))))))
      (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero))) hMk3
  refine ⟨.sort (.param 0), _, _, .succ (.param 0), _, _, rfl, rfl,
    by simpa [v, VLevel.eval] using hBu1, hS0,
    .lam hBRel hRelTy (.lam hBBeta hBetaTy
      (.lam (by simpa [v, VLevel.eval] using hIB.1) hAllQuot
        (.lam (by simpa [v, VLevel.eval] using hBu) hATy hLhsBody))),
    .lam hBRel hRelTy (.lam hBBeta hBetaTy
      (.lam (by simpa [v, VLevel.eval] using hIB.1) hAllQuot
        (.lam (by simpa [v, VLevel.eval] using hBu) hATy hRhsBody)))⟩

theorem vQuotDefEqs_allInv_castB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hqi : QuotInitialized env)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hOkL : ∀ u w, bud.okDefEq vQuotLiftDefEq [u, w] →
      InBound (u + 1) ∧ InBound (w + 1) ∧ bud.okConst vNameEq [w] ∧
        bud.okConst vNameQuotMk [u] ∧ bud.okConst vNameQuotLift [u, w])
    (hOkI : ∀ u, bud.okDefEq vQuotIndDefEq [u] →
      InBound (u + 1) ∧ bud.okConst vNameQuot [u] ∧
        bud.okConst vNameQuotMk [u] ∧ bud.okConst vNameQuotInd [u]) :
    (∀ us, us.length = 2 → bud.okDefEq vQuotLiftDefEq us →
      SingleDefEqAllInvCastB InBound bud env oc vQuotLiftDefEq us) ∧
    (∀ us, us.length = 1 → bud.okDefEq vQuotIndDefEq us →
      SingleDefEqAllInvCastB InBound bud env oc vQuotIndDefEq us) := by
  refine ⟨fun us hl hok => ?_, fun us hl hok => ?_⟩
  · match us, hl with
    | [u, w], _ =>
      obtain ⟨hBu1, hBw1, h1, h2, h3⟩ := hOkL u w hok
      obtain ⟨_, _, _, _, _, _, hL, hR, hb, hA, hBL, hBR⟩ :=
        vQuotLiftDefEq_syn hIB hqi hEqC hBu1 hBw1 h1 h2 h3
      exact singleDefEqAllInvCastB_of_lam_syn hL hR hb hA hBL hb hA hBR
  · match us, hl with
    | [u], _ =>
      obtain ⟨hBu1, h1, h2, h3⟩ := hOkI u hok
      obtain ⟨_, _, _, _, _, _, hL, hR, hb, hA, hBL, hBR⟩ :=
        vQuotIndDefEq_syn hIB hqi hBu1 h1 h2 h3
      exact singleDefEqAllInvCastB_of_lam_syn hL hR hb hA hBL hb hA hBR

theorem vQuotDefEqs_lamInv13 {env : Spec.VEnv} (hqi : QuotInitialized env)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩) :
    ((∀ A b, vQuotLiftDefEq.lhs = .lam A b → ∃ B, env.HasType 2 [A] b B) ∧
     (∀ A b, vQuotLiftDefEq.rhs = .lam A b → ∃ B, env.HasType 2 [A] b B)) ∧
    ((∀ A b, vQuotIndDefEq.lhs = .lam A b → ∃ B, env.HasType 1 [A] b B) ∧
     (∀ A b, vQuotIndDefEq.rhs = .lam A b → ∃ B, env.HasType 1 [A] b B)) := by
  have hIB : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, _, _, hLL, hLR, _, _, hBL1, hBR1⟩ :=
    vQuotLiftDefEq_syn (InBound := fun _ => True) (bud := VBudget.top) hIB hqi hEqC
      (u := 0) (w := 0) trivial trivial trivial trivial trivial
  obtain ⟨_, _, _, _, _, _, hIL, hIR, _, _, hBL2, hBR2⟩ :=
    vQuotIndDefEq_syn (InBound := fun _ => True) (bud := VBudget.top) hIB hqi
      (u := 0) trivial trivial trivial trivial
  exact ⟨⟨lam_inv13_of_eq hLL hBL1.to_13, lam_inv13_of_eq hLR hBR1.to_13⟩,
         ⟨lam_inv13_of_eq hIL hBL2.to_13, lam_inv13_of_eq hIR hBR2.to_13⟩⟩

/-! ## 4. Parametric Standard Inductives (`False`, `Eq.{u}`, `Nat`, `Bool`, `String`/`ByteArray`) -/

/-- `vFalseDecl` has `0` defeqs, so `InductDefEqAllInv` holds unconditionally! -/
theorem vFalseDecl_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
    InductDefEqAllInv InBound bud env oc vFalseDecl := by
  have hnil : vFalseDecl.allDefEqs = [] := rfl
  exact ⟨fun _ _ h => by rw [hnil] at h; exact False.elim (List.not_mem_nil h),
         fun _ h => by rw [hnil] at h; exact False.elim (List.not_mem_nil h)⟩

private theorem vEqDecl_defeqs_shape_iv :
    let it := vEqDecl.types[0]'(by decide)
    let c := it.ctors[0]'(by decide)
    let αT : VExpr := .sort (.param 1)
    let mT : VExpr := .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
      [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0)))
    let hT : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
    let eT : VExpr := VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]
    let dfI : VDefEq := vEqDecl.mkIotaDefEq 0 0 it c
    let dfK : VDefEq :=
      ⟨2, .lam αT (.lam (.bvar 0) (.lam mT (.lam hT (.lam eT
            (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
              [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]))))),
          .lam αT (.lam (.bvar 0) (.lam mT (.lam hT (.lam eT (.bvar 1))))),
          .forallE αT (.forallE (.bvar 0) (.forallE mT (.forallE hT (.forallE eT
            (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))))⟩
    vEqDecl.kDefEq? = some dfK ∧
    vEqDecl.allDefEqs = [dfI, dfK] ∧
    (vEqDecl.recTypeExpr 0 it).instL [.param 0, .param 1] =
      .forallE αT (.forallE (.bvar 0) (.forallE mT (.forallE hT
        (.forallE (.bvar 3) (.forallE (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 4, .bvar 3, .bvar 0]) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) ∧
    dfI.uvars = 2 ∧
    dfI.lhs = .lam αT (.lam (.bvar 0) (.lam mT (.lam hT
      (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
        [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
          VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])))) ∧
    dfI.rhs = .lam αT (.lam (.bvar 0) (.lam mT (.lam hT (.bvar 0)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vEqDecl_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound)
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hEqR : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hEqRec : env.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩)
    {uE u : Nat} (hBu1 : InBound (u + 1)) (hBuE1 : InBound (uE + 1))
    (hCEq : bud.okConst vNameEq [u]) (hCEqR : bud.okConst vNameEqRefl [u])
    (hCEqRec : bud.okConst vNameEq.mkRec [uE, u]) :
    let v := fun i => ([uE, u] : List Nat).getD i 0
    let αT : VExpr := .sort (.param 1)
    let mT : VExpr := .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
      [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0)))
    let hT : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
    let eT : VExpr := VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]
    SynType InBound bud env 2 v [] αT (.sort (.succ (.param 1))) ∧
    SynType InBound bud env 2 v [αT]
      (.lam (.bvar 0) (.lam mT (.lam hT
        (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
            VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]]))))
      (.forallE (.bvar 0) (.forallE mT (.forallE hT
        (.app (.app (.bvar 1) (.bvar 2))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]))))) ∧
    SynType InBound bud env 2 v [αT]
      (.lam (.bvar 0) (.lam mT (.lam hT (.bvar 0))))
      (.forallE (.bvar 0) (.forallE mT (.forallE hT
        (.app (.app (.bvar 1) (.bvar 2))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]))))) ∧
    SynType InBound bud env 2 v [αT]
      (.lam (.bvar 0) (.lam mT (.lam hT (.lam eT
        (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])))))
      (.forallE (.bvar 0) (.forallE mT (.forallE hT (.forallE eT
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)))))) ∧
    SynType InBound bud env 2 v [αT]
      (.lam (.bvar 0) (.lam mT (.lam hT (.lam eT (.bvar 1)))))
      (.forallE (.bvar 0) (.forallE mT (.forallE hT (.forallE eT
        (.app (.app (.bvar 2) (.bvar 3))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3])))))) := by
  intro v αT mT hT eT
  have hRecTy := vEqDecl_defeqs_shape_iv.2.2.1
  have hBu : InBound u := hIB.2.2 (Nat.le_succ u) hBu1
  have hBuE : InBound uE := hIB.2.2 (Nat.le_succ uE) hBuE1
  have hEqC : ∀ Γ, SynType InBound bud env 2 v Γ (.const vNameEq [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    fun Γ => .const hEq rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.lt_succ_self 1)
      (by simpa [v, VLevel.eval] using hCEq)
  have hEqRC : ∀ Γ, SynType InBound bud env 2 v Γ (.const vNameEqRefl [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ =>
    .const hEqR rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.lt_succ_self 1)
      (by simpa [v, VLevel.eval] using hCEqR)
  have hEqRecC : ∀ Γ, SynType InBound bud env 2 v Γ
      (.const vNameEq.mkRec [.param 0, .param 1])
      (.forallE αT (.forallE (.bvar 0) (.forallE mT (.forallE hT
        (.forallE (.bvar 3) (.forallE (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 4, .bvar 3, .bvar 0]) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))) :=
    fun Γ => by
      have h : SynType InBound bud env 2 v Γ (.const vNameEq.mkRec [.param 0, .param 1])
          ((vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))).instL [.param 0, .param 1]) :=
        .const hEqRec rfl
          (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                          rcases hl with rfl | rfl <;> simp [VLevel.WF])
          (by simpa [v, VLevel.eval] using hCEqRec)
      rwa [hRecTy] at h
  have hDmT : SynType InBound bud env 2 v [.bvar 0, αT] mT
      (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
    .forallE (by simpa [v, VLevel.eval] using hBu)
      (by simpa [v, VLevel.eval] using inBound_imax_iv hIB hIB.1 hBuE1) (.bvar (.succ .zero))
      (.forallE (by simpa [v, VLevel.eval] using hIB.1)
        (by simpa [v, VLevel.eval] using hBuE1)
        (.app (.app (.app (hEqC _) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero))
        (.sort Nat.zero_lt_two (by simpa [v, VLevel.eval] using hBuE1)))
  have hMa : SynType InBound bud env 2 v [mT, .bvar 0, αT] (.app (.bvar 0) (.bvar 1))
      (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1])
        (.sort (.param 0))) :=
    .app (A := .bvar 2)
      (B := .forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 0])
        (.sort (.param 0)))
      (.bvar .zero) (.bvar (.succ .zero))
  have hRefl : SynType InBound bud env 2 v [mT, .bvar 0, αT]
      (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
      (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) :=
    .app (.app (hEqRC _) (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))
  have hDhT : SynType InBound bud env 2 v [mT, .bvar 0, αT] hT (.sort (.param 0)) :=
    .app (B := .sort (.param 0)) hMa hRefl
  have hDeT : SynType InBound bud env 2 v [hT, mT, .bvar 0, αT] eT (.sort .zero) :=
    .app (.app (.app (hEqC _) (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero)))
  have hBm : InBound (VLevel.eval v (.imax (.param 1) (.imax .zero (.succ (.param 0))))) := by
    simpa [v, VLevel.eval] using inBound_imax_iv hIB hBu (inBound_imax_iv hIB hIB.1 hBuE1)
  refine ⟨.sort (Nat.lt_succ_self 1) (by simpa [v, VLevel.eval] using hBu1), ?_, ?_, ?_, ?_⟩
  · have hRefl4 : SynType InBound bud env 2 v [hT, mT, .bvar 0, αT]
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]) :=
      .app (.app (hEqRC _) (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero)))
    exact .lam (by simpa [v, VLevel.eval] using hBu) (.bvar .zero)
      (.lam hBm hDmT (.lam (by simpa [v, VLevel.eval] using hBuE) hDhT
        (.app (.app (.app (.app (.app (.app (hEqRecC _)
          (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero)) (.bvar (.succ (.succ .zero)))) hRefl4)))
  · exact .lam (by simpa [v, VLevel.eval] using hBu) (.bvar .zero)
      (.lam hBm hDmT (.lam (by simpa [v, VLevel.eval] using hBuE) hDhT (.bvar .zero)))
  · exact .lam (by simpa [v, VLevel.eval] using hBu) (.bvar .zero)
      (.lam hBm hDmT (.lam (by simpa [v, VLevel.eval] using hBuE) hDhT
        (.lam (by simpa [v, VLevel.eval] using hIB.1) hDeT
          (.app (.app (.app (.app (.app (.app (hEqRecC _)
            (.bvar (.succ (.succ (.succ (.succ .zero))))))
            (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
            (.bvar (.succ .zero))) (.bvar (.succ (.succ (.succ .zero))))) (.bvar .zero)))))
  · exact .lam (by simpa [v, VLevel.eval] using hBu) (.bvar .zero)
      (.lam hBm hDmT (.lam (by simpa [v, VLevel.eval] using hBuE) hDhT
        (.lam (by simpa [v, VLevel.eval] using hIB.1) hDeT (.bvar (.succ .zero)))))

/-- Parametric `InductDefEqAllInv` for `vEqDecl` on ANY `env` and ANY `oc` under `+1` headroom! -/
theorem vEqDecl_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound)
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hEqR : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hEqRec : env.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩)
    (hOk : ∀ df uE u, df ∈ vEqDecl.allDefEqs → bud.okDefEq df [uE, u] →
      InBound (u + 1) ∧ InBound (uE + 1) ∧
      bud.okConst vNameEq [u] ∧ bud.okConst vNameEqRefl [u] ∧
      bud.okConst vNameEq.mkRec [uE, u]) :
    InductDefEqAllInv InBound bud env oc vEqDecl := by
  obtain ⟨_, hAll, _, hIu, hIL, hIR⟩ := vEqDecl_defeqs_shape_iv
  refine ⟨fun df us hmem hl hok => ?_, fun df hmem => ?_⟩
  · rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rw [hIu] at hl
      match us, hl with
      | [uE, u], _ =>
        obtain ⟨hBu1, hBuE1, h1, h2, h3⟩ := hOk _ uE u (by rw [hAll]; exact List.mem_cons_self) hok
        obtain ⟨hA, hBL, hBR, _, _⟩ := vEqDecl_syn hIB hEq hEqR hEqRec hBu1 hBuE1 h1 h2 h3
        exact singleDefEqAllInvCastB_of_lam_syn hIL hIR
          (by simpa [VLevel.eval] using hBu1) hA hBL
          (by simpa [VLevel.eval] using hBu1) hA hBR
    · match us, hl with
      | [uE, u], _ =>
        obtain ⟨hBu1, hBuE1, h1, h2, h3⟩ :=
          hOk _ uE u (by rw [hAll]; exact List.mem_cons_of_mem _ List.mem_cons_self) hok
        obtain ⟨hA, _, _, hBL, hBR⟩ := vEqDecl_syn hIB hEq hEqR hEqRec hBu1 hBuE1 h1 h2 h3
        exact singleDefEqAllInvCastB_of_lam_syn rfl rfl
          (by simpa [VLevel.eval] using hBu1) hA hBL
          (by simpa [VLevel.eval] using hBu1) hA hBR
  · have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
    obtain ⟨_, hILt, hIRt, hKLt, hKRt⟩ :=
      vEqDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt hEq hEqR hEqRec
        (uE := 0) (u := 0) trivial trivial trivial trivial trivial
    rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨lam_inv13_of_eq hIL hILt.to_13, lam_inv13_of_eq hIR hIRt.to_13⟩
    · exact ⟨lam_inv13_of_eq rfl hKLt.to_13, lam_inv13_of_eq rfl hKRt.to_13⟩

private theorem vNatDecl_defeqs_shape_iv :
    let it := vNatDecl.types[0]'(by decide)
    let df0 : VDefEq := vNatDecl.mkIotaDefEq 0 0 it (it.ctors[0]'(by decide))
    let df1 : VDefEq := vNatDecl.mkIotaDefEq 0 1 it (it.ctors[1]'(by decide))
    let mT : VExpr := .forallE (.const vNameNat []) (.sort (.param 0))
    let zT : VExpr := .app (.bvar 0) (.const vNameNatZero [])
    let sT : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    vNatDecl.allDefEqs = [df0, df1] ∧
    (vNatDecl.recTypeExpr 0 it).instL [.param 0] =
      .forallE mT (.forallE zT (.forallE sT
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) ∧
    df0.uvars = 1 ∧
    df0.lhs = .lam mT (.lam zT (.lam sT (VExpr.apps (.const vNameNat.mkRec [.param 0])
      [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]))) ∧
    df0.rhs = .lam mT (.lam zT (.lam sT (.bvar 1))) ∧
    df1.uvars = 1 ∧
    df1.lhs = .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
      (VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])))) ∧
    df1.rhs = .lam mT (.lam zT (.lam sT (.lam (.const vNameNat [])
      (.app (.app (.bvar 1) (.bvar 0))
        (VExpr.apps (.const vNameNat.mkRec [.param 0])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simp [vNatDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]
  · simp [vNatDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
      VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VLevel.inst]
  all_goals
    simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, VInductDecl.mkRecCall,
      VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.hasIndOcc, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indNames, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]

theorem vNatDecl_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound)
    (hN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hNZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hNS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hNRec : env.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩)
    (hOkNat : bud.okConst vNameNat [] ∧ bud.okConst vNameNatZero [] ∧ bud.okConst vNameNatSucc [])
    {uE : Nat} (hBuE1 : InBound (uE + 1)) (hCRec : bud.okConst vNameNat.mkRec [uE]) :
    let v := fun i => ([uE] : List Nat).getD i 0
    let mT : VExpr := .forallE (.const vNameNat []) (.sort (.param 0))
    let zT : VExpr := .app (.bvar 0) (.const vNameNatZero [])
    let sT : VExpr := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    SynType InBound bud env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam zT (.lam sT (VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []])))
      (.forallE zT (.forallE sT (.app (.bvar 2) (.const vNameNatZero [])))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam zT (.lam sT (.bvar 1)))
      (.forallE zT (.forallE sT (.app (.bvar 2) (.const vNameNatZero [])))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam zT (.lam sT (.lam (.const vNameNat [])
        (VExpr.apps (.const vNameNat.mkRec [.param 0])
          [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)]))))
      (.forallE zT (.forallE sT (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0)))))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam zT (.lam sT (.lam (.const vNameNat [])
        (.app (.app (.bvar 1) (.bvar 0))
          (VExpr.apps (.const vNameNat.mkRec [.param 0])
            [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))
      (.forallE zT (.forallE sT (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0)))))) := by
  intro v mT zT sT
  have hRecTy := vNatDecl_defeqs_shape_iv.2.1
  have hBuE : InBound uE := hIB.2.2 (Nat.le_succ uE) hBuE1
  have hNT : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun Γ => .const hN rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkNat.1
  have hZT : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun Γ => .const hNZ rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkNat.2.1
  have hST : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun Γ => .const hNS rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkNat.2.2
  have hRecC : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameNat.mkRec [.param 0])
      (.forallE mT (.forallE zT (.forallE sT
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))) := fun Γ => by
    have h : SynType InBound bud env 1 v Γ (.const vNameNat.mkRec [.param 0])
        ((vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))).instL [.param 0]) :=
      .const hNRec rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
        (by simpa [v, VLevel.eval] using hCRec)
    rwa [hRecTy] at h
  have hDmT : SynType InBound bud env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallE (by simpa [VLevel.eval] using hIB.2.1) (by simpa [v, VLevel.eval] using hBuE1)
      (hNT []) (.sort Nat.zero_lt_one (by simpa [v, VLevel.eval] using hBuE1))
  have hDzT : SynType InBound bud env 1 v [mT] zT (.sort (.param 0)) :=
    .app (A := .const vNameNat []) (B := .sort (.param 0)) (.bvar .zero) (hZT _)
  have hDsT : SynType InBound bud env 1 v [zT, mT] sT
      (.sort (.imax (.succ .zero) (.imax (.param 0) (.param 0)))) :=
    .forallE (by simpa [VLevel.eval] using hIB.2.1)
      (by simpa [v, VLevel.eval] using inBound_imax_iv hIB hBuE hBuE) (hNT _)
      (.forallE (by simpa [v, VLevel.eval] using hBuE) (by simpa [v, VLevel.eval] using hBuE)
        (.app (A := .const vNameNat []) (B := .sort (.param 0))
          (.bvar (.succ (.succ .zero))) (.bvar .zero))
        (.app (A := .const vNameNat []) (B := .sort (.param 0))
          (.bvar (.succ (.succ (.succ .zero)))) (.app (hST _) (.bvar (.succ .zero)))))
  have hBs : InBound (VLevel.eval v (.imax (.succ .zero) (.imax (.param 0) (.param 0)))) := by
    simpa [v, VLevel.eval] using inBound_imax_iv hIB hIB.2.1 (inBound_imax_iv hIB hBuE hBuE)
  refine ⟨hDmT, ?_, ?_, ?_, ?_⟩
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDzT
      (.lam hBs hDsT (.app (.app (.app (.app (hRecC _)
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)) (hZT _)))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDzT (.lam hBs hDsT (.bvar (.succ .zero)))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDzT
      (.lam hBs hDsT (.lam (by simpa [VLevel.eval] using hIB.2.1) (hNT _)
        (.app (.app (.app (.app (hRecC _) (.bvar (.succ (.succ (.succ .zero)))))
          (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero)))
          (.app (hST _) (.bvar .zero)))))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDzT
      (.lam hBs hDsT (.lam (by simpa [VLevel.eval] using hIB.2.1) (hNT _)
        (.app
          (.app (A := .const vNameNat [])
            (B := .forallE (.app (.bvar 4) (.bvar 0))
              (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))
            (.bvar (.succ .zero)) (.bvar .zero))
          (.app (.app (.app (.app (hRecC _) (.bvar (.succ (.succ (.succ .zero)))))
            (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)))))

/-- Parametric `InductDefEqAllInv` for `vNatDecl` on ANY `env` and ANY `oc` under `+1` headroom! -/
theorem vNatDecl_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound)
    (hN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hNZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hNS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hNRec : env.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩)
    (hOk : ∀ df uE, df ∈ vNatDecl.allDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst vNameNat [] ∧ bud.okConst vNameNatZero [] ∧
      bud.okConst vNameNatSucc [] ∧ bud.okConst vNameNat.mkRec [uE]) :
    InductDefEqAllInv InBound bud env oc vNatDecl := by
  obtain ⟨hAll, _, h0u, h0L, h0R, h1u, h1L, h1R⟩ := vNatDecl_defeqs_shape_iv
  refine ⟨fun df us hmem hl hok => ?_, fun df hmem => ?_⟩
  · rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rw [h0u] at hl
      match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4⟩ := hOk _ uE (by rw [hAll]; exact List.mem_cons_self) hok
        obtain ⟨hA, hBL, hBR, _, _⟩ := vNatDecl_syn hIB hN hNZ hNS hNRec ⟨h1, h2, h3⟩ hBuE1 h4
        have hBm : InBound (VLevel.eval (fun i => [uE].getD i 0)
            (.imax (.succ .zero) (.succ (.param 0)))) := by
          simpa [VLevel.eval] using inBound_imax_iv hIB hIB.2.1 hBuE1
        exact singleDefEqAllInvCastB_of_lam_syn h0L h0R hBm hA hBL hBm hA hBR
    · rw [h1u] at hl
      match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4⟩ :=
          hOk _ uE (by rw [hAll]; exact List.mem_cons_of_mem _ List.mem_cons_self) hok
        obtain ⟨hA, _, _, hBL, hBR⟩ := vNatDecl_syn hIB hN hNZ hNS hNRec ⟨h1, h2, h3⟩ hBuE1 h4
        have hBm : InBound (VLevel.eval (fun i => [uE].getD i 0)
            (.imax (.succ .zero) (.succ (.param 0)))) := by
          simpa [VLevel.eval] using inBound_imax_iv hIB hIB.2.1 hBuE1
        exact singleDefEqAllInvCastB_of_lam_syn h1L h1R hBm hA hBL hBm hA hBR
  · have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
    obtain ⟨_, h0Lt, h0Rt, h1Lt, h1Rt⟩ :=
      vNatDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt hN hNZ hNS hNRec
        ⟨trivial, trivial, trivial⟩ (uE := 0) trivial trivial
    rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨lam_inv13_of_eq h0L h0Lt.to_13, lam_inv13_of_eq h0R h0Rt.to_13⟩
    · exact ⟨lam_inv13_of_eq h1L h1Lt.to_13, lam_inv13_of_eq h1R h1Rt.to_13⟩

private theorem vBoolDecl_defeqs_shape_iv :
    let it := vBoolDecl.types[0]'(by decide)
    let df0 : VDefEq := vBoolDecl.mkIotaDefEq 0 0 it (it.ctors[0]'(by decide))
    let df1 : VDefEq := vBoolDecl.mkIotaDefEq 0 1 it (it.ctors[1]'(by decide))
    let mT : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
    let fT : VExpr := .app (.bvar 0) (.const vNameBoolFalse [])
    let tT : VExpr := .app (.bvar 1) (.const vNameBoolTrue [])
    vBoolDecl.allDefEqs = [df0, df1] ∧
    (vBoolDecl.recTypeExpr 0 it).instL [.param 0] =
      .forallE mT (.forallE fT (.forallE tT
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))) ∧
    df0.uvars = 1 ∧
    df0.lhs = .lam mT (.lam fT (.lam tT (VExpr.apps (.const vNameBool.mkRec [.param 0])
      [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolFalse []]))) ∧
    df0.rhs = .lam mT (.lam fT (.lam tT (.bvar 1))) ∧
    df1.uvars = 1 ∧
    df1.lhs = .lam mT (.lam fT (.lam tT (VExpr.apps (.const vNameBool.mkRec [.param 0])
      [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolTrue []]))) ∧
    df1.rhs = .lam mT (.lam fT (.lam tT (.bvar 0))) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [vBoolDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
    VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]

theorem vBoolDecl_syn {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound)
    (hB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hBF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hBT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hBRec : env.constants vNameBool.mkRec =
      some ⟨1, vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))⟩)
    (hOkB : bud.okConst vNameBool [] ∧ bud.okConst vNameBoolFalse [] ∧
      bud.okConst vNameBoolTrue [])
    {uE : Nat} (hBuE1 : InBound (uE + 1)) (hCRec : bud.okConst vNameBool.mkRec [uE]) :
    let v := fun i => ([uE] : List Nat).getD i 0
    let mT : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
    let fT : VExpr := .app (.bvar 0) (.const vNameBoolFalse [])
    let tT : VExpr := .app (.bvar 1) (.const vNameBoolTrue [])
    SynType InBound bud env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam fT (.lam tT (VExpr.apps (.const vNameBool.mkRec [.param 0])
        [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolFalse []])))
      (.forallE fT (.forallE tT (.app (.bvar 2) (.const vNameBoolFalse [])))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam fT (.lam tT (.bvar 1)))
      (.forallE fT (.forallE tT (.app (.bvar 2) (.const vNameBoolFalse [])))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam fT (.lam tT (VExpr.apps (.const vNameBool.mkRec [.param 0])
        [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolTrue []])))
      (.forallE fT (.forallE tT (.app (.bvar 2) (.const vNameBoolTrue [])))) ∧
    SynType InBound bud env 1 v [mT]
      (.lam fT (.lam tT (.bvar 0)))
      (.forallE fT (.forallE tT (.app (.bvar 2) (.const vNameBoolTrue [])))) := by
  intro v mT fT tT
  have hRecTy := vBoolDecl_defeqs_shape_iv.2.1
  have hBuE : InBound uE := hIB.2.2 (Nat.le_succ uE) hBuE1
  have hBTy : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameBool []) (.sort (.succ .zero)) :=
    fun Γ => .const hB rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkB.1
  have hFT : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameBoolFalse []) (.const vNameBool []) :=
    fun Γ => .const hBF rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkB.2.1
  have hTT : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameBoolTrue []) (.const vNameBool []) :=
    fun Γ => .const hBT rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkB.2.2
  have hRecC : ∀ Γ, SynType InBound bud env 1 v Γ (.const vNameBool.mkRec [.param 0])
      (.forallE mT (.forallE fT (.forallE tT
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := fun Γ => by
    have h : SynType InBound bud env 1 v Γ (.const vNameBool.mkRec [.param 0])
        ((vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))).instL [.param 0]) :=
      .const hBRec rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
        (by simpa [v, VLevel.eval] using hCRec)
    rwa [hRecTy] at h
  have hDmT : SynType InBound bud env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallE (by simpa [VLevel.eval] using hIB.2.1) (by simpa [v, VLevel.eval] using hBuE1)
      (hBTy []) (.sort Nat.zero_lt_one (by simpa [v, VLevel.eval] using hBuE1))
  have hDfT : SynType InBound bud env 1 v [mT] fT (.sort (.param 0)) :=
    .app (A := .const vNameBool []) (B := .sort (.param 0)) (.bvar .zero) (hFT _)
  have hDtT : SynType InBound bud env 1 v [fT, mT] tT (.sort (.param 0)) :=
    .app (A := .const vNameBool []) (B := .sort (.param 0)) (.bvar (.succ .zero)) (hTT _)
  refine ⟨hDmT, ?_, ?_, ?_, ?_⟩
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDfT
      (.lam (by simpa [v, VLevel.eval] using hBuE) hDtT
        (.app (.app (.app (.app (hRecC _) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero)) (hFT _)))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDfT
      (.lam (by simpa [v, VLevel.eval] using hBuE) hDtT (.bvar (.succ .zero)))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDfT
      (.lam (by simpa [v, VLevel.eval] using hBuE) hDtT
        (.app (.app (.app (.app (hRecC _) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero)) (hTT _)))
  · exact .lam (by simpa [v, VLevel.eval] using hBuE) hDfT
      (.lam (by simpa [v, VLevel.eval] using hBuE) hDtT (.bvar .zero))

/-- Parametric `InductDefEqAllInv` for `vBoolDecl` on ANY `env` and ANY `oc` under `+1` headroom! -/
theorem vBoolDecl_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound)
    (hB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hBF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hBT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hBRec : env.constants vNameBool.mkRec =
      some ⟨1, vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))⟩)
    (hOk : ∀ df uE, df ∈ vBoolDecl.allDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst vNameBool [] ∧ bud.okConst vNameBoolFalse [] ∧
      bud.okConst vNameBoolTrue [] ∧ bud.okConst vNameBool.mkRec [uE]) :
    InductDefEqAllInv InBound bud env oc vBoolDecl := by
  obtain ⟨hAll, _, h0u, h0L, h0R, h1u, h1L, h1R⟩ := vBoolDecl_defeqs_shape_iv
  refine ⟨fun df us hmem hl hok => ?_, fun df hmem => ?_⟩
  · rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rw [h0u] at hl
      match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4⟩ := hOk _ uE (by rw [hAll]; exact List.mem_cons_self) hok
        obtain ⟨hA, hBL, hBR, _, _⟩ := vBoolDecl_syn hIB hB hBF hBT hBRec ⟨h1, h2, h3⟩ hBuE1 h4
        have hBm : InBound (VLevel.eval (fun i => [uE].getD i 0)
            (.imax (.succ .zero) (.succ (.param 0)))) := by
          simpa [VLevel.eval] using inBound_imax_iv hIB hIB.2.1 hBuE1
        exact singleDefEqAllInvCastB_of_lam_syn h0L h0R hBm hA hBL hBm hA hBR
    · rw [h1u] at hl
      match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4⟩ :=
          hOk _ uE (by rw [hAll]; exact List.mem_cons_of_mem _ List.mem_cons_self) hok
        obtain ⟨hA, _, _, hBL, hBR⟩ := vBoolDecl_syn hIB hB hBF hBT hBRec ⟨h1, h2, h3⟩ hBuE1 h4
        have hBm : InBound (VLevel.eval (fun i => [uE].getD i 0)
            (.imax (.succ .zero) (.succ (.param 0)))) := by
          simpa [VLevel.eval] using inBound_imax_iv hIB hIB.2.1 hBuE1
        exact singleDefEqAllInvCastB_of_lam_syn h1L h1R hBm hA hBL hBm hA hBR
  · have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
    obtain ⟨_, h0Lt, h0Rt, h1Lt, h1Rt⟩ :=
      vBoolDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt hB hBF hBT hBRec
        ⟨trivial, trivial, trivial⟩ (uE := 0) trivial trivial
    rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨lam_inv13_of_eq h0L h0Lt.to_13, lam_inv13_of_eq h0R h0Rt.to_13⟩
    · exact ⟨lam_inv13_of_eq h1L h1Lt.to_13, lam_inv13_of_eq h1R h1Rt.to_13⟩

/-- Parametric `InductDefEqAllInv` for ANY 0-param 0-index 1-ctor 1-field non-recursive `Sort 1`
structure (covering BOTH `vStringDeclKw` and `vByteArrayDeclKw` in `bs_kissat`!), discharging
`iota`, `structEta`, AND `projRed` for arbitrary `InBound`, `bud`, `env`, `oc`! -/
theorem vNonRec1Field_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hIB2 : InBound 2)
    (hFNoI : F.hasConst (fun n => [I].contains n) = false)
    (_hFWf : F.WF 0 0)
    (hFInst0 : ∀ ls, F.instL ls = F)
    (hFLift : ∀ n k, F.liftN n k = F)
    (hFInst : ∀ a k, F.inst a k = F)
    (hFTySyn : ∀ {U v Γ} {IB' : Nat → Prop} {bud' : VBudget},
      (∀ k, IB' k → InBound k → True) →
      (bud' = bud ∨ bud' = VBudget.top) →
      SynType IB' bud' env U v Γ F (.sort (.succ .zero)))
    (hI : env.constants I = some ⟨0, .sort (.succ .zero)⟩)
    (hC : env.constants C = some ⟨0, .forallE F (.const I [])⟩)
    (hR : env.constants I.mkRec =
      some ⟨1, ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
                  types := [{ name := I, indices := []
                              ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                          indices := [] }] }] } : VInductDecl).recTypeExpr 0
        { name := I, indices := []
          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }⟩)
    (hOkIota : ∀ df uE,
      df ∈ ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
              types := [{ name := I, indices := []
                          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                      indices := [] }] }] } : VInductDecl).iotaDefEqs →
      bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst I [] ∧ bud.okConst C [] ∧ bud.okConst I.mkRec [uE])
    (hOkStruct : ∀ df,
      (df ∈ ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
               types := [{ name := I, indices := []
                           ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                       indices := [] }] }] } : VInductDecl).structEtaDefEq?.toList ∨
       df ∈ ({ uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
               types := [{ name := I, indices := []
                           ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                       indices := [] }] }] } : VInductDecl).projRedDefEqs) →
      bud.okDefEq df [] →
      bud.okConst I [] ∧ bud.okConst C [] ∧ bud.okConst I.mkRec [1]) :
    let decl : VInductDecl :=
      { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
        types := [{ name := I, indices := []
                    ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                indices := [] }] }] }
    InductDefEqAllInv InBound bud env oc decl := by
  intro decl
  have hRecF : decl.recFieldsOf
      { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf VInductDecl.recFieldsOf.go
    have hocc : decl.hasIndOcc F = false := hFNoI
    rw [ite_eq_right (by rw [hocc]; decide)]; rfl
  have hNrs : decl.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct VInductDecl.isRec VInductDecl.hasIndOcc VInductDecl.indNames
    dsimp only [decl]; simpa using hFNoI
  let mT : VExpr := .forallE (.const I []) (.sort (.param 0))
  let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))
  let iotaDf : VDefEq :=
    ⟨1, .lam mT (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2))
          (.bvar 1)) (.app (.const C []) (.bvar 0))))),
        .lam mT (.lam minT (.lam F (.app (.bvar 1) (.bvar 0)))),
        .forallE mT (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0)))))⟩
  let projE (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0))) sE
  let etaDf : VDefEq :=
    ⟨0, .lam (.const I []) (.bvar 0),
        .lam (.const I []) (.app (.const C []) (projE (.bvar 0))),
        .forallE (.const I []) (.const I [])⟩
  let projDf : VDefEq :=
    ⟨0, .lam F (projE (.app (.const C []) (.bvar 0))), .lam F (.bvar 0), .forallE F F⟩
  have hm1 : decl.minorTele = [minT] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN_zero, hFInst0, hFLift, decl, minT]
  have hRecTyEq : decl.recTypeExpr 0
      { name := I, indices := []
        ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] } =
      .forallE mT (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr; rw [hm1]; rfl
  have hIotaEq : decl.iotaDefEqs = [iotaDf] := by
    have h0 : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0
        { name := I, indices := []
          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
        { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] := rfl
    rw [h0]; unfold VInductDecl.mkIotaDefEq; rw [hm1, hRecF]
    simp [decl, VInductDecl.recUvars, VInductDecl.numParams, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.elimLevel, VInductDecl.indLvlsInRec,
      VInductDecl.shiftRec, VInductDecl.allCtors, VInductDecl.allCtors.go, VLevel.params,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN_zero, hFInst0, hFLift,
      iotaDf, mT, minT]
  have hEtaEq : decl.structEtaDefEq? = some etaDf := by
    unfold VInductDecl.structEtaDefEq?; rw [hNrs]
    simp [decl, mkStructProjs, VInductDecl.numParams, VInductDecl.indLvls, VLevel.params,
      VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.instList,
      hFInst0, etaDf, projE]
  have hProjEq : decl.projRedDefEqs = [projDf] := by
    unfold VInductDecl.projRedDefEqs; rw [hNrs]
    simp [decl, mkStructProjs, mkStructProj, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, hFLift, hFInst0, projDf, projE]
  have hAllEq : decl.allDefEqs = [iotaDf, etaDf, projDf] := by
    have hK : decl.kDefEq? = none := rfl
    have hU : decl.unitEqDefEq? = none := by
      simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, decl]
    rw [VInductDecl.allDefEqs, hIotaEq, hK, hEtaEq, hProjEq, hU]; rfl
  have hSynIota : ∀ {IB' : Nat → Prop} {bud' : VBudget} (hIB' : InBoundWf IB')
      (hbudOr : bud' = bud ∨ bud' = VBudget.top) {uE : Nat},
      IB' (uE + 1) → bud'.okConst I [] → bud'.okConst C [] → bud'.okConst I.mkRec [uE] →
      let v := fun i => ([uE] : List Nat).getD i 0
      SynType IB' bud' env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) ∧
      SynType IB' bud' env 1 v [mT]
        (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
          (.app (.const C []) (.bvar 0)))))
        (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0))))) ∧
      SynType IB' bud' env 1 v [mT]
        (.lam minT (.lam F (.app (.bvar 1) (.bvar 0))))
        (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0))))) := by
    intro IB' bud' hIB' hbudOr uE hBuE1 hOkI hOkC hOkR v
    have hBuE : IB' uE := hIB'.2.2 (Nat.le_succ uE) hBuE1
    have hIT : ∀ Γ, SynType IB' bud' env 1 v Γ (.const I []) (.sort (.succ .zero)) :=
      fun Γ => .const hI rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkI
    have hCT : ∀ Γ, SynType IB' bud' env 1 v Γ (.const C []) (.forallE F (.const I [])) :=
      fun Γ => by
        have h := SynType.const (InBound := IB') (bud := bud') (U := 1) (v := v) (Γ := Γ)
          hC rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkC
        simpa [VExpr.instL, hFInst0] using h
    have hRT : ∀ Γ, SynType IB' bud' env 1 v Γ (.const I.mkRec [.param 0])
        (.forallE mT (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))) :=
      fun Γ => by
        have h := SynType.const (InBound := IB') (bud := bud') (U := 1) (v := v) (Γ := Γ)
          (ls := [.param 0]) hR rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (by simpa [v, VLevel.eval] using hOkR)
        rw [hRecTyEq] at h
        simpa [mT, minT, VExpr.instL, hFInst0, VLevel.inst] using h
    have hDmT : SynType IB' bud' env 1 v [] mT (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallE (by simpa [VLevel.eval] using hIB'.2.1) (by simpa [v, VLevel.eval] using hBuE1)
        (hIT []) (.sort Nat.zero_lt_one (by simpa [v, VLevel.eval] using hBuE1))
    have hDminT : SynType IB' bud' env 1 v [mT] minT (.sort (.imax (.succ .zero) (.param 0))) :=
      .forallE (by simpa [VLevel.eval] using hIB'.2.1) (by simpa [v, VLevel.eval] using hBuE)
        (hFTySyn (fun _ _ _ => trivial) hbudOr)
        (.app (A := .const I []) (B := .sort (.param 0)) (.bvar (.succ .zero))
          (by
            have hbv0 : SynType IB' bud' env 1 v [F, mT] (.bvar 0) F := by
              simpa [hFLift] using (SynType.bvar (InBound := IB') (bud := bud') (env := env)
                (U := 1) (v := v) (Γ := [F, mT]) .zero)
            simpa [VExpr.inst] using SynType.app (hCT _) hbv0))
    have hBmin : IB' (VLevel.eval v (.imax (.succ .zero) (.param 0))) := by
      simpa [v, VLevel.eval] using inBound_imax_iv hIB' hIB'.2.1 hBuE
    refine ⟨hDmT, ?_, ?_⟩
    · refine .lam hBmin hDminT
        (.lam (by simpa [VLevel.eval] using hIB'.2.1) (hFTySyn (fun _ _ _ => trivial) hbudOr) ?_)
      have hbv2 : SynType IB' bud' env 1 v [F, minT, mT] (.bvar 2) mT := by
        simpa [mT, VExpr.liftN] using (SynType.bvar (InBound := IB') (bud := bud') (env := env)
          (U := 1) (v := v) (Γ := [F, minT, mT]) (.succ (.succ .zero)))
      have h1 := SynType.app (hRT _) hbv2
      simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, ↓reduceIte] at h1
      have hmin1 : SynType IB' bud' env 1 v [F, minT, mT] (.bvar 1) (minT.inst (.bvar 2) 0) := by
        have h := SynType.bvar (InBound := IB') (bud := bud') (env := env) (U := 1) (v := v)
          (Γ := [F, minT, mT]) (.succ .zero)
        simpa [minT, VExpr.inst, VExpr.liftN, hFInst, hFLift] using h
      have h2 := SynType.app h1 hmin1
      simp only [VExpr.inst] at h2
      have hbv0 : SynType IB' bud' env 1 v [F, minT, mT] (.bvar 0) F := by
        simpa [hFLift] using (SynType.bvar (InBound := IB') (bud := bud') (env := env)
          (U := 1) (v := v) (Γ := [F, minT, mT]) .zero)
      have hCx : SynType IB' bud' env 1 v [F, minT, mT] (.app (.const C []) (.bvar 0))
          (.const I []) := by simpa [VExpr.inst] using SynType.app (hCT _) hbv0
      simpa [VExpr.inst, VExpr.liftN_zero] using SynType.app h2 hCx
    · refine .lam hBmin hDminT
        (.lam (by simpa [VLevel.eval] using hIB'.2.1) (hFTySyn (fun _ _ _ => trivial) hbudOr) ?_)
      have hm : SynType IB' bud' env 1 v [F, minT, mT] (.bvar 1)
          (.forallE F (.app (.bvar 3) (.app (.const C []) (.bvar 0)))) := by
        have h := SynType.bvar (InBound := IB') (bud := bud') (env := env) (U := 1) (v := v)
          (Γ := [F, minT, mT]) (.succ .zero)
        simpa [minT, VExpr.liftN, hFLift] using h
      have hbv0 : SynType IB' bud' env 1 v [F, minT, mT] (.bvar 0) F := by
        simpa [hFLift] using (SynType.bvar (InBound := IB') (bud := bud') (env := env)
          (U := 1) (v := v) (Γ := [F, minT, mT]) .zero)
      simpa [VExpr.inst, VExpr.liftN_zero] using SynType.app hm hbv0
  have hSynStruct : ∀ {IB' : Nat → Prop} {bud' : VBudget} (hIB' : InBoundWf IB') (hIB'2 : IB' 2)
      (hbudOr : bud' = bud ∨ bud' = VBudget.top),
      bud'.okConst I [] → bud'.okConst C [] → bud'.okConst I.mkRec [1] →
      let v : Nat → Nat := fun _ => 0
      HasTypeB IB' bud' env 0 v [] (.const I []) (.sort (.succ .zero)) ∧
      HasTypeB IB' bud' env 0 v [.const I []] (.bvar 0) (.const I []) ∧
      HasTypeB IB' bud' env 0 v [.const I []] (.app (.const C []) (projE (.bvar 0)))
        (.const I []) ∧
      HasTypeB IB' bud' env 0 v [] F (.sort (.succ .zero)) ∧
      HasTypeB IB' bud' env 0 v [F] (projE (.app (.const C []) (.bvar 0))) F ∧
      HasTypeB IB' bud' env 0 v [F] (.bvar 0) F := by
    intro IB' bud' hIB' _hIB'2 hbudOr hOkI hOkC hOkR v
    have hIT : ∀ Γ, HasTypeB IB' bud' env 0 v Γ (.const I []) (.sort (.succ .zero)) :=
      fun Γ => (SynType.const hI rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkI).to_isDefEqB
    have hCT : ∀ Γ, HasTypeB IB' bud' env 0 v Γ (.const C []) (.forallE F (.const I [])) :=
      fun Γ => by
        have h := (SynType.const (InBound := IB') (bud := bud') (U := 0) (v := v) (Γ := Γ)
          hC rfl (fun _ h => False.elim (List.not_mem_nil h)) hOkC).to_isDefEqB
        simpa [HasTypeB, VExpr.instL, hFInst0] using h
    have hFT : ∀ Γ, HasTypeB IB' bud' env 0 v Γ F (.sort (.succ .zero)) :=
      fun Γ => (hFTySyn (fun _ _ _ => trivial) hbudOr).to_isDefEqB
    have hRT1 : ∀ Γ, HasTypeB IB' bud' env 0 v Γ (.const I.mkRec [.succ .zero])
        (.forallE (.forallE (.const I []) (.sort (.succ .zero)))
          (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
            (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))) := fun Γ => by
      have h := (SynType.const (InBound := IB') (bud := bud') (U := 0) (v := v) (Γ := Γ)
        (ls := [.succ .zero]) hR rfl (fun l hl => by simp at hl; subst hl; trivial)
        (by simpa [v, VLevel.eval] using hOkR)).to_isDefEqB
      rw [hRecTyEq] at h
      simpa [HasTypeB, mT, minT, VExpr.instL, hFInst0, VLevel.inst] using h
    have hProjTy : ∀ Γ sE, HasTypeB IB' bud' env 0 v Γ sE (.const I []) →
        HasTypeB IB' bud' env 0 v Γ (projE sE) F := fun Γ sE hs => by
      have hmot : HasTypeB IB' bud' env 0 v Γ (.lam (.const I []) F)
          (.forallE (.const I []) (.sort (.succ .zero))) :=
        .lamDF (by simpa [VLevel.eval] using hIB'.2.1) (hIT Γ) (hFT (.const I [] :: Γ))
      have h1 : HasTypeB IB' bud' env 0 v Γ
          (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F))
          (.forallE (.forallE F (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0))))
            (.forallE (.const I []) (.app (.lam (.const I []) F) (.bvar 0)))) := by
        simpa [HasTypeB, VExpr.inst, hFInst, VExpr.liftN, hFLift] using IsDefEqB.appDF (hRT1 Γ) hmot
      have hbvF0 : HasTypeB IB' bud' env 0 v (F :: Γ) (.bvar 0) F := by
        simpa [HasTypeB, hFLift] using (IsDefEqB.bvar (InBound := IB') (bud := bud') (env := env)
          (U := 0) (v := v) (Γ := F :: Γ) .zero)
      have hBetaMin : IsDefEqB IB' bud' env 0 v (F :: Γ)
          (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0))) F (.sort (.succ .zero)) := by
        have hb := IsDefEqB.beta (by simpa [VLevel.eval] using hIB'.2.1) (hIT (F :: Γ))
          (hFT (.const I [] :: F :: Γ))
          (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCT (F :: Γ)) hbvF0)
        simpa [VExpr.inst, hFInst] using hb
      have hMinBody : HasTypeB IB' bud' env 0 v (F :: Γ) (.bvar 0)
          (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0))) :=
        .defeq (by simpa [VLevel.eval] using hIB'.2.1) (.symm hBetaMin) hbvF0
      have hMin : HasTypeB IB' bud' env 0 v Γ (.lam F (.bvar 0))
          (.forallE F (.app (.lam (.const I []) F) (.app (.const C []) (.bvar 0)))) :=
        .lamDF (by simpa [VLevel.eval] using hIB'.2.1) (hFT Γ) hMinBody
      have h2 : HasTypeB IB' bud' env 0 v Γ
          (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0)))
          (.forallE (.const I []) (.app (.lam (.const I []) F) (.bvar 0))) := by
        simpa [HasTypeB, VExpr.inst, hFInst, VExpr.liftN, hFLift] using IsDefEqB.appDF h1 hMin
      have h3 : HasTypeB IB' bud' env 0 v Γ (projE sE) (.app (.lam (.const I []) F) sE) := by
        simpa [HasTypeB, projE, VExpr.inst, VExpr.liftN_zero, hFInst] using IsDefEqB.appDF h2 hs
      have hBetaS : IsDefEqB IB' bud' env 0 v Γ (.app (.lam (.const I []) F) sE) F
          (.sort (.succ .zero)) := by
        have hb := IsDefEqB.beta (by simpa [VLevel.eval] using hIB'.2.1) (hIT Γ)
          (hFT (.const I [] :: Γ)) hs
        simpa [VExpr.inst, hFInst] using hb
      exact .defeq (by simpa [VLevel.eval] using hIB'.2.1) hBetaS h3
    have hbvI : HasTypeB IB' bud' env 0 v [.const I []] (.bvar 0) (.const I []) := .bvar .zero
    have hbvF : HasTypeB IB' bud' env 0 v [F] (.bvar 0) F := by
      simpa [HasTypeB, hFLift] using (IsDefEqB.bvar (InBound := IB') (bud := bud') (env := env)
        (U := 0) (v := v) (Γ := [F]) .zero)
    refine ⟨hIT [], hbvI, ?_, hFT [], ?_, hbvF⟩
    · simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCT [.const I []]) (hProjTy _ _ hbvI)
    · exact hProjTy [F] (.app (.const C []) (.bvar 0))
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCT [F]) hbvF)
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  refine ⟨fun df us hmem hl hok => ?_, fun df hmem => ?_⟩
  · rw [hAllEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3⟩ := hOkIota iotaDf uE (by rw [hIotaEq]; exact List.mem_cons_self)
          hok
        obtain ⟨hA, hBL, hBR⟩ := hSynIota hIB (Or.inl rfl) hBuE1 h1 h2 h3
        have hBm : InBound (VLevel.eval (fun i => [uE].getD i 0)
            (.imax (.succ .zero) (.succ (.param 0)))) := by
          simpa [VLevel.eval] using inBound_imax_iv hIB hIB.2.1 hBuE1
        exact singleDefEqAllInvCastB_of_lam_syn rfl rfl hBm hA hBL hBm hA hBR
    · match us, hl with
      | [], _ =>
        have hEtaMem : etaDf ∈ decl.structEtaDefEq?.toList := by
          rw [hEtaEq]; exact List.mem_cons_self
        obtain ⟨h1, h2, h3⟩ := hOkStruct etaDf (Or.inl hEtaMem) hok
        obtain ⟨hIT, hEL, hER, _, _, _⟩ := hSynStruct hIB hIB2 (Or.inl rfl) h1 h2 h3
        exact ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩,
          ⟨fun A b h => (by
            injection h with h1' h2'; subst h1'; subst h2'
            exact ⟨.succ .zero, _, by simpa [VLevel.eval] using hIB.2.1,
              isDefEqB_to_castB hIT, isDefEqB_to_castB hEL⟩),
           fun A b h => (by
            injection h with h1' h2'; subst h1'; subst h2'
            exact ⟨.succ .zero, _, by simpa [VLevel.eval] using hIB.2.1,
              isDefEqB_to_castB hIT, isDefEqB_to_castB hER⟩)⟩⟩
    · match us, hl with
      | [], _ =>
        have hProjMem : projDf ∈ decl.projRedDefEqs := by rw [hProjEq]; exact List.mem_cons_self
        obtain ⟨h1, h2, h3⟩ := hOkStruct projDf (Or.inr hProjMem) hok
        obtain ⟨_, _, _, hFT, hPL, hPR⟩ := hSynStruct hIB hIB2 (Or.inl rfl) h1 h2 h3
        exact ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩,
          ⟨fun A b h => (by
            injection h with h1' h2'; subst h1'; subst h2'
            exact ⟨.succ .zero, _, by simpa [VLevel.eval] using hIB.2.1,
              isDefEqB_to_castB hFT, isDefEqB_to_castB hPL⟩),
           fun A b h => (by
            injection h with h1' h2'; subst h1'; subst h2'
            exact ⟨.succ .zero, _, by simpa [VLevel.eval] using hIB.2.1,
              isDefEqB_to_castB hFT, isDefEqB_to_castB hPR⟩)⟩⟩
  · obtain ⟨_, hILt, hIRt⟩ :=
      hSynIota (IB' := fun _ => True) (bud' := VBudget.top) hIBt (Or.inr rfl)
        (uE := 0) trivial trivial trivial trivial
    obtain ⟨_, hELt, hERt, _, hPLt, hPRt⟩ :=
      hSynStruct (IB' := fun _ => True) (bud' := VBudget.top) hIBt trivial (Or.inr rfl)
        trivial trivial trivial
    rw [hAllEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨lam_inv13_of_eq rfl hILt.to_13, lam_inv13_of_eq rfl hIRt.to_13⟩
    · exact ⟨lam_inv13_of_eq rfl (isDefEqB_to_isDefEq13 hELt),
             lam_inv13_of_eq rfl (isDefEqB_to_isDefEq13 hERt)⟩
    · exact ⟨lam_inv13_of_eq rfl (isDefEqB_to_isDefEq13 hPLt),
             lam_inv13_of_eq rfl (isDefEqB_to_isDefEq13 hPRt)⟩

/-- Direct `InductDefEqAllInv` corollary for `vStringDeclKw` (`String.mk : Nat → String`). -/
theorem vStringDeclKw_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hIB2 : InBound 2)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hOkNat : bud.okConst vNameNat [])
    (hS : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩)
    (hSMk : env.constants (VName.mkStr2 "String" "mk") =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩)
    (hSRec : env.constants vNameString.mkRec =
      some ⟨1, vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide))⟩)
    (hOkIota : ∀ df uE, df ∈ vStringDeclKw.iotaDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst vNameString [] ∧
      bud.okConst (VName.mkStr2 "String" "mk") [] ∧ bud.okConst vNameString.mkRec [uE])
    (hOkStruct : ∀ df,
      (df ∈ vStringDeclKw.structEtaDefEq?.toList ∨ df ∈ vStringDeclKw.projRedDefEqs) →
      bud.okDefEq df [] →
      bud.okConst vNameString [] ∧ bud.okConst (VName.mkStr2 "String" "mk") [] ∧
      bud.okConst vNameString.mkRec [1]) :
    InductDefEqAllInv InBound bud env oc vStringDeclKw :=
  vNonRec1Field_allInv hIB hIB2
    (by unfold vNameNat vNameString; simp [VExpr.hasConst,
      VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "String")])
    ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hbud => .const hNat rfl (fun _ h => False.elim (List.not_mem_nil h))
      (hbud.elim (fun h => h ▸ hOkNat) (fun h => h ▸ trivial)))
    hS hSMk hSRec hOkIota hOkStruct

/-- Direct `InductDefEqAllInv` corollary for `vByteArrayDeclKw` (`ByteArray.mk : Nat → ByteArray`).
-/
theorem vByteArrayDeclKw_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hIB2 : InBound 2)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hOkNat : bud.okConst vNameNat [])
    (hB : env.constants (VName.mkStr1 "ByteArray") = some ⟨0, .sort (.succ .zero)⟩)
    (hBMk : env.constants (VName.mkStr2 "ByteArray" "mk") =
      some ⟨0, .forallE (.const vNameNat []) (.const (VName.mkStr1 "ByteArray") [])⟩)
    (hBRec : env.constants (VName.mkStr1 "ByteArray").mkRec =
      some ⟨1, vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide))⟩)
    (hOkIota : ∀ df uE, df ∈ vByteArrayDeclKw.iotaDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst (VName.mkStr1 "ByteArray") [] ∧
      bud.okConst (VName.mkStr2 "ByteArray" "mk") [] ∧
      bud.okConst (VName.mkStr1 "ByteArray").mkRec [uE])
    (hOkStruct : ∀ df,
      (df ∈ vByteArrayDeclKw.structEtaDefEq?.toList ∨ df ∈ vByteArrayDeclKw.projRedDefEqs) →
      bud.okDefEq df [] →
      bud.okConst (VName.mkStr1 "ByteArray") [] ∧
      bud.okConst (VName.mkStr2 "ByteArray" "mk") [] ∧
      bud.okConst (VName.mkStr1 "ByteArray").mkRec [1]) :
    InductDefEqAllInv InBound bud env oc vByteArrayDeclKw :=
  vNonRec1Field_allInv hIB hIB2
    (by unfold vNameNat; simp [VExpr.hasConst,
      VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "ByteArray")])
    ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hbud => .const hNat rfl (fun _ h => False.elim (List.not_mem_nil h))
      (hbud.elim (fun h => h ▸ hOkNat) (fun h => h ▸ trivial)))
    hB hBMk hBRec hOkIota hOkStruct

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 SynType
#assert_std3 SynType.to_isDefEqB
#assert_std3 isDefEqB_to_isDefEq13
#assert_std3 SynType.to_castB
#assert_std3 SynType.to_13
#assert_std3 SingleDefEqAllInvCastB
#assert_std3 singleDefEqAllInvCastB_of_lam_syn
#assert_std3 InductDefEqAllInv
#assert_std3 vQuotLiftDefEq_syn
#assert_std3 vQuotIndDefEq_syn
#assert_std3 vQuotDefEqs_allInv_castB
#assert_std3 vQuotDefEqs_lamInv13
#assert_std3 vFalseDecl_allInv
#assert_std3 vEqDecl_syn
#assert_std3 vEqDecl_allInv
#assert_std3 vNatDecl_syn
#assert_std3 vNatDecl_allInv
#assert_std3 vBoolDecl_syn
#assert_std3 vBoolDecl_allInv
#assert_std3 vNonRec1Field_allInv
#assert_std3 vStringDeclKw_allInv
#assert_std3 vByteArrayDeclKw_allInv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
