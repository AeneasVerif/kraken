/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VExpr

/-!
# Pure Core Environment & Declarative CIC Judgment (`LeanKernel/Spec/VEnv`)

Layer 1A `lean4lean`-style declarative CIC kernel specification (`0` C0/ISA/`Lean`/`batteries`
imports):
- `VConstant` (`uvars`, `type`), `VDefEq` (`uvars`, `lhs`, `rhs`, `type`), `VEnv` (`constants`,
  `defeqs`),
- Environment extension operations `VEnv.empty`, `VEnv.addConst`, `VEnv.addConstRaw`,
  `VEnv.addDefEq`, `VEnv.addDefEqs`, and monotonicity preorder `VEnv.LE`,
- De Bruijn context lookup `VLookup`,
- Compact 13-rule combined typing + definitional equality judgment `VEnv.IsDefEq`:
  `bvar`, `symm`, `trans`, `sortDF`, `constDF`, `appDF`, `lamDF`, `forallEDF`, `defeq`,
  `beta`, `eta`, `proofIrrel`, `extra`,
- Derived typing predicates `VEnv.HasType`, `VEnv.IsType`, `VEnv.Closed`, `VTelescopeWF`,
  and `VEnv.CtxWF`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure constant declaration stored in a `VEnv`. -/
structure VConstant where
  uvars : Nat
  type  : VExpr
  deriving DecidableEq, Repr

/-- Pure closed definitional-equality rule stored in a `VEnv`. -/
structure VDefEq where
  uvars : Nat
  lhs   : VExpr
  rhs   : VExpr
  type  : VExpr
  deriving DecidableEq, Repr

/-- Pure declarative CIC environment: declared constants plus closed definitional equalities. -/
structure VEnv where
  constants : VName → Option VConstant
  defeqs    : VDefEq → Prop

/-- The empty environment with no constants and no definitional equalities. -/
@[expose] def VEnv.empty : VEnv :=
  ⟨fun _ => none, fun _ => False⟩

/-- Unconditionally insert constant `(name, ci)` (shadowing any previous entry). -/
@[expose] def VEnv.addConstRaw (env : VEnv) (name : VName) (ci : VConstant) : VEnv :=
  { env with constants := fun n => if n = name then some ci else env.constants n }

/-- Insert constant `(name, ci)` if `name` is not already declared. -/
@[expose] def VEnv.addConst (env : VEnv) (name : VName) (ci : VConstant) : Option VEnv :=
  if (env.constants name).isSome then none
  else some (env.addConstRaw name ci)

/-- Adjoin a single closed definitional-equality rule `df`. -/
@[expose] def VEnv.addDefEq (env : VEnv) (df : VDefEq) : VEnv :=
  { env with defeqs := fun d => env.defeqs d ∨ d = df }

/-- Adjoin a predicate of closed definitional-equality rules `dfs`. -/
@[expose] def VEnv.addDefEqs (env : VEnv) (dfs : VDefEq → Prop) : VEnv :=
  { env with defeqs := fun d => env.defeqs d ∨ dfs d }

/-- Adjoin a finite list of closed definitional-equality rules. -/
@[expose] def VEnv.addDefEqList (env : VEnv) (dfs : List VDefEq) : VEnv :=
  { env with defeqs := fun d => env.defeqs d ∨ d ∈ dfs }

/-- Environment extension preorder: `e2` preserves all constants and defeqs of `e1`. -/
@[expose] def VEnv.LE (e1 e2 : VEnv) : Prop :=
  (∀ n ci, e1.constants n = some ci → e2.constants n = some ci) ∧
  (∀ df, e1.defeqs df → e2.defeqs df)

/-- Closedness invariant: every constant type and every defeq term in `env` is closed (`ClosedN 0`)
and universe-level well-formed at its declared `uvars`. -/
@[expose] def VEnv.Closed (env : VEnv) : Prop :=
  (∀ c ci, env.constants c = some ci → ci.type.WF ci.uvars 0) ∧
  (∀ df, env.defeqs df →
    df.lhs.WF df.uvars 0 ∧ df.rhs.WF df.uvars 0 ∧ df.type.WF df.uvars 0)

/-- De Bruijn context lookup: `VLookup Γ i T` holds when variable `i` in `Γ` has lifted type `T`. -/
inductive VLookup : List VExpr → Nat → VExpr → Prop where
  | zero {Γ : List VExpr} {A : VExpr} :
      VLookup (A :: Γ) 0 (A.liftN 1 0)
  | succ {Γ : List VExpr} {A B : VExpr} {i : Nat} :
      VLookup Γ i B →
      VLookup (A :: Γ) (i + 1) (B.liftN 1 0)

/-- Compact 13-rule declarative CIC typing and definitional-equality judgment
`env; U; Γ ⊢ e1 ≡ e2 : A`. -/
inductive VEnv.IsDefEq (env : VEnv) (U : Nat) :
    List VExpr → VExpr → VExpr → VExpr → Prop where
  | bvar {Γ : List VExpr} {i : Nat} {A : VExpr} :
      VLookup Γ i A →
      VEnv.IsDefEq env U Γ (.bvar i) (.bvar i) A
  | symm {Γ : List VExpr} {e1 e2 A : VExpr} :
      VEnv.IsDefEq env U Γ e1 e2 A →
      VEnv.IsDefEq env U Γ e2 e1 A
  | trans {Γ : List VExpr} {e1 e2 e3 A : VExpr} :
      VEnv.IsDefEq env U Γ e1 e2 A →
      VEnv.IsDefEq env U Γ e2 e3 A →
      VEnv.IsDefEq env U Γ e1 e3 A
  | sortDF {Γ : List VExpr} {l1 l2 : VLevel} :
      l1.WF U → l2.WF U → l1.Equiv l2 →
      VEnv.IsDefEq env U Γ (.sort l1) (.sort l2) (.sort (.succ l1))
  | constDF {Γ : List VExpr} {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel} :
      env.constants c = some ci →
      ls1.length = ci.uvars →
      ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) →
      (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      VEnv.IsDefEq env U Γ (.const c ls1) (.const c ls2) (ci.type.instL ls1)
  | appDF {Γ : List VExpr} {f1 f2 a1 a2 A B : VExpr} :
      VEnv.IsDefEq env U Γ f1 f2 (.forallE A B) →
      VEnv.IsDefEq env U Γ a1 a2 A →
      VEnv.IsDefEq env U Γ (.app f1 a1) (.app f2 a2) (B.inst a1 0)
  | lamDF {Γ : List VExpr} {A1 A2 b1 b2 B : VExpr} {u : VLevel} :
      VEnv.IsDefEq env U Γ A1 A2 (.sort u) →
      VEnv.IsDefEq env U (A1 :: Γ) b1 b2 B →
      VEnv.IsDefEq env U Γ (.lam A1 b1) (.lam A2 b2) (.forallE A1 B)
  | forallEDF {Γ : List VExpr} {A1 A2 B1 B2 : VExpr} {u v : VLevel} :
      VEnv.IsDefEq env U Γ A1 A2 (.sort u) →
      VEnv.IsDefEq env U (A1 :: Γ) B1 B2 (.sort v) →
      VEnv.IsDefEq env U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort (.imax u v))
  | defeq {Γ : List VExpr} {e1 e2 A B : VExpr} {u : VLevel} :
      VEnv.IsDefEq env U Γ A B (.sort u) →
      VEnv.IsDefEq env U Γ e1 e2 A →
      VEnv.IsDefEq env U Γ e1 e2 B
  | beta {Γ : List VExpr} {A b a B : VExpr} {u : VLevel} :
      VEnv.IsDefEq env U Γ A A (.sort u) →
      VEnv.IsDefEq env U (A :: Γ) b b B →
      VEnv.IsDefEq env U Γ a a A →
      VEnv.IsDefEq env U Γ (.app (.lam A b) a) (b.inst a 0) (B.inst a 0)
  | eta {Γ : List VExpr} {f A B : VExpr} {u : VLevel} :
      VEnv.IsDefEq env U Γ f f (.forallE A B) →
      VEnv.IsDefEq env U Γ A A (.sort u) →
      VEnv.IsDefEq env U Γ (.lam A (.app (f.liftN 1 0) (.bvar 0))) f (.forallE A B)
  | proofIrrel {Γ : List VExpr} {p h1 h2 : VExpr} :
      VEnv.IsDefEq env U Γ p p (.sort .zero) →
      VEnv.IsDefEq env U Γ h1 h1 p →
      VEnv.IsDefEq env U Γ h2 h2 p →
      VEnv.IsDefEq env U Γ h1 h2 p
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      env.defeqs df →
      ls.length = df.uvars →
      (∀ l ∈ ls, l.WF U) →
      VEnv.IsDefEq env U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

/-- Typing judgment `env; U; Γ ⊢ e : A`, defined as reflexive `VEnv.IsDefEq`. -/
@[expose] def VEnv.HasType (env : VEnv) (U : Nat) (Γ : List VExpr) (e A : VExpr) : Prop :=
  env.IsDefEq U Γ e e A

/-- Typehood judgment `env; U; Γ ⊢ A : Sort u` for some `u`. -/
@[expose] def VEnv.IsType (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) : Prop :=
  ∃ u : VLevel, env.HasType U Γ A (.sort u)

/-- Well-formedness of a dependent telescope `tele` extending context `Γ`. -/
inductive VTelescopeWF (env : VEnv) (U : Nat) : List VExpr → List VExpr → Prop where
  | nil {Γ : List VExpr} : VTelescopeWF env U Γ []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} {rest : List VExpr} :
      env.HasType U Γ A (.sort u) →
      VTelescopeWF env U (A :: Γ) rest →
      VTelescopeWF env U Γ (A :: rest)

/-- Well-formedness of a de Bruijn local context `Γ`. -/
inductive VEnv.CtxWF (env : VEnv) (U : Nat) : List VExpr → Prop where
  | nil : VEnv.CtxWF env U []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} :
      VEnv.CtxWF env U Γ →
      env.HasType U Γ A (.sort u) →
      VEnv.CtxWF env U (A :: Γ)

/-! ## Basic `VEnv.LE` & `VEnv.Closed` Lemmas -/

theorem VEnv.le_refl (env : VEnv) : env.LE env :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem VEnv.le_trans {e1 e2 e3 : VEnv} (h12 : e1.LE e2) (h23 : e2.LE e3) : e1.LE e3 :=
  ⟨fun n ci h => h23.1 n ci (h12.1 n ci h), fun df h => h23.2 df (h12.2 df h)⟩

theorem VEnv.le_addConstRaw {env : VEnv} {name : VName} {ci : VConstant}
    (hfresh : env.constants name = none) : env.LE (env.addConstRaw name ci) := by
  refine ⟨fun n c hc => ?_, fun _ hd => hd⟩
  simp only [addConstRaw]
  split
  · next heq =>
    subst heq
    rw [hfresh] at hc
    cases hc
  · exact hc

theorem VEnv.le_addDefEq (env : VEnv) (df : VDefEq) : env.LE (env.addDefEq df) :=
  ⟨fun _ _ h => h, fun _ h => Or.inl h⟩

theorem VEnv.le_addDefEqList (env : VEnv) (dfs : List VDefEq) :
    env.LE (env.addDefEqList dfs) :=
  ⟨fun _ _ h => h, fun _ h => Or.inl h⟩

theorem VEnv.closed_empty : VEnv.empty.Closed := by
  refine ⟨fun _ _ h => ?_, fun _ h => False.elim h⟩
  cases h

theorem VEnv.closed_addConstRaw {env : VEnv} {name : VName} {ci : VConstant}
    (hcl : env.Closed) (hwf : ci.type.WF ci.uvars 0) :
    (env.addConstRaw name ci).Closed := by
  refine ⟨fun c ci' hc => ?_, hcl.2⟩
  simp only [addConstRaw] at hc
  split at hc
  · cases hc; exact hwf
  · exact hcl.1 c ci' hc

theorem VEnv.closed_addDefEq {env : VEnv} {df : VDefEq}
    (hcl : env.Closed)
    (hl : df.lhs.WF df.uvars 0) (hr : df.rhs.WF df.uvars 0) (ht : df.type.WF df.uvars 0) :
    (env.addDefEq df).Closed := by
  refine ⟨hcl.1, fun d hd => ?_⟩
  rcases hd with hd | rfl
  · exact hcl.2 d hd
  · exact ⟨hl, hr, ht⟩

theorem VEnv.closed_addDefEqList {env : VEnv} {dfs : List VDefEq}
    (hcl : env.Closed)
    (hlist : ∀ df ∈ dfs, df.lhs.WF df.uvars 0 ∧ df.rhs.WF df.uvars 0 ∧ df.type.WF df.uvars 0) :
    (env.addDefEqList dfs).Closed := by
  refine ⟨hcl.1, fun d hd => ?_⟩
  rcases hd with hd | hmem
  · exact hcl.2 d hd
  · exact hlist d hmem

theorem VLookup.iff_getElem? (Γ : List VExpr) (i : Nat) (T : VExpr) :
    VLookup Γ i T ↔ ∃ A, Γ[i]? = some A ∧ T = A.liftN (i + 1) 0 := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨_, rfl, rfl⟩
    | succ _ ih =>
      obtain ⟨A, hget, rfl⟩ := ih
      refine ⟨A, hget, ?_⟩
      exact VExpr.liftN_liftN_same A _ 1 0
  · rintro ⟨A, hget, rfl⟩
    induction Γ generalizing i with
    | nil => cases hget
    | cons hd tl ih =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact .zero
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget
        have hrec := ih j hget
        have hlift : A.liftN (j + 1 + 1) 0 = (A.liftN (j + 1) 0).liftN 1 0 :=
          (VExpr.liftN_liftN_same A (j + 1) 1 0).symm
        rw [hlift]
        exact .succ hrec

end

end LeanQbe.T.Examples.LeanKernel.Spec
