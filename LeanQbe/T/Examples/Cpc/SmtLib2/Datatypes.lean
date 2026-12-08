/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import Init.Omega

/-!
# SMT-LIB 2.6 Algebraic Datatypes & Signature Extension (`Cpc.SmtLib2.Datatypes`)

Pure L0 semantic foundation (`<= std3`, arch-free, zero C0/Proof imports) shared between `Cpc`
and `Sundance`:
1. `argsValGet`, `castSortVal`, `castFunVal`.
2. Algebraic datatype declarations (`DtCtorDecl`, `DtDecl`), canonical tester (`isCtorVal`),
   proper subterm relation (`DtDirectSubterm`, `DtSubtermChain`), and SMT-LIB 2.6 model axioms
   (`DtModelAxioms`: exhaustiveness, injectivity, disjointness, selector collapse, rank acyclicity).
3. Signature & model extension (`extendSig`, `extendModel`) for `CERT.SYMX` and Skolemization.
4. Core `<= std3` theorems: `dtSubtermChain_rank_lt`, `dtSubtermChain_irrefl`,
   `extendModel_symApply_orig`, `dtModelAxioms_nil`, `skolem_choice_exists`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## 1. `ArgsVal` Indexing & Algebraic Datatype Semantics (`DtDecl`, `DtModelAxioms`) -/

/-- Extract the `j`-th argument from a heterogeneous `ArgsVal` tuple. -/
def argsValGet {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → ArgsVal R U D dom → (j : Fin dom.length) →
    Value R U D (dom.get j)
  | _ :: _, .cons x _,  ⟨0, _⟩     => x
  | _ :: _, .cons _ xs, ⟨j + 1, h⟩ => argsValGet xs ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Semantic algebraic datatype constructor declaration (`ctorSym` + positional `selSyms`). -/
structure DtCtorDecl where
  ctorSym : Nat
  selSyms : List Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Semantic algebraic datatype declaration for sort `SmtSort.dt dtId`. -/
structure DtDecl where
  dtId  : Nat
  ctors : List DtCtorDecl
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Cast a typed semantic value across a sort equality `σ₁ = σ₂`. -/
def castSortVal {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (x : M.Val σ₁) : M.Val σ₂ :=
  h ▸ x

/-- Canonical tester predicate `((_ is ctorSym) x)` for `x : M.D dtId`:
holds iff `x` equals `ctorSym(args)` for some well-typed argument tuple `args`. -/
def isCtorVal {sig : Sig} (M : Model sig) (dtId : Nat) (ctorSym : Nat)
    (x : M.D dtId) : Prop :=
  ∃ (hc : ctorSym < sig.funs.length)
    (hret : (sig.funs.get ⟨ctorSym, hc⟩).ret = .dt dtId)
    (args : M.Args (sig.funs.get ⟨ctorSym, hc⟩).args),
    castSortVal hret (M.symApply ⟨ctorSym, hc⟩ args) = x

/-- One direct proper constructor subterm step `sub ≺_dt parent` across datatype sorts. -/
def DtDirectSubterm {sig : Sig} (M : Model sig) (dts : List DtDecl)
    (sub parent : Σ id : Nat, M.D id) : Prop :=
  ∃ d ∈ dts, d.dtId = parent.1 ∧
    ∃ c ∈ d.ctors,
      ∃ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt parent.1)
        (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args)
        (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
        (harg : (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j = .dt sub.1),
        (castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args) = parent.2) ∧
        (castSortVal harg (argsValGet args j) = sub.2)

/-- Nonempty transitive proper subterm chain `x ≺⁺ y` (used for `StepOp.dtCycle`). -/
inductive DtSubtermChain {sig : Sig} (M : Model sig) (dts : List DtDecl) :
    (Σ id : Nat, M.D id) → (Σ id : Nat, M.D id) → Prop where
  | single {x y} : DtDirectSubterm M dts x y → DtSubtermChain M dts x y
  | step {x y z} : DtDirectSubterm M dts x y → DtSubtermChain M dts y z →
      DtSubtermChain M dts x z

/-- SMT-LIB 2.6 algebraic datatype model axioms for `dts` in model `M`:
1. Exhaustiveness (`dtSplit` / `dtTesterSplit`),
2. Constructor injectivity (`dtInjective`),
3. Constructor disjointness (`dtClash`),
4. Selector-over-constructor collapse (`dtCollapseSelector`),
5. Strict `Nat`-valued rank witness guaranteeing well-founded acyclicity (`dtCycle`). -/
structure DtModelAxioms (sig : Sig) (dts : List DtDecl) (M : Model sig) : Prop where
  exhaustive :
    ∀ d ∈ dts, ∀ x : M.D d.dtId, ∃ c ∈ d.ctors, isCtorVal M d.dtId c.ctorSym x
  injective :
    ∀ d ∈ dts, ∀ c ∈ d.ctors,
      ∀ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
        (a₁ a₂ : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args),
        castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₁) =
          castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₂) →
        a₁ = a₂
  disjoint :
    ∀ d ∈ dts, ∀ c₁ ∈ d.ctors, ∀ c₂ ∈ d.ctors, c₁.ctorSym ≠ c₂.ctorSym →
      ∀ (hc₁ : c₁.ctorSym < sig.funs.length)
        (hr₁ : (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).ret = .dt d.dtId)
        (a₁ : M.Args (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).args)
        (hc₂ : c₂.ctorSym < sig.funs.length)
        (hr₂ : (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).ret = .dt d.dtId)
        (a₂ : M.Args (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).args),
        castSortVal hr₁ (M.symApply ⟨c₁.ctorSym, hc₁⟩ a₁) ≠
          castSortVal hr₂ (M.symApply ⟨c₂.ctorSym, hc₂⟩ a₂)
  selector :
    ∀ d ∈ dts, ∀ c ∈ d.ctors,
      ∀ (hc : c.ctorSym < sig.funs.length)
        (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
        (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
        (selSym : Nat),
        c.selSyms[j.val]? = some selSym →
        ∀ (hsel : selSym < sig.funs.length)
          (hdom : (sig.funs.get ⟨selSym, hsel⟩).args = [.dt d.dtId])
          (hcod : (sig.funs.get ⟨selSym, hsel⟩).ret = (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j)
          (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args),
          castSortVal hcod (M.symApply ⟨selSym, hsel⟩
            (hdom ▸ ArgsVal.cons (castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args))
              ArgsVal.nil)) =
            argsValGet args j
  acyclic :
    ∃ rank : (id : Nat) → M.D id → Nat,
      ∀ x y, DtDirectSubterm M dts x y → rank x.1 x.2 < rank y.1 y.2

/-! ## 2. Signature & Model Extension (for `CERT.SYMX` & Skolemization) -/

/-- Append extra function symbols `extraFuns` to signature `sig`. -/
def extendSig (sig : Sig) (extraFuns : List FunSig) : Sig :=
  { sig with funs := sig.funs ++ extraFuns }

/-- Cast a `FunVal` across a `FunSig` equality. -/
def castFunVal {R : Type} {U D : Nat → Type} {f₁ f₂ : FunSig}
    (h : f₁ = f₂) (v : FunVal R U D f₁.args f₁.ret) : FunVal R U D f₂.args f₂.ret :=
  h ▸ v

/-- Extend model `M : Model sig` with interpretations `extraSyms` for `extraFuns`,
leaving `R`, `U`, `D`, `divZ`, `modZ`, `divR`, and all original `sig.funs` untouched. -/
def extendModel {sig : Sig} (M : Model sig) (extraFuns : List FunSig)
    (extraSyms : (j : Fin extraFuns.length) →
      FunVal M.R M.U M.D (extraFuns.get j).args (extraFuns.get j).ret) :
    Model (extendSig sig extraFuns) where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    if h : i.val < sig.funs.length then
      have hget : sig.funs.get ⟨i.val, h⟩ = (extendSig sig extraFuns).funs.get i := by
        simp only [extendSig, List.get_eq_getElem]
        exact (List.getElem_append_left h).symm
      castFunVal hget (M.sym ⟨i.val, h⟩)
    else
      have hj : i.val - sig.funs.length < extraFuns.length := by
        have hi := i.isLt
        simp only [extendSig, List.length_append] at hi
        omega
      have hget : extraFuns.get ⟨i.val - sig.funs.length, hj⟩ =
          (extendSig sig extraFuns).funs.get i := by
        simp only [extendSig, List.get_eq_getElem]
        exact (List.getElem_append_right (Nat.le_of_not_lt h)).symm
      castFunVal hget (extraSyms ⟨i.val - sig.funs.length, hj⟩)
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

end

/-! ## 3. Core Datatype & Skolem Theorems (`<= std3`) -/

/-- Along any nonempty DT subterm chain `x ≺⁺ y`, the rank strictly decreases. -/
public protected theorem dtSubtermChain_rank_lt {sig : Sig} {dts : List DtDecl} {M : Model sig}
    {rank : (id : Nat) → M.D id → Nat}
    (hrank : ∀ a b, DtDirectSubterm M dts a b → rank a.1 a.2 < rank b.1 b.2)
    {x y : Σ id : Nat, M.D id} (hc : DtSubtermChain M dts x y) :
    rank x.1 x.2 < rank y.1 y.2 := by
  induction hc with
  | single h => exact hrank _ _ h
  | step h _ ih => exact Nat.lt_trans (hrank _ _ h) ih

/-- **Algebraic Datatype Acyclicity (`StepOp.dtCycle`):**
No datatype value can be a proper constructor subterm of itself under `DtModelAxioms`. -/
public protected theorem dtSubtermChain_irrefl {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) (x : Σ id : Nat, M.D id) :
    ¬ DtSubtermChain M dts x x := by
  intro hc
  rcases hdt.acyclic with ⟨rank, hrank⟩
  exact Nat.lt_irrefl _ (SmtLib2.dtSubtermChain_rank_lt hrank hc)

private theorem castFunVal_apply {R : Type} {U D : Nat → Type} {f₁ f₂ : FunSig}
    (h : f₁ = f₂) (fn : FunVal R U D f₁.args f₁.ret) (args : ArgsVal R U D f₁.args) :
    FunVal.apply (castFunVal h fn) (h ▸ args) =
      (congrArg FunSig.ret h) ▸ FunVal.apply fn args := by
  cases h
  rfl

/-- Extending `M : Model sig` with extra symbols leaves every original `sig` symbol unchanged. -/
public protected theorem extendModel_symApply_orig {sig : Sig} (M : Model sig)
    (extraFuns : List FunSig)
    (extraSyms : (j : Fin extraFuns.length) →
      FunVal M.R M.U M.D (extraFuns.get j).args (extraFuns.get j).ret)
    (i : Fin sig.funs.length)
    (args : M.Args (sig.funs.get i).args) :
    have hi : i.val < (extendSig sig extraFuns).funs.length := by
      simp [extendSig]; omega
    have hget : sig.funs.get i = (extendSig sig extraFuns).funs.get ⟨i.val, hi⟩ := by
      simp only [extendSig, List.get_eq_getElem]
      exact (List.getElem_append_left i.isLt).symm
    (extendModel M extraFuns extraSyms).symApply ⟨i.val, hi⟩ (hget ▸ args) =
      castSortVal (congrArg FunSig.ret hget) (M.symApply i args) := by
  intro hi hget
  unfold Model.symApply extendModel castSortVal
  dsimp only
  split
  · exact castFunVal_apply hget (M.sym i) args
  · rename_i hge
    exact (hge i.isLt).elim

/-- `DtModelAxioms` is trivially satisfied when no datatypes are declared (`dts = []`). -/
public protected theorem dtModelAxioms_nil (sig : Sig) (M : Model sig) :
    DtModelAxioms sig [] M where
  exhaustive := fun _ hd => by cases hd
  injective := fun _ hd => by cases hd
  disjoint := fun _ hd => by cases hd
  selector := fun _ hd => by cases hd
  acyclic := ⟨fun _ _ => 0, fun _ _ ⟨_, hd, _⟩ => by cases hd⟩

/-- Classical Skolem choice witness: for any `P : A → B → Prop` and nonempty `B`, there is
a Skolem function `sk : A → B` realizing `∃ y, P x y` whenever it holds (`<= std3`). -/
public protected theorem skolem_choice_exists {A B : Type} (hB : Nonempty B) (P : A → B → Prop) :
    ∃ sk : A → B, ∀ x : A, (∃ y : B, P x y) → P x (sk x) := by
  refine ⟨fun x => @Classical.epsilon B hB (P x), fun x hx => ?_⟩
  exact @Classical.epsilon_spec B (P x) hx

end LeanQbe.T.Examples.Cpc.SmtLib2
