/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Quot
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive

/-!
# Pure Declarations & Environment Well-Formedness (`LeanKernel/Spec/VDecl`)

Layer 1A pure declaration stepping (`VDecl`, `VEnv.AddDecl`, `VEnv.WF`, and `VEnv.WFStd3`):
- `VDecl`: `axiom`, `def`, `thm`, `opaque`, `quot`, `induct`,
- `VEnv.AddDecl env d env'`: declarative validity of adding `d` to `env`,
- `VEnv.WF env`: inductive well-formedness of an environment built from valid `VDecl`s,
- `VEnv.WFStd3 env`: well-formedness restricted to the `<= std3` axiom basis (`propext`,
  `Quot.sound`, `Classical.choice`) with zero non-`std3` axioms and zero opaques,
- Soundness lemmas: `VEnv.AddDecl.le`, `VEnv.AddDecl.closed`, `VEnv.WF.closed`, `VEnv.WFStd3.toWF`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure Layer 1A core declaration kinds. -/
inductive VDecl where
  | ax (name : VName) (uvars : Nat) (type : VExpr)
  | defn (name : VName) (uvars : Nat) (type val : VExpr)
  | thm (name : VName) (uvars : Nat) (type val : VExpr)
  | opaq (name : VName) (uvars : Nat) (type val : VExpr)
  | quot
  | induct (d : VInductDecl)
  deriving DecidableEq, Repr

/-- Declarative single-step environment extension relation `VEnv.AddDecl env d env'`. -/
inductive VEnv.AddDecl : VEnv → VDecl → VEnv → Prop where
  | ax {env : VEnv} {name : VName} {uvars : Nat} {type : VExpr} {u : VLevel} :
      env.constants name = none →
      env.HasType uvars [] type (.sort u) →
      type.WF uvars 0 →
      VEnv.AddDecl env (.ax name uvars type)
        (env.addConstRaw name ⟨uvars, type⟩)
  | defn {env : VEnv} {name : VName} {uvars : Nat} {type val : VExpr} {u : VLevel} :
      env.constants name = none →
      env.HasType uvars [] type (.sort u) →
      env.HasType uvars [] val type →
      type.WF uvars 0 →
      val.WF uvars 0 →
      VEnv.AddDecl env (.defn name uvars type val)
        ((env.addConstRaw name ⟨uvars, type⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, type⟩)
  | thm {env : VEnv} {name : VName} {uvars : Nat} {type val : VExpr} :
      env.constants name = none →
      env.HasType uvars [] type (.sort .zero) →
      env.HasType uvars [] val type →
      type.WF uvars 0 →
      val.WF uvars 0 →
      VEnv.AddDecl env (.thm name uvars type val)
        (env.addConstRaw name ⟨uvars, type⟩)
  | opaq {env : VEnv} {name : VName} {uvars : Nat} {type val : VExpr} {u : VLevel} :
      env.constants name = none →
      env.HasType uvars [] type (.sort u) →
      env.HasType uvars [] val type →
      type.WF uvars 0 →
      val.WF uvars 0 →
      VEnv.AddDecl env (.opaq name uvars type val)
        (env.addConstRaw name ⟨uvars, type⟩)
  | quot {env : VEnv} :
      QuotPrecond env →
      VEnv.AddDecl env .quot env.addQuot
  | induct {env : VEnv} {d : VInductDecl} :
      d.WF env →
      VEnv.AddDecl env (.induct d) (d.addInduct env)

/-- Verbatim Lean `4.37.0` (`Init/Core.lean:1605`) type of `propext`:
`∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b` (`uvars = 0`). -/
@[expose] def vPropextType : VExpr :=
  .forallE (.sort .zero)
    (.forallE (.sort .zero)
      (.forallE (VExpr.apps (.const vNameIff []) [.bvar 1, .bvar 0])
        (VExpr.apps (.const vNameEq [.succ .zero]) [.sort .zero, .bvar 2, .bvar 1])))

/-- Verbatim Lean `4.38.0` (`Init/Prelude.lean`) type of `Quot.sound`:
`∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Eq.{max 1 u} (Quot.{u} α r)
(Quot.mk.{u} α r a) (Quot.mk.{u} α r b)` (`uvars = 1`). -/
@[expose] def vQuotSoundType : VExpr :=
  let quotTy := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]
  let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2]
  let mkB := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy
      (.forallE (.bvar 1)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
            (VExpr.apps (.const vNameEq [.max (.succ .zero) (.param 0)]) [quotTy, mkA, mkB])))))

/-- Verbatim Lean `4.37.0` (`Init/Prelude.lean:865`) type of `Classical.choice`:
`∀ {α : Sort u}, Nonempty.{u} α → α` (`uvars = 1`). -/
@[expose] def vClassicalChoiceType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.bvar 1))

theorem vPropextType_wf : vPropextType.WF 0 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotSoundType_wf : vQuotSoundType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vClassicalChoiceType_wf : vClassicalChoiceType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

/-- Whether a `VDecl` obeys the `<= std3` axiom-hygiene policy:
- axioms must match the exact `(name, uvars, type)` of `propext`, `Quot.sound`, or
  `Classical.choice` (rejecting spoofed signatures such as `axiom propext : False`),
- `opaque` declarations are excluded. -/
@[expose] def VDecl.IsStd3Safe : VDecl → Prop
  | .ax name uvars ty =>
    (name = vNamePropext ∧ uvars = 0 ∧ ty = vPropextType) ∨
    (name = vNameQuotSound ∧ uvars = 1 ∧ ty = vQuotSoundType) ∨
    (name = vNameClassicalChoice ∧ uvars = 1 ∧ ty = vClassicalChoiceType)
  | .defn _ _ _ _ => True
  | .thm _ _ _ _ => True
  | .opaq _ _ _ _ => False
  | .quot => True
  | .induct _ => True

/-- Inductive well-formedness of a `VEnv` constructed from a finite chain of valid `VDecl`s. -/
inductive VEnv.WF : VEnv → Prop where
  | empty : VEnv.WF VEnv.empty
  | decl {env env' : VEnv} {d : VDecl} :
      VEnv.WF env →
      VEnv.AddDecl env d env' →
      VEnv.WF env'

/-- Inductive `<= std3` well-formedness of a `VEnv` (no non-`std3` axioms, no opaques). -/
inductive VEnv.WFStd3 : VEnv → Prop where
  | empty : VEnv.WFStd3 VEnv.empty
  | decl {env env' : VEnv} {d : VDecl} :
      VEnv.WFStd3 env →
      d.IsStd3Safe →
      VEnv.AddDecl env d env' →
      VEnv.WFStd3 env'

/-! ## Structural Properties of `AddDecl`, `WF`, & `WFStd3` -/

theorem VEnv.AddDecl.le {env env' : VEnv} {d : VDecl} (h : VEnv.AddDecl env d env') :
    env.LE env' := by
  cases h with
  | ax hfresh _ _ => exact VEnv.le_addConstRaw hfresh
  | defn hfresh _ _ _ _ =>
    exact VEnv.le_trans (VEnv.le_addConstRaw hfresh) (VEnv.le_addDefEq _ _)
  | thm hfresh _ _ _ _ => exact VEnv.le_addConstRaw hfresh
  | opaq hfresh _ _ _ _ => exact VEnv.le_addConstRaw hfresh
  | quot hp => exact VEnv.le_addQuot hp
  | induct hwf => exact VInductDecl.le_addInduct hwf

theorem VEnv.AddDecl.closed {env env' : VEnv} {d : VDecl}
    (hcl : env.Closed) (h : VEnv.AddDecl env d env') : env'.Closed := by
  cases h with
  | ax _ _ htwf => exact VEnv.closed_addConstRaw hcl htwf
  | defn _ _ _ htwf hvwf =>
    apply VEnv.closed_addDefEq (VEnv.closed_addConstRaw hcl htwf)
    · exact ⟨VLevel.params_wf _, trivial⟩
    · exact hvwf
    · exact htwf
  | thm _ _ _ htwf _ => exact VEnv.closed_addConstRaw hcl htwf
  | opaq _ _ _ htwf _ => exact VEnv.closed_addConstRaw hcl htwf
  | quot _ => exact VEnv.closed_addQuot hcl
  | induct hwf => exact VInductDecl.closed_addInduct hcl hwf

theorem VEnv.WF.closed {env : VEnv} (hwf : env.WF) : env.Closed := by
  induction hwf with
  | empty => exact VEnv.closed_empty
  | decl _ hadd ih => exact hadd.closed ih

theorem VEnv.WFStd3.toWF {env : VEnv} (hwf : env.WFStd3) : env.WF := by
  induction hwf with
  | empty => exact .empty
  | decl _ _ hadd ih => exact .decl ih hadd

theorem VEnv.WFStd3.closed {env : VEnv} (hwf : env.WFStd3) : env.Closed :=
  hwf.toWF.closed

end

end LeanQbe.T.Examples.LeanKernel.Spec
