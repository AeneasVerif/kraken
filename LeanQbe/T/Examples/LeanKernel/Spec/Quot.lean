/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv

/-!
# Quotient Primitive Specification (`LeanKernel/Spec/Quot`)

Exact Layer 1A declarative specification of Lean 4's quotient module matching
`src/kernel/quot.cpp` and `src/kernel/quot.h`:
- `Eq` and `Eq.refl` expected types & `QuotPrecond`,
- The 4 `VConstant`s (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`),
- The 2 closed `VDefEq` computation rules (`Quot.lift` and `Quot.ind` on `Quot.mk`),
- `VEnv.addQuot`, `QuotInitialized`, plus closedness & monotonicity theorems (`0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Expected type of `Eq.{u} : ∀ (α : Sort u) (a b : α), Prop`. -/
@[expose] def vEqType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0)
      (.forallE (.bvar 1) (.sort .zero)))

/-- Expected type of `Eq.refl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α a a`. -/
@[expose] def vEqReflType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0)
      (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]))

/-- Helper relation type `α → α → Prop` at binder depth 1 (where `α = .bvar 0`). -/
@[expose] def vQuotRelTy : VExpr :=
  .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))

/-- Type of `Quot.{u} : ∀ {α : Sort u} (r : α → α → Prop), Sort u`. -/
@[expose] def vQuotType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy (.sort (.param 0)))

/-- Type of `Quot.mk.{u} : ∀ {α : Sort u} (r : α → α → Prop) (a : α), Quot.{u} α r`. -/
@[expose] def vQuotMkType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy
      (.forallE (.bvar 1)
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1])))

/-- Sanity hypothesis `(∀ a b : α, r a b → Eq.{v} β (f a) (f b))` for `Quot.lift` at depth 4
(`[f=0, β=1, r=2, α=3]`). -/
@[expose] def vQuotLiftSanity : VExpr :=
  .forallE (.bvar 3)
    (.forallE (.bvar 4)
      (.forallE (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0])
        (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)])))

/-- Type of `Quot.lift.{u, v} : ∀ {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β),
(∀ a b, r a b → f a = f b) → Quot.{u} α r → β`. -/
@[expose] def vQuotLiftType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy
      (.forallE (.sort (.param 1))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE vQuotLiftSanity
            (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
              (.bvar 3))))))

/-- Type of `Quot.ind.{u} : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop},
(∀ a : α, β (Quot.mk.{u} α r a)) → ∀ q : Quot.{u} α r, β q`. -/
@[expose] def vQuotIndType : VExpr :=
  let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  let betaTy := VExpr.forallE quotApp2 (.sort .zero)
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  let quotApp4 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy
      (.forallE betaTy
        (.forallE allQuot
          (.forallE quotApp4 (.app (.bvar 2) (.bvar 0))))))

/-- Closed `VDefEq` computation rule for `Quot.lift`:
`Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β`. -/
@[expose] def vQuotLiftDefEq : VDefEq :=
  let tele : List VExpr :=
    [ .sort (.param 0)
    , vQuotRelTy
    , .sort (.param 1)
    , .forallE (.bvar 2) (.bvar 1)
    , vQuotLiftSanity
    , .bvar 4 ]
  let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]
  let lhsBody := VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
    [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]
  let rhsBody := VExpr.app (.bvar 2) (.bvar 0)
  let tyBody := VExpr.bvar 3
  ⟨2, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody, VExpr.foralls tele tyBody⟩

/-- Closed `VDefEq` computation rule for `Quot.ind`:
`Quot.ind.{u} α r β h (Quot.mk.{u} α r a) ≡ h a : β (Quot.mk.{u} α r a)`. -/
@[expose] def vQuotIndDefEq : VDefEq :=
  let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  let betaTy := VExpr.forallE quotApp2 (.sort .zero)
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  let tele : List VExpr :=
    [ .sort (.param 0)
    , vQuotRelTy
    , betaTy
    , allQuot
    , .bvar 3 ]
  let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]
  let lhsBody := VExpr.apps (.const vNameQuotInd [.param 0])
    [.bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]
  let rhsBody := VExpr.app (.bvar 1) (.bvar 0)
  let tyBody := VExpr.app (.bvar 2) mkA
  ⟨1, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody, VExpr.foralls tele tyBody⟩

/-- Precondition matching `src/kernel/quot.cpp:check_eq_type` + freshness of all 4 `Quot` names. -/
@[expose] def QuotPrecond (env : VEnv) : Prop :=
  env.constants vNameEq = some ⟨1, vEqType⟩ ∧
  env.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
  env.constants vNameQuot = none ∧
  env.constants vNameQuotMk = none ∧
  env.constants vNameQuotLift = none ∧
  env.constants vNameQuotInd = none

/-- Predicate asserting that `env` contains all 4 `Quot` constants and both computation rules. -/
@[expose] def QuotInitialized (env : VEnv) : Prop :=
  env.constants vNameQuot = some ⟨1, vQuotType⟩ ∧
  env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ ∧
  env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ ∧
  env.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ ∧
  env.defeqs vQuotLiftDefEq ∧
  env.defeqs vQuotIndDefEq

/-- Extend `env` with the 4 `Quot` constants and 2 computation rules. -/
@[expose] def VEnv.addQuot (env : VEnv) : VEnv :=
  let e1 := env.addConstRaw vNameQuot ⟨1, vQuotType⟩
  let e2 := e1.addConstRaw vNameQuotMk ⟨1, vQuotMkType⟩
  let e3 := e2.addConstRaw vNameQuotLift ⟨2, vQuotLiftType⟩
  let e4 := e3.addConstRaw vNameQuotInd ⟨1, vQuotIndType⟩
  e4.addDefEqList [vQuotLiftDefEq, vQuotIndDefEq]

/-! ## Well-Formedness, Closedness, & Monotonicity Lemmas -/

theorem vEqType_wf : vEqType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vEqReflType_wf : vEqReflType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotType_wf : vQuotType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotMkType_wf : vQuotMkType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotLiftType_wf : vQuotLiftType.WF 2 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotIndType_wf : vQuotIndType.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotLiftDefEq_wf :
    vQuotLiftDefEq.lhs.WF 2 0 ∧ vQuotLiftDefEq.rhs.WF 2 0 ∧ vQuotLiftDefEq.type.WF 2 0 :=
  ⟨VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide)⟩

theorem vQuotIndDefEq_wf :
    vQuotIndDefEq.lhs.WF 1 0 ∧ vQuotIndDefEq.rhs.WF 1 0 ∧ vQuotIndDefEq.type.WF 1 0 :=
  ⟨VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide)⟩

theorem VEnv.le_addQuot {env : VEnv} (hp : QuotPrecond env) : env.LE env.addQuot := by
  obtain ⟨_, _, hq, hmk, hlift, hind⟩ := hp
  let e1 := env.addConstRaw vNameQuot ⟨1, vQuotType⟩
  let e2 := e1.addConstRaw vNameQuotMk ⟨1, vQuotMkType⟩
  let e3 := e2.addConstRaw vNameQuotLift ⟨2, vQuotLiftType⟩
  let e4 := e3.addConstRaw vNameQuotInd ⟨1, vQuotIndType⟩
  have h1 : env.LE e1 := VEnv.le_addConstRaw hq
  have h2 : e1.LE e2 := by
    apply VEnv.le_addConstRaw
    have hne : vNameQuotMk ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "mk" "Quot"
    simp [e1, VEnv.addConstRaw, hne, hmk]
  have h3 : e2.LE e3 := by
    apply VEnv.le_addConstRaw
    have hne1 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
    simp [e2, e1, VEnv.addConstRaw, hne1, hne2, hlift]
  have h4 : e3.LE e4 := by
    apply VEnv.le_addConstRaw
    have hne1 : vNameQuotInd ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameQuotInd ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne3 : vNameQuotInd ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "ind" "Quot"
    simp [e3, e2, e1, VEnv.addConstRaw, hne1, hne2, hne3, hind]
  exact VEnv.le_trans h1 (VEnv.le_trans h2 (VEnv.le_trans h3 (VEnv.le_trans h4
    (VEnv.le_addDefEqList e4 _))))

theorem VEnv.closed_addQuot {env : VEnv} (hcl : env.Closed) : env.addQuot.Closed := by
  apply VEnv.closed_addDefEqList
  · exact VEnv.closed_addConstRaw
      (VEnv.closed_addConstRaw
        (VEnv.closed_addConstRaw
          (VEnv.closed_addConstRaw hcl vQuotType_wf)
          vQuotMkType_wf)
        vQuotLiftType_wf)
      vQuotIndType_wf
  · intro df hdf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
    rcases hdf with rfl | rfl
    · exact vQuotLiftDefEq_wf
    · exact vQuotIndDefEq_wf

theorem VEnv.quotInitialized_addQuot (env : VEnv) : QuotInitialized env.addQuot := by
  have h1 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have h2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have h3 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have h4 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have h5 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have h6 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  refine ⟨?_, ?_, ?_, ?_, Or.inr List.mem_cons_self,
    Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · simp [addQuot, addDefEqList, addConstRaw, h1, h2, h3]
  · simp [addQuot, addDefEqList, addConstRaw, h4, h5]
  · simp [addQuot, addDefEqList, addConstRaw, h6]
  · simp [addQuot, addDefEqList, addConstRaw]

/-! ## Lean `4.38.0` Quotient Primitives (`Sort (max 1 u)`)

Upstream Lean `4.38.0` (`src/kernel/quot.cpp:63-67`) changed `Quot`'s result sort from `Sort u`
to `Sort (max 1 u)` (`{α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)`), and correspondingly
changed `Quot.sound`'s equality universe to `Eq.{max 1 u}`. These staging definitions coexist
with `vQuotType` / `VEnv.addQuot` without breaking downstream `Env/QuotProofs.lean`. -/

/-- Lean `4.38.0` (`src/kernel/quot.cpp:63-67`) type of
`Quot.{u} : ∀ {α : Sort u} (r : α → α → Prop), Sort (max 1 u)`. -/
@[expose] def vQuotType438 : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy (.sort (.max (.succ .zero) (.param 0))))

/-- Lean `4.38.0` type of `Quot.mk.{u} : ∀ {α : Sort u} (r : α → α → Prop) (a : α), Quot.{u} α r`
(identical AST to `vQuotMkType`). -/
@[expose] def vQuotMkType438 : VExpr := vQuotMkType

/-- Lean `4.38.0` type of `Quot.lift.{u, v}` (identical AST to `vQuotLiftType`). -/
@[expose] def vQuotLiftType438 : VExpr := vQuotLiftType

/-- Lean `4.38.0` type of `Quot.ind.{u}` (identical AST to `vQuotIndType`). -/
@[expose] def vQuotIndType438 : VExpr := vQuotIndType

/-- Lean `4.38.0` (`Init/Prelude.lean`) type of `Quot.sound`:
`∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Eq.{max 1 u} (Quot.{u} α r)
(Quot.mk.{u} α r a) (Quot.mk.{u} α r b)` (`uvars = 1`). -/
@[expose] def vQuotSoundType438 : VExpr :=
  let quotTy := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]
  let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2]
  let mkB := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]
  .forallE (.sort (.param 0))
    (.forallE vQuotRelTy
      (.forallE (.bvar 1)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
            (VExpr.apps (.const vNameEq [.max (.succ .zero) (.param 0)]) [quotTy, mkA, mkB])))))

/-- Predicate asserting that `env` contains all 4 Lean `4.38.0` `Quot` constants
(`Quot : ... → Sort (max 1 u)`) and both computation rules. -/
@[expose] def QuotInitialized438 (env : VEnv) : Prop :=
  env.constants vNameQuot = some ⟨1, vQuotType438⟩ ∧
  env.constants vNameQuotMk = some ⟨1, vQuotMkType438⟩ ∧
  env.constants vNameQuotLift = some ⟨2, vQuotLiftType438⟩ ∧
  env.constants vNameQuotInd = some ⟨1, vQuotIndType438⟩ ∧
  env.defeqs vQuotLiftDefEq ∧
  env.defeqs vQuotIndDefEq

/-- Extend `env` with the 4 Lean `4.38.0` `Quot` constants (`Quot : ... → Sort (max 1 u)`)
and 2 computation rules. -/
@[expose] def VEnv.addQuot438 (env : VEnv) : VEnv :=
  let e1 := env.addConstRaw vNameQuot ⟨1, vQuotType438⟩
  let e2 := e1.addConstRaw vNameQuotMk ⟨1, vQuotMkType438⟩
  let e3 := e2.addConstRaw vNameQuotLift ⟨2, vQuotLiftType438⟩
  let e4 := e3.addConstRaw vNameQuotInd ⟨1, vQuotIndType438⟩
  e4.addDefEqList [vQuotLiftDefEq, vQuotIndDefEq]

theorem vQuotType438_wf : vQuotType438.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem vQuotMkType438_wf : vQuotMkType438.WF 1 0 :=
  vQuotMkType_wf

theorem vQuotLiftType438_wf : vQuotLiftType438.WF 2 0 :=
  vQuotLiftType_wf

theorem vQuotIndType438_wf : vQuotIndType438.WF 1 0 :=
  vQuotIndType_wf

theorem vQuotSoundType438_wf : vQuotSoundType438.WF 1 0 :=
  VExpr.wf_of_wfBool (by decide)

theorem VEnv.le_addQuot438 {env : VEnv} (hp : QuotPrecond env) : env.LE env.addQuot438 := by
  obtain ⟨_, _, hq, hmk, hlift, hind⟩ := hp
  let e1 := env.addConstRaw vNameQuot ⟨1, vQuotType438⟩
  let e2 := e1.addConstRaw vNameQuotMk ⟨1, vQuotMkType438⟩
  let e3 := e2.addConstRaw vNameQuotLift ⟨2, vQuotLiftType438⟩
  let e4 := e3.addConstRaw vNameQuotInd ⟨1, vQuotIndType438⟩
  have h1 : env.LE e1 := VEnv.le_addConstRaw hq
  have h2 : e1.LE e2 := by
    apply VEnv.le_addConstRaw
    have hne : vNameQuotMk ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "mk" "Quot"
    simp [e1, VEnv.addConstRaw, hne, hmk]
  have h3 : e2.LE e3 := by
    apply VEnv.le_addConstRaw
    have hne1 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
    simp [e2, e1, VEnv.addConstRaw, hne1, hne2, hlift]
  have h4 : e3.LE e4 := by
    apply VEnv.le_addConstRaw
    have hne1 : vNameQuotInd ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameQuotInd ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne3 : vNameQuotInd ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "ind" "Quot"
    simp [e3, e2, e1, VEnv.addConstRaw, hne1, hne2, hne3, hind]
  exact VEnv.le_trans h1 (VEnv.le_trans h2 (VEnv.le_trans h3 (VEnv.le_trans h4
    (VEnv.le_addDefEqList e4 _))))

theorem VEnv.closed_addQuot438 {env : VEnv} (hcl : env.Closed) : env.addQuot438.Closed := by
  apply VEnv.closed_addDefEqList
  · exact VEnv.closed_addConstRaw
      (VEnv.closed_addConstRaw
        (VEnv.closed_addConstRaw
          (VEnv.closed_addConstRaw hcl vQuotType438_wf)
          vQuotMkType438_wf)
        vQuotLiftType438_wf)
      vQuotIndType438_wf
  · intro df hdf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
    rcases hdf with rfl | rfl
    · exact vQuotLiftDefEq_wf
    · exact vQuotIndDefEq_wf

theorem VEnv.quotInitialized438_addQuot438 (env : VEnv) : QuotInitialized438 env.addQuot438 := by
  have h1 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have h2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have h3 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have h4 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have h5 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have h6 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  refine ⟨?_, ?_, ?_, ?_, Or.inr List.mem_cons_self,
    Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · simp [addQuot438, addDefEqList, addConstRaw, h1, h2, h3]
  · simp [addQuot438, addDefEqList, addConstRaw, h4, h5]
  · simp [addQuot438, addDefEqList, addConstRaw, h6]
  · simp [addQuot438, addDefEqList, addConstRaw]

end

end LeanQbe.T.Examples.LeanKernel.Spec
