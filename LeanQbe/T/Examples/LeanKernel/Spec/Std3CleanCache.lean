/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
meta import LeanQbe.T.Native.Std3Guard

/-!
# Per-Definition Incremental & `.olean` `std3Clean` Caching Theory (`Spec/Std3CleanCache`)

Zero-ISA (`0` X64/Amd64/Arm64/AArch64 imports), `0` `import Lean`, `<= std3`, `0` `sorry`:
1. Executable `std3`-safety & direct-dep checkers (`Bool ↔ Prop` parity with `TypeChecker.Spec`),
2. Core invariant `Std3CleanInv`, path-induction (`std3CleanInv_reaches_safe`), and $O(|h|)$
   direct-dep ProofGate (`std3CleanInv_direct_implies_LkExprClosedStd3`),
3. Incremental `add_decl` preservation (`check == 1` monotonic single decls forbidding cycles,
   atomic mutual-inductive blocks `B`, atomic 4-const `Quot` block) vs fail-closed `check == 0`
   overwrite & attach/detach invalidation (`cleanValid := false`, `pinsVerified := false`),
4. Monotonic `EnvPinned` preservation (`LkPinTableMatches`, `LkEnvPinnedOn`, `LkEnvPinnedForLqb0`),
5. Top-level `const` proof fast-path soundness (`const_proof_fastpath_sound_{bounded,unbounded}`,
   `lkConstFastPathGate{B8,}` → `lkTrSubEnvGate{B8,}` → `LkWhnfAccelTopSpec`),
6. `.olean` persistence: Mode 3A (`moduleDag_preserves_Std3CleanInv`) & Mode 3B zero-trust linear
   hint verifier (`verifyModuleCleanHints_sound`, fail-closed on pruned bodies & `defn`/`thm`
   cycles).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest

public section

/-! ## 1. Executable `std3`-Safety & Direct-Dep Checkers (`Bool ↔ Prop` Parity) -/

/-- All direct constant-name dependencies of `ci` (metadata names + expression constants). -/
@[expose] def lkConstInfoDirectDeps (ci : LkConstInfo) : List LkName :=
  lkConstInfoDirectNames ci ++ (lkConstInfoDeclExprs ci).flatMap lkExprConsts

theorem mem_lkConstInfoDirectDeps_iff (ci : LkConstInfo) (d : LkName) :
    d ∈ lkConstInfoDirectDeps ci ↔
      d ∈ lkConstInfoDirectNames ci ∨ ∃ e ∈ lkConstInfoDeclExprs ci, d ∈ lkExprConsts e := by
  simp [lkConstInfoDirectDeps, List.mem_append, List.mem_flatMap]

theorem lkConstStep_iff_directDeps (env : LkEnv) (nm d : LkName) :
    LkConstStep env nm d ↔
      ∃ ci : LkConstInfo, env.find? nm = some ci ∧ d ∈ lkConstInfoDirectDeps ci :=
  ⟨fun ⟨ci, hf, hd⟩ => ⟨ci, hf, (mem_lkConstInfoDirectDeps_iff ci d).mpr hd⟩,
   fun ⟨ci, hf, hd⟩ => ⟨ci, hf, (mem_lkConstInfoDirectDeps_iff ci d).mp hd⟩⟩

/-- Executable whitelist check for `{Quot, Quot.mk, Quot.lift, Quot.ind}`. -/
@[expose] def lkNameIsQuotPrimitiveBool (nm : LkName) : Bool :=
  nm == lkStrName1 "Quot" || nm == lkStrName2 "Quot" "mk" ||
  nm == lkStrName2 "Quot" "lift" || nm == lkStrName2 "Quot" "ind"

theorem lkNameIsQuotPrimitiveBool_iff (nm : LkName) :
    lkNameIsQuotPrimitiveBool nm = true ↔ lkNameIsQuotPrimitive nm := by
  simp [lkNameIsQuotPrimitiveBool, lkNameIsQuotPrimitive, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Executable canonical `Quot` name/kind matcher. -/
@[expose] def lkQuotNameMatchesKindBool (nm : LkName) (k : LkQuotKind) : Bool :=
  (nm == lkStrName1 "Quot" && k == .type) || (nm == lkStrName2 "Quot" "mk" && k == .ctor) ||
  (nm == lkStrName2 "Quot" "lift" && k == .lift) || (nm == lkStrName2 "Quot" "ind" && k == .ind)

theorem lkQuotNameMatchesKindBool_iff (nm : LkName) (k : LkQuotKind) :
    lkQuotNameMatchesKindBool nm k = true ↔ lkQuotNameMatchesKind nm k := by
  simp [lkQuotNameMatchesKindBool, lkQuotNameMatchesKind, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, or_assoc]

/-- Canonical `propext` type template (alpha-invariant under `LkExpr.eqv`). -/
@[expose] def lkCanonPropextType : LkExpr :=
  .forallE .anonymous (.sort .zero) (.forallE .anonymous (.sort .zero)
    (.forallE .anonymous (lkMkAppSpine (.const (lkStrName1 "Iff") []) [.bvar 1, .bvar 0])
      (lkMkAppSpine (.const (lkStrName1 "Eq") [.succ .zero]) [.sort .zero, .bvar 2, .bvar 1])
      .default) .default) .default

/-- Canonical `Quot.sound` type template for universe param `u` and `Eq` level `eqLvl`. -/
@[expose] def lkCanonQuotSoundType (u : LkName) (eqLvl : LkLevel) : LkExpr :=
  let rTy := .forallE .anonymous (.bvar 0)
    (.forallE .anonymous (.bvar 1) (.sort .zero) .default) .default
  let qTy := lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3]
  let mkA := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 2]
  let mkB := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 1]
  .forallE .anonymous (.sort (.param u)) (.forallE .anonymous rTy (.forallE .anonymous (.bvar 1)
    (.forallE .anonymous (.bvar 2) (.forallE .anonymous
      (lkMkAppSpine (.bvar 2) [.bvar 1, .bvar 0])
      (lkMkAppSpine (.const (lkStrName1 "Eq") [eqLvl]) [qTy, mkA, mkB]) .default)
    .default) .default) .default) .default

/-- Canonical `Classical.choice` type template for universe param `u`. -/
@[expose] def lkCanonClassicalChoiceType (u : LkName) : LkExpr :=
  .forallE .anonymous (.sort (.param u))
    (.forallE .anonymous (.app (.const (lkStrName1 "Nonempty") [.param u]) (.bvar 0))
      (.bvar 1) .default) .default

private theorem lkExpr_eqv_bvar_eq {i : Nat} {e : LkExpr} (h : e.eqv (.bvar i) = true) :
    e = .bvar i := by cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; rw [h]

private theorem lkExpr_eqv_sort_eq {u : LkLevel} {e : LkExpr} (h : e.eqv (.sort u) = true) :
    e = .sort u := by cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; rw [h]

private theorem lkExpr_eqv_const_eq {nm : LkName} {us : List LkLevel} {e : LkExpr}
    (h : e.eqv (.const nm us) = true) : e = .const nm us := by
  cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; rw [h.1, h.2]

private theorem lkExpr_eqv_lit_eq {l : LkLiteral} {e : LkExpr} (h : e.eqv (.lit l) = true) :
    e = .lit l := by cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; rw [h]

private theorem lkExpr_eqv_app_inv {f a e : LkExpr} (h : e.eqv (.app f a) = true) :
    ∃ f0 a0, e = .app f0 a0 ∧ f0.eqv f = true ∧ a0.eqv a = true := by
  cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ⟨_, _, rfl, h.1, h.2⟩

private theorem lkExpr_eqv_forallE_inv {n : LkName} {t b : LkExpr} {bi : LkBinderInfo} {e : LkExpr}
    (h : e.eqv (.forallE n t b bi) = true) :
    ∃ n0 t0 b0 bi0, e = .forallE n0 t0 b0 bi0 ∧ t0.eqv t = true ∧ b0.eqv b = true := by
  cases e <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ⟨_, _, _, _, rfl, h.1, h.2⟩

private theorem lkExpr_eqv_app2_eq {c1 c2 c3 e : LkExpr}
    (h1 : ∀ x, x.eqv c1 = true → x = c1) (h2 : ∀ x, x.eqv c2 = true → x = c2)
    (h3 : ∀ x, x.eqv c3 = true → x = c3) (he : e.eqv (.app (.app c1 c2) c3) = true) :
    e = .app (.app c1 c2) c3 := by
  obtain ⟨_, _, rfl, hf1, ha2⟩ := lkExpr_eqv_app_inv he
  obtain ⟨_, _, rfl, hf2, ha1⟩ := lkExpr_eqv_app_inv hf1
  rw [h1 _ hf2, h2 _ ha1, h3 _ ha2]

private theorem lkExpr_eqv_app3_eq {c1 c2 c3 c4 e : LkExpr}
    (h1 : ∀ x, x.eqv c1 = true → x = c1) (h2 : ∀ x, x.eqv c2 = true → x = c2)
    (h3 : ∀ x, x.eqv c3 = true → x = c3) (h4 : ∀ x, x.eqv c4 = true → x = c4)
    (he : e.eqv (.app (.app (.app c1 c2) c3) c4) = true) :
    e = .app (.app (.app c1 c2) c3) c4 := by
  obtain ⟨_, _, rfl, hf1, ha3⟩ := lkExpr_eqv_app_inv he
  rw [lkExpr_eqv_app2_eq h1 h2 h3 hf1, h4 _ ha3]

/-- Executable canonical AST shape checker for `propext`. -/
@[expose] def lkIsCanonPropextAxiomBool (av : LkAxiomVal) : Bool :=
  av.toConstantVal.name == lkStrName1 "propext" &&
  av.toConstantVal.levelParams.isEmpty && av.toConstantVal.type.eqv lkCanonPropextType

theorem lkIsCanonPropextAxiomBool_iff (av : LkAxiomVal) :
    lkIsCanonPropextAxiomBool av = true ↔ lkIsCanonPropextAxiom av := by
  unfold lkIsCanonPropextAxiomBool lkIsCanonPropextAxiom
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨hnm, hlps⟩, heqv⟩ := h
    obtain ⟨n1, t1, b1, bi1, h1, ht1, hb1⟩ := lkExpr_eqv_forallE_inv heqv
    obtain ⟨n2, t2, b2, bi2, h2, ht2, hb2⟩ := lkExpr_eqv_forallE_inv hb1
    obtain ⟨n3, t3, b3, bi3, h3, ht3, hb3⟩ := lkExpr_eqv_forallE_inv hb2
    have hT1 := lkExpr_eqv_sort_eq ht1; have hT2 := lkExpr_eqv_sort_eq ht2
    have hT3 : t3 = lkMkAppSpine (.const (lkStrName1 "Iff") []) [.bvar 1, .bvar 0] :=
      lkExpr_eqv_app2_eq (fun _ => lkExpr_eqv_const_eq) (fun _ => lkExpr_eqv_bvar_eq)
        (fun _ => lkExpr_eqv_bvar_eq) ht3
    have hB3 : b3 = lkMkAppSpine (.const (lkStrName1 "Eq") [.succ .zero])
        [.sort .zero, .bvar 2, .bvar 1] :=
      lkExpr_eqv_app3_eq (fun _ => lkExpr_eqv_const_eq) (fun _ => lkExpr_eqv_sort_eq)
        (fun _ => lkExpr_eqv_bvar_eq) (fun _ => lkExpr_eqv_bvar_eq) hb3
    exact ⟨hnm, hlps, n1, n2, n3, bi1, bi2, bi3, by rw [h1, hT1, h2, hT2, h3, hT3, hB3]⟩
  · rintro ⟨hnm, hlps, n1, n2, n3, b1, b2, b3, hty⟩
    simp only [hnm, hlps, hty, beq_self_eq_true, List.isEmpty_nil, Bool.true_and]
    simp [lkCanonPropextType, LkExpr.eqv, LkExpr.eqWith, lkMkAppSpine]

/-- Executable canonical AST shape checker for `Quot.sound` (`Eq.{max 1 u}` or `Eq.{u}`). -/
@[expose] def lkIsCanonQuotSoundAxiomBool (av : LkAxiomVal) : Bool :=
  av.toConstantVal.name == lkStrName2 "Quot" "sound" &&
  match av.toConstantVal.levelParams with
  | [u] =>
    av.toConstantVal.type.eqv (lkCanonQuotSoundType u (.max (.succ .zero) (.param u))) ||
    av.toConstantVal.type.eqv (lkCanonQuotSoundType u (.param u))
  | _ => false

private theorem lkExpr_eqv_quotSoundType_inv {u : LkName} {eqLvl : LkLevel} {e : LkExpr}
    (heqv : e.eqv (lkCanonQuotSoundType u eqLvl) = true) :
    ∃ (n1 n2 n3 n4 n5 nr1 nr2 : LkName) (b1 b2 b3 b4 b5 br1 br2 : LkBinderInfo),
      let rTy := .forallE nr1 (.bvar 0) (.forallE nr2 (.bvar 1) (.sort .zero) br2) br1
      let qTy := lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3]
      let mkA := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 2]
      let mkB := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 1]
      e = .forallE n1 (.sort (.param u)) (.forallE n2 rTy (.forallE n3 (.bvar 1)
        (.forallE n4 (.bvar 2) (.forallE n5 (lkMkAppSpine (.bvar 2) [.bvar 1, .bvar 0])
          (lkMkAppSpine (.const (lkStrName1 "Eq") [eqLvl]) [qTy, mkA, mkB]) b5)
        b4) b3) b2) b1 := by
  obtain ⟨n1, t1, b1, bi1, h1, ht1, hb1⟩ := lkExpr_eqv_forallE_inv heqv
  obtain ⟨n2, t2, b2, bi2, h2, ht2, hb2⟩ := lkExpr_eqv_forallE_inv hb1
  obtain ⟨nr1, tr1, br1e, bir1, hr1, htr1, hbr1⟩ := lkExpr_eqv_forallE_inv ht2
  obtain ⟨nr2, tr2, br2e, bir2, hr2, htr2, hbr2⟩ := lkExpr_eqv_forallE_inv hbr1
  obtain ⟨n3, t3, b3, bi3, h3, ht3, hb3⟩ := lkExpr_eqv_forallE_inv hb2
  obtain ⟨n4, t4, b4, bi4, h4, ht4, hb4⟩ := lkExpr_eqv_forallE_inv hb3
  obtain ⟨n5, t5, b5, bi5, h5, ht5, hb5⟩ := lkExpr_eqv_forallE_inv hb4
  have hT1 := lkExpr_eqv_sort_eq ht1; have hTr1 := lkExpr_eqv_bvar_eq htr1
  have hTr2 := lkExpr_eqv_bvar_eq htr2; have hBr2 := lkExpr_eqv_sort_eq hbr2
  have hT3 := lkExpr_eqv_bvar_eq ht3; have hT4 := lkExpr_eqv_bvar_eq ht4
  have hT5 : t5 = lkMkAppSpine (.bvar 2) [.bvar 1, .bvar 0] :=
    lkExpr_eqv_app2_eq (fun _ => lkExpr_eqv_bvar_eq) (fun _ => lkExpr_eqv_bvar_eq)
      (fun _ => lkExpr_eqv_bvar_eq) ht5
  have hQTy : ∀ x,
      x.eqv (lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3]) = true →
      x = lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3] := fun _ hx =>
    lkExpr_eqv_app2_eq (fun _ => lkExpr_eqv_const_eq) (fun _ => lkExpr_eqv_bvar_eq)
      (fun _ => lkExpr_eqv_bvar_eq) hx
  have hMkA : ∀ x,
      x.eqv (lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 2]) = true →
      x = lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 2] := fun _ hx =>
    lkExpr_eqv_app3_eq (fun _ => lkExpr_eqv_const_eq) (fun _ => lkExpr_eqv_bvar_eq)
      (fun _ => lkExpr_eqv_bvar_eq) (fun _ => lkExpr_eqv_bvar_eq) hx
  have hMkB : ∀ x,
      x.eqv (lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 1]) = true →
      x = lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
        [.bvar 4, .bvar 3, .bvar 1] := fun _ hx =>
    lkExpr_eqv_app3_eq (fun _ => lkExpr_eqv_const_eq) (fun _ => lkExpr_eqv_bvar_eq)
      (fun _ => lkExpr_eqv_bvar_eq) (fun _ => lkExpr_eqv_bvar_eq) hx
  have hB5 : b5 = lkMkAppSpine (.const (lkStrName1 "Eq") [eqLvl])
      [lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3],
       lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 2],
       lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 1]] :=
    lkExpr_eqv_app3_eq (fun _ => lkExpr_eqv_const_eq) hQTy hMkA hMkB hb5
  exact ⟨n1, n2, n3, n4, n5, nr1, nr2, bi1, bi2, bi3, bi4, bi5, bir1, bir2,
    by subst h1 hT1 h2 hr1 hTr1 hr2 hTr2 hBr2 h3 hT3 h4 hT4 h5 hT5 hB5; rfl⟩

theorem lkIsCanonQuotSoundAxiomBool_iff (av : LkAxiomVal) :
    lkIsCanonQuotSoundAxiomBool av = true ↔ lkIsCanonQuotSoundAxiom av := by
  unfold lkIsCanonQuotSoundAxiomBool lkIsCanonQuotSoundAxiom
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hnm, hrest⟩ := h; refine ⟨hnm, ?_⟩
    cases hlps : av.toConstantVal.levelParams with
    | nil => rw [hlps] at hrest; cases hrest
    | cons u rest =>
      cases rest with
      | cons _ _ => rw [hlps] at hrest; cases hrest
      | nil =>
        rw [hlps] at hrest
        rcases (Bool.or_eq_true _ _).mp hrest with h1 | h2
        · obtain ⟨n1, n2, n3, n4, n5, nr1, nr2, b1, b2, b3, b4, b5, br1, br2, heq⟩ :=
            lkExpr_eqv_quotSoundType_inv h1
          exact ⟨u, n1, n2, n3, n4, n5, nr1, nr2, b1, b2, b3, b4, b5, br1, br2,
            .max (.succ .zero) (.param u), rfl, Or.inl rfl, heq⟩
        · obtain ⟨n1, n2, n3, n4, n5, nr1, nr2, b1, b2, b3, b4, b5, br1, br2, heq⟩ :=
            lkExpr_eqv_quotSoundType_inv h2
          exact ⟨u, n1, n2, n3, n4, n5, nr1, nr2, b1, b2, b3, b4, b5, br1, br2,
            .param u, rfl, Or.inr rfl, heq⟩
  · rintro ⟨hnm, u, n1, n2, n3, n4, n5, nr1, nr2, b1, b2, b3, b4, b5, br1, br2, eqLvl,
      hlps, heqLvl, hty⟩
    simp only [hnm, hlps, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    rcases heqLvl with rfl | rfl
    · left; rw [hty]; simp [lkCanonQuotSoundType, LkExpr.eqv, LkExpr.eqWith, lkMkAppSpine]
    · right; rw [hty]; simp [lkCanonQuotSoundType, LkExpr.eqv, LkExpr.eqWith, lkMkAppSpine]

/-- Executable canonical AST shape checker for `Classical.choice`. -/
@[expose] def lkIsCanonClassicalChoiceAxiomBool (av : LkAxiomVal) : Bool :=
  av.toConstantVal.name == lkStrName2 "Classical" "choice" &&
  match av.toConstantVal.levelParams with
  | [u] => av.toConstantVal.type.eqv (lkCanonClassicalChoiceType u)
  | _ => false

theorem lkIsCanonClassicalChoiceAxiomBool_iff (av : LkAxiomVal) :
    lkIsCanonClassicalChoiceAxiomBool av = true ↔ lkIsCanonClassicalChoiceAxiom av := by
  unfold lkIsCanonClassicalChoiceAxiomBool lkIsCanonClassicalChoiceAxiom
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hnm, hrest⟩ := h; refine ⟨hnm, ?_⟩
    cases hlps : av.toConstantVal.levelParams with
    | nil => rw [hlps] at hrest; cases hrest
    | cons u rest =>
      cases rest with
      | cons _ _ => rw [hlps] at hrest; cases hrest
      | nil =>
        rw [hlps] at hrest
        obtain ⟨n1, t1, b1, bi1, h1, ht1, hb1⟩ := lkExpr_eqv_forallE_inv hrest
        obtain ⟨n2, t2, b2, bi2, h2, ht2, hb2⟩ := lkExpr_eqv_forallE_inv hb1
        obtain ⟨tf, ta, hta, htf, hta2⟩ := lkExpr_eqv_app_inv ht2
        have hT1 := lkExpr_eqv_sort_eq ht1; have hTf := lkExpr_eqv_const_eq htf
        have hTa := lkExpr_eqv_bvar_eq hta2; have hB2 := lkExpr_eqv_bvar_eq hb2
        exact ⟨u, n1, n2, bi1, bi2, rfl, by rw [h1, hT1, h2, hta, hTf, hTa, hB2]⟩
  · rintro ⟨hnm, u, n1, n2, b1, b2, hlps, hty⟩
    simp only [hnm, hlps, hty, beq_self_eq_true, Bool.true_and]
    simp [lkCanonClassicalChoiceType, LkExpr.eqv, LkExpr.eqWith]

/-- Executable canonical `<= std3` axiom checker (`propext`, `Quot.sound`, `Classical.choice`). -/
@[expose] def lkIsCanonStd3AxiomBool (nm : LkName) (av : LkAxiomVal) : Bool :=
  !av.isUnsafe &&
  ((nm == lkStrName1 "propext" && lkIsCanonPropextAxiomBool av) ||
   (nm == lkStrName2 "Quot" "sound" && lkIsCanonQuotSoundAxiomBool av) ||
   (nm == lkStrName2 "Classical" "choice" && lkIsCanonClassicalChoiceAxiomBool av))

theorem lkIsCanonStd3AxiomBool_iff (nm : LkName) (av : LkAxiomVal) :
    lkIsCanonStd3AxiomBool nm av = true ↔ lkIsCanonStd3Axiom nm av := by
  simp [lkIsCanonStd3AxiomBool, lkIsCanonStd3Axiom, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, lkIsCanonPropextAxiomBool_iff, lkIsCanonQuotSoundAxiomBool_iff,
    lkIsCanonClassicalChoiceAxiomBool_iff, or_assoc]

/-- Executable single-declaration safety checker (`Bool ↔ lkConstInfoIsSafeDecl`). -/
@[expose] def lkConstInfoIsSafeDeclBool (nm : LkName) : LkConstInfo → Bool
  | .axInfo av => lkIsCanonStd3AxiomBool nm av && !lkNameIsQuotPrimitiveBool nm
  | .defnInfo dv =>
    dv.safety == .safeDef &&
    !lkNameIsQuotPrimitiveBool nm && !lkNameIsQuotPrimitiveBool dv.toConstantVal.name
  | .thmInfo tv =>
    !lkNameIsQuotPrimitiveBool nm && !lkNameIsQuotPrimitiveBool tv.toConstantVal.name
  | .opaqueInfo _ => false
  | .quotInfo qv =>
    lkQuotNameMatchesKindBool qv.toConstantVal.name qv.kind &&
    lkQuotNameMatchesKindBool nm qv.kind
  | .inductInfo iv =>
    !iv.isUnsafe &&
    !lkNameIsQuotPrimitiveBool nm && !lkNameIsQuotPrimitiveBool iv.toConstantVal.name
  | .ctorInfo cv =>
    !cv.isUnsafe &&
    !lkNameIsQuotPrimitiveBool nm && !lkNameIsQuotPrimitiveBool cv.toConstantVal.name
  | .recInfo rv =>
    !rv.isUnsafe &&
    !lkNameIsQuotPrimitiveBool nm && !lkNameIsQuotPrimitiveBool rv.toConstantVal.name

private theorem quotPrimBool_eq_false_iff (nm : LkName) :
    lkNameIsQuotPrimitiveBool nm = false ↔ ¬ lkNameIsQuotPrimitive nm := by
  rw [← lkNameIsQuotPrimitiveBool_iff]
  cases lkNameIsQuotPrimitiveBool nm <;> simp

theorem lkConstInfoIsSafeDeclBool_iff (nm : LkName) (ci : LkConstInfo) :
    lkConstInfoIsSafeDeclBool nm ci = true ↔ lkConstInfoIsSafeDecl nm ci := by
  cases ci with
  | axInfo av =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', lkIsCanonStd3AxiomBool_iff, quotPrimBool_eq_false_iff]
  | defnInfo dv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, quotPrimBool_eq_false_iff, and_assoc]
  | thmInfo tv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', quotPrimBool_eq_false_iff]
  | opaqueInfo _ => simp [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl]
  | quotInfo qv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      lkQuotNameMatchesKindBool_iff]
  | inductInfo iv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', quotPrimBool_eq_false_iff, and_assoc]
  | ctorInfo cv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', quotPrimBool_eq_false_iff, and_assoc]
  | recInfo rv =>
    simp only [lkConstInfoIsSafeDeclBool, lkConstInfoIsSafeDecl, Bool.and_eq_true,
      Bool.not_eq_true', quotPrimBool_eq_false_iff, and_assoc]

/-- Executable `levelParams`-scoped closedness checker across all expressions in `ci`. -/
@[expose] def lkConstInfoClosedInLParamsBool (ci : LkConstInfo) : Bool :=
  (lkConstInfoDeclExprs ci).all (lkExprClosedInLParams ci.levelParams)

theorem lkConstInfoClosedInLParamsBool_iff (ci : LkConstInfo) :
    lkConstInfoClosedInLParamsBool ci = true ↔
      ∀ e ∈ lkConstInfoDeclExprs ci, lkExprClosedInLParams ci.levelParams e = true := by
  simp [lkConstInfoClosedInLParamsBool, List.all_eq_true]

/-- Combined executable check for `LkConstSafeStd3` given `(nm, ci)`. -/
@[expose] def lkConstInfoSafeStd3Bool (nm : LkName) (ci : LkConstInfo) : Bool :=
  lkConstInfoIsSafeDeclBool nm ci && lkConstInfoClosedInLParamsBool ci

theorem lkConstSafeStd3_of_bool {env : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hfind : env.find? nm = some ci) (hbool : lkConstInfoSafeStd3Bool nm ci = true) :
    LkConstSafeStd3 env nm := by
  simp only [lkConstInfoSafeStd3Bool, Bool.and_eq_true] at hbool
  exact ⟨ci, hfind, (lkConstInfoIsSafeDeclBool_iff nm ci).mp hbool.1,
    (lkConstInfoClosedInLParamsBool_iff ci).mp hbool.2⟩

theorem lkConstSafeStd3_iff_bool {env : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hfind : env.find? nm = some ci) :
    LkConstSafeStd3 env nm ↔ lkConstInfoSafeStd3Bool nm ci = true := by
  refine ⟨fun ⟨ci', hf', hsafe, hcl⟩ => ?_, lkConstSafeStd3_of_bool hfind⟩
  rw [hfind] at hf'; injection hf' with hEq; subst hEq
  simp only [lkConstInfoSafeStd3Bool, Bool.and_eq_true]
  exact ⟨(lkConstInfoIsSafeDeclBool_iff nm ci).mpr hsafe,
    (lkConstInfoClosedInLParamsBool_iff ci).mpr hcl⟩

/-! ## 2. Core Invariant `Std3CleanInv` & $O(|h|)$ Direct-Dep ProofGate -/

/-- **Core Per-Definition `std3Clean` Invariant (`Std3CleanInv`):**
every constant marked `clean nm = true` exists in `env`, satisfies `LkConstSafeStd3 env nm`, and
has every direct dependency `d` (`LkConstStep env nm d`) also marked `clean d = true`. -/
@[expose] def Std3CleanInv (env : LkEnv) (clean : LkName → Bool) : Prop :=
  ∀ nm : LkName, clean nm = true →
    ∃ ci : LkConstInfo,
      env.find? nm = some ci ∧ LkConstSafeStd3 env nm ∧
      (∀ d : LkName, LkConstStep env nm d → clean d = true)

theorem std3CleanInv_empty : Std3CleanInv {} (fun _ => false) := fun _ h => nomatch h

theorem std3CleanInv_find?_some {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {nm : LkName} (hc : clean nm = true) :
    ∃ ci : LkConstInfo, env.find? nm = some ci :=
  let ⟨ci, hfind, _, _⟩ := hinv nm hc; ⟨ci, hfind⟩

theorem std3CleanInv_false_of_find?_none {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {nm : LkName} (hnone : env.find? nm = none) :
    clean nm = false := by
  cases hc : clean nm with
  | false => rfl
  | true => obtain ⟨_, hf, _, _⟩ := hinv nm hc; rw [hnone] at hf; cases hf

/-- Path-induction cleanliness: any constant reachable along `LkConstReach` from a clean constant
is itself marked `clean = true`. -/
theorem std3CleanInv_reaches_clean {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {nm : LkName} (hclean : clean nm = true) :
    ∀ nm' : LkName, LkConstReach env nm nm' → clean nm' = true := by
  intro nm' hreach
  induction hreach with
  | refl => exact hclean
  | step hstep _ ih => obtain ⟨_, _, _, hdeps⟩ := hinv _ hclean; exact ih (hdeps _ hstep)

/-- **Path-Induction Theorem (`std3CleanInv_reaches_safe`):**
every constant transitively reachable from a clean constant satisfies `LkConstSafeStd3`. -/
theorem std3CleanInv_reaches_safe {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {nm : LkName} (hclean : clean nm = true) :
    ∀ nm' : LkName, LkConstReach env nm nm' → LkConstSafeStd3 env nm' := fun nm' hr =>
  let ⟨_, _, hsafe, _⟩ := hinv nm' (std3CleanInv_reaches_clean hinv hclean nm' hr); hsafe

/-- Executable $O(|h|)$ direct-dependency proof-gate check (ZERO transitive re-walk!). -/
@[expose] def lkExprDirectCleanCheck (clean : LkName → Bool) (h : LkExpr) : Bool :=
  lkExprIsGround h && (lkExprConsts h).all clean

/-- **$O(|h|)$ Direct-Dep ProofGate Theorem (`std3CleanInv_direct_implies_LkExprClosedStd3`):**
checking ONLY `h`'s syntax tree (`lkExprIsGround h = true`) and
`∀ c ∈ lkExprConsts h, clean c = true` directly implies `LkExprClosedStd3 env h`! -/
theorem std3CleanInv_direct_implies_LkExprClosedStd3 {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {h : LkExpr}
    (hground : lkExprIsGround h = true)
    (hdirect : ∀ c ∈ lkExprConsts h, clean c = true) :
    LkExprClosedStd3 env h :=
  ⟨hground, fun nm ⟨nm0, hmem0, hr⟩ => std3CleanInv_reaches_safe hinv (hdirect nm0 hmem0) nm hr⟩

theorem lkExprDirectCleanCheck_sound {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {h : LkExpr}
    (hchk : lkExprDirectCleanCheck clean h = true) : LkExprClosedStd3 env h := by
  simp only [lkExprDirectCleanCheck, Bool.and_eq_true, List.all_eq_true] at hchk
  exact std3CleanInv_direct_implies_LkExprClosedStd3 hinv hchk.1 hchk.2

/-- $O(1)$ top-level constant specialization: `clean c = true → LkExprClosedStd3 env (.const c [])`.
-/
theorem std3CleanInv_const_nil_implies_LkExprClosedStd3 {env : LkEnv} {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) {c : LkName} (hc : clean c = true) :
    LkExprClosedStd3 env (.const c []) :=
  std3CleanInv_direct_implies_LkExprClosedStd3 hinv rfl fun _ hm => by
    simp only [lkExprConsts, List.mem_singleton] at hm; subst hm; exact hc

/-! ## 3. Monotonic Extensions & Incremental `add_decl` Preservation -/

/-- Write-once constant-map extension (`check == 1` `add_decl` rejects overwrites). -/
@[expose] def LkEnvConstExt (env env' : LkEnv) : Prop :=
  ∀ (nm : LkName) (ci : LkConstInfo), env.find? nm = some ci → env'.find? nm = some ci

/-- Full monotonic extension preserving existing constants and `quotInit = true`. -/
@[expose] def LkEnvMonoExt (env env' : LkEnv) : Prop :=
  LkEnvConstExt env env' ∧ (env.quotInit = true → env'.quotInit = true)

theorem lkEnvConstExt_refl (env : LkEnv) : LkEnvConstExt env env := fun _ _ h => h

theorem lkEnvConstExt_trans {e1 e2 e3 : LkEnv}
    (h12 : LkEnvConstExt e1 e2) (h23 : LkEnvConstExt e2 e3) : LkEnvConstExt e1 e3 :=
  fun nm ci h => h23 nm ci (h12 nm ci h)

theorem lkEnvMonoExt_refl (env : LkEnv) : LkEnvMonoExt env env :=
  ⟨lkEnvConstExt_refl env, id⟩

theorem lkEnvMonoExt_trans {e1 e2 e3 : LkEnv}
    (h12 : LkEnvMonoExt e1 e2) (h23 : LkEnvMonoExt e2 e3) : LkEnvMonoExt e1 e3 :=
  ⟨lkEnvConstExt_trans h12.1 h23.1, fun hq => h23.2 (h12.2 hq)⟩

theorem lkEnv_addConst_find?_self {env env' : LkEnv} {ci : LkConstInfo}
    (hadd : env.addConst ci = some env') : env'.find? ci.name = some ci := by
  unfold LkEnv.addConst at hadd; split at hadd
  · cases hadd
  · injection hadd with hEq; subst hEq; simp [LkEnv.find?]

theorem lkEnv_addConst_find?_ne {env env' : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hadd : env.addConst ci = some env') (hne : nm ≠ ci.name) :
    env'.find? nm = env.find? nm := by
  unfold LkEnv.addConst at hadd; split at hadd
  · cases hadd
  · injection hadd with hEq; subst hEq
    simp [LkEnv.find?, beq_false_of_ne hne.symm]

theorem lkEnv_addConst_fresh {env env' : LkEnv} {ci : LkConstInfo}
    (hadd : env.addConst ci = some env') : env.find? ci.name = none := by
  unfold LkEnv.addConst LkEnv.contains at hadd; split at hadd
  · cases hadd
  · next hnot =>
    cases hf : env.find? ci.name with
    | none => rfl
    | some _ => simp [hf] at hnot

theorem lkEnv_addConst_monoExt {env env' : LkEnv} {ci : LkConstInfo}
    (hadd : env.addConst ci = some env') : LkEnvMonoExt env env' := by
  have hfresh := lkEnv_addConst_fresh hadd
  refine ⟨fun nm ci0 hfind => ?_, ?_⟩
  · by_cases hEq : nm = ci.name
    · subst hEq; rw [hfresh] at hfind; cases hfind
    · rw [lkEnv_addConst_find?_ne hadd hEq]; exact hfind
  · unfold LkEnv.addConst at hadd; split at hadd
    · cases hadd
    · injection hadd with hEq; subst hEq; exact id

/-- Write-once insertion of a list of constants (`check == 1` block addition). -/
@[expose] def lkEnvAddConstList (env : LkEnv) : List LkConstInfo → Option LkEnv
  | [] => some env
  | ci :: rest => match env.addConst ci with
    | none => none
    | some env1 => lkEnvAddConstList env1 rest

theorem lkEnvAddConstList_monoExt {env env' : LkEnv} {cis : List LkConstInfo}
    (hadd : lkEnvAddConstList env cis = some env') : LkEnvMonoExt env env' := by
  induction cis generalizing env with
  | nil => cases hadd; exact lkEnvMonoExt_refl _
  | cons ci rest ih =>
    unfold lkEnvAddConstList at hadd
    cases h1 : env.addConst ci with
    | none => rw [h1] at hadd; cases hadd
    | some env1 => rw [h1] at hadd; exact lkEnvMonoExt_trans (lkEnv_addConst_monoExt h1) (ih hadd)

/-- Any write-once constant extension `LkEnvConstExt env env'` preserves `Std3CleanInv` for the
existing `clean` map without re-checking any prior constant. -/
theorem std3CleanInv_mono_env {env env' : LkEnv} {clean : LkName → Bool}
    (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean) :
    Std3CleanInv env' clean := by
  intro nm hclean
  obtain ⟨ci, hfind, ⟨ci', hfind', hsafe, hcl⟩, hdeps⟩ := hinv nm hclean
  rw [hfind] at hfind'; injection hfind' with hEq; subst hEq
  have hfind'' := hext nm ci hfind
  refine ⟨ci, hfind'', ⟨ci, hfind'', hsafe, hcl⟩, fun d ⟨ci2, hf2, hdep2⟩ => ?_⟩
  rw [hfind''] at hf2; injection hf2 with hEq2; subst hEq2
  exact hdeps d ⟨ci, hfind, hdep2⟩

/-- Atomically mark every constant name in block `B` as `clean = true`. -/
@[expose] def markBlockClean (clean : LkName → Bool) (B : List LkName) : LkName → Bool :=
  fun nm => if B.contains nm then true else clean nm

theorem markBlockClean_of_mem {clean : LkName → Bool} {B : List LkName} {nm : LkName}
    (hmem : nm ∈ B) : markBlockClean clean B nm = true := by
  simp [markBlockClean, hmem]

theorem markBlockClean_of_old {clean : LkName → Bool} {B : List LkName} {nm : LkName}
    (hc : clean nm = true) : markBlockClean clean B nm = true := by
  unfold markBlockClean; cases B.contains nm <;> simp [hc]

theorem markBlockClean_of_not_mem {clean : LkName → Bool} {B : List LkName} {nm : LkName}
    (hnot : nm ∉ B) : markBlockClean clean B nm = clean nm := by
  simp [markBlockClean, hnot]

/-- **Master Atomic Block Preservation Theorem (`std3CleanInv_markBlockClean`):**
marking `B` clean atomically preserves `Std3CleanInv` iff every `c ∈ B` satisfies `LkConstSafeStd3`
and every external dep `d ∉ B` already had `clean d = true` in `env`. -/
theorem std3CleanInv_markBlockClean {env env' : LkEnv} {clean : LkName → Bool}
    {B : List LkName} (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean)
    (hsafeB : ∀ c ∈ B, LkConstSafeStd3 env' c)
    (hdepsB : ∀ c ∈ B, ∀ d, LkConstStep env' c d → d ∈ B ∨ clean d = true) :
    Std3CleanInv env' (markBlockClean clean B) := by
  have hinv' := std3CleanInv_mono_env hext hinv
  intro nm hclean
  by_cases hmem : nm ∈ B
  · obtain ⟨ci, hfind, hsafe, hcl⟩ := hsafeB nm hmem
    refine ⟨ci, hfind, ⟨ci, hfind, hsafe, hcl⟩, fun d hstep => ?_⟩
    rcases hdepsB nm hmem d hstep with hdB | hdOld
    · exact markBlockClean_of_mem hdB
    · exact markBlockClean_of_old hdOld
  · rw [markBlockClean_of_not_mem hmem] at hclean
    obtain ⟨ci, hfind, hsafe, hdeps⟩ := hinv' nm hclean
    exact ⟨ci, hfind, hsafe, fun d hstep => markBlockClean_of_old (hdeps d hstep)⟩

/-- Canonical 4-const `Quot` block `{Quot, Quot.mk, Quot.lift, Quot.ind}`. -/
@[expose] def lkQuotBlockNames : List LkName :=
  [lkStrName1 "Quot", lkStrName2 "Quot" "mk", lkStrName2 "Quot" "lift", lkStrName2 "Quot" "ind"]

@[expose] def lkConstInfoIsInductFamily : LkConstInfo → Bool
  | .inductInfo _ | .ctorInfo _ | .recInfo _ => true
  | _ => false

@[expose] def lkConstInfoIsQuot : LkConstInfo → Bool
  | .quotInfo _ => true
  | _ => false

@[expose] def lkConstInfoIsSingleNonInd : LkConstInfo → Bool
  | .axInfo _ | .defnInfo _ | .thmInfo _ => true
  | _ => false

/-- Topological check for a single non-inductive declaration (`axInfo`, `defnInfo`, `thmInfo`):
forbids self-cycles and mutual `defn`/`thm` cycles while permitting normal `all = [nm]` metadata.
-/
@[expose] def checkSingleDeclClean (env' : LkEnv) (clean : LkName → Bool) (nm : LkName) : Bool :=
  match env'.find? nm with
  | none => false
  | some ci =>
    lkConstInfoIsSingleNonInd ci && lkConstInfoSafeStd3Bool nm ci &&
    (lkConstInfoDirectNames ci).all (fun d => d == nm || clean d) &&
    (lkConstInfoDeclExprs ci).all (fun e => (lkExprConsts e).all clean)

/-- Atomic mutual-inductive block check (strictly restricted to `induct`/`ctor`/`rec` entries). -/
@[expose] def checkInductBlockClean (env' : LkEnv) (clean : LkName → Bool)
    (B : List LkName) : Bool :=
  !B.isEmpty && B.all fun c => match env'.find? c with
    | none => false
    | some ci =>
      lkConstInfoIsInductFamily ci && lkConstInfoSafeStd3Bool c ci &&
      (lkConstInfoDirectDeps ci).all fun d => B.contains d || clean d

/-- Atomic 4-const `Quot` block check (`{Quot, Quot.mk, Quot.lift, Quot.ind}`). -/
@[expose] def checkQuotBlockClean (env' : LkEnv) (clean : LkName → Bool) : Bool :=
  lkQuotBlockNames.all fun c => match env'.find? c with
    | none => false
    | some ci =>
      lkConstInfoIsQuot ci && lkConstInfoSafeStd3Bool c ci &&
      (lkConstInfoDirectDeps ci).all fun d => lkQuotBlockNames.contains d || clean d

theorem checkSingleDeclClean_preserves {env env' : LkEnv} {clean : LkName → Bool} {nm : LkName}
    (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean)
    (hchk : checkSingleDeclClean env' clean nm = true) :
    Std3CleanInv env' (markBlockClean clean [nm]) := by
  unfold checkSingleDeclClean at hchk
  cases hf : env'.find? nm with
  | none => rw [hf] at hchk; cases hchk
  | some ci =>
    rw [hf] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨_, hsafeB⟩, hdirB⟩, hexprB⟩ := hchk
    apply std3CleanInv_markBlockClean hext hinv
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc
      exact lkConstSafeStd3_of_bool hf hsafeB
    · intro c hc d ⟨ci', hf', hdep⟩
      simp only [List.mem_singleton] at hc; subst hc
      rw [hf] at hf'; injection hf' with hEq; subst hEq
      rcases hdep with hdir | ⟨e, he, hd⟩
      · rcases hdirB d hdir with rfl | hdc
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hdc
      · exact Or.inr (hexprB e he d hd)

private theorem checkListBlock_preserves {env env' : LkEnv} {clean : LkName → Bool}
    {B : List LkName} {kindOk : LkConstInfo → Bool}
    (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean)
    (hall : ∀ c ∈ B, (match env'.find? c with
      | none => false
      | some ci => kindOk ci && lkConstInfoSafeStd3Bool c ci &&
          (lkConstInfoDirectDeps ci).all fun d => B.contains d || clean d) = true) :
    Std3CleanInv env' (markBlockClean clean B) := by
  apply std3CleanInv_markBlockClean hext hinv
  · intro c hc; have hbc := hall c hc
    cases hf : env'.find? c with
    | none => rw [hf] at hbc; cases hbc
    | some ci => rw [hf] at hbc; simp only [Bool.and_eq_true] at hbc
                 exact lkConstSafeStd3_of_bool hf hbc.1.2
  · intro c hc d hstep; have hbc := hall c hc
    cases hf : env'.find? c with
    | none => rw [hf] at hbc; cases hbc
    | some ci =>
      rw [hf] at hbc; simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hbc
      obtain ⟨ci', hf', hdep⟩ := (lkConstStep_iff_directDeps env' c d).mp hstep
      rw [hf] at hf'; injection hf' with hEq; subst hEq
      rcases hbc.2 d hdep with hm | hd
      · exact Or.inl (List.elem_iff.mp hm)
      · exact Or.inr hd

theorem checkInductBlockClean_preserves {env env' : LkEnv} {clean : LkName → Bool}
    {B : List LkName} (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean)
    (hchk : checkInductBlockClean env' clean B = true) :
    Std3CleanInv env' (markBlockClean clean B) := by
  unfold checkInductBlockClean at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  exact checkListBlock_preserves hext hinv hchk.2

theorem checkQuotBlockClean_preserves {env env' : LkEnv} {clean : LkName → Bool}
    (hext : LkEnvConstExt env env') (hinv : Std3CleanInv env clean)
    (hchk : checkQuotBlockClean env' clean = true) :
    Std3CleanInv env' (markBlockClean clean lkQuotBlockNames) := by
  unfold checkQuotBlockClean at hchk; simp only [List.all_eq_true] at hchk
  exact checkListBlock_preserves hext hinv hchk

/-! ### Cycle & Unsafe-Declaration Rejection Lemmas -/

theorem checkSingleDeclClean_rejects_opaque {env' : LkEnv} {clean : LkName → Bool}
    {nm : LkName} {ov : LkOpaqueVal} (hfind : env'.find? nm = some (.opaqueInfo ov)) :
    checkSingleDeclClean env' clean nm = false := by
  simp [checkSingleDeclClean, hfind, lkConstInfoIsSingleNonInd]

theorem checkSingleDeclClean_rejects_nonSafeDefn {env' : LkEnv} {clean : LkName → Bool}
    {nm : LkName} {dv : LkDefinitionVal} (hfind : env'.find? nm = some (.defnInfo dv))
    (hbad : dv.safety ≠ .safeDef) : checkSingleDeclClean env' clean nm = false := by
  simp [checkSingleDeclClean, hfind, lkConstInfoIsSingleNonInd, lkConstInfoSafeStd3Bool,
    lkConstInfoIsSafeDeclBool, beq_false_of_ne hbad]

theorem checkSingleDeclClean_rejects_nonCanonAxiom {env' : LkEnv} {clean : LkName → Bool}
    {nm : LkName} {av : LkAxiomVal} (hfind : env'.find? nm = some (.axInfo av))
    (hbad : ¬ lkIsCanonStd3Axiom nm av) : checkSingleDeclClean env' clean nm = false := by
  have hf : lkIsCanonStd3AxiomBool nm av = false :=
    Bool.eq_false_iff.mpr fun ht => hbad ((lkIsCanonStd3AxiomBool_iff nm av).mp ht)
  simp [checkSingleDeclClean, hfind, lkConstInfoIsSingleNonInd, lkConstInfoSafeStd3Bool,
    lkConstInfoIsSafeDeclBool, hf]

private theorem checkSingleDeclClean_false_of_unclean_exprDep {env' : LkEnv}
    {clean : LkName → Bool} {nm d : LkName} {ci : LkConstInfo} {e : LkExpr}
    (hfind : env'.find? nm = some ci) (hcd : clean d = false)
    (he : e ∈ lkConstInfoDeclExprs ci) (hd : d ∈ lkExprConsts e) :
    checkSingleDeclClean env' clean nm = false := by
  cases h : checkSingleDeclClean env' clean nm with
  | false => rfl
  | true =>
    unfold checkSingleDeclClean at h; rw [hfind] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hcT := h.2 e he d hd; rw [hcd] at hcT; cases hcT

theorem checkSingleDeclClean_forbids_self_cycle {env' : LkEnv} {clean : LkName → Bool}
    {nm : LkName} {ci : LkConstInfo} {e : LkExpr}
    (hfind : env'.find? nm = some ci) (hcleanF : clean nm = false)
    (he : e ∈ lkConstInfoDeclExprs ci) (hmem : nm ∈ lkExprConsts e) :
    checkSingleDeclClean env' clean nm = false :=
  checkSingleDeclClean_false_of_unclean_exprDep hfind hcleanF he hmem

theorem checkSingleDeclClean_forbids_mutual_cycle {env' : LkEnv} {clean : LkName → Bool}
    {a b : LkName} {cia cib : LkConstInfo} {ea eb : LkExpr}
    (hfa : env'.find? a = some cia) (hfb : env'.find? b = some cib)
    (hca : clean a = false) (hcb : clean b = false)
    (hea : ea ∈ lkConstInfoDeclExprs cia) (hba : b ∈ lkExprConsts ea)
    (heb : eb ∈ lkConstInfoDeclExprs cib) (hab : a ∈ lkExprConsts eb) :
    let clean1 := if checkSingleDeclClean env' clean a then markBlockClean clean [a] else clean
    let clean2 := if checkSingleDeclClean env' clean1 b then markBlockClean clean1 [b] else clean1
    clean2 a = false ∧ clean2 b = false := by
  have hfaChk := checkSingleDeclClean_false_of_unclean_exprDep hfa hcb hea hba
  have hfbChk := checkSingleDeclClean_false_of_unclean_exprDep hfb hca heb hab
  simp [hfaChk, hfbChk, hca, hcb]

/-! ### `LkCleanCacheState` & Fail-Closed Cache State Machine -/

/-- Incremental `std3Clean` & `EnvPinned` cache state. -/
structure LkCleanCacheState where
  cleanValid   : Bool
  clean        : LkName → Bool
  pinsVerified : Bool

@[expose] def LkCleanCacheState.empty : LkCleanCacheState :=
  { cleanValid := true, clean := fun _ => false, pinsVerified := false }

@[expose] def LkCleanCacheState.invalidated : LkCleanCacheState :=
  { cleanValid := false, clean := fun _ => false, pinsVerified := false }

/-- Kernel environment mutation events observed by the cache. -/
inductive LkCacheEvent where
  | addSingle (nm : LkName)
  | addInductBlock (B : List LkName)
  | addQuotBlock
  | addUnclean
  | uncheckedOrAttachDetach
  deriving DecidableEq, Repr

/-- Deterministic cache state transition for kernel environment events. -/
@[expose] def lkCleanCacheStep (env' : LkEnv) (ev : LkCacheEvent)
    (st : LkCleanCacheState) : LkCleanCacheState :=
  match ev with
  | .uncheckedOrAttachDetach => LkCleanCacheState.invalidated
  | .addUnclean => st
  | .addSingle nm =>
    if st.cleanValid then
      { st with clean :=
        if checkSingleDeclClean env' st.clean nm then markBlockClean st.clean [nm] else st.clean }
    else st
  | .addInductBlock B =>
    if st.cleanValid then
      { st with clean :=
        if checkInductBlockClean env' st.clean B then markBlockClean st.clean B else st.clean }
    else st
  | .addQuotBlock =>
    if st.cleanValid then
      { st with clean :=
        if checkQuotBlockClean env' st.clean then markBlockClean st.clean lkQuotBlockNames
        else st.clean }
    else st

@[expose] def LkCleanCacheInv (env : LkEnv) (st : LkCleanCacheState) : Prop :=
  st.cleanValid = true → Std3CleanInv env st.clean

@[expose] def LkCleanCacheContractGen (Pinned : LkEnv → Prop) (env : LkEnv)
    (st : LkCleanCacheState) : Prop :=
  LkCleanCacheInv env st ∧ (st.pinsVerified = true → Pinned env)

@[expose] def LkCleanCacheContract (ns : LkAccelNames) (env : LkEnv)
    (st : LkCleanCacheState) : Prop :=
  LkCleanCacheContractGen (LkEnvPinnedForLqb0 ns) env st

@[expose] def LkCleanCacheContractOn (ns : LkAccelNames)
    (C : Nat → Nat → Nat → Nat → Prop) (env : LkEnv) (st : LkCleanCacheState) : Prop :=
  LkCleanCacheContractGen (fun e => LkEnvPinnedOn ns e C) env st

theorem lkCleanCacheContractGen_empty (Pinned : LkEnv → Prop) :
    LkCleanCacheContractGen Pinned {} LkCleanCacheState.empty :=
  ⟨fun _ => std3CleanInv_empty, fun h => nomatch h⟩

/-- **`check == 0` / Attach / Detach Fail-Closed Preservation:** invalidating `cleanValid := false`
and `pinsVerified := false` preserves `LkCleanCacheContractGen` vacuously across ARBITRARY
(even non-monotonic overwrite!) transitions `env'`. -/
theorem lkCleanCacheStep_unchecked_failClosed (Pinned : LkEnv → Prop)
    (env' : LkEnv) (st : LkCleanCacheState) :
    let st' := lkCleanCacheStep env' .uncheckedOrAttachDetach st
    st'.cleanValid = false ∧ st'.pinsVerified = false ∧
    (∀ nm, st'.clean nm = false) ∧ LkCleanCacheContractGen Pinned env' st' := by
  dsimp only [lkCleanCacheStep, LkCleanCacheState.invalidated]
  exact ⟨rfl, rfl, fun _ => rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩

theorem lkCleanCacheStep_preserves_inv_mono {env env' : LkEnv} {st : LkCleanCacheState}
    {ev : LkCacheEvent} (hext : LkEnvConstExt env env') (hinv : LkCleanCacheInv env st) :
    LkCleanCacheInv env' (lkCleanCacheStep env' ev st) := by
  cases ev with
  | uncheckedOrAttachDetach => intro h; cases h
  | addUnclean => exact fun hv => std3CleanInv_mono_env hext (hinv hv)
  | addSingle nm =>
    unfold lkCleanCacheStep; cases hv0 : st.cleanValid with
    | false => intro hv; simp [hv0] at hv
    | true =>
      simp only [↓reduceIte]; intro _; split
      · next hchk => exact checkSingleDeclClean_preserves hext (hinv hv0) hchk
      · exact std3CleanInv_mono_env hext (hinv hv0)
  | addInductBlock B =>
    unfold lkCleanCacheStep; cases hv0 : st.cleanValid with
    | false => intro hv; simp [hv0] at hv
    | true =>
      simp only [↓reduceIte]; intro _; split
      · next hchk => exact checkInductBlockClean_preserves hext (hinv hv0) hchk
      · exact std3CleanInv_mono_env hext (hinv hv0)
  | addQuotBlock =>
    unfold lkCleanCacheStep; cases hv0 : st.cleanValid with
    | false => intro hv; simp [hv0] at hv
    | true =>
      simp only [↓reduceIte]; intro _; split
      · next hchk => exact checkQuotBlockClean_preserves hext (hinv hv0) hchk
      · exact std3CleanInv_mono_env hext (hinv hv0)

theorem lkCleanCache_setPinsVerified {Pinned : LkEnv → Prop} {env : LkEnv}
    {st : LkCleanCacheState} (hinv : LkCleanCacheInv env st) (hpin : Pinned env) :
    LkCleanCacheContractGen Pinned env { st with pinsVerified := true } :=
  ⟨hinv, fun _ => hpin⟩

/-! ## 4. Monotonic `EnvPinned` Preservation (`pins_verified`) -/

/-- Exact structural pin-table match (modeling the 588-pin scan in `Accel/Hook/EnvPinned`). -/
@[expose] def LkPinTableMatches (pins : List (LkName × LkConstInfo)) (env : LkEnv) : Prop :=
  ∀ p ∈ pins, env.find? p.1 = some p.2

theorem lkPinTableMatches_mono {pins : List (LkName × LkConstInfo)} {env env' : LkEnv}
    (hext : LkEnvConstExt env env') (hmatch : LkPinTableMatches pins env) :
    LkPinTableMatches pins env' := fun p hp => hext p.1 p.2 (hmatch p hp)

theorem lkEnv_findDefn?_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {nm : LkName} {dv : LkDefinitionVal} (h : env.findDefn? nm = some dv) :
    env'.findDefn? nm = some dv := by
  unfold LkEnv.findDefn? at h ⊢
  cases hf : env.find? nm with
  | none => rw [hf] at h; cases h
  | some ci => rw [hf] at h; cases ci <;> cases h; rw [hext nm _ hf]

theorem lkEnv_findCtor?_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {nm : LkName} {cv : LkConstructorVal} (h : env.findCtor? nm = some cv) :
    env'.findCtor? nm = some cv := by
  unfold LkEnv.findCtor? at h ⊢
  cases hf : env.find? nm with
  | none => rw [hf] at h; cases h
  | some ci => rw [hf] at h; cases ci <;> cases h; rw [hext nm _ hf]

theorem lkEnv_findThm?_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {nm : LkName} {tv : LkTheoremVal} (h : env.findThm? nm = some tv) :
    env'.findThm? nm = some tv := by
  unfold LkEnv.findThm? at h ⊢
  cases hf : env.find? nm with
  | none => rw [hf] at h; cases h
  | some ci => rw [hf] at h; cases ci <;> cases h; rw [hext nm _ hf]

theorem lkUnfoldDefnPure_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {e e' : LkExpr} (h : lkUnfoldDefnPure env e = some e') :
    lkUnfoldDefnPure env' e = some e' := by
  unfold lkUnfoldDefnPure at h ⊢
  cases hsp : lkAppSpine e with
  | mk hd args =>
    rw [hsp] at h
    cases hd with
    | const nm us =>
      dsimp only at h ⊢
      cases hd0 : env.findDefn? nm with
      | some dv => rw [hd0] at h; rw [lkEnv_findDefn?_mono hext hd0]; exact h
      | none =>
        rw [hd0] at h
        cases ht0 : env.findThm? nm with
        | none => rw [ht0] at h; cases h
        | some tv =>
          rw [ht0] at h; have ht1 := lkEnv_findThm?_mono hext ht0
          have hd1 : env'.findDefn? nm = none := by
            unfold LkEnv.findThm? at ht1; unfold LkEnv.findDefn?
            cases hf' : env'.find? nm with
            | none => rfl
            | some ci => rw [hf'] at ht1; cases ci <;> cases ht1; rfl
          rw [hd1, ht1]; exact h
    | _ => cases h

theorem lkWhnfStep_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {a b : LkExpr} (h : LkWhnfStep env a b) : LkWhnfStep env' a b := by
  induction h with
  | mdata md e => exact .mdata md e
  | zeta n ty val body nd => exact .zeta n ty val body nd
  | beta n ty body arg bi => exact .beta n ty body arg bi
  | betaMany lamE body args m hm hle hpeel => exact .betaMany lamE body args m hm hle hpeel
  | delta e e' hunf => exact .delta e e' (lkUnfoldDefnPure_mono hext hunf)
  | proj sn idx cnm us args cv fld hfc hind hlt hlen hget =>
    exact .proj sn idx cnm us args cv fld (lkEnv_findCtor?_mono hext hfc) hind hlt hlen hget
  | projStr sn idx bs => exact .projStr sn idx bs
  | natOp nm args r hred => exact .natOp nm args r hred
  | appHead f f' a _ ih => exact .appHead f f' a ih
  | projArg sn idx e e' _ ih => exact .projArg sn idx e e' ih
  | natArg1 nm a a' hu _ ih => exact .natArg1 nm a a' hu ih
  | natArg2L nm a a' b hb _ ih => exact .natArg2L nm a a' b hb ih
  | natArg2R nm a b b' hb _ ih => exact .natArg2R nm a b b' hb ih

theorem lkWhnfRel_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {a b : LkExpr} (h : LkWhnfRel env a b) : LkWhnfRel env' a b := by
  induction h with
  | refl e => exact .refl e
  | step hst _ ih => exact .step (lkWhnfStep_mono hext hst) ih

theorem lkPiPeelsToProp_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {ty : LkExpr} {args : List LkExpr} (h : LkPiPeelsToProp env ty args) :
    LkPiPeelsToProp env' ty args := by
  induction h with
  | done hw => exact .done (lkWhnfRel_mono hext hw)
  | step hw _ ih => exact .step (lkWhnfRel_mono hext hw) ih

theorem lkTypeIsProp_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {T : LkExpr} (h : LkTypeIsProp env T) : LkTypeIsProp env' T :=
  let ⟨c, us, args, ci, hsp, hf, hl, hp⟩ := h
  ⟨c, us, args, ci, hsp, hext c ci hf, hl, lkPiPeelsToProp_mono hext hp⟩

theorem lkDefEqRel_mono {env env' : LkEnv} (hext : LkEnvConstExt env env')
    {a b : LkExpr} (h : LkDefEqRel env a b) : LkDefEqRel env' a b := by
  induction h with
  | refl e => exact .refl e
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | eqv heqv => exact .eqv heqv
  | whnfL hw _ ih => exact .whnfL (lkWhnfRel_mono hext hw) ih
  | whnfR hw _ ih => exact .whnfR (lkWhnfRel_mono hext hw) ih
  | sort hl => exact .sort hl
  | const hls => exact .const hls
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | natLit n => exact .natLit n
  | strLit bs => exact .strLit bs
  | proj _ ih => exact .proj ih
  | eta hnb hmf => exact .eta hnb hmf
  | proofIrrel ht1 ht2 hl1 hl2 hprop _ ih =>
    exact .proofIrrel (lkEnv_findThm?_mono hext ht1) (lkEnv_findThm?_mono hext ht2)
      hl1 hl2 (lkTypeIsProp_mono hext hprop) ih

/-- Unconditional preservation of `LkEnvPinnedOn ns env C` under monotonic extension. -/
theorem lkEnvPinnedOn_mono {ns : LkAccelNames} {env env' : LkEnv}
    {C : Nat → Nat → Nat → Nat → Prop} (hext : LkEnvConstExt env env')
    (hpin : LkEnvPinnedOn ns env C) : LkEnvPinnedOn ns env' C where
  runSafeLqb0_reduces p i s f rc ob hC hok :=
    lkWhnfRel_mono hext (hpin.runSafeLqb0_reduces p i s f rc ob hC hok)
  runSafeLqb0Wp_reduces p i s f rc ob h hC hgr hok :=
    lkWhnfRel_mono hext (hpin.runSafeLqb0Wp_reduces p i s f rc ob h hC hgr hok)

/-- Structural preservation of all 14 fields of `LkEnvPinnedForLqb0` under a conversion-conservative
monotonic extension `LkEnvMonoExt env env'`. -/
theorem lkEnvPinnedForLqb0_mono_of_conservative {ns : LkAccelNames} {env env' : LkEnv}
    (hmono : LkEnvMonoExt env env') (hpin : LkEnvPinnedForLqb0 ns env)
    (hnegCsw : ∀ p i s f, ¬ CallSafeWithin p i s f →
      ¬ LkDefEqRel env' (lkMkCallSafeWithinType ns p i s f) (.const (lkStrName1 "True") []))
    (hnegCs : ∀ p i s, ¬ CallSafe p i s →
      ¬ LkDefEqRel env' (lkMkCallSafeType ns p i s) (.const (lkStrName1 "True") []))
    (hnegRes : ∀ p i s f, ¬ CallSafeWithin p i s f →
      ¬ LkDefEqRel env' (lkMkResIsOkRunApp ns p i s f) (.const (lkStrName2 "Bool" "true") [])) :
    LkEnvPinnedForLqb0 ns env' where
  runSafeLqb0_reduces p i s f rc ob hok :=
    lkWhnfRel_mono hmono.1 (hpin.runSafeLqb0_reduces p i s f rc ob hok)
  runSafeLqb0Wp_reduces p i s f rc ob h hg hok :=
    lkWhnfRel_mono hmono.1 (hpin.runSafeLqb0Wp_reduces p i s f rc ob h hg hok)
  evalWpLqb0_defEq p i s hPow h hg :=
    lkDefEqRel_mono hmono.1 (hpin.evalWpLqb0_defEq p i s hPow h hg)
  callSafeWithin_pinned :=
    let ⟨dv, hf, hs, hl, hv⟩ := hpin.callSafeWithin_pinned
    ⟨dv, lkEnv_findDefn?_mono hmono.1 hf, hs, hl, hv⟩
  callSafeWithin_not_true_of_unsafe := hnegCsw
  callSafe_pinned :=
    let ⟨dv, hf, hs, hl, hv⟩ := hpin.callSafe_pinned
    ⟨dv, lkEnv_findDefn?_mono hmono.1 hf, hs, hl, hv⟩
  callSafe_not_true_of_unsafe := hnegCs
  quot_init := hmono.2 hpin.quot_init
  quot_primitives_pinned nm k hk :=
    let ⟨qv, hf, hnm, hkd⟩ := hpin.quot_primitives_pinned nm k hk
    ⟨qv, hmono.1 nm _ hf, hnm, hkd⟩
  eq_induct_pinned := let ⟨iv, hf, hu, hc⟩ := hpin.eq_induct_pinned; ⟨iv, hmono.1 _ _ hf, hu, hc⟩
  bool_induct_pinned :=
    let ⟨iv, hf, hu, hc⟩ := hpin.bool_induct_pinned; ⟨iv, hmono.1 _ _ hf, hu, hc⟩
  nat_induct_pinned :=
    let ⟨iv, hf, hu, hc⟩ := hpin.nat_induct_pinned; ⟨iv, hmono.1 _ _ hf, hu, hc⟩
  res_isOk_pinned :=
    let ⟨dv, hf, hs⟩ := hpin.res_isOk_pinned; ⟨dv, lkEnv_findDefn?_mono hmono.1 hf, hs⟩
  res_isOk_not_true_of_unsafe := hnegRes

/-- Soundness of syntactic `LkDefEqRel` into `IsDefEqB InBound` on the 3 pinned LQB0 goals. -/
structure LkDefEqPinnedSoundB (InBound : Nat → Prop) (ns : LkAccelNames) (bud : VBudget)
    (venv : SpecVEnv) (lkenv : LkEnv) : Prop where
  csw_true : ∀ p i s f,
    LkDefEqRel lkenv (lkMkCallSafeWithinType ns p i s f) (.const (lkStrName1 "True") []) →
    IsDefEqB InBound bud venv 0 (fun _ => 0) []
      (vCallSafeWithinApp ns p i s f) (.const vNameTrue []) (.sort .zero)
  cs_true : ∀ p i s,
    LkDefEqRel lkenv (lkMkCallSafeType ns p i s) (.const (lkStrName1 "True") []) →
    IsDefEqB InBound bud venv 0 (fun _ => 0) []
      (vCallSafeApp ns p i s) (.const vNameTrue []) (.sort .zero)
  res_true : ∀ p i s f,
    LkDefEqRel lkenv (lkMkResIsOkRunApp ns p i s f) (.const (lkStrName2 "Bool" "true") []) →
    IsDefEqB InBound bud venv 0 (fun _ => 0) []
      (vRunSafeLqb0IsOk ns p i s f) (.const vNameBoolTrue []) (.const vNameBool [])

/-- Generic semantic `LkEnvPinnedForLqb0` monotonicity over any `SemHierarchy InBound`. -/
theorem lkEnvPinnedForLqb0_mono_of_semHierarchy {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {ns : LkAccelNames} {env env' : LkEnv} {bud : VBudget} {venv : SpecVEnv}
    (hmono : LkEnvMonoExt env env') (hpin : LkEnvPinnedForLqb0 ns env)
    (hwf : WFStd3B InBound bud venv) (hfaith : VEnvFaithfulLqb0 InBound ns bud venv)
    (hTrueIntro : HasTypeB InBound bud venv 0 (fun _ => 0) []
      (.const vNameTrueIntro []) (.const vNameTrue []))
    (hsd : LkDefEqPinnedSoundB InBound ns bud venv env') :
    LkEnvPinnedForLqb0 ns env' := by
  obtain ⟨hw, hs⟩ := lkVEnvCallSafeAdequate_of_semHierarchy (lkenv := env') H hwf hfaith
  apply lkEnvPinnedForLqb0_mono_of_conservative hmono hpin
  · intro p i s f hnot hdeq
    have hty : HasTypeB InBound bud venv 0 (fun _ => 0) []
        (.const vNameTrueIntro []) (vCallSafeWithinApp ns p i s f) :=
      .defeq (u := .zero) H.inBound_zero (.symm (hsd.csw_true p i s f hdeq)) hTrueIntro
    exact hnot (hw p i s f _ _ (.app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit) hty)
  · intro p i s hnot hdeq
    have hty : HasTypeB InBound bud venv 0 (fun _ => 0) []
        (.const vNameTrueIntro []) (vCallSafeApp ns p i s) :=
      .defeq (u := .zero) H.inBound_zero (.symm (hsd.cs_true p i s hdeq)) hTrueIntro
    exact hnot (hs p i s _ _ (.app (.app (.app (.const rfl) .lit) .lit) .lit) hty)
  · intro p i s f hnot hdeq
    obtain ⟨hcl, _, M, hM, _, _⟩ := wfStd3B_model_exists H hwf
    have hIsOkF : (runSafeLqb0 p i s f).isOk = false := by
      cases h : (runSafeLqb0 p i s f).isOk with
      | false => rfl
      | true => exact False.elim (hnot h)
    have hRunF := hfaith.runSafeLqb0_isOk_defEq p i s f
    rw [hIsOkF] at hRunF; simp only [vBoolCtor, Bool.false_eq_true, ↓reduceIte] at hRunF
    have hFT : IsDefEqB InBound bud venv 0 (fun _ => 0) []
        (.const vNameBoolFalse []) (.const vNameBoolTrue []) (.const vNameBool []) :=
      .trans (.symm hRunF) (hsd.res_true p i s f hdeq)
    exact (evalExpr_bool_false_ne_true hM hfaith.has_bool (fun _ => 0) []).1
      (hFT.sound hcl hM .nil).2.2

/-- Bounded (`Sort 0..8`, `<= std3`) `LkEnvPinnedForLqb0` monotonicity on faithful extensions. -/
theorem lkEnvPinnedForLqb0_mono_of_faithfulB8 {ns : LkAccelNames} {env env' : LkEnv}
    {bud : VBudget} {venv : SpecVEnv}
    (hmono : LkEnvMonoExt env env') (hpin : LkEnvPinnedForLqb0 ns env)
    (hwf : WFStd3B (fun k => k ≤ 8) bud venv)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud venv)
    (hTrueIntro : HasTypeB (fun k => k ≤ 8) bud venv 0 (fun _ => 0) []
      (.const vNameTrueIntro []) (.const vNameTrue []))
    (hsd : LkDefEqPinnedSoundB (fun k => k ≤ 8) ns bud venv env') :
    LkEnvPinnedForLqb0 ns env' :=
  lkEnvPinnedForLqb0_mono_of_semHierarchy boundedHierarchy8 hmono hpin hwf hfaith hTrueIntro hsd

/-- Unbounded (`∀ u`, `OmegaInaccessible`) `LkEnvPinnedForLqb0` monotonicity on faithful extensions.
-/
theorem lkEnvPinnedForLqb0_mono_of_faithful_unbounded (H : OmegaInaccessible)
    {ns : LkAccelNames} {env env' : LkEnv} {venv : SpecVEnv}
    (hmono : LkEnvMonoExt env env') (hpin : LkEnvPinnedForLqb0 ns env)
    (hwf : WFStd3StdHooks venv) (hfaith : VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top venv)
    (hTrueIntro : venv.HasType 0 [] (.const vNameTrueIntro []) (.const vNameTrue []))
    (hsd : LkDefEqPinnedSoundB (fun _ => True) ns VBudget.top venv env') :
    LkEnvPinnedForLqb0 ns env' :=
  lkEnvPinnedForLqb0_mono_of_semHierarchy H hmono hpin
    (wfStd3StdHooks_to_wfStd3B_top hwf).2 hfaith (isDefEq_to_isDefEqB_unbounded hTrueIntro) hsd

/-- General cache contract preservation across ANY `check == 1` event when `Pinned` is monotonic. -/
theorem lkCleanCacheStep_preserves_contractGen {Pinned : LkEnv → Prop}
    {env env' : LkEnv} {st : LkCleanCacheState} {ev : LkCacheEvent}
    (hext : LkEnvConstExt env env') (hpinMono : Pinned env → Pinned env')
    (hcon : LkCleanCacheContractGen Pinned env st) :
    LkCleanCacheContractGen Pinned env' (lkCleanCacheStep env' ev st) := by
  refine ⟨lkCleanCacheStep_preserves_inv_mono hext hcon.1, ?_⟩
  cases ev with
  | uncheckedOrAttachDetach => intro h; cases h
  | addUnclean => exact fun hp => hpinMono (hcon.2 hp)
  | addSingle _ =>
    unfold lkCleanCacheStep; cases st.cleanValid <;> exact fun hp => hpinMono (hcon.2 hp)
  | addInductBlock _ =>
    unfold lkCleanCacheStep; cases st.cleanValid <;> exact fun hp => hpinMono (hcon.2 hp)
  | addQuotBlock =>
    unfold lkCleanCacheStep; cases st.cleanValid <;> exact fun hp => hpinMono (hcon.2 hp)

theorem lkCleanCacheStep_preserves_contractOn {ns : LkAccelNames}
    {C : Nat → Nat → Nat → Nat → Prop} {env env' : LkEnv}
    {st : LkCleanCacheState} {ev : LkCacheEvent}
    (hext : LkEnvConstExt env env') (hcon : LkCleanCacheContractOn ns C env st) :
    LkCleanCacheContractOn ns C env' (lkCleanCacheStep env' ev st) :=
  lkCleanCacheStep_preserves_contractGen hext (lkEnvPinnedOn_mono hext) hcon

/-! ## 5. Top-Level `const` Proof Fast Path Soundness (`~200 ns` Bypass of Fresh TC) -/

/-- Binder-free `LkExpr.eqv` on `lkMkCallSafeWithinType` implies literal equality! -/
theorem lkExpr_eqv_callSafeWithinType_eq {ns : LkAccelNames} {prog inBuf scrLen fuel : Nat}
    {e : LkExpr} (heqv : e.eqv (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) = true) :
    e = lkMkCallSafeWithinType ns prog inBuf scrLen fuel := by
  unfold lkMkCallSafeWithinType lkMkAppSpine at heqv ⊢; dsimp only [List.foldl] at heqv ⊢
  obtain ⟨_, _, rfl, hf1, ha4⟩ := lkExpr_eqv_app_inv heqv
  obtain ⟨_, _, rfl, hf2, ha3⟩ := lkExpr_eqv_app_inv hf1
  obtain ⟨_, _, rfl, hf3, ha2⟩ := lkExpr_eqv_app_inv hf2
  obtain ⟨_, _, rfl, hf4, ha1⟩ := lkExpr_eqv_app_inv hf3
  rw [lkExpr_eqv_const_eq hf4, lkExpr_eqv_lit_eq ha1, lkExpr_eqv_lit_eq ha2,
    lkExpr_eqv_lit_eq ha3, lkExpr_eqv_lit_eq ha4]

/-- Binder-free `LkExpr.eqv` on `lkMkCallSafeType` implies literal equality! -/
theorem lkExpr_eqv_callSafeType_eq {ns : LkAccelNames} {prog inBuf scrLen : Nat}
    {e : LkExpr} (heqv : e.eqv (lkMkCallSafeType ns prog inBuf scrLen) = true) :
    e = lkMkCallSafeType ns prog inBuf scrLen := by
  unfold lkMkCallSafeType lkMkAppSpine at heqv ⊢; dsimp only [List.foldl] at heqv ⊢
  obtain ⟨_, _, rfl, hf1, ha3⟩ := lkExpr_eqv_app_inv heqv
  obtain ⟨_, _, rfl, hf2, ha2⟩ := lkExpr_eqv_app_inv hf1
  obtain ⟨_, _, rfl, hf3, ha1⟩ := lkExpr_eqv_app_inv hf2
  rw [lkExpr_eqv_const_eq hf3, lkExpr_eqv_lit_eq ha1, lkExpr_eqv_lit_eq ha2, lkExpr_eqv_lit_eq ha3]

theorem trExprS_callSafeWithinType_build (venv : SpecVEnv) (lkenv : LkEnv) (ns : LkAccelNames)
    (prog inBuf scrLen fuel : Nat) :
    TrExprS venv lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
      (vCallSafeWithinApp ns prog inBuf scrLen fuel) :=
  .app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit

theorem trExprS_callSafeType_build (venv : SpecVEnv) (lkenv : LkEnv) (ns : LkAccelNames)
    (prog inBuf scrLen : Nat) :
    TrExprS venv lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen)
      (vCallSafeApp ns prog inBuf scrLen) :=
  .app (.app (.app (.const rfl) .lit) .lit) .lit

/-- Core `TrEnv'` constant-lookup typing bridge for `h = .const c []` at `CallSafeWithin`
(direct via `HasType.const`, ZERO fresh TypeChecker run!). -/
theorem const_fastpath_typing_within {ns : LkAccelNames} {lkenv : LkEnv} {venv : SpecVEnv}
    {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen fuel : Nat}
    (htr : TrEnv' lkenv venv) (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) = true) :
    venv.constants (lkNameToVName c) = some ⟨0, vCallSafeWithinApp ns prog inBuf scrLen fuel⟩ ∧
    venv.HasType 0 [] (.const (lkNameToVName c) [])
      (vCallSafeWithinApp ns prog inBuf scrLen fuel) := by
  obtain ⟨vc, hvc, _, huv, htrTy, _⟩ := htr.consts_tr c ci hfind
  have hlps' : ci.toConstantVal.levelParams = [] := hlps
  have htyEq : ci.toConstantVal.type = lkMkCallSafeWithinType ns prog inBuf scrLen fuel :=
    lkExpr_eqv_callSafeWithinType_eq heqv
  rw [hlps', htyEq] at htrTy
  have hvcTy := trExprS_callSafeWithinType_inv htrTy
  have huv0 : vc.uvars = 0 := by rw [huv, hlps']; rfl
  have hvcEq : vc = ⟨0, vCallSafeWithinApp ns prog inBuf scrLen fuel⟩ := by
    cases vc; simp only at huv0 hvcTy; subst huv0 hvcTy; rfl
  subst hvcEq
  have hinst : (vCallSafeWithinApp ns prog inBuf scrLen fuel).instL [] =
      vCallSafeWithinApp ns prog inBuf scrLen fuel :=
    VExpr.instL_id (U := 0) (htr.env_wf.closed.1 _ _ hvc).1
  have hty : venv.HasType 0 [] (.const (lkNameToVName c) [])
      ((vCallSafeWithinApp ns prog inBuf scrLen fuel).instL []) :=
    VEnv.HasType.const hvc rfl (fun _ h => nomatch h)
  rw [hinst] at hty; exact ⟨hvc, hty⟩

/-- Core `TrEnv'` constant-lookup typing bridge for `h = .const c []` at `CallSafe`. -/
theorem const_fastpath_typing_safe {ns : LkAccelNames} {lkenv : LkEnv} {venv : SpecVEnv}
    {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen : Nat}
    (htr : TrEnv' lkenv venv) (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeType ns prog inBuf scrLen) = true) :
    venv.constants (lkNameToVName c) = some ⟨0, vCallSafeApp ns prog inBuf scrLen⟩ ∧
    venv.HasType 0 [] (.const (lkNameToVName c) []) (vCallSafeApp ns prog inBuf scrLen) := by
  obtain ⟨vc, hvc, _, huv, htrTy, _⟩ := htr.consts_tr c ci hfind
  have hlps' : ci.toConstantVal.levelParams = [] := hlps
  have htyEq : ci.toConstantVal.type = lkMkCallSafeType ns prog inBuf scrLen :=
    lkExpr_eqv_callSafeType_eq heqv
  rw [hlps', htyEq] at htrTy
  have hvcTy := trExprS_callSafeType_inv htrTy
  have huv0 : vc.uvars = 0 := by rw [huv, hlps']; rfl
  have hvcEq : vc = ⟨0, vCallSafeApp ns prog inBuf scrLen⟩ := by
    cases vc; simp only at huv0 hvcTy; subst huv0 hvcTy; rfl
  subst hvcEq
  have hinst : (vCallSafeApp ns prog inBuf scrLen).instL [] = vCallSafeApp ns prog inBuf scrLen :=
    VExpr.instL_id (U := 0) (htr.env_wf.closed.1 _ _ hvc).1
  have hty : venv.HasType 0 [] (.const (lkNameToVName c) [])
      ((vCallSafeApp ns prog inBuf scrLen).instL []) :=
    VEnv.HasType.const hvc rfl (fun _ h => nomatch h)
  rw [hinst] at hty; exact ⟨hvc, hty⟩

private theorem hasTypeB_const_nil {bud : VBudget} {venv : SpecVEnv} {c : VName} {ty : VExpr}
    (hcl : venv.Closed) (hvc : venv.constants c = some ⟨0, ty⟩) (hok : bud.okConst c []) :
    HasTypeB (fun k => k ≤ 8) bud venv 0 (fun _ => 0) [] (.const c []) ty := by
  have hinst : ty.instL [] = ty := VExpr.instL_id (U := 0) (hcl.1 _ _ hvc).1
  have h0 : HasTypeB (fun k => k ≤ 8) bud venv 0 (fun _ => 0) [] (.const c []) (ty.instL []) :=
    .constDF hvc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok
  rwa [hinst] at h0

/-- **Top-Level `const` Proof Fast Path Soundness — Bounded (`Sort 0..8`, `<= std3`):**
discharges `LkExprClosedStd3` in $O(1)$, `HasTypeB` / `venv.HasType 0 []` via `HasType.const`
(independent of caller `lctx`, ZERO fresh TypeChecker run!), `lkTrSpecGateB8`, and
`CallSafeWithin prog inBuf scrLen fuel`! -/
theorem const_proof_fastpath_sound_bounded
    {ns : LkAccelNames} {lkenv : LkEnv} {bud : VBudget} {venv : SpecVEnv}
    {st : LkCleanCacheState} {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen fuel : Nat}
    (htr : TrEnvStd3 lkenv venv) (hwf : WFStd3B (fun k => k ≤ 8) bud venv)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud venv)
    (hinv : LkCleanCacheInv lkenv st) (hvalid : st.cleanValid = true) (hclean : st.clean c = true)
    (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) = true)
    (hok : bud.okConst (lkNameToVName c) []) :
    let h := LkExpr.const c []
    let ty := lkMkCallSafeWithinType ns prog inBuf scrLen fuel
    LkExprClosedStd3 lkenv h ∧
    TrExprS venv lkenv [] .empty h (.const (lkNameToVName c) []) ∧
    TrExprS venv lkenv [] .empty ty (vCallSafeWithinApp ns prog inBuf scrLen fuel) ∧
    HasTypeB (fun k => k ≤ 8) bud venv 0 (fun _ => 0) []
      (.const (lkNameToVName c) []) (vCallSafeWithinApp ns prog inBuf scrLen fuel) ∧
    venv.HasType 0 []
      (.const (lkNameToVName c) []) (vCallSafeWithinApp ns prog inBuf scrLen fuel) ∧
    lkTrSpecGateB8 bud venv lkenv h ty ∧ CallSafeWithin prog inBuf scrLen fuel := by
  dsimp only
  have hstd3 := std3CleanInv_const_nil_implies_LkExprClosedStd3 (hinv hvalid) hclean
  obtain ⟨hvc, hty⟩ := const_fastpath_typing_within htr.toTrEnv' hfind hlps heqv
  have htyB := hasTypeB_const_nil htr.env_wf.closed hvc hok
  have htrTy := trExprS_callSafeWithinType_build venv lkenv ns prog inBuf scrLen fuel
  have hgate : lkTrSpecGateB8 bud venv lkenv (.const c [])
      (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) := ⟨_, _, .const rfl, htrTy, htyB, hstd3⟩
  exact ⟨hstd3, .const rfl, htrTy, htyB, hty, hgate,
    (lkKernelStd3Sound_bounded_of_consistency (lkenv := lkenv) hwf hfaith).sound_within
      prog inBuf scrLen fuel (.const c []) hgate⟩

/-- **Top-Level `const` Proof Fast Path Soundness — Unbounded (`∀ u`, `OmegaInaccessible`):** -/
theorem const_proof_fastpath_sound_unbounded (H : OmegaInaccessible)
    {ns : LkAccelNames} {lkenv : LkEnv} {venv : SpecVEnv}
    {st : LkCleanCacheState} {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen fuel : Nat}
    (htr : TrEnvStd3 lkenv venv) (hwf : WFStd3StdHooks venv)
    (hfaith : VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top venv)
    (hinv : LkCleanCacheInv lkenv st) (hvalid : st.cleanValid = true) (hclean : st.clean c = true)
    (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) = true) :
    let h := LkExpr.const c []
    let ty := lkMkCallSafeWithinType ns prog inBuf scrLen fuel
    LkExprClosedStd3 lkenv h ∧
    TrExprS venv lkenv [] .empty h (.const (lkNameToVName c) []) ∧
    TrExprS venv lkenv [] .empty ty (vCallSafeWithinApp ns prog inBuf scrLen fuel) ∧
    venv.HasType 0 []
      (.const (lkNameToVName c) []) (vCallSafeWithinApp ns prog inBuf scrLen fuel) ∧
    lkTrSpecGate venv lkenv h ty ∧ CallSafeWithin prog inBuf scrLen fuel := by
  dsimp only
  have hstd3 := std3CleanInv_const_nil_implies_LkExprClosedStd3 (hinv hvalid) hclean
  obtain ⟨_, hty⟩ := const_fastpath_typing_within htr.toTrEnv' hfind hlps heqv
  have htrTy := trExprS_callSafeWithinType_build venv lkenv ns prog inBuf scrLen fuel
  have hgate : lkTrSpecGate venv lkenv (.const c [])
      (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) := ⟨_, _, .const rfl, htrTy, hty, hstd3⟩
  exact ⟨hstd3, .const rfl, htrTy, hty, hgate,
    (lkKernelStd3Sound_unbounded_of_inaccessible (lkenv := lkenv) H hwf hfaith).sound_within
      prog inBuf scrLen fuel (.const c []) hgate⟩

/-- Bounded fast-path soundness for `CallSafe prog inBuf scrLen`. -/
theorem const_proof_fastpath_safe_sound_bounded
    {ns : LkAccelNames} {lkenv : LkEnv} {bud : VBudget} {venv : SpecVEnv}
    {st : LkCleanCacheState} {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen : Nat}
    (htr : TrEnvStd3 lkenv venv) (hwf : WFStd3B (fun k => k ≤ 8) bud venv)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud venv)
    (hinv : LkCleanCacheInv lkenv st) (hvalid : st.cleanValid = true) (hclean : st.clean c = true)
    (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeType ns prog inBuf scrLen) = true)
    (hok : bud.okConst (lkNameToVName c) []) :
    let h := LkExpr.const c []
    let ty := lkMkCallSafeType ns prog inBuf scrLen
    LkExprClosedStd3 lkenv h ∧
    HasTypeB (fun k => k ≤ 8) bud venv 0 (fun _ => 0) []
      (.const (lkNameToVName c) []) (vCallSafeApp ns prog inBuf scrLen) ∧
    venv.HasType 0 [] (.const (lkNameToVName c) []) (vCallSafeApp ns prog inBuf scrLen) ∧
    lkTrSpecGateB8 bud venv lkenv h ty ∧ CallSafe prog inBuf scrLen := by
  dsimp only
  have hstd3 := std3CleanInv_const_nil_implies_LkExprClosedStd3 (hinv hvalid) hclean
  obtain ⟨hvc, hty⟩ := const_fastpath_typing_safe htr.toTrEnv' hfind hlps heqv
  have htyB := hasTypeB_const_nil htr.env_wf.closed hvc hok
  have hgate : lkTrSpecGateB8 bud venv lkenv (.const c [])
      (lkMkCallSafeType ns prog inBuf scrLen) :=
    ⟨_, _, .const rfl, trExprS_callSafeType_build venv lkenv ns prog inBuf scrLen, htyB, hstd3⟩
  exact ⟨hstd3, htyB, hty, hgate,
    (lkKernelStd3Sound_bounded_of_consistency (lkenv := lkenv) hwf hfaith).sound_safe
      prog inBuf scrLen (.const c []) hgate⟩

/-- Unbounded fast-path soundness for `CallSafe prog inBuf scrLen`. -/
theorem const_proof_fastpath_safe_sound_unbounded (H : OmegaInaccessible)
    {ns : LkAccelNames} {lkenv : LkEnv} {venv : SpecVEnv}
    {st : LkCleanCacheState} {c : LkName} {ci : LkConstInfo} {prog inBuf scrLen : Nat}
    (htr : TrEnvStd3 lkenv venv) (hwf : WFStd3StdHooks venv)
    (hfaith : VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top venv)
    (hinv : LkCleanCacheInv lkenv st) (hvalid : st.cleanValid = true) (hclean : st.clean c = true)
    (hfind : lkenv.find? c = some ci) (hlps : ci.levelParams = [])
    (heqv : ci.type.eqv (lkMkCallSafeType ns prog inBuf scrLen) = true) :
    let h := LkExpr.const c []
    let ty := lkMkCallSafeType ns prog inBuf scrLen
    LkExprClosedStd3 lkenv h ∧
    venv.HasType 0 [] (.const (lkNameToVName c) []) (vCallSafeApp ns prog inBuf scrLen) ∧
    lkTrSpecGate venv lkenv h ty ∧ CallSafe prog inBuf scrLen := by
  dsimp only
  have hstd3 := std3CleanInv_const_nil_implies_LkExprClosedStd3 (hinv hvalid) hclean
  obtain ⟨_, hty⟩ := const_fastpath_typing_safe htr.toTrEnv' hfind hlps heqv
  have hgate : lkTrSpecGate venv lkenv (.const c []) (lkMkCallSafeType ns prog inBuf scrLen) :=
    ⟨_, _, .const rfl, trExprS_callSafeType_build venv lkenv ns prog inBuf scrLen, hty, hstd3⟩
  exact ⟨hstd3, hty, hgate,
    (lkKernelStd3Sound_unbounded_of_inaccessible (lkenv := lkenv) H hwf hfaith).sound_safe
      prog inBuf scrLen (.const c []) hgate⟩

/-! ### Direct Connection to `lkTrSubEnvGate{B8,}` & `LkWhnfAccelTopSpec` -/

/-- Bounded $O(1)$ top-level `const` fast-path proof gate plugged into `LkSubEnvProjB`. -/
@[expose] def lkConstFastPathGateB8 {ns : LkAccelNames}
    (P : LkSubEnvProjB (fun k => k ≤ 8) ns) (lkenv : LkEnv) (h ty : LkExpr) : Prop :=
  ∃ (st : LkCleanCacheState) (c : LkName) (ci : LkConstInfo),
    h = .const c [] ∧ LkCleanCacheInv lkenv st ∧ st.cleanValid = true ∧ st.clean c = true ∧
    lkenv.find? c = some ci ∧ ci.levelParams = [] ∧ ci.type.eqv ty = true ∧
    ((∃ p i s f, ty = lkMkCallSafeWithinType ns p i s f) ∨
     (∃ p i s, ty = lkMkCallSafeType ns p i s)) ∧
    ∃ (hstd3 : LkExprClosedStd3 lkenv (.const c []))
      (hdom : P.Dom (lkEnvRestrictClosedStd3 lkenv (.const c []))),
      (P.budOf (lkEnvRestrictClosedStd3 lkenv (.const c []))
        (lkEnvRestrictClosedStd3_closedSafeStd3 hstd3) hdom).okConst (lkNameToVName c) []

/-- Unbounded $O(1)$ top-level `const` fast-path proof gate plugged into `LkSubEnvProjUnbounded`.
-/
@[expose] def lkConstFastPathGate {ns : LkAccelNames}
    (P : LkSubEnvProjUnbounded ns) (lkenv : LkEnv) (h ty : LkExpr) : Prop :=
  ∃ (st : LkCleanCacheState) (c : LkName) (ci : LkConstInfo),
    h = .const c [] ∧ LkCleanCacheInv lkenv st ∧ st.cleanValid = true ∧ st.clean c = true ∧
    lkenv.find? c = some ci ∧ ci.levelParams = [] ∧ ci.type.eqv ty = true ∧
    ((∃ p i s f, ty = lkMkCallSafeWithinType ns p i s f) ∨
     (∃ p i s, ty = lkMkCallSafeType ns p i s)) ∧
    P.Dom (lkEnvRestrictClosedStd3 lkenv (.const c []))

theorem lkConstFastPathGateB8_implies_lkTrSubEnvGateB8 {ns : LkAccelNames}
    {P : LkSubEnvProjB (fun k => k ≤ 8) ns} {lkenv : LkEnv} {h ty : LkExpr}
    (hfp : lkConstFastPathGateB8 P lkenv h ty) : lkTrSubEnvGateB8 P lkenv h ty := by
  obtain ⟨st, c, ci, rfl, hinv, hvalid, hclean, hfind, hlps, heqv, htyShape,
    hstd3, hdom, hok⟩ := hfp
  let lkenvSub := lkEnvRestrictClosedStd3 lkenv (.const c [])
  have hsafeSub := lkEnvRestrictClosedStd3_closedSafeStd3 hstd3
  let envSub := P.envOf lkenvSub hsafeSub hdom
  have htrSub : TrEnvStd3 lkenvSub envSub := P.sub_tr lkenvSub hsafeSub hdom
  have hreachC : LkExprReachesConst lkenv (.const c []) c :=
    ⟨c, List.mem_singleton.mpr rfl, .refl c⟩
  have hfindSub : lkenvSub.find? c = some ci := by
    dsimp only [lkenvSub]; rw [lkEnvRestrictClosedStd3, lkEnvRestrictTo_find?_of_mem hreachC]
    exact hfind
  rcases htyShape with ⟨p, i, s, f, rfl⟩ | ⟨p, i, s, rfl⟩
  · obtain ⟨hvc, _⟩ := const_fastpath_typing_within htrSub.toTrEnv' hfindSub hlps heqv
    exact ⟨hstd3, hdom, _, _, .const rfl,
      trExprS_callSafeWithinType_build envSub lkenvSub ns p i s f,
      hasTypeB_const_nil htrSub.env_wf.closed hvc hok⟩
  · obtain ⟨hvc, _⟩ := const_fastpath_typing_safe htrSub.toTrEnv' hfindSub hlps heqv
    exact ⟨hstd3, hdom, _, _, .const rfl,
      trExprS_callSafeType_build envSub lkenvSub ns p i s,
      hasTypeB_const_nil htrSub.env_wf.closed hvc hok⟩

theorem lkConstFastPathGate_implies_lkTrSubEnvGate {ns : LkAccelNames}
    {P : LkSubEnvProjUnbounded ns} {lkenv : LkEnv} {h ty : LkExpr}
    (hfp : lkConstFastPathGate P lkenv h ty) : lkTrSubEnvGate P lkenv h ty := by
  obtain ⟨st, c, ci, rfl, hinv, hvalid, hclean, hfind, hlps, heqv, htyShape, hdom⟩ := hfp
  have hstd3 := std3CleanInv_const_nil_implies_LkExprClosedStd3 (hinv hvalid) hclean
  let lkenvSub := lkEnvRestrictClosedStd3 lkenv (.const c [])
  have hsafeSub := lkEnvRestrictClosedStd3_closedSafeStd3 hstd3
  let envSub := P.envOf lkenvSub hsafeSub hdom
  have htrSub : TrEnvStd3 lkenvSub envSub := P.sub_tr lkenvSub hsafeSub hdom
  have hreachC : LkExprReachesConst lkenv (.const c []) c :=
    ⟨c, List.mem_singleton.mpr rfl, .refl c⟩
  have hfindSub : lkenvSub.find? c = some ci := by
    dsimp only [lkenvSub]; rw [lkEnvRestrictClosedStd3, lkEnvRestrictTo_find?_of_mem hreachC]
    exact hfind
  rcases htyShape with ⟨p, i, s, f, rfl⟩ | ⟨p, i, s, rfl⟩
  · obtain ⟨_, hty⟩ := const_fastpath_typing_within htrSub.toTrEnv' hfindSub hlps heqv
    exact ⟨hstd3, hdom, _, _, .const rfl,
      trExprS_callSafeWithinType_build envSub lkenvSub ns p i s f, hty⟩
  · obtain ⟨_, hty⟩ := const_fastpath_typing_safe htrSub.toTrEnv' hfindSub hlps heqv
    exact ⟨hstd3, hdom, _, _, .const rfl,
      trExprS_callSafeType_build envSub lkenvSub ns p i s, hty⟩

/-- End-to-end bounded `LkWhnfAccelTopSpec` via $O(1)$ cached `const` fast path (universally valid
over ALL `(lkenv, lctx, delta)`, including contradictory `lctx = [(x, False)]`). -/
theorem lkConstFastPathKernel_topSpec_bounded (ns : LkAccelNames) (I : SoundInterp)
    (P : LkSubEnvProjB (fun k => k ≤ 8) ns) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkConstFastPathGateB8 P lkenv) I) := by
  apply lkVerifiedAccelKernel_satisfies_topSpec ns (fun lkenv => lkConstFastPathGateB8 P lkenv)
  intro lkenv _
  have hSub := lkVEnvCallSafeAdequate_of_subEnv_projection_bounded P lkenv
  exact
    { gate_closedStd3 := fun h ty hg =>
        hSub.gate_closedStd3 h ty (lkConstFastPathGateB8_implies_lkTrSubEnvGateB8 hg)
    , sound_within := fun p i s f h hg =>
        hSub.sound_within p i s f h (lkConstFastPathGateB8_implies_lkTrSubEnvGateB8 hg)
    , sound_safe := fun p i s h hg =>
        hSub.sound_safe p i s h (lkConstFastPathGateB8_implies_lkTrSubEnvGateB8 hg) }

/-- End-to-end unbounded `LkWhnfAccelTopSpec` via $O(1)$ cached `const` fast path. -/
theorem lkConstFastPathKernel_topSpec_unbounded (H : OmegaInaccessible) (ns : LkAccelNames)
    (I : SoundInterp) (P : LkSubEnvProjUnbounded ns) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkConstFastPathGate P lkenv) I) := by
  apply lkVerifiedAccelKernel_satisfies_topSpec ns (fun lkenv => lkConstFastPathGate P lkenv)
  intro lkenv _
  have hSub := lkVEnvCallSafeAdequate_of_subEnv_projection H P lkenv
  exact
    { gate_closedStd3 := fun h ty hg =>
        hSub.gate_closedStd3 h ty (lkConstFastPathGate_implies_lkTrSubEnvGate hg)
    , sound_within := fun p i s f h hg =>
        hSub.sound_within p i s f h (lkConstFastPathGate_implies_lkTrSubEnvGate hg)
    , sound_safe := fun p i s h hg =>
        hSub.sound_safe p i s h (lkConstFastPathGate_implies_lkTrSubEnvGate hg) }

/-! ## 6. `.olean` Persistence: Mode 3A (Build DAG) & Mode 3B (Zero-Trust Verifier) -/

/-- Pointwise disjunction merging imported module `clean` maps across an arbitrary DAG. -/
@[expose] def mergeCleanMaps (cleans : List (LkName → Bool)) : LkName → Bool :=
  fun nm => cleans.any (fun c => c nm)

/-- Imported module DAG merge preserves `Std3CleanInv` with ZERO re-walking of imports! -/
theorem mergeCleanMaps_preserves_Std3CleanInv
    {imports : List (LkEnv × (LkName → Bool))} {mergedBase : LkEnv}
    (himp : ∀ m ∈ imports, Std3CleanInv m.1 m.2 ∧ LkEnvConstExt m.1 mergedBase) :
    Std3CleanInv mergedBase (mergeCleanMaps (imports.map Prod.snd)) := by
  intro nm hclean
  simp only [mergeCleanMaps, List.any_eq_true, List.mem_map] at hclean
  obtain ⟨_, ⟨⟨envi, ci⟩, hmem, rfl⟩, hnm⟩ := hclean
  obtain ⟨hinvI, hextI⟩ := himp (envi, ci) hmem
  obtain ⟨cinfo, hfind, hsafe, hdeps⟩ := std3CleanInv_mono_env hextI hinvI nm hnm
  refine ⟨cinfo, hfind, hsafe, fun d hstep => ?_⟩
  simp only [mergeCleanMaps, List.any_eq_true, List.mem_map]
  exact ⟨ci, ⟨(envi, ci), hmem, rfl⟩, hdeps d hstep⟩

/-- Serialized `.olean` module block: single non-inductive decl, mutual-inductive block, or `Quot`.
-/
inductive LkOleanBlock where
  | single (nm : LkName)
  | inductBlock (names : List LkName)
  | quotBlock
  deriving DecidableEq, Repr

/-- Untrusted `.olean` block paired with an untrusted `hint : Bool`. -/
structure LkHintedBlock where
  block : LkOleanBlock
  hint  : Bool
  deriving DecidableEq, Repr

/-- Fail-closed body-presence check for zero-trust `.olean` verification (Mode 3B): rejects pruned
`defn`/`thm` bodies (`body? nm = none`) or tampered bodies (`v ≠ dv.value`/`tv.value`). -/
@[expose] def lkOleanHasUnprunedBody (body? : LkName → Option LkExpr)
    (nm : LkName) (ci : LkConstInfo) : Bool :=
  match ci with
  | .defnInfo dv => match body? nm with | some v => v == dv.value | none => false
  | .thmInfo tv => match body? nm with | some v => v == tv.value | none => false
  | _ => true

/-- Unpruned body map extracted from a pre-pruning `LkEnv` (`LkConstInfo.value? true`). -/
@[expose] def lkFullBodyMap (env : LkEnv) : LkName → Option LkExpr :=
  fun nm => (env.find? nm).bind (fun ci => ci.value? true)

theorem lkOleanHasUnprunedBody_full (env : LkEnv) {nm : LkName} {ci : LkConstInfo}
    (hfind : env.find? nm = some ci) :
    lkOleanHasUnprunedBody (lkFullBodyMap env) nm ci = true := by
  cases ci <;> simp [lkOleanHasUnprunedBody, lkFullBodyMap, hfind, LkConstInfo.value?]

/-- Single-block step of the Mode 3B zero-trust linear hint verifier. -/
@[expose] def verifyBlockCleanHint (env : LkEnv) (body? : LkName → Option LkExpr)
    (clean : LkName → Bool) (hb : LkHintedBlock) : LkName → Bool :=
  if !hb.hint then clean
  else match hb.block with
    | .single nm => match env.find? nm with
      | none => clean
      | some ci =>
        if lkOleanHasUnprunedBody body? nm ci && checkSingleDeclClean env clean nm then
          markBlockClean clean [nm]
        else clean
    | .inductBlock B =>
      if checkInductBlockClean env clean B then markBlockClean clean B else clean
    | .quotBlock =>
      if checkQuotBlockClean env clean then markBlockClean clean lkQuotBlockNames else clean

/-- **Mode 3B Executable Single-Pass Zero-Trust Hint Verifier (`verifyModuleCleanHints`):** -/
@[expose] def verifyModuleCleanHints (env : LkEnv) (body? : LkName → Option LkExpr)
    (baseClean : LkName → Bool) (blocks : List LkHintedBlock) : LkName → Bool :=
  blocks.foldl (verifyBlockCleanHint env body?) baseClean

/-- Zip variant accepting parallel `(blocks : List LkOleanBlock)` and `(hints : List Bool)`. -/
@[expose] def verifyModuleCleanHintsZip (env : LkEnv) (body? : LkName → Option LkExpr)
    (baseClean : LkName → Bool) (blocks : List LkOleanBlock) (hints : List Bool) :
    LkName → Bool :=
  verifyModuleCleanHints env body? baseClean ((blocks.zip hints).map fun p => ⟨p.1, p.2⟩)

theorem verifyBlockCleanHint_preserves_Std3CleanInv {env : LkEnv}
    (body? : LkName → Option LkExpr) {clean : LkName → Bool}
    (hinv : Std3CleanInv env clean) (hb : LkHintedBlock) :
    Std3CleanInv env (verifyBlockCleanHint env body? clean hb) := by
  rcases hb with ⟨blk, hint⟩
  unfold verifyBlockCleanHint
  cases hint with
  | false => exact hinv
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases blk with
    | single nm =>
      dsimp only
      cases hf : env.find? nm with
      | none => exact hinv
      | some ci =>
        dsimp only; split
        · next hchk =>
          simp only [Bool.and_eq_true] at hchk
          exact checkSingleDeclClean_preserves (lkEnvConstExt_refl env) hinv hchk.2
        · exact hinv
    | inductBlock B =>
      dsimp only; split
      · next hchk => exact checkInductBlockClean_preserves (lkEnvConstExt_refl env) hinv hchk
      · exact hinv
    | quotBlock =>
      dsimp only; split
      · next hchk => exact checkQuotBlockClean_preserves (lkEnvConstExt_refl env) hinv hchk
      · exact hinv

/-- **Mode 3B Master Zero-Trust Soundness Theorem (`verifyModuleCleanHints_sound`):**
for ANY untrusted block/hint list `blocks` (even adversarial / all-`true`!), the verified output
satisfies `Std3CleanInv env'` without trusting a single bit of the hints! -/
theorem verifyModuleCleanHints_sound {baseEnv env' : LkEnv} {baseClean : LkName → Bool}
    (hext : LkEnvConstExt baseEnv env') (hbase : Std3CleanInv baseEnv baseClean)
    (body? : LkName → Option LkExpr) (blocks : List LkHintedBlock) :
    Std3CleanInv env' (verifyModuleCleanHints env' body? baseClean blocks) := by
  suffices ∀ cl, Std3CleanInv env' cl →
      Std3CleanInv env' (verifyModuleCleanHints env' body? cl blocks) from
    this baseClean (std3CleanInv_mono_env hext hbase)
  unfold verifyModuleCleanHints
  induction blocks with
  | nil => intro cl hcl; exact hcl
  | cons hb rest ih =>
    intro cl hcl; exact ih _ (verifyBlockCleanHint_preserves_Std3CleanInv body? hcl hb)

theorem verifyModuleCleanHintsZip_sound {baseEnv env' : LkEnv} {baseClean : LkName → Bool}
    (hext : LkEnvConstExt baseEnv env') (hbase : Std3CleanInv baseEnv baseClean)
    (body? : LkName → Option LkExpr) (blocks : List LkOleanBlock) (hints : List Bool) :
    Std3CleanInv env' (verifyModuleCleanHintsZip env' body? baseClean blocks hints) := by
  unfold verifyModuleCleanHintsZip
  exact verifyModuleCleanHints_sound hext hbase body? ((blocks.zip hints).map fun p => ⟨p.1, p.2⟩)

/-- **Mode 3A Modular Build DAG Soundness Theorem (`moduleDag_preserves_Std3CleanInv`):**
checking ONLY `M`'s local blocks (pre-pruning via `lkFullBodyMap envM`) yields `Std3CleanInv envM`
for the merged environment with ZERO re-walking of imported modules! -/
theorem moduleDag_preserves_Std3CleanInv
    {imports : List (LkEnv × (LkName → Bool))} {mergedBase envM : LkEnv}
    (himp : ∀ m ∈ imports, Std3CleanInv m.1 m.2 ∧ LkEnvConstExt m.1 mergedBase)
    (hlocalExt : LkEnvConstExt mergedBase envM) (localBlocks : List LkOleanBlock) :
    let baseClean := mergeCleanMaps (imports.map Prod.snd)
    let cleanM := verifyModuleCleanHints envM (lkFullBodyMap envM) baseClean
      (localBlocks.map fun b => ⟨b, true⟩)
    Std3CleanInv envM cleanM :=
  verifyModuleCleanHints_sound hlocalExt (mergeCleanMaps_preserves_Std3CleanInv himp)
    (lkFullBodyMap envM) (localBlocks.map fun b => ⟨b, true⟩)

/-! ### Explicit Fail-Closed Rejection Theorems for Mode 3B -/

theorem verifyBlockCleanHint_rejects_pruned_thm {env : LkEnv}
    {body? : LkName → Option LkExpr} {clean : LkName → Bool} {nm : LkName} {tv : LkTheoremVal}
    (hfind : env.find? nm = some (.thmInfo tv)) (hpruned : body? nm = none) (hint : Bool) :
    verifyBlockCleanHint env body? clean ⟨.single nm, hint⟩ = clean := by
  cases hint with
  | false => rfl
  | true => simp [verifyBlockCleanHint, hfind, lkOleanHasUnprunedBody, hpruned]

theorem verifyBlockCleanHint_rejects_pruned_defn {env : LkEnv}
    {body? : LkName → Option LkExpr} {clean : LkName → Bool} {nm : LkName} {dv : LkDefinitionVal}
    (hfind : env.find? nm = some (.defnInfo dv)) (hpruned : body? nm = none) (hint : Bool) :
    verifyBlockCleanHint env body? clean ⟨.single nm, hint⟩ = clean := by
  cases hint with
  | false => rfl
  | true => simp [verifyBlockCleanHint, hfind, lkOleanHasUnprunedBody, hpruned]

/-- **Universal Mutual `defn`/`thm` Cycle Immunity of Mode 3B:**
NO untrusted block/hint list `blocks` (of ANY length/order, even attempting `.inductBlock [a, b]`!)
can EVER mark mutually cyclic `defn`/`thm` declarations `a, b` clean! -/
theorem verifyModuleCleanHints_rejects_mutual_defn_cycle {env : LkEnv}
    {body? : LkName → Option LkExpr} {baseClean : LkName → Bool}
    {a b : LkName} {cia cib : LkConstInfo} {ea eb : LkExpr}
    (hfa : env.find? a = some cia) (hfb : env.find? b = some cib)
    (hnotIndA : lkConstInfoIsInductFamily cia = false)
    (hnotIndB : lkConstInfoIsInductFamily cib = false)
    (hnotQuotA : lkConstInfoIsQuot cia = false)
    (hnotQuotB : lkConstInfoIsQuot cib = false)
    (hca : baseClean a = false) (hcb : baseClean b = false)
    (hea : ea ∈ lkConstInfoDeclExprs cia) (hba : b ∈ lkExprConsts ea)
    (heb : eb ∈ lkConstInfoDeclExprs cib) (hab : a ∈ lkExprConsts eb)
    (blocks : List LkHintedBlock) :
    let clean' := verifyModuleCleanHints env body? baseClean blocks
    clean' a = false ∧ clean' b = false := by
  have hstep : ∀ (cl : LkName → Bool) (hb : LkHintedBlock),
      cl a = false → cl b = false →
      verifyBlockCleanHint env body? cl hb a = false ∧
      verifyBlockCleanHint env body? cl hb b = false := by
    intro cl ⟨blk, hint⟩ hcla hclb
    unfold verifyBlockCleanHint
    cases hint with
    | false => exact ⟨hcla, hclb⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases blk with
      | single nm =>
        dsimp only
        cases hf : env.find? nm with
        | none => exact ⟨hcla, hclb⟩
        | some ci =>
          dsimp only
          by_cases hEqA : nm = a
          · subst hEqA
            have hchkF := checkSingleDeclClean_false_of_unclean_exprDep hfa hclb hea hba
            simp [hchkF, hcla, hclb]
          · by_cases hEqB : nm = b
            · subst hEqB
              have hchkF := checkSingleDeclClean_false_of_unclean_exprDep hfb hcla heb hab
              simp [hchkF, hcla, hclb]
            · split
              · exact ⟨by rw [markBlockClean_of_not_mem (by simp [Ne.symm hEqA])]; exact hcla,
                  by rw [markBlockClean_of_not_mem (by simp [Ne.symm hEqB])]; exact hclb⟩
              · exact ⟨hcla, hclb⟩
      | inductBlock B =>
        dsimp only; split
        · next hchk =>
          have hna : a ∉ B := fun hm => by
            unfold checkInductBlockClean at hchk
            simp only [Bool.and_eq_true, List.all_eq_true] at hchk
            have hba' := hchk.2 a hm; simp [hfa, hnotIndA] at hba'
          have hnb : b ∉ B := fun hm => by
            unfold checkInductBlockClean at hchk
            simp only [Bool.and_eq_true, List.all_eq_true] at hchk
            have hbb' := hchk.2 b hm; simp [hfb, hnotIndB] at hbb'
          exact ⟨by rw [markBlockClean_of_not_mem hna]; exact hcla,
            by rw [markBlockClean_of_not_mem hnb]; exact hclb⟩
        · exact ⟨hcla, hclb⟩
      | quotBlock =>
        dsimp only; split
        · next hchk =>
          have hna : a ∉ lkQuotBlockNames := fun hm => by
            unfold checkQuotBlockClean at hchk
            have hba' := List.all_eq_true.mp hchk a hm; simp [hfa, hnotQuotA] at hba'
          have hnb : b ∉ lkQuotBlockNames := fun hm => by
            unfold checkQuotBlockClean at hchk
            have hbb' := List.all_eq_true.mp hchk b hm; simp [hfb, hnotQuotB] at hbb'
          exact ⟨by rw [markBlockClean_of_not_mem hna]; exact hcla,
            by rw [markBlockClean_of_not_mem hnb]; exact hclb⟩
        · exact ⟨hcla, hclb⟩
  unfold verifyModuleCleanHints
  induction blocks generalizing baseClean with
  | nil => exact ⟨hca, hcb⟩
  | cons hb rest ih => have ⟨ha1, hb1⟩ := hstep baseClean hb hca hcb; exact ih ha1 hb1

end

/-! ## 7. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 mem_lkConstInfoDirectDeps_iff
#assert_std3 lkConstStep_iff_directDeps
#assert_std3 lkNameIsQuotPrimitiveBool_iff
#assert_std3 lkQuotNameMatchesKindBool_iff
#assert_std3 lkIsCanonPropextAxiomBool_iff
#assert_std3 lkIsCanonQuotSoundAxiomBool_iff
#assert_std3 lkIsCanonClassicalChoiceAxiomBool_iff
#assert_std3 lkIsCanonStd3AxiomBool_iff
#assert_std3 lkConstInfoIsSafeDeclBool_iff
#assert_std3 lkConstInfoClosedInLParamsBool_iff
#assert_std3 lkConstSafeStd3_of_bool
#assert_std3 lkConstSafeStd3_iff_bool
#assert_std3 std3CleanInv_empty
#assert_std3 std3CleanInv_find?_some
#assert_std3 std3CleanInv_false_of_find?_none
#assert_std3 std3CleanInv_reaches_clean
#assert_std3 std3CleanInv_reaches_safe
#assert_std3 std3CleanInv_direct_implies_LkExprClosedStd3
#assert_std3 lkExprDirectCleanCheck_sound
#assert_std3 std3CleanInv_const_nil_implies_LkExprClosedStd3
#assert_std3 lkEnv_addConst_monoExt
#assert_std3 lkEnvAddConstList_monoExt
#assert_std3 std3CleanInv_mono_env
#assert_std3 std3CleanInv_markBlockClean
#assert_std3 checkSingleDeclClean_preserves
#assert_std3 checkInductBlockClean_preserves
#assert_std3 checkQuotBlockClean_preserves
#assert_std3 checkSingleDeclClean_rejects_opaque
#assert_std3 checkSingleDeclClean_rejects_nonSafeDefn
#assert_std3 checkSingleDeclClean_rejects_nonCanonAxiom
#assert_std3 checkSingleDeclClean_forbids_self_cycle
#assert_std3 checkSingleDeclClean_forbids_mutual_cycle
#assert_std3 lkCleanCacheContractGen_empty
#assert_std3 lkCleanCacheStep_unchecked_failClosed
#assert_std3 lkCleanCacheStep_preserves_inv_mono
#assert_std3 lkCleanCache_setPinsVerified
#assert_std3 lkPinTableMatches_mono
#assert_std3 lkWhnfRel_mono
#assert_std3 lkDefEqRel_mono
#assert_std3 lkEnvPinnedOn_mono
#assert_std3 lkEnvPinnedForLqb0_mono_of_conservative
#assert_std3 lkEnvPinnedForLqb0_mono_of_semHierarchy
#assert_std3 lkEnvPinnedForLqb0_mono_of_faithfulB8
#assert_std3 lkEnvPinnedForLqb0_mono_of_faithful_unbounded
#assert_std3 lkCleanCacheStep_preserves_contractGen
#assert_std3 lkCleanCacheStep_preserves_contractOn
#assert_std3 lkExpr_eqv_callSafeWithinType_eq
#assert_std3 lkExpr_eqv_callSafeType_eq
#assert_std3 const_fastpath_typing_within
#assert_std3 const_fastpath_typing_safe
#assert_std3 const_proof_fastpath_sound_bounded
#assert_std3 const_proof_fastpath_sound_unbounded
#assert_std3 const_proof_fastpath_safe_sound_bounded
#assert_std3 const_proof_fastpath_safe_sound_unbounded
#assert_std3 lkConstFastPathGateB8_implies_lkTrSubEnvGateB8
#assert_std3 lkConstFastPathGate_implies_lkTrSubEnvGate
#assert_std3 lkConstFastPathKernel_topSpec_bounded
#assert_std3 lkConstFastPathKernel_topSpec_unbounded
#assert_std3 mergeCleanMaps_preserves_Std3CleanInv
#assert_std3 lkOleanHasUnprunedBody_full
#assert_std3 verifyBlockCleanHint_preserves_Std3CleanInv
#assert_std3 verifyModuleCleanHints_sound
#assert_std3 verifyModuleCleanHintsZip_sound
#assert_std3 moduleDag_preserves_Std3CleanInv
#assert_std3 verifyBlockCleanHint_rejects_pruned_thm
#assert_std3 verifyBlockCleanHint_rejects_pruned_defn
#assert_std3 verifyModuleCleanHints_rejects_mutual_defn_cycle

end LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache
