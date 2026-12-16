/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
public import LeanQbe.T.Native.Qbe3WpFloatDet
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LkEnv` Witness, Positive Acceptance, & Zero-Hyp Mutation 6 Refutation
  (`Qbe3WpKernelWitnessLk`)

Architecture-free (`0` Amd64/Arm64/Kraken.X64/Kraken.AArch64 imports, `0` `sorry`, `<= std3`,
`#assert_std3`) companion to `Qbe3WpKernelWitness.lean`, constructing:
1. Concrete `<= std3` `LkEnv` `lkenvQbe3Witness` pinning `Qbe3Wp`, `Qbe3WpSingleton`, `evalQbe3Wp`,
   `Module`, `Func.wp`, `Quot*`, `Eq`, `Bool`, `Nat`, `False`, `True`, `qbe3ModTag`/`qbe3ValTag`.
2. Concrete `LkEnvPinnedForQbe3` inhabitants (`nv_lkenvQbe3Witness_pinned_bounded8` with `0` extra
   hypotheses, and `nv_lkenvQbe3Witness_pinned_unbounded` parametric in `OmegaInaccessible`).
3. Positive `ProofGate` acceptance (`nv_qbe3Ret42_proofGate_accept` on `True.intro` +
   `qbe3Ret42Mod`), negative rejection (`nv_qbe3BadOob_and_f64Nan_rejected` on OOB UB & NaN), and
   zero-hypothesis Mutation 6 refutation (`nv_qbe3_mutation6_extern_impl_refuted`) directly
   refuting `LkQbe3ModStd3Clean.no_extern_or_impl` while every other gate holds!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitnessLk

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Qbe3WpKernelWitnessLk leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete `lkenvQbe3Witness` & `LkEnvPinnedForQbe3` Inhabitants -/

@[expose] def lkEvalQbe3WpVal : LkExpr :=
  let b := LkExpr.const (lkStrName1 "Bool") []
  let p := LkExpr.sort .zero
  .lam .anonymous b (.lam .anonymous b (.lam .anonymous b (.lam .anonymous b (.lam .anonymous b
    (.lam .anonymous p (lkOutProp qbe3Out42) .default) .default) .default) .default) .default)
    .default

@[expose] def lkTagVal : LkExpr :=
  .lam .anonymous (.const (lkStrName1 "Bool") [])
    (.lam .anonymous (.sort .zero) (.bvar 1) .default) .default

@[expose] def lkTagType : LkExpr :=
  .forallE .anonymous (.const (lkStrName1 "Bool") [])
    (.forallE .anonymous (.sort .zero) (.const (lkStrName1 "Bool") []) .default) .default

@[expose] def lkSingType : LkExpr :=
  let b := LkExpr.const (lkStrName1 "Bool") []
  .forallE .anonymous b (.forallE .anonymous b (.forallE .anonymous b
    (.forallE .anonymous b (.forallE .anonymous b (.sort .zero) .default) .default)
    .default) .default) .default

@[expose] def lkSingVal : LkExpr :=
  let b := LkExpr.const (lkStrName1 "Bool") []
  .lam .anonymous b (.lam .anonymous b (.lam .anonymous b
    (.lam .anonymous b (.lam .anonymous b (.const (lkStrName1 "True") []) .default) .default)
    .default) .default) .default

@[expose] def lkEvalType : LkExpr :=
  let b := LkExpr.const (lkStrName1 "Bool") []
  .forallE .anonymous b (.forallE .anonymous b (.forallE .anonymous b
    (.forallE .anonymous b (.forallE .anonymous b
      (.forallE .anonymous (.sort .zero) (.sort .zero) .default) .default)
    .default) .default) .default) .default

@[expose] def lkNameLastStr : LkName → Option (List UInt8)
  | .str _ s => some s
  | _ => none

private theorem lkName_ne_of_lastStr {a b : LkName} {sa sb : String}
    (ha : lkNameLastStr a = some sa.toUTF8.toList)
    (hb : lkNameLastStr b = some sb.toUTF8.toList) (hne : sa ≠ sb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private theorem lkName_not_quotPrim_of_lastStr {nm : LkName} {s : String}
    (hs : lkNameLastStr nm = some s.toUTF8.toList)
    (h1 : s ≠ "Quot") (h2 : s ≠ "mk") (h3 : s ≠ "lift") (h4 : s ≠ "ind") :
    ¬ lkNameIsQuotPrimitive nm := by
  rintro (rfl | rfl | rfl | rfl)
  · exact lkName_ne_of_lastStr hs (b := lkStrName1 "Quot") rfl h1 rfl
  · exact lkName_ne_of_lastStr hs (b := lkStrName2 "Quot" "mk") rfl h2 rfl
  · exact lkName_ne_of_lastStr hs (b := lkStrName2 "Quot" "lift") rfl h3 rfl
  · exact lkName_ne_of_lastStr hs (b := lkStrName2 "Quot" "ind") rfl h4 rfl

@[expose] def lkMkSafeDefn (s : String) (nm : LkName) (ty val : LkExpr) :
    String × LkName × LkConstInfo :=
  (s, nm, .defnInfo ⟨⟨nm, [], ty⟩, val, .abbrevHint, .safeDef, [nm]⟩)

@[expose] def lkMkSafeInd (s : String) (nm : LkName) (ty : LkExpr) (ctors : List LkName) :
    String × LkName × LkConstInfo :=
  (s, nm, .inductInfo ⟨⟨nm, [], ty⟩, 0, 0, [nm], ctors, 0, false, false, false, false,
    false, false, false, false⟩)

@[expose] def lkMkSafeCtor (s : String) (nm ind : LkName) (cidx : Nat) (ty : LkExpr) :
    String × LkName × LkConstInfo :=
  (s, nm, .ctorInfo ⟨⟨nm, [], ty⟩, ind, cidx, 0, 0, false⟩)

@[expose] def lkMkQuot (s : String) (nm : LkName) (k : LkQuotKind) :
    String × LkName × LkConstInfo :=
  (s, nm, .quotInfo ⟨⟨nm, [], .sort .zero⟩, k⟩)

/-- Tagged list of all 22 declarations in `lkenvQbe3Witness` (pairwise distinct last labels). -/
@[expose] def lkenvWitnessEntries : List (String × LkName × LkConstInfo) :=
  let ns : Qbe3KernelNames := {}
  [ lkMkSafeDefn "Qbe3Wp" ns.qbe3WpName (.sort .zero) (.const (lkStrName1 "True") [])
  , lkMkSafeDefn "Qbe3WpSingleton" ns.qbe3WpSingletonName lkSingType lkSingVal
  , lkMkSafeDefn "evalQbe3Wp" ns.evalQbe3WpName lkEvalType lkEvalQbe3WpVal
  , lkMkSafeInd "Module" ns.moduleName (.sort .zero) []
  , lkMkSafeDefn "wp" ns.funcWpName (.sort .zero) (.const (lkStrName1 "True") [])
  , lkMkSafeDefn "qbe3ModTag" qbe3ModTagName lkTagType lkTagVal
  , lkMkSafeDefn "qbe3ValTag" qbe3ValTagName lkTagType lkTagVal
  , lkMkQuot "Quot" (lkStrName1 "Quot") .type
  , lkMkQuot "mk" (lkStrName2 "Quot" "mk") .ctor
  , lkMkQuot "lift" (lkStrName2 "Quot" "lift") .lift
  , lkMkQuot "ind" (lkStrName2 "Quot" "ind") .ind
  , lkMkSafeInd "Eq" (lkStrName1 "Eq") (.sort .zero) [lkStrName2 "Eq" "refl"]
  , lkMkSafeCtor "refl" (lkStrName2 "Eq" "refl") (lkStrName1 "Eq") 0 (.const (lkStrName1 "Eq") [])
  , lkMkSafeInd "Bool" (lkStrName1 "Bool") (.sort (.succ .zero))
      [lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]
  , lkMkSafeCtor "false" (lkStrName2 "Bool" "false") (lkStrName1 "Bool") 0
      (.const (lkStrName1 "Bool") [])
  , lkMkSafeCtor "true" (lkStrName2 "Bool" "true") (lkStrName1 "Bool") 1
      (.const (lkStrName1 "Bool") [])
  , lkMkSafeInd "Nat" ns.natName (.sort (.succ .zero))
      [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"]
  , lkMkSafeCtor "zero" (lkStrName2 "Nat" "zero") ns.natName 0 (.const ns.natName [])
  , lkMkSafeCtor "succ" (lkStrName2 "Nat" "succ") ns.natName 1 (.const ns.natName [])
  , lkMkSafeInd "False" (lkStrName1 "False") (.sort .zero) []
  , lkMkSafeInd "True" (lkStrName1 "True") (.sort .zero) [lkStrName2 "True" "intro"]
  , lkMkSafeCtor "intro" (lkStrName2 "True" "intro") (lkStrName1 "True") 0
      (.const (lkStrName1 "True") []) ]

/-- Concrete `<= std3` `LkEnv` pinning `Qbe3Wp`, `Qbe3WpSingleton`, `evalQbe3Wp`, `Module`,
`Func.wp`, `Quot*`, `Eq`, `Bool`, `Nat`, `False`, `True`, and `qbe3ModTag`/`qbe3ValTag`. -/
@[expose] def lkenvQbe3Witness : LkEnv :=
  { constants := lkenvWitnessEntries.map fun e => (e.2.1, e.2.2)
  , quotInit := true
  , trustLevel := 0 }

private theorem find_map_of_lastStr_nodup :
    ∀ {xs : List (String × LkName × LkConstInfo)},
      (∀ e ∈ xs, lkNameLastStr e.2.1 = some e.1.toUTF8.toList) →
      (xs.map Prod.fst).Nodup →
      ∀ {s nm ci}, (s, nm, ci) ∈ xs →
        (xs.map fun e => (e.2.1, e.2.2)).find? (fun p => p.1 == nm) = some (nm, ci)
  | [], _, _, _, _, _, h => nomatch h
  | (s0, nm0, ci0) :: rest, hLast, hNod, s, nm, ci, hmem => by
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hs h2; injection h2 with hnm hci
      subst hs; subst hnm; subst hci; simp
    · simp only [List.map_cons, List.nodup_cons] at hNod
      have hsNe : s0 ≠ s := fun heq => by
        subst heq; exact hNod.1 (List.mem_map.mpr ⟨(s0, nm, ci), htail, rfl⟩)
      have hnmNe : nm0 ≠ nm := lkName_ne_of_lastStr (hLast _ List.mem_cons_self)
        (hLast _ (List.mem_cons_of_mem _ htail)) hsNe
      rw [beq_eq_false_iff_ne.mpr hnmNe]
      exact find_map_of_lastStr_nodup (fun e he => hLast e (List.mem_cons_of_mem _ he)) hNod.2 htail

private theorem lkenvWitnessEntries_lastStr :
    ∀ e ∈ lkenvWitnessEntries, lkNameLastStr e.2.1 = some e.1.toUTF8.toList := by
  intro e he
  simp only [lkenvWitnessEntries, lkMkSafeDefn, lkMkSafeInd, lkMkSafeCtor, lkMkQuot,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lkenvWitnessEntries_nodup : (lkenvWitnessEntries.map Prod.fst).Nodup := by
  decide

private theorem lkenvQbe3Witness_find_of_mem {s : String} {nm : LkName} {ci : LkConstInfo}
    (hmem : (s, nm, ci) ∈ lkenvWitnessEntries) :
    lkenvQbe3Witness.find? nm = some ci := by
  unfold LkEnv.find? lkenvQbe3Witness
  rw [find_map_of_lastStr_nodup lkenvWitnessEntries_lastStr lkenvWitnessEntries_nodup hmem]; rfl

private theorem lkenvQbe3Witness_contains_of_mem {s : String} {nm : LkName} {ci : LkConstInfo}
    (hmem : (s, nm, ci) ∈ lkenvWitnessEntries) :
    lkenvQbe3Witness.contains nm = true := by
  simp [LkEnv.contains, lkenvQbe3Witness_find_of_mem hmem]

private theorem lkenvQbe3Witness_find_idx (i : Nat) (hi : i < lkenvWitnessEntries.length) :
    lkenvQbe3Witness.find? lkenvWitnessEntries[i].2.1 = some lkenvWitnessEntries[i].2.2 :=
  lkenvQbe3Witness_find_of_mem (List.getElem_mem hi)

private theorem lkenvQbe3Witness_contains_idx (i : Nat) (hi : i < lkenvWitnessEntries.length) :
    lkenvQbe3Witness.contains lkenvWitnessEntries[i].2.1 = true :=
  lkenvQbe3Witness_contains_of_mem (List.getElem_mem hi)

private theorem lkNatProp_consts_sub :
    ∀ (n : Nat) (nm : LkName), nm ∈ lkExprConsts (lkNatProp n) →
      nm = lkStrName1 "False" ∨ nm = lkStrName1 "True" := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nm hmem; unfold lkNatProp at hmem
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte, lkProp0, lkExprConsts, List.mem_singleton] at hmem
      exact Or.inl hmem
    · simp only [h0, ↓reduceDIte, lkPropPair, lkExprConsts, List.mem_append] at hmem
      rcases hmem with hl | hr
      · split at hl
        · simp only [lkProp0, lkExprConsts, List.mem_singleton] at hl; exact Or.inl hl
        · simp only [lkProp1, lkExprConsts, List.mem_singleton] at hl; exact Or.inr hl
      · exact ih (n / 2) (by omega) nm hr

private theorem lkOutProp_consts_sub (o : Qbe3Out) (nm : LkName)
    (h : nm ∈ lkExprConsts (lkOutProp o)) :
    nm = lkStrName1 "False" ∨ nm = lkStrName1 "True" := by
  simp only [lkOutProp, lkBytesProp, lkPropPair, lkExprConsts, List.mem_append] at h
  rcases h with h1 | (h2 | (h3 | h4))
  · exact lkNatProp_consts_sub _ nm h1
  · exact lkNatProp_consts_sub _ nm h2
  · exact lkNatProp_consts_sub _ nm h3
  · exact lkNatProp_consts_sub _ nm h4

private theorem lkOutProp_isGround (o : Qbe3Out) : lkExprIsGround (lkOutProp o) = true :=
  qbe3ConcreteSyntaxCodec.lkOut_ground o

private theorem lkExprIsGround_lam {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
    (ht : lkExprIsGround ty = true) (hb : lkExprIsGround body = true) :
    lkExprIsGround (.lam nm ty body bi) = true := by
  unfold lkExprIsGround at ht hb ⊢
  simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structHasLevelParam, LkExpr.structLooseBVarRange, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_iff_eq] at ht hb ⊢
  exact ⟨⟨⟨⟨⟨ht.1.1.1.1, hb.1.1.1.1⟩, ⟨ht.1.1.1.2, hb.1.1.1.2⟩⟩,
    ⟨ht.1.1.2, hb.1.1.2⟩⟩, ⟨ht.1.2, hb.1.2⟩⟩, by rw [ht.2, hb.2]; rfl⟩

private theorem lkenvQbe3Witness_contains_true :
    lkenvQbe3Witness.contains (lkStrName1 "True") = true :=
  lkenvQbe3Witness_contains_idx 20 (by decide)

private theorem lkenvQbe3Witness_contains_false :
    lkenvQbe3Witness.contains (lkStrName1 "False") = true :=
  lkenvQbe3Witness_contains_idx 19 (by decide)

private theorem lkenvQbe3Witness_contains_bool :
    lkenvQbe3Witness.contains (lkStrName1 "Bool") = true :=
  lkenvQbe3Witness_contains_idx 13 (by decide)

private theorem lkenvQbe3Witness_all_safe :
    ∀ p ∈ lkenvQbe3Witness.constants,
      lkenvQbe3Witness.find? p.1 = some p.2 ∧
      lkConstInfoIsSafeDecl p.1 p.2 ∧
      (∀ e ∈ lkConstInfoDeclExprs p.2, lkExprClosedInLParams p.2.levelParams e = true) ∧
      (∀ nm' ∈ lkConstInfoDirectNames p.2, lkenvQbe3Witness.contains nm' = true) ∧
      (∀ e ∈ lkConstInfoDeclExprs p.2, ∀ nm' ∈ lkExprConsts e,
        lkenvQbe3Witness.contains nm' = true) := by
  have hEvalValCl : lkExprClosedInLParams [] lkEvalQbe3WpVal = true := by
    rw [lkExprClosedInLParams_nil_iff_isGround]
    have hB : lkExprIsGround (.const (lkStrName1 "Bool") []) = true := rfl
    have hP : lkExprIsGround (.sort .zero) = true := rfl
    exact lkExprIsGround_lam hB (lkExprIsGround_lam hB (lkExprIsGround_lam hB
      (lkExprIsGround_lam hB (lkExprIsGround_lam hB
        (lkExprIsGround_lam hP (lkOutProp_isGround qbe3Out42))))))
  have hEvalValConsts : ∀ nm' ∈ lkExprConsts lkEvalQbe3WpVal,
      lkenvQbe3Witness.contains nm' = true := fun nm' h => by
    simp only [lkEvalQbe3WpVal, lkExprConsts, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | ho
    · exact lkenvQbe3Witness_contains_bool
    · exact lkenvQbe3Witness_contains_bool
    · exact lkenvQbe3Witness_contains_bool
    · exact lkenvQbe3Witness_contains_bool
    · exact lkenvQbe3Witness_contains_bool
    · rcases lkOutProp_consts_sub qbe3Out42 nm' ho with rfl | rfl
      · exact lkenvQbe3Witness_contains_false
      · exact lkenvQbe3Witness_contains_true
  have hCont : ∀ (i : Nat) (hi : i < lkenvWitnessEntries.length) {nm : LkName},
      lkenvWitnessEntries[i].2.1 = nm → lkenvQbe3Witness.contains nm = true :=
    fun i hi _ heq => heq ▸ lkenvQbe3Witness_contains_idx i hi
  have hNil : ∀ nm' ∈ ([] : List LkName), lkenvQbe3Witness.contains nm' = true :=
    fun _ h => nomatch h
  have hCons : ∀ {a : LkName} {xs : List LkName},
      lkenvQbe3Witness.contains a = true →
      (∀ nm' ∈ xs, lkenvQbe3Witness.contains nm' = true) →
      ∀ nm' ∈ a :: xs, lkenvQbe3Witness.contains nm' = true := by
    intro a xs ha hxs nm' hm
    rcases List.mem_cons.mp hm with rfl | h'; exact ha; exact hxs nm' h'
  intro p hp
  simp only [lkenvQbe3Witness, List.mem_map] at hp
  obtain ⟨⟨s, nm, ci⟩, he, rfl⟩ := hp
  have hFind : lkenvQbe3Witness.find? nm = some ci := lkenvQbe3Witness_find_of_mem he
  simp only [lkenvWitnessEntries, lkMkSafeDefn, lkMkSafeInd, lkMkSafeCtor, lkMkQuot,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he |
    he | he | he | he | he | he | he | he
  all_goals
    injection he with hs h2; injection h2 with hnm hci
    subst hs; subst hnm; subst hci
    dsimp only [LkConstInfo.levelParams, LkConstInfo.toConstantVal]
    refine ⟨hFind, ?_, ?_, ?_, ?_⟩
    · first
        | exact ⟨rfl,
            lkName_not_quotPrim_of_lastStr rfl (by decide) (by decide) (by decide) (by decide),
            lkName_not_quotPrim_of_lastStr rfl (by decide) (by decide) (by decide) (by decide)⟩
        | exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        | exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        | exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        | exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · intro e he'
      simp only [lkConstInfoDeclExprs, List.mem_cons, List.not_mem_nil, or_false] at he'
      first
        | (rcases he' with rfl | rfl
           · rw [lkExprClosedInLParams_nil_iff_isGround]; rfl
           · exact hEvalValCl)
        | (rcases he' with rfl | rfl <;> (rw [lkExprClosedInLParams_nil_iff_isGround]; rfl))
        | (subst he'; rw [lkExprClosedInLParams_nil_iff_isGround]; rfl)
    · dsimp only [lkConstInfoDirectNames, List.append_nil, List.nil_append, List.cons_append]
      repeat
        refine hCons ?_ ?_
        · first
            | exact hCont 0 (by decide) rfl  | exact hCont 1 (by decide) rfl
            | exact hCont 2 (by decide) rfl  | exact hCont 3 (by decide) rfl
            | exact hCont 4 (by decide) rfl  | exact hCont 5 (by decide) rfl
            | exact hCont 6 (by decide) rfl  | exact hCont 11 (by decide) rfl
            | exact hCont 12 (by decide) rfl | exact hCont 13 (by decide) rfl
            | exact hCont 14 (by decide) rfl | exact hCont 15 (by decide) rfl
            | exact hCont 16 (by decide) rfl | exact hCont 17 (by decide) rfl
            | exact hCont 18 (by decide) rfl | exact hCont 19 (by decide) rfl
            | exact hCont 20 (by decide) rfl | exact hCont 21 (by decide) rfl
      exact hNil
    · intro e he'
      simp only [lkConstInfoDeclExprs, List.mem_cons, List.not_mem_nil, or_false] at he'
      first
        | (subst he'
           dsimp only [lkExprConsts, List.append_nil, List.nil_append, List.cons_append]
           repeat
             refine hCons ?_ ?_
             · first
                 | exact hCont 11 (by decide) rfl | exact hCont 13 (by decide) rfl
                 | exact hCont 16 (by decide) rfl | exact hCont 20 (by decide) rfl
           exact hNil)
        | (rcases he' with rfl | rfl <;>
           first
             | exact hEvalValConsts
             | (dsimp only [lkEvalType, lkSingType, lkSingVal, lkTagType, lkTagVal, lkExprConsts,
                  List.append_nil, List.nil_append, List.cons_append]
                repeat
                  refine hCons ?_ ?_
                  · first
                      | exact hCont 13 (by decide) rfl | exact hCont 20 (by decide) rfl
                exact hNil))

private theorem lkenvQbe3Witness_closed_std3_of_consts {e : LkExpr}
    (hg : lkExprIsGround e = true)
    (hc : ∀ nm ∈ lkExprConsts e, lkenvQbe3Witness.contains nm = true) :
    LkExprClosedStd3 lkenvQbe3Witness e := by
  have hStep : ∀ a b, lkenvQbe3Witness.contains a = true →
      LkConstStep lkenvQbe3Witness a b → lkenvQbe3Witness.contains b = true := by
    intro a b ha ⟨ci, hfind, hsub⟩
    have hmem : (a, ci) ∈ lkenvQbe3Witness.constants := by
      unfold LkEnv.find? at hfind
      cases hf : lkenvQbe3Witness.constants.find? (fun p => p.1 == a) with
      | none => rw [hf] at hfind; cases hfind
      | some p =>
        rw [hf] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind
        have hmemP := List.mem_of_find?_eq_some hf
        have hpa : p.1 = a := beq_iff_eq.mp
          (List.find?_some (p := fun q : LkName × LkConstInfo => q.1 == a) hf)
        cases p; dsimp only at hpa hfind; subst hpa; subst hfind; exact hmemP
    have hall := lkenvQbe3Witness_all_safe (a, ci) hmem
    rcases hsub with hd | ⟨e', he', hb⟩
    · exact hall.2.2.2.1 b hd
    · exact hall.2.2.2.2 e' he' b hb
  have hReach : ∀ a b, lkenvQbe3Witness.contains a = true →
      LkConstReach lkenvQbe3Witness a b → lkenvQbe3Witness.contains b = true := by
    intro a b ha hr
    induction hr with
    | refl _ => exact ha
    | step hs _ ih => exact ih (hStep _ _ ha hs)
  refine ⟨hg, fun nm ⟨nm0, hnm0, hr⟩ => ?_⟩
  have hcont := hReach nm0 nm (hc nm0 hnm0) hr
  unfold LkEnv.contains LkEnv.find? at hcont
  cases hf : lkenvQbe3Witness.constants.find? (fun p => p.1 == nm) with
  | none => rw [hf] at hcont; cases hcont
  | some p =>
    have hmemP := List.mem_of_find?_eq_some hf
    have hpa : p.1 = nm := beq_iff_eq.mp (List.find?_some (p := fun q : LkName × LkConstInfo =>
      q.1 == nm) hf)
    have hall := lkenvQbe3Witness_all_safe p hmemP
    rw [hpa] at hall
    exact ⟨p.2, hall.1, hall.2.1, hall.2.2.1⟩

private theorem lkEvalQbe3WpVal_isGround : lkExprIsGround lkEvalQbe3WpVal = true := by
  have hB : lkExprIsGround (.const (lkStrName1 "Bool") []) = true := rfl
  have hP : lkExprIsGround (.sort .zero) = true := rfl
  exact lkExprIsGround_lam hB (lkExprIsGround_lam hB (lkExprIsGround_lam hB
    (lkExprIsGround_lam hB (lkExprIsGround_lam hB
      (lkExprIsGround_lam hP (lkOutProp_isGround qbe3Out42))))))

private theorem lkEvalQbe3Wp_whnf_out42 (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (h : LkExpr) :
    LkWhnfRel lkenvQbe3Witness
      (lkMkEvalQbe3WpApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2 h)
      (lkOutProp qbe3Out42) := by
  let C := qbe3ConcreteSyntaxCodec
  let args := [C.lkMod mod, C.lkSym fn, C.lkBytes b0, C.lkBytes b1, C.lkBytes b2, h]
  have hDelta : LkWhnfStep lkenvQbe3Witness
      (lkMkEvalQbe3WpApp {} C mod fn b0 b1 b2 h)
      (lkMkAppSpine lkEvalQbe3WpVal args) := by
    apply LkWhnfStep.delta
    dsimp only [lkMkEvalQbe3WpApp, lkUnfoldDefnPure, lkMkAppSpine, List.foldl, lkAppSpine,
      lkAppSpineAcc]
    have hfind := lkenvQbe3Witness_find_idx 2 (by decide)
    simp only [LkEnv.findDefn?, lkenvWitnessEntries, lkMkSafeDefn, List.getElem_cons_succ,
      List.getElem_cons_zero] at hfind ⊢
    rw [hfind]
    have hinst := (lkExpr_isGround_fixed_points _ lkEvalQbe3WpVal_isGround).2.2.2.2 [] []
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, hinst]
    rfl
  have hBeta : LkWhnfStep lkenvQbe3Witness
      (lkMkAppSpine lkEvalQbe3WpVal args)
      (lkOutProp qbe3Out42) := by
    have hstep := LkWhnfStep.betaMany (env := lkenvQbe3Witness)
      lkEvalQbe3WpVal (lkOutProp qbe3Out42) args 6 (by decide) (by simp [args])
      (by simp [args, lkEvalQbe3WpVal, lkPeelLams])
    have hfix := (lkExpr_isGround_fixed_points _ (lkOutProp_isGround qbe3Out42)).2.2.1 0
      (args.take 6) true
    rw [hfix] at hstep
    simpa [args, lkMkAppSpine] using hstep
  exact .step hDelta (.step hBeta (.refl _))

/-- **Concrete Inhabitant of `LkEnvPinnedForQbe3` (Bounded `Sort 0..8`, `0` extra hyps!):** -/
theorem nv_lkenvQbe3Witness_pinned_bounded8 :
    LkEnvPinnedForQbe3 {} qbe3ConcreteSyntaxCodec
      (lkTrSpecGateB8 budQbe3Witness8 envQbe3Witness lkenvQbe3Witness) lkenvQbe3Witness where
  qbe3Wp_pinned := by
    have hf : lkenvQbe3Witness.find? ({} : Qbe3KernelNames).qbe3WpName =
        some (.defnInfo ⟨⟨({} : Qbe3KernelNames).qbe3WpName, [], .sort .zero⟩,
          .const (lkStrName1 "True") [], .abbrevHint, .safeDef,
          [({} : Qbe3KernelNames).qbe3WpName]⟩) := lkenvQbe3Witness_find_idx 0 (by decide)
    exact ⟨_, by rw [LkEnv.findDefn?, hf], rfl, rfl⟩
  qbe3WpSingleton_pinned := by
    have hf : lkenvQbe3Witness.find? ({} : Qbe3KernelNames).qbe3WpSingletonName =
        some (.defnInfo ⟨⟨({} : Qbe3KernelNames).qbe3WpSingletonName, [], lkSingType⟩,
          lkSingVal, .abbrevHint, .safeDef,
          [({} : Qbe3KernelNames).qbe3WpSingletonName]⟩) := lkenvQbe3Witness_find_idx 1 (by decide)
    exact ⟨_, by rw [LkEnv.findDefn?, hf], rfl, rfl⟩
  evalQbe3Wp_pinned := by
    have hf : lkenvQbe3Witness.find? ({} : Qbe3KernelNames).evalQbe3WpName =
        some (.defnInfo ⟨⟨({} : Qbe3KernelNames).evalQbe3WpName, [], lkEvalType⟩,
          lkEvalQbe3WpVal, .abbrevHint, .safeDef,
          [({} : Qbe3KernelNames).evalQbe3WpName]⟩) := lkenvQbe3Witness_find_idx 2 (by decide)
    exact ⟨_, by rw [LkEnv.findDefn?, hf], rfl, rfl⟩
  module_pinned := ⟨_, lkenvQbe3Witness_find_idx 3 (by decide), rfl⟩
  funcWp_pinned := by
    have hf : lkenvQbe3Witness.find? ({} : Qbe3KernelNames).funcWpName =
        some (.defnInfo ⟨⟨({} : Qbe3KernelNames).funcWpName, [], .sort .zero⟩,
          .const (lkStrName1 "True") [], .abbrevHint, .safeDef,
          [({} : Qbe3KernelNames).funcWpName]⟩) := lkenvQbe3Witness_find_idx 4 (by decide)
    exact ⟨_, by rw [LkEnv.findDefn?, hf], rfl⟩
  quot_init := rfl
  quot_primitives_pinned := fun nm k hk => by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, lkenvQbe3Witness_find_idx 7 (by decide), rfl, rfl⟩
    · exact ⟨_, lkenvQbe3Witness_find_idx 8 (by decide), rfl, rfl⟩
    · exact ⟨_, lkenvQbe3Witness_find_idx 9 (by decide), rfl, rfl⟩
    · exact ⟨_, lkenvQbe3Witness_find_idx 10 (by decide), rfl, rfl⟩
  eq_induct_pinned := ⟨_, lkenvQbe3Witness_find_idx 11 (by decide), rfl, rfl⟩
  bool_induct_pinned := ⟨_, lkenvQbe3Witness_find_idx 13 (by decide), rfl, rfl⟩
  nat_induct_pinned := ⟨_, lkenvQbe3Witness_find_idx 16 (by decide), rfl, rfl⟩
  evalQbe3Wp_defEq := by
    intro mod fn b0 b1 b2 hwp h _ hgate
    obtain ⟨h', ty', _, htrTy, htyB, _⟩ := hgate
    rw [trExprS_qbe3WpSingletonType_inv htrTy] at htyB
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      ret42_of_vQbe3Sing_inhabited_b8 (Qbe3WpSingleton.toModuleWf hwp) htyB
    obtain ⟨_, heq42⟩ := qbe3Ret42_qbe3WpSingleton
    have houtEq : evalQbe3Wp qbe3Ret42Mod "qbe3_ret42" ByteArray.empty ByteArray.empty
        ByteArray.empty hwp = qbe3Out42 := heq42
    rw [houtEq]
    exact .whnfL (lkEvalQbe3Wp_whnf_out42 _ _ _ _ _ _) (.refl _)

/-- **Concrete Inhabitant of `LkEnvPinnedForQbe3` (Unbounded `∀ u`, parametric in `H`):** -/
theorem nv_lkenvQbe3Witness_pinned_unbounded.{u} (H : OmegaInaccessible.{u}) :
    LkEnvPinnedForQbe3 {} qbe3ConcreteSyntaxCodec
      (lkTrSpecGate envQbe3Witness lkenvQbe3Witness) lkenvQbe3Witness where
  qbe3Wp_pinned := nv_lkenvQbe3Witness_pinned_bounded8.qbe3Wp_pinned
  qbe3WpSingleton_pinned := nv_lkenvQbe3Witness_pinned_bounded8.qbe3WpSingleton_pinned
  evalQbe3Wp_pinned := nv_lkenvQbe3Witness_pinned_bounded8.evalQbe3Wp_pinned
  module_pinned := nv_lkenvQbe3Witness_pinned_bounded8.module_pinned
  funcWp_pinned := nv_lkenvQbe3Witness_pinned_bounded8.funcWp_pinned
  quot_init := rfl
  quot_primitives_pinned := nv_lkenvQbe3Witness_pinned_bounded8.quot_primitives_pinned
  eq_induct_pinned := nv_lkenvQbe3Witness_pinned_bounded8.eq_induct_pinned
  bool_induct_pinned := nv_lkenvQbe3Witness_pinned_bounded8.bool_induct_pinned
  nat_induct_pinned := nv_lkenvQbe3Witness_pinned_bounded8.nat_induct_pinned
  evalQbe3Wp_defEq := by
    intro mod fn b0 b1 b2 hwp h _ hgate
    obtain ⟨h', ty', _, htrTy, hty, _⟩ := hgate
    rw [trExprS_qbe3WpSingletonType_inv htrTy] at hty
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      ret42_of_vQbe3Sing_inhabited_top H (Qbe3WpSingleton.toModuleWf hwp)
        (IsDefEqB.iff_isDefEq.mpr hty)
    obtain ⟨_, heq42⟩ := qbe3Ret42_qbe3WpSingleton
    have houtEq : evalQbe3Wp qbe3Ret42Mod "qbe3_ret42" ByteArray.empty ByteArray.empty
        ByteArray.empty hwp = qbe3Out42 := heq42
    rw [houtEq]
    exact .whnfL (lkEvalQbe3Wp_whnf_out42 _ _ _ _ _ _) (.refl _)

/-! ## 2. Positive ProofGate Acceptance, Negative Rejection, & Zero-Hyp Mutation 6 Refutation -/

private theorem trExprS_lkNatProp_fwd {env : SpecVEnv} {lkenv : LkEnv} :
    ∀ (n : Nat) (Δ : VLCtx), TrExprS env lkenv [] Δ (lkNatProp n) (vNatProp n) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Δ; unfold lkNatProp vNatProp
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte]; exact .const rfl
    · simp only [h0, ↓reduceDIte]
      refine .forallE ?_ (ih (n / 2) (by omega) _)
      split <;> exact .const rfl

private theorem trExprS_lkListProp_fwd {α : Type} {fL : α → LkExpr} {fV : α → VExpr}
    {env : SpecVEnv} {lkenv : LkEnv}
    (hf : ∀ x Δ, TrExprS env lkenv [] Δ (fL x) (fV x)) :
    ∀ xs Δ, TrExprS env lkenv [] Δ (lkListProp fL xs) (vListProp fV xs)
  | [], _ => .const rfl
  | x :: xs, Δ => .forallE (hf x Δ) (trExprS_lkListProp_fwd hf xs _)

private theorem trExprS_lkTyProp_fwd {env : SpecVEnv} {lkenv : LkEnv} :
    ∀ t Δ, TrExprS env lkenv [] Δ (lkTyProp t) (vTyProp t)
  | .bool, Δ => .forallE (trExprS_lkNatProp_fwd 0 Δ) (.const rfl)
  | .bits n, Δ => .forallE (trExprS_lkNatProp_fwd 1 Δ) (trExprS_lkNatProp_fwd n _)
  | .float _, Δ => .forallE (trExprS_lkNatProp_fwd 2 Δ) (trExprS_lkNatProp_fwd _ _)
  | .pair a b, Δ => .forallE (trExprS_lkNatProp_fwd 3 Δ)
      (.forallE (trExprS_lkTyProp_fwd a _) (trExprS_lkTyProp_fwd b _))

private theorem trExprS_lkRodataItemProp_fwd {env : SpecVEnv} {lkenv : LkEnv} :
    ∀ it Δ, TrExprS env lkenv [] Δ (lkRodataItemProp it) (vRodataItemProp it)
  | .bytes _, Δ => .forallE (trExprS_lkNatProp_fwd 0 Δ) (trExprS_lkNatProp_fwd _ _)
  | .zero n, Δ => .forallE (trExprS_lkNatProp_fwd 1 Δ) (trExprS_lkNatProp_fwd n _)
  | .fnPtr _, Δ => .forallE (trExprS_lkNatProp_fwd 2 Δ) (trExprS_lkNatProp_fwd _ _)
  | .roPtr _ _, Δ => .forallE (trExprS_lkNatProp_fwd 3 Δ)
      (.forallE (trExprS_lkNatProp_fwd _ _) (trExprS_lkNatProp_fwd _ _))

private theorem trExprS_qbe3SingType_fwd (env : SpecVEnv) (lkenv : LkEnv)
    (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray) :
    TrExprS env lkenv [] .empty
      (lkMkQbe3WpSingletonType {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2)
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2) := by
  have hBool : ∀ b Δ, TrExprS env lkenv [] Δ (Qbe3WpKernelSound.lkBoolConst b) (vBoolCtor b) :=
    fun b _ => by cases b <;> exact .const rfl
  have hMod : TrExprS env lkenv [] .empty (qbe3ConcreteSyntaxCodec.lkMod mod)
      (qbe3ConcreteSyntaxCodec.vMod mod) :=
    .app (.app (.const rfl) (hBool (isRet42Mod mod) .empty))
      (.forallE (trExprS_lkNatProp_fwd (encodeModuleToNat mod) .empty)
        (.forallE (trExprS_lkListProp_fwd (fun _ Δ =>
          .forallE (trExprS_lkNatProp_fwd _ Δ)
            (.forallE (trExprS_lkListProp_fwd trExprS_lkTyProp_fwd _ _)
              (trExprS_lkListProp_fwd trExprS_lkTyProp_fwd _ _))) mod.externs _)
          (.forallE (trExprS_lkListProp_fwd (fun s Δ => trExprS_lkNatProp_fwd
              (encodeBytes s.toUTF8.toList) Δ) mod.exits _)
            (trExprS_lkListProp_fwd (fun r Δ =>
              .forallE (trExprS_lkNatProp_fwd (encodeBytes r.name.toUTF8.toList) Δ)
                (.forallE (trExprS_lkNatProp_fwd r.align _)
                  (.forallE (trExprS_lkListProp_fwd trExprS_lkRodataItemProp_fwd r.items _)
                    (trExprS_lkNatProp_fwd r.isGlobal.toNat _)))) mod.rodata _))))
  have hSym : TrExprS env lkenv [] .empty (qbe3ConcreteSyntaxCodec.lkSym fn)
      (qbe3ConcreteSyntaxCodec.vSym fn) :=
    .app (.app (.const rfl) (hBool (fn == "qbe3_ret42") .empty))
      (trExprS_lkNatProp_fwd (encodeBytes fn.toUTF8.toList) .empty)
  have hB : ∀ b, TrExprS env lkenv [] .empty (qbe3ConcreteSyntaxCodec.lkBytes b)
      (qbe3ConcreteSyntaxCodec.vBytes b) := fun b =>
    .app (.app (.const rfl) (hBool (b == ByteArray.empty) .empty))
      (trExprS_lkNatProp_fwd (encodeByteArray b) .empty)
  exact .app (.app (.app (.app (.app (.const rfl) hMod) hSym) (hB b0)) (hB b1)) (hB b2)

private theorem isDefEqB_vQbe3Sing_ret42_eq_true :
    IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty)
      (.const vNameTrue []) (.sort .zero) := by
  have hB := nv_envQbe3Witness_hasBool_bud8
  have hcl := (wfStd3B_model_exists boundedHierarchy8 nv_envQbe3Witness_wfStd3B8).1
  have hle := nv_envQbe3Witness_wf.2.2
  have hF := hle.1 _ _ envPrelude_has_false
  have hT := hle.1 _ _ envPrelude_has_true
  have hEq := hle.1 _ _ envPrelude_has_eq_const
  have hokF := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false
  have hokT := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_true
  have hokEq1 := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_eq1
  have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.const vNameBool []) (.sort (.succ .zero)) := fun _ =>
    .constDF hB.bool_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hB.ok_bool
  have hPropTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.sort .zero) (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hBoolT : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.const vNameBoolTrue []) (.const vNameBool []) := fun _ =>
    .constDF hB.true_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hB.ok_true
  have hBoolF : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.const vNameBoolFalse []) (.const vNameBool []) := fun _ =>
    .constDF hB.false_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hB.ok_false
  have hTrue : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.const vNameTrue []) (.sort .zero) := fun _ =>
    .constDF hT rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokT
  have hFalse : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
      (.const vNameFalse []) (.sort .zero) := fun _ =>
    .constDF hF rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokF
  have hTagTrue : ∀ {tagNm : VName} {P : VExpr},
      envQbe3Witness.defeqs ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩ →
      budQbe3Witness8.okDefEq ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩ [] →
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] P (.sort .zero) →
      IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (.app (.app (.const tagNm []) (.const vNameBoolTrue [])) P)
        (.const vNameBoolTrue []) (.const vNameBool []) := by
    intro tagNm P hdf hok hP
    have hUnf : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (.const tagNm []) vQbe3TagVal vQbe3TagType := by
      have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budQbe3Witness8)
        (env := envQbe3Witness) (U := 0) (v := fun _ => 0) (Γ := []) (ls := []) hdf rfl
        (fun _ h => by cases h) hok
      have hw := hcl.2 _ hdf
      change IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (VExpr.instL (VLevel.params 0) (.const tagNm []))
        (VExpr.instL (VLevel.params 0) vQbe3TagVal)
        (VExpr.instL (VLevel.params 0) vQbe3TagType) at h0
      rw [VExpr.instL_id (U := 0) hw.1.1, VExpr.instL_id (U := 0) hw.2.1.1,
        VExpr.instL_id (U := 0) hw.2.2.1] at h0
      exact h0
    have h1 : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (.app (.const tagNm []) (.const vNameBoolTrue []))
        (.lam (.sort .zero) (.const vNameBoolTrue []))
        (.forallE (.sort .zero) (.const vNameBool [])) :=
      .trans (.appDF hUnf (hBoolT []))
        (.beta (by simp [VLevel.eval]) (hBoolTy [])
          (.lamDF (by simp [VLevel.eval]) (hPropTy _) (.bvar (.succ .zero))) (hBoolT []))
    exact .trans (.appDF h1 hP) (.beta (by simp [VLevel.eval]) (hPropTy []) (hBoolT _) hP)
  have hPair : ∀ {Γ a b},
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ a (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) (a :: Γ) b
        (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ (vPropPair a b)
        (.sort .zero) :=
    fun ha hb => hasTypeB_forall_prop (u := .zero) trivial (by simp [VLevel.eval]) (by omega)
      (by omega) ha hb
  have hModPayTy : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (vModPayloadProp qbe3Ret42Mod) (.sort .zero) :=
    hPair (hasTypeB_vNatProp (by omega) (by omega) hF hokF hT hokT _ 0 _ [])
      (hPair (hFalse _) (hPair (hFalse _) (hFalse _)))
  have hModEq : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (qbe3ConcreteSyntaxCodec.vMod qbe3Ret42Mod) (.const vNameBoolTrue [])
      (.const vNameBool []) := by
    dsimp only [qbe3ConcreteSyntaxCodec]; rw [isRet42Mod_self]
    exact hTagTrue envQbe3Witness_defeq_modTag budQbe3Witness8_okDefEq_modTag hModPayTy
  have hSymEq : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (qbe3ConcreteSyntaxCodec.vSym "qbe3_ret42") (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    hTagTrue envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag
      (hasTypeB_vNatProp (by omega) (by omega) hF hokF hT hokT _ 0 _ [])
  have hEmptyEq : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (qbe3ConcreteSyntaxCodec.vBytes ByteArray.empty) (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    hTagTrue envQbe3Witness_defeq_valTag budQbe3Witness8_okDefEq_valTag
      (hasTypeB_vNatProp (by omega) (by omega) hF hokF hT hokT _ 0 _ [])
  have hSingUnf : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (.const vNameQbe3Sing []) vQbe3SingVal vQbe3SingType := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budQbe3Witness8)
      (env := envQbe3Witness) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
      envQbe3Witness_defeq_sing rfl (fun _ h => by cases h) budQbe3Witness8_okDefEq_sing
    have hw := hcl.2 _ envQbe3Witness_defeq_sing
    change IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (VExpr.instL (VLevel.params 0) (.const vNameQbe3Sing []))
      (VExpr.instL (VLevel.params 0) vQbe3SingVal)
      (VExpr.instL (VLevel.params 0) vQbe3SingType) at h0
    rw [VExpr.instL_id (U := 0) hw.1.1, VExpr.instL_id (U := 0) hw.2.1.1,
      VExpr.instL_id (U := 0) hw.2.2.1] at h0
    exact h0
  let k1 := vBoolRecProp (.const vNameTrue []) (.const vNameBoolTrue [])
  let k2 := vBoolRecProp k1 (.const vNameBoolTrue [])
  let k3 := vBoolRecProp k2 (.const vNameBoolTrue [])
  let k4 := vBoolRecProp k3 (.const vNameBoolTrue [])
  let k5 := vBoolRecProp k4 (.const vNameBoolTrue [])
  have hAppSing : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty)
      (VExpr.apps vQbe3SingVal (List.replicate 5 (.const vNameBoolTrue []))) (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF hSingUnf hModEq) hSymEq) hEmptyEq) hEmptyEq) hEmptyEq
  have hRecTy : ∀ {Γ k b},
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ k (.sort .zero) →
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ b
        (.const vNameBool []) →
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
        (vBoolRecProp k b) (.sort .zero) := fun hk hb => hasTypeB_vBoolRecProp hB hEq hokEq1 hk hb
  have hRed5 : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (VExpr.apps vQbe3SingVal (List.replicate 5 (.const vNameBoolTrue []))) k5 (.sort .zero) := by
    have hb1 := IsDefEqB.beta (by simp [VLevel.eval]) (hBoolTy [])
      (.lamDF (by simp [VLevel.eval]) (hBoolTy _) (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (.lamDF (by simp [VLevel.eval]) (hBoolTy _) (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
          (hRecTy (hRecTy (hRecTy (hRecTy (hRecTy (hTrue _) (.bvar .zero))
            (.bvar (.succ .zero))) (.bvar (.succ (.succ .zero))))
            (.bvar (.succ (.succ (.succ .zero)))))
            (.bvar (.succ (.succ (.succ (.succ .zero)))))))))) (hBoolT [])
    have hb2 := IsDefEqB.beta (by simp [VLevel.eval]) (hBoolTy [])
      (.lamDF (by simp [VLevel.eval]) (hBoolTy _) (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
          (hRecTy (hRecTy (hRecTy (hRecTy (hRecTy (hTrue _) (.bvar .zero))
            (.bvar (.succ .zero))) (.bvar (.succ (.succ .zero))))
            (.bvar (.succ (.succ (.succ .zero))))) (hBoolT _))))) (hBoolT [])
    have hb3 := IsDefEqB.beta (by simp [VLevel.eval]) (hBoolTy [])
      (.lamDF (by simp [VLevel.eval]) (hBoolTy _) (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (hRecTy (hRecTy (hRecTy (hRecTy (hRecTy (hTrue _) (.bvar .zero))
          (.bvar (.succ .zero))) (.bvar (.succ (.succ .zero)))) (hBoolT _)) (hBoolT _))))
      (hBoolT [])
    have hb4 := IsDefEqB.beta (by simp [VLevel.eval]) (hBoolTy [])
      (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (hRecTy (hRecTy (hRecTy (hRecTy (hRecTy (hTrue _) (.bvar .zero))
          (.bvar (.succ .zero))) (hBoolT _)) (hBoolT _)) (hBoolT _))) (hBoolT [])
    have hb5 := IsDefEqB.beta (by simp [VLevel.eval]) (hBoolTy [])
      (hRecTy (hRecTy (hRecTy (hRecTy (hRecTy (hTrue _) (.bvar .zero))
        (hBoolT _)) (hBoolT _)) (hBoolT _)) (hBoolT _)) (hBoolT [])
    exact .trans
      (.appDF (.appDF (.appDF (.appDF hb1 (hBoolT [])) (hBoolT [])) (hBoolT [])) (hBoolT []))
      (.trans (.appDF (.appDF (.appDF hb2 (hBoolT [])) (hBoolT [])) (hBoolT []))
        (.trans (.appDF (.appDF hb3 (hBoolT [])) (hBoolT []))
          (.trans (.appDF hb4 (hBoolT [])) hb5)))
  have hMotTy : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (.forallE (.const vNameBool []) (.sort (.succ .zero))) (.sort (.succ (.succ .zero))) :=
    .defeq (u := .succ (.imax (.succ .zero) (.succ (.succ .zero)))) (by simp [VLevel.eval])
      (.sortDF (l1 := .imax (.succ .zero) (.succ (.succ .zero))) (l2 := .succ (.succ .zero))
        ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval]) (by simp [VLevel.eval]))
      (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval]) (hBoolTy [])
        (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])))
  have hIotaStep : ∀ {k : VExpr},
      HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] k (.sort .zero) →
      k.ClosedN 0 →
      IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (vBoolRecProp k (.const vNameBoolTrue [])) k (.sort .zero) := by
    intro k hk hclK
    have hIota := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budQbe3Witness8)
      (env := envQbe3Witness) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [.succ .zero])
      hB.iota_true rfl (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (by simpa [VLevel.eval] using hB.ok_iota_true1)
    let mot := VExpr.lam (.const vNameBool []) (.sort .zero)
    have hMot : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ mot
        (.forallE (.const vNameBool []) (.sort (.succ .zero))) := fun Γ =>
      .lamDF (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _)
    have hBetaF : ∀ Γ, IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
        (.app mot (.const vNameBoolFalse [])) (.sort .zero) (.sort (.succ .zero)) := fun Γ =>
      .beta (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _) (hBoolF Γ)
    have hBetaT : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (.app mot (.const vNameBoolTrue [])) (.sort .zero) (.sort (.succ .zero)) :=
      .beta (by simp [VLevel.eval]) (hBoolTy []) (hPropTy _) (hBoolT [])
    have hEqFT : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
        vEqBoolFalseTrue (.app mot (.const vNameBoolFalse [])) := fun Γ =>
      .defeq (by simp [VLevel.eval]) (.symm (hBetaF Γ))
        (.appDF (.appDF (.appDF
          (.constDF hEq rfl rfl
            (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
            (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
            (.cons (fun _ => rfl) .nil)
            (by simpa [VLevel.eval] using hokEq1)) (hBoolTy Γ)) (hBoolF Γ)) (hBoolT Γ))
    have hkT : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        k (.app mot (.const vNameBoolTrue [])) :=
      .defeq (by simp [VLevel.eval]) (.symm hBetaT) hk
    have hApp0 : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (VExpr.apps (vBoolIotaTrue.lhs.instL [.succ .zero]) [mot, vEqBoolFalseTrue, k])
        (VExpr.apps (vBoolIotaTrue.rhs.instL [.succ .zero]) [mot, vEqBoolFalseTrue, k])
        (.sort .zero) :=
      .defeq (by simp [VLevel.eval]) hBetaT
        (.appDF (.appDF (.appDF hIota (hMot [])) (hEqFT [])) hkT)
    have hM0F : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0)
        [.forallE (.const vNameBool []) (.sort (.succ .zero))]
        (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.succ .zero)) := by
      have hb0 : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0)
          [.forallE (.const vNameBool []) (.sort (.succ .zero))] (.bvar 0)
          (.forallE (.const vNameBool []) (.sort (.succ .zero))) := .bvar .zero
      exact .appDF hb0 (hBoolF _)
    have hM0T : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0)
        [.app (.bvar 0) (.const vNameBoolFalse []),
          .forallE (.const vNameBool []) (.sort (.succ .zero))]
        (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.succ .zero)) := by
      have hb1 : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0)
          [.app (.bvar 0) (.const vNameBoolFalse []),
            .forallE (.const vNameBool []) (.sort (.succ .zero))] (.bvar 1)
          (.forallE (.const vNameBool []) (.sort (.succ .zero))) := .bvar (.succ .zero)
      exact .appDF hb1 (hBoolT _)
    have hMotF : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (.app mot (.const vNameBoolFalse [])) (.sort (.succ .zero)) :=
      .appDF (hMot []) (hBoolF [])
    have hMotT : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
        (.app mot (.const vNameBoolTrue [])) (.sort (.succ .zero)) := fun Γ =>
      .appDF (hMot Γ) (hBoolT Γ)
    have hIotaLhs : vBoolIotaTrue.lhs.instL [.succ .zero] =
        .lam (.forallE (.const vNameBool []) (.sort (.succ .zero)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
              (VExpr.apps (.const vNameBool.mkRec [.succ .zero])
                [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolTrue []]))) := rfl
    have hIotaRhs : vBoolIotaTrue.rhs.instL [.succ .zero] =
        .lam (.forallE (.const vNameBool []) (.sort (.succ .zero)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))) := rfl
    have hLhsRed : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (VExpr.apps (vBoolIotaTrue.lhs.instL [.succ .zero]) [mot, vEqBoolFalseTrue, k])
        (vBoolRecProp k (.const vNameBoolTrue [])) (.sort .zero) := by
      rw [hIotaLhs]
      have hRec : ∀ Γ, HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) Γ
          (.const vNameBool.mkRec [.succ .zero]) (vBoolRecType.instL [.succ .zero]) := fun _ =>
        .constDF hB.rec_const rfl rfl
          (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
          (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
          (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hB.ok_rec1)
      have hb1 := IsDefEqB.beta (by simp [VLevel.eval]) hMotTy
        (.lamDF (by simp [VLevel.eval]) hM0F (.lamDF (by simp [VLevel.eval]) hM0T
          (.appDF (.appDF (.appDF (.appDF (hRec _) (.bvar (.succ (.succ .zero))))
            (.bvar (.succ .zero))) (.bvar .zero)) (hBoolT _)))) (hMot [])
      have hb2 := IsDefEqB.beta (by simp [VLevel.eval]) hMotF
        (.lamDF (by simp [VLevel.eval]) (hMotT _)
          (.appDF (.appDF (.appDF (.appDF (hRec _) (hMot _))
            (.bvar (.succ .zero))) (.bvar .zero)) (hBoolT _))) (hEqFT [])
      have hb3 := IsDefEqB.beta (by simp [VLevel.eval]) (hMotT [])
        (.appDF (.appDF (.appDF (.appDF (hRec _) (hMot _)) (hEqFT _)) (.bvar .zero)) (hBoolT _))
        hkT
      have htr := IsDefEqB.defeq (by simp [VLevel.eval]) hBetaT
        (.trans (.appDF (.appDF hb1 (hEqFT [])) hkT) (.trans (.appDF hb2 hkT) hb3))
      have hclEq : vEqBoolFalseTrue.ClosedN 0 := (VExpr.wf_of_wfBool (U := 0) (by decide)).2
      simpa [VExpr.apps, VExpr.inst, vBoolRecProp, mot,
        vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le _) hclEq),
        vExpr_liftN_closedN hclK] using htr
    have hRhsRed : IsDefEqB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
        (VExpr.apps (vBoolIotaTrue.rhs.instL [.succ .zero]) [mot, vEqBoolFalseTrue, k])
        k (.sort .zero) := by
      rw [hIotaRhs]
      have hb1 := IsDefEqB.beta (by simp [VLevel.eval]) hMotTy
        (.lamDF (by simp [VLevel.eval]) hM0F (.lamDF (by simp [VLevel.eval]) hM0T (.bvar .zero)))
        (hMot [])
      have hb2 := IsDefEqB.beta (by simp [VLevel.eval]) hMotF
        (.lamDF (by simp [VLevel.eval]) (hMotT _) (.bvar .zero)) (hEqFT [])
      have hb3 := IsDefEqB.beta (by simp [VLevel.eval]) (hMotT []) (.bvar .zero) hkT
      have htr := IsDefEqB.defeq (by simp [VLevel.eval]) hBetaT
        (.trans (.appDF (.appDF hb1 (hEqFT [])) hkT) (.trans (.appDF hb2 hkT) hb3))
      simpa [VExpr.apps, VExpr.inst, mot, vExpr_liftN_closedN hclK] using htr
    exact .trans (.symm hLhsRed) (.trans hApp0 hRhsRed)
  have hk1Ty : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] k1
      (.sort .zero) := hRecTy (hTrue []) (hBoolT [])
  have hk2Ty : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] k2
      (.sort .zero) := hRecTy hk1Ty (hBoolT [])
  have hk3Ty : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] k3
      (.sort .zero) := hRecTy hk2Ty (hBoolT [])
  have hk4Ty : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] k4
      (.sort .zero) := hRecTy hk3Ty (hBoolT [])
  have hI5 := hIotaStep hk4Ty (VExpr.wf_of_wfBool (U := 0) (by decide)).2
  have hI4 := hIotaStep hk3Ty (VExpr.wf_of_wfBool (U := 0) (by decide)).2
  have hI3 := hIotaStep hk2Ty (VExpr.wf_of_wfBool (U := 0) (by decide)).2
  have hI2 := hIotaStep hk1Ty (VExpr.wf_of_wfBool (U := 0) (by decide)).2
  have hI1 := hIotaStep (hTrue []) trivial
  exact .trans hAppSing (.trans hRed5 (.trans hI5 (.trans hI4 (.trans hI3 (.trans hI2 hI1)))))

/-- **Concrete Positive ProofGate Acceptance (`<= std3`, `0` extra hypotheses!):**
`True.intro` passes BOTH bounded (`lkQbe3ProofGateB8`) and unbounded (`lkQbe3ProofGate`)
ProofGates on `qbe3Ret42Mod`, AND `qbe3Ret42Mod` passes `LkQbe3ModStd3Clean`! -/
theorem nv_qbe3Ret42_proofGate_accept :
    LkQbe3ModStd3Clean (fun _ => False) lkenvQbe3Witness qbe3ConcreteSyntaxCodec qbe3Ret42Mod ∧
    lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness lkenvQbe3Witness true
      (.const (lkStrName2 "True" "intro") [])
      (lkMkQbe3WpSingletonType {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty) ∧
    lkQbe3ProofGate envQbe3Witness lkenvQbe3Witness true
      (.const (lkStrName2 "True" "intro") [])
      (lkMkQbe3WpSingletonType {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty) := by
  have hModClosed :
      LkExprClosedStd3 lkenvQbe3Witness (qbe3ConcreteSyntaxCodec.lkMod qbe3Ret42Mod) := by
    refine lkenvQbe3Witness_closed_std3_of_consts (qbe3ConcreteSyntaxCodec.lkMod_ground _) ?_
    intro nm hmem
    simp only [qbe3ConcreteSyntaxCodec, Qbe3WpKernelSound.lkBoolConst,
      lkModPayloadProp, lkPropPair, lkListProp, lkProp0, lkExprConsts, qbe3Ret42Mod,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
    rcases hmem with rfl | rfl | h2 | rfl | rfl | rfl
    · exact lkenvQbe3Witness_contains_idx 5 (by decide)
    · exact lkenvQbe3Witness_contains_idx 15 (by decide)
    · rcases lkNatProp_consts_sub _ nm h2 with rfl | rfl
      · exact lkenvQbe3Witness_contains_false
      · exact lkenvQbe3Witness_contains_true
    · exact lkenvQbe3Witness_contains_false
    · exact lkenvQbe3Witness_contains_false
    · exact lkenvQbe3Witness_contains_false
  have hClean : LkQbe3ModStd3Clean (fun _ => False) lkenvQbe3Witness qbe3ConcreteSyntaxCodec
      qbe3Ret42Mod :=
    ⟨hModClosed, fun _ _ h => h, rfl, by decide, moduleWf_of_moduleOk qbe3Ret42Mod_moduleOk⟩
  have hle := nv_envQbe3Witness_wf.2.2
  have hTI : envQbe3Witness.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
    hle.1 _ _ envPrelude_has_trueIntro
  have hokTI : budQbe3Witness8.okConst vNameTrueIntro [] :=
    budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_trueIntro
  have hTyTI : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (.const vNameTrueIntro []) (.const vNameTrue []) :=
    .constDF hTI rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokTI
  have hTySing : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) []
      (.const vNameTrueIntro [])
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec qbe3Ret42Mod "qbe3_ret42"
        ByteArray.empty ByteArray.empty ByteArray.empty) :=
    .defeq (by simp [VLevel.eval]) (.symm isDefEqB_vQbe3Sing_ret42_eq_true) hTyTI
  have hStd3TI : LkExprClosedStd3 lkenvQbe3Witness (.const (lkStrName2 "True" "intro") []) :=
    lkenvQbe3Witness_closed_std3_of_consts rfl (fun nm h => by
      simp [lkExprConsts] at h; subst h
      exact lkenvQbe3Witness_contains_idx 21 (by decide))
  have hTrTI : TrExprS envQbe3Witness lkenvQbe3Witness [] .empty
      (.const (lkStrName2 "True" "intro") []) (.const vNameTrueIntro []) := .const rfl
  have hTrTy := trExprS_qbe3SingType_fwd envQbe3Witness lkenvQbe3Witness qbe3Ret42Mod "qbe3_ret42"
    ByteArray.empty ByteArray.empty ByteArray.empty
  exact ⟨hClean, ⟨rfl, _, _, hTrTI, hTrTy, hTySing, hStd3TI⟩,
    ⟨rfl, _, _, hTrTI, hTrTy, hTySing.toIsDefEq, hStd3TI⟩⟩

/-- **Concrete Negative ProofGate Rejection (`qbe3BadOobMod` & `f64NanStoreMod`, `<= std3`):**
Neither OOB-UB `qbe3BadOobMod` nor nondeterministic NaN-payload `f64NanStoreMod` can EVER pass
`lkQbe3ProofGateB8` in `envQbe3Witness` (`0` extra hypotheses!)! -/
theorem nv_qbe3BadOob_and_f64Nan_rejected :
    (∀ h, ¬ lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness lkenvQbe3Witness true h
      (lkMkQbe3WpSingletonType {} qbe3ConcreteSyntaxCodec qbe3BadOobMod "qbe3_bad_oob"
        ByteArray.empty ByteArray.empty ByteArray.empty)) ∧
    (∀ h, ¬ lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness lkenvQbe3Witness true h
      (lkMkQbe3WpSingletonType {} qbe3ConcreteSyntaxCodec f64NanStoreMod "f64_nan_store"
        ByteArray.empty ByteArray.empty (zeroByteArray 8))) := by
  have hBadWf : ModuleWf qbe3BadOobMod := by
    intro fn hfn
    simp only [qbe3BadOobMod, qbe3BadOobFn, List.mem_singleton] at hfn
    subst hfn; intro _ _ _ _ _ _; exact .hlt
  refine ⟨fun h hg => ?_, fun h hg => ?_⟩
  · exact qbe3BadOob_not_singleton _ _ _
      (qbe3_proofGate_adequate_bounded8 nv_envQbe3Witness_wfStd3B8
        nv_envQbe3Witness_faithful_bounded8 hBadWf hg)
  · exact f64_nan_not_qbe3WpSingleton
      (qbe3_proofGate_adequate_bounded8 nv_envQbe3Witness_wfStd3B8
        nv_envQbe3Witness_faithful_bounded8
        (moduleWf_of_moduleOk f64NanStoreMod_moduleOk) hg)

/-- **Concrete Zero-Hypothesis Mutation 6 Refutation (`nv_qbe3_mutation6_extern_impl_refuted`):**
Instantiates `qbe3_mutation6_extern_impl_refuted` with our concrete `lkenvQbe3Witness`,
`envQbe3Witness`, `qbe3ConcreteSyntaxCodec`, and `True.intro` proof (`0` remaining hypotheses,
`0` extra axioms beyond `std3`!), directly refuting `LkQbe3ModStd3Clean.no_extern_or_impl` while
EVERY other gate (`ProofGate`, `EnvPinned`, `hooksNull = true`, `Qbe3WpSingleton`) holds! -/
theorem nv_qbe3_mutation6_extern_impl_refuted :
    ¬ LkQbe3WhnfTopSpec
        (mutatedQbe3ExternImplKernel {} qbe3ConcreteSyntaxCodec
          (fun nm => nm = qbe3ModTagName)
          (lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness)) := by
  have hAcc := nv_qbe3Ret42_proofGate_accept
  obtain ⟨_, _, _, _, _, _, hStd3TI⟩ := hAcc.2.1
  have hPin := nv_lkenvQbe3Witness_pinned_bounded8
  have hPinGate : LkEnvPinnedForQbe3 {} qbe3ConcreteSyntaxCodec
      (lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness lkenvQbe3Witness true)
      lkenvQbe3Witness :=
    { hPin with evalQbe3Wp_defEq := fun m f b0 b1 b2 hwp h hg hgate =>
        hPin.evalQbe3Wp_defEq m f b0 b1 b2 hwp h hg hgate.2 }
  exact qbe3_mutation6_extern_impl_refuted {} qbe3ModTagName qbe3ValTagName
    (lkQbe3ProofGateB8 budQbe3Witness8 envQbe3Witness) lkenvQbe3Witness
    (.const (lkStrName2 "True" "intro") []) hPinGate
    hAcc.1.expr_closed_std3 hStd3TI hAcc.2.1

end

/-! ## 3. `#assert_std3` Axiom Hygiene Audit -/

#assert_std3 lkenvQbe3Witness
#assert_std3 nv_lkenvQbe3Witness_pinned_bounded8
#assert_std3 nv_lkenvQbe3Witness_pinned_unbounded
#assert_std3 nv_qbe3Ret42_proofGate_accept
#assert_std3 nv_qbe3BadOob_and_f64Nan_rejected
#assert_std3 nv_qbe3_mutation6_extern_impl_refuted

end LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitnessLk
