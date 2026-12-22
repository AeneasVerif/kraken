/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndSem
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 2-Type Mutual Inductive `0`-Hyp Witnesses (`SingleFile/UnivV4Mutual2IndWitness`)

Standalone, arch-free (`0` ISA imports `#eval` guard), zero-open-structure, `100%` `#assert_std3`
witness companion to `UnivV4Mutual2IndSem.lean`, constructing concrete 2-type mutual inductives
covering the real `BvSolveInKernelBridge` shapes and proving they coexist simultaneously in a
single `WFStd3CastB (fun k => k ≤ 8)` environment with `EnvModel boundedHierarchy8` and
unconditional `Sort 0..8` `False`-consistency (both `HasTypeCastB` and `HasTypeB`):

1. **`MiniSigTrie` / `MiniSigTrieList`** (`np = 0, ni = (0, 0), ctors = 1 + 2`, `Type 0`,
   `largeElim = true`): matches `LeanQbe.T.SigTrie` / `SigTrieList` with cross-mutual AND
   self-recursive fields (`v4MiniSigTrie_specOk`,
   `v4MiniSigTrie_wfStd3CastB_and_consistent_zero_hyp`).
2. **Indexed `MiniExpr` / `MiniBlocks`** (`np = 1, ni = (0, 1), ctors = 2 + 2`, `Type 0`,
   `largeElim = true`, indexed by `MiniName` with constant & dependent index passing): matches
   `LeanQbe.T.Expr` / `Blocks` & `LeanQbe.T.TFlat` / `TBlocks`
   (`v4MiniExprBlocks_specOk`, `v4MiniExprBlocks_wfStd3CastB_and_consistent_zero_hyp`).
3. **Impredicative `Prop`-Indexed `MiniWf` / `MiniWfB`** (`np = 1, ni = (1, 1), ctors = 2 + 2`,
   `Prop`, `largeElim = false`, `isK = false`, with `Type 0` index field in `Prop`): matches
   `LeanQbe.T.Wf` / `WfB` (`v4MiniWf_specOk`).
4. **Combined Environment (`v4CombinedMut2Env`) & Master `0`-Hyp Witness
   (`nv_univV4Mutual2Ind_zero_hyp`)**: proves ALL three 2-type mutual families coexist in ONE
   `WFStd3CastB` env alongside `v4Mut2Ind_rejects_neg_mutual`, with compile-time `isForall = false`
   MetaM verification.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.X86" ||
    s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV4Mutual2IndWitness: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWitness

open LeanQbe.T.Examples.LeanKernel LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndSem

public section

/-! ## 1. Witness 1: `MiniSigTrie` / `MiniSigTrieList` (`np = 0, ni = 0, ctors = 1 + 2`) -/

/-- Fresh tag-30 name for `MiniSigTrie` (`LeanQbe.T.SigTrie` shape). -/
@[expose] def v4NameMiniSigTrie : VName := v3TagName 30 [77, 83, 84]

/-- Fresh tag-31 name for `MiniSigTrieList` (`LeanQbe.T.SigTrieList` shape). -/
@[expose] def v4NameMiniSigTrieList : VName := v3TagName 31 [77, 83, 84, 76]

/-- Mutual type `MiniSigTrie : Type 0` with `node (sig : MiniName) (children : MiniSigTrieList)`. -/
@[expose] def v4MiniSigTrieType : VInductType :=
  { name := v4NameMiniSigTrie, indices := []
  , ctors :=
    [ { name := v4NameMiniSigTrie.appendStr "node"
      , fields := [.const v3NameMiniName [], .const v4NameMiniSigTrieList []]
      , fieldSorts := [.succ .zero, .succ .zero]
      , indices := [] } ] }

/-- Mutual type `MiniSigTrieList : Type 0` with `nil` and
`cons (k : MiniString) (v : MiniSigTrie) (rest : MiniSigTrieList)`. -/
@[expose] def v4MiniSigTrieListType : VInductType :=
  { name := v4NameMiniSigTrieList, indices := []
  , ctors :=
    [ { name := v4NameMiniSigTrieList.appendStr "nil"
      , fields := [], fieldSorts := [], indices := [] }
    , { name := v4NameMiniSigTrieList.appendStr "cons"
      , fields := [.const v3NameMiniString [], .const v4NameMiniSigTrie [],
          .const v4NameMiniSigTrieList []]
      , fieldSorts := [.succ .zero, .succ .zero, .succ .zero]
      , indices := [] } ] }

/-- Concrete 2-type mutual `VInductDecl` for `MiniSigTrie` / `MiniSigTrieList`
(`np = 0, ni = (0, 0), ctors = 1 + 2, Sort 1, largeElim = true, isK = false`). -/
@[expose] def v4MiniSigTrieDecl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types := [v4MiniSigTrieType, v4MiniSigTrieListType] }

/-- All declared names of `v4MiniSigTrieDecl` live under numeric root tags `30` or `31`. -/
theorem v4MiniSigTrie_roots :
    ∀ nm ∈ v4MiniSigTrieDecl.allDeclaredNames,
      v3NameRoot nm = .num .anonymous 30 ∨ v3NameRoot nm = .num .anonymous 31 :=
  v4Mut2_roots_of_tags rfl rfl rfl
    (fun c hc => by simp [v4MiniSigTrieType] at hc; subst hc; rfl)
    (fun c hc => by simp [v4MiniSigTrieListType] at hc; rcases hc with rfl | rfl <;> rfl)
    rfl rfl

/-- `RespectsStdHooks` for `v4MiniSigTrieDecl`. -/
theorem v4MiniSigTrie_respectsStdHooks : RespectsStdHooks (.induct v4MiniSigTrieDecl) :=
  v3RespectsStdHooks_of_numRoot fun nm hm =>
    (v4MiniSigTrie_roots nm hm).elim (fun h => ⟨30, h⟩) (fun h => ⟨31, h⟩)

/-- General `V4Mut2IndSpecOk` proof for `MiniSigTrie` / `MiniSigTrieList` over ANY env containing
`MiniName` and `MiniString` in `Sort 1` with fresh names. -/
theorem v4MiniSigTrie_specOk {bud : VBudget} {env : Spec.VEnv}
    (hFresh : ∀ nm ∈ v4MiniSigTrieDecl.allDeclaredNames, env.constants nm = none)
    (hNm : env.constants v3NameMiniName = some ⟨0, .sort (.succ .zero)⟩)
    (hStr : env.constants v3NameMiniString = some ⟨0, .sort (.succ .zero)⟩)
    (hOkNm : bud.okConst v3NameMiniName [])
    (hOkStr : bud.okConst v3NameMiniString []) :
    V4Mut2IndSpecOk (fun k => k ≤ 8) bud env v4MiniSigTrieDecl v4MiniSigTrieType
      v4MiniSigTrieListType (.succ .zero) (.succ .zero) 0 false (fun _ => True) := by
  obtain ⟨hLk0, hLk1⟩ := v4Mut2_addIndTypes_lookup (env := env) (decl := v4MiniSigTrieDecl)
    rfl (by decide)
  obtain ⟨hOk0, hOk1, hOkOld⟩ := v4Mut2_addIndTypesBudget_ok (bud := bud)
    (decl := v4MiniSigTrieDecl) (okInd := fun _ => True) rfl
  let hTyB_Nm := fun v Γ => v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ)
    (v4Mut2_addIndTypes_lookup_old (decl := v4MiniSigTrieDecl) rfl hNm (by decide) (by decide))
    (hOkOld _ [] (by decide) (by decide) hOkNm)
  let hTyB_Str := fun v Γ => v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ)
    (v4Mut2_addIndTypes_lookup_old (decl := v4MiniSigTrieDecl) rfl hStr (by decide) (by decide))
    (hOkOld _ [] (by decide) (by decide) hOkStr)
  let hTyB_0 := fun v Γ => v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ)
    hLk0 (hOk0 [] trivial)
  let hTyB_1 := fun v Γ => v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ)
    hLk1 (hOk1 [] trivial)
  have hNodup := v4Mut2_nodup_of_tags (decl := v4MiniSigTrieDecl)
    (t0 := 30) (t1 := 31) (s0 := ["node"]) (s1 := ["nil", "cons"])
    rfl (by decide) rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (by decide) (by decide)
  refine ⟨rfl, rfl, rfl, rfl, rfl, trivial, trivial,
    ⟨fun _ _ => Nat.zero_lt_succ 0, fun _ => rfl⟩, rfl, hNodup, hFresh, .nil, .nil, .nil, ?_, ?_,
    VInductDecl.synthClosed_of_bool rfl, ?_⟩
  · intro c hc
    simp only [v4MiniSigTrieType, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), (hTyB_Nm (fun _ => 0) _).toIsDefEq,
        Or.inl rfl, trivial, Or.inl (fun _ => Nat.le_refl _), (hTyB_1 (fun _ => 0) _).toIsDefEq,
        Or.inr rfl, trivial⟩, fun _ hm => False.elim (List.not_mem_nil hm), .nil⟩
  · intro c hc
    simp only [v4MiniSigTrieListType, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, fun _ hm => False.elim (List.not_mem_nil hm), .nil⟩
    · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), (hTyB_Str (fun _ => 0) _).toIsDefEq,
          Or.inl rfl, trivial, Or.inl (fun _ => Nat.le_refl _), (hTyB_0 (fun _ => 0) _).toIsDefEq,
          Or.inr rfl, trivial, Or.inl (fun _ => Nat.le_refl _), (hTyB_1 (fun _ => 0) _).toIsDefEq,
          Or.inr rfl, trivial⟩, fun _ hm => False.elim (List.not_mem_nil hm), .nil⟩
  · intro us _ _
    let v := fun i => us.getD i 0
    have h1 : VLevel.eval v (.succ .zero) ≤ 8 := by simp [VLevel.eval]
    refine ⟨h1, h1, .nil, .nil, .nil, ?_, ?_⟩
    · intro c hc
      simp only [v4MiniSigTrieType, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyB_Nm v _, Or.inl rfl,
          trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyB_1 v _, Or.inr rfl, trivial⟩, .nil⟩
    · intro c hc
      simp only [v4MiniSigTrieListType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨trivial, .nil⟩
      · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyB_Str v _, Or.inl rfl,
            trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyB_0 v _, Or.inr rfl,
            trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyB_1 v _, Or.inr rfl, trivial⟩, .nil⟩

/-- Concrete `0`-hyp (`isForall = false`) soundness & consistency witness for
`MiniSigTrie` / `MiniSigTrieList` over `v3BaseEnv`. -/
theorem v4MiniSigTrie_wfStd3CastB_and_consistent_zero_hyp :
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v4MiniSigTrieDecl
      (fun _ => True)
    let env' := v4MiniSigTrieDecl.addInduct v3BaseEnv
    v4MiniSigTrieDecl.types.length = 2 ∧ v4MiniSigTrieDecl.numParams = 0 ∧
    v4MiniSigTrieType.indices.length = 0 ∧ v4MiniSigTrieListType.indices.length = 0 ∧
    v4MiniSigTrieType.ctors.length = 1 ∧ v4MiniSigTrieListType.ctors.length = 2 ∧
    ∃ oc',
      InductWFB (fun k => k ≤ 8) v3BaseBud v3BaseEnv v4MiniSigTrieDecl (fun _ => True) ∧
      WFStd3CastB (fun k => k ≤ 8) bud' bud' env' oc' ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 bud' env' M ∧
        HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
        OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  obtain ⟨_, hwfBase, hFalseB, _, hNm, hStr, _, _, hOkNm, hOkStr, _⟩ := v3BaseEnv_wfStd3CastB
  have hFresh : ∀ nm ∈ v4MiniSigTrieDecl.allDeclaredNames, v3BaseEnv.constants nm = none :=
    fun nm hm => (v4MiniSigTrie_roots nm hm).elim
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
  have hSpec := v4MiniSigTrie_specOk hFresh hNm hStr hOkNm hOkStr
  obtain ⟨hwfb, hwf', hMod, hConsC, hConsB, _, _, _, _⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwfBase hSpec v4MiniSigTrie_respectsStdHooks hFalseB
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, hwfb, hwf', hMod, hConsC, hConsB⟩

/-! ## 3. Witness 2: Indexed `MiniExpr` / `MiniBlocks` (`np = 1, ni = (0, 1), ctors = 2 + 2`) -/

/-- Fresh tag-32 name for `MiniExpr` (`Expr` / `TFlat` shape, `np = 1, ni_0 = 0`). -/
@[expose] def v4NameMiniExpr : VName := v3TagName 32 [77, 69, 120, 112]

/-- Fresh tag-33 name for `MiniBlocks` (`Blocks` / `TBlocks` shape, `np = 1, ni_1 = 1`). -/
@[expose] def v4NameMiniBlocks : VName := v3TagName 33 [77, 66, 108, 107]

/-- Mutual type `MiniExpr (rs : MiniSourceInfo) : Type 0` (`ni_0 = 0`) with `lit` and `blk`. -/
@[expose] def v4MiniExprType : VInductType :=
  { name := v4NameMiniExpr, indices := []
  , ctors :=
    [ { name := v4NameMiniExpr.appendStr "lit"
      , fields := [.const v3NameMiniString []], fieldSorts := [.succ .zero], indices := [] }
    , { name := v4NameMiniExpr.appendStr "blk"
      , fields := [.const v3NameMiniName [],
          .app (.app (.const v4NameMiniBlocks []) (.bvar 1)) (.bvar 0)]
      , fieldSorts := [.succ .zero, .succ .zero], indices := [] } ] }

/-- Mutual indexed type `MiniBlocks (rs : MiniSourceInfo) : MiniName → Type 0` (`ni_1 = 1`) with
constant-index `empty` and dependent-index `cons`. -/
@[expose] def v4MiniBlocksType : VInductType :=
  { name := v4NameMiniBlocks, indices := [.const v3NameMiniName []]
  , ctors :=
    [ { name := v4NameMiniBlocks.appendStr "empty"
      , fields := [], fieldSorts := [], indices := [.const v4NameMiniNameMk []] }
    , { name := v4NameMiniBlocks.appendStr "cons"
      , fields := [.const v3NameMiniName [],
          .app (.const v4NameMiniExpr []) (.bvar 1),
          .app (.app (.const v4NameMiniBlocks []) (.bvar 2)) (.bvar 1)]
      , fieldSorts := [.succ .zero, .succ .zero, .succ .zero], indices := [.bvar 2] } ] }

/-- Concrete indexed parametric 2-type mutual `VInductDecl` for `MiniExpr` / `MiniBlocks`
(`np = 1, ni = (0, 1), ctors = 2 + 2, Sort 1, largeElim = true, isK = false`). -/
@[expose] def v4MiniExprBlocksDecl : VInductDecl :=
  { uvars := 0, params := [.const v3NameMiniSourceInfo []], level := .succ .zero
  , largeElim := true, isK := false
  , types := [v4MiniExprType, v4MiniBlocksType] }

/-- All declared names of `v4MiniExprBlocksDecl` live under numeric root tags `32` or `33`. -/
theorem v4MiniExprBlocks_roots :
    ∀ nm ∈ v4MiniExprBlocksDecl.allDeclaredNames,
      v3NameRoot nm = .num .anonymous 32 ∨ v3NameRoot nm = .num .anonymous 33 :=
  v4Mut2_roots_of_tags rfl rfl rfl
    (fun c hc => by simp [v4MiniExprType] at hc; rcases hc with rfl | rfl <;> rfl)
    (fun c hc => by simp [v4MiniBlocksType] at hc; rcases hc with rfl | rfl <;> rfl)
    rfl rfl

/-- `RespectsStdHooks` for `v4MiniExprBlocksDecl`. -/
theorem v4MiniExprBlocks_respectsStdHooks : RespectsStdHooks (.induct v4MiniExprBlocksDecl) :=
  v3RespectsStdHooks_of_numRoot fun nm hm =>
    (v4MiniExprBlocks_roots nm hm).elim (fun h => ⟨32, h⟩) (fun h => ⟨33, h⟩)

/-- General `V4Mut2IndSpecOk` proof for indexed parametric `MiniExpr` / `MiniBlocks` over ANY env
containing `MiniSourceInfo`, `MiniName`, `MiniString`, and `MiniName.mk` with fresh names. -/
theorem v4MiniExprBlocks_specOk {bud : VBudget} {env : Spec.VEnv}
    (hFresh : ∀ nm ∈ v4MiniExprBlocksDecl.allDeclaredNames, env.constants nm = none)
    (hSI : env.constants v3NameMiniSourceInfo = some ⟨0, .sort (.succ .zero)⟩)
    (hNm : env.constants v3NameMiniName = some ⟨0, .sort (.succ .zero)⟩)
    (hStr : env.constants v3NameMiniString = some ⟨0, .sort (.succ .zero)⟩)
    (hMk : env.constants v4NameMiniNameMk = some ⟨0, .const v3NameMiniName []⟩)
    (hOkSI : bud.okConst v3NameMiniSourceInfo [])
    (hOkNm : bud.okConst v3NameMiniName [])
    (hOkStr : bud.okConst v3NameMiniString [])
    (hOkMk : bud.okConst v4NameMiniNameMk []) :
    V4Mut2IndSpecOk (fun k => k ≤ 8) bud env v4MiniExprBlocksDecl v4MiniExprType
      v4MiniBlocksType (.succ .zero) (.succ .zero) 0 false (fun _ => True) := by
  let envI := v4MiniExprBlocksDecl.addIndTypes env
  let budI := addIndTypesBudget bud v4MiniExprBlocksDecl (fun _ => True)
  have hMkNe0 : v4NameMiniNameMk ≠ v4MiniExprType.name :=
    v4Mut2_miniNameMk_ne_of_tag (tag := 32) rfl (by decide)
  have hMkNe1 : v4NameMiniNameMk ≠ v4MiniBlocksType.name :=
    v4Mut2_miniNameMk_ne_of_tag (tag := 33) rfl (by decide)
  obtain ⟨hLk0, hLk1⟩ := v4Mut2_addIndTypes_lookup (env := env) (decl := v4MiniExprBlocksDecl)
    rfl (by decide)
  obtain ⟨hOk0, hOk1, hOkOld⟩ := v4Mut2_addIndTypesBudget_ok (bud := bud)
    (decl := v4MiniExprBlocksDecl) (okInd := fun _ => True) rfl
  let mkB := fun {c : VName} {ty : VExpr} {b : VBudget} {e : Spec.VEnv}
      (hL : e.constants c = some ⟨0, ty⟩) (hO : b.okConst c []) v Γ =>
    v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ) hL hO
  let hTyBaseSI := mkB hSI hOkSI
  let hTyBaseNm := mkB hNm hOkNm
  let hTyINm := mkB (v4Mut2_addIndTypes_lookup_old (decl := v4MiniExprBlocksDecl) rfl hNm
    (by decide) (by decide)) (hOkOld _ [] (by decide) (by decide) hOkNm)
  let hTyIStr := mkB (v4Mut2_addIndTypes_lookup_old (decl := v4MiniExprBlocksDecl) rfl hStr
    (by decide) (by decide)) (hOkOld _ [] (by decide) (by decide) hOkStr)
  let hTyIMk := mkB (v4Mut2_addIndTypes_lookup_old (decl := v4MiniExprBlocksDecl) rfl hMk
    hMkNe0 hMkNe1) (hOkOld _ [] hMkNe0 hMkNe1 hOkMk)
  let hTyI0 := mkB hLk0 (hOk0 [] trivial)
  let hTyI1 := mkB hLk1 (hOk1 [] trivial)
  let Γ1 : List VExpr := [.const v3NameMiniName [], .const v3NameMiniSourceInfo []]
  let Γ2 : List VExpr := [.app (.const v4NameMiniExpr []) (.bvar 1), .const v3NameMiniName [],
    .const v3NameMiniSourceInfo []]
  have hBlkApp : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ1
      (.app (.app (.const v4NameMiniBlocks []) (.bvar 1)) (.bvar 0)) (.sort (.succ .zero)) :=
    fun v => .appDF (.appDF (hTyI1 v Γ1) v4Mut2_hasTypeB_bvar1) v4Mut2_hasTypeB_bvar0
  have hConsE : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ1
      (.app (.const v4NameMiniExpr []) (.bvar 1)) (.sort (.succ .zero)) :=
    fun v => .appDF (hTyI0 v Γ1) v4Mut2_hasTypeB_bvar1
  have hConsRest : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ2
      (.app (.app (.const v4NameMiniBlocks []) (.bvar 2)) (.bvar 1)) (.sort (.succ .zero)) :=
    fun v => .appDF (.appDF (hTyI1 v Γ2) v4Mut2_hasTypeB_bvar2) v4Mut2_hasTypeB_bvar1
  have hConsIdx : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v
      (.app (.app (.const v4NameMiniBlocks []) (.bvar 2)) (.bvar 1) :: Γ2)
      (.bvar 2) (.const v3NameMiniName []) := fun _ => v4Mut2_hasTypeB_bvar2
  have hMkNoOcc : v4Mut2HasOcc v4MiniExprType v4MiniBlocksType (.const v4NameMiniNameMk []) =
      false := by
    simp [v4Mut2HasOcc, VExpr.hasConst, hMkNe0, hMkNe1]
  have hNodup := v4Mut2_nodup_of_tags (decl := v4MiniExprBlocksDecl)
    (t0 := 32) (t1 := 33) (s0 := ["lit", "blk"]) (s1 := ["empty", "cons"])
    rfl (by decide) rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (by decide) (by decide)
  have hPBlk : v4MiniExprBlocksDecl.parseRecField 1
      (.app (.app (.const v4NameMiniBlocks []) (.bvar 1)) (.bvar 0)) = some ([], 1, [.bvar 0]) :=
    v4Mut2_parseRecField_p1_i1_ni1 (it0 := v4MiniExprType) (it1 := v4MiniBlocksType)
      rfl rfl rfl (by decide) rfl rfl
  have hPCE : v4MiniExprBlocksDecl.parseRecField 1
      (.app (.const v4NameMiniExpr []) (.bvar 1)) = some ([], 0, []) :=
    v4Mut2_parseRecField_p1_i0_ni0 (it0 := v4MiniExprType) (it1 := v4MiniBlocksType) rfl rfl rfl rfl
  have hPCR : v4MiniExprBlocksDecl.parseRecField 2
      (.app (.app (.const v4NameMiniBlocks []) (.bvar 2)) (.bvar 1)) = some ([], 1, [.bvar 1]) :=
    v4Mut2_parseRecField_p1_i1_ni1 (it0 := v4MiniExprType) (it1 := v4MiniBlocksType)
      rfl rfl rfl (by decide) rfl rfl
  have hRfBlk : v4MiniExprBlocksDecl.recFieldsOf v4MiniExprType.ctors[1] =
      [(1, [], 1, [.bvar 0])] := v4Mut2_recFieldsOf_2 rfl rfl rfl hPBlk
  have hRfCons : v4MiniExprBlocksDecl.recFieldsOf v4MiniBlocksType.ctors[1] =
      [(1, [], 0, []), (2, [], 1, [.bvar 1])] := v4Mut2_recFieldsOf_3 rfl rfl rfl rfl hPCE hPCR
  have hSynth : v4MiniExprBlocksDecl.SynthClosed :=
    v4Mut2_synthClosed_2x2 rfl rfl rfl rfl rfl hRfBlk rfl hRfCons
      rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, trivial, trivial,
    ⟨fun _ _ => Nat.zero_lt_succ 0, fun _ => rfl⟩, rfl, hNodup, hFresh,
    .cons (hTyBaseSI (fun _ => 0) _).toIsDefEq .nil, .nil,
    .cons (hTyBaseNm (fun _ => 0) _).toIsDefEq .nil, ?_, ?_, hSynth, ?_⟩
  · intro c hc
    simp only [v4MiniExprType, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), (hTyIStr (fun _ => 0) _).toIsDefEq,
          Or.inl rfl, trivial⟩, fun _ hm => False.elim (List.not_mem_nil hm), .nil⟩
    · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), (hTyINm (fun _ => 0) _).toIsDefEq,
          Or.inl rfl, trivial, Or.inl (fun _ => Nat.le_refl _), (hBlkApp (fun _ => 0)).toIsDefEq,
          Or.inr (by simp [hPBlk]), trivial⟩, fun _ hm => False.elim (List.not_mem_nil hm), .nil⟩
  · intro c hc
    simp only [v4MiniBlocksType, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, fun idx hm => by simp at hm; rw [hm]; exact hMkNoOcc,
        .cons (hTyIMk (fun _ => 0) _).toIsDefEq .nil⟩
    · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), (hTyINm (fun _ => 0) _).toIsDefEq,
          Or.inl rfl, trivial, Or.inl (fun _ => Nat.le_refl _), (hConsE (fun _ => 0)).toIsDefEq,
          Or.inr (by simp [hPCE]), trivial, Or.inl (fun _ => Nat.le_refl _),
          (hConsRest (fun _ => 0)).toIsDefEq, Or.inr (by simp [hPCR]), trivial⟩,
        fun idx hm => by simp at hm; rw [hm]; rfl,
        .cons (hConsIdx (fun _ => 0)).toIsDefEq .nil⟩
  · intro us _ _
    let v := fun i => us.getD i 0
    have h1 : VLevel.eval v (.succ .zero) ≤ 8 := by simp [VLevel.eval]
    refine ⟨h1, h1, .cons h1 (hTyBaseSI v _) .nil, .nil, .cons h1 (hTyBaseNm v _) .nil, ?_, ?_⟩
    · intro c hc
      simp only [v4MiniExprType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyIStr v _, Or.inl rfl, trivial⟩,
          .nil⟩
      · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyINm v _, Or.inl rfl,
            trivial, Or.inl (fun _ => Nat.le_refl _), h1, hBlkApp v, Or.inr (by simp [hPBlk]),
            trivial⟩, .nil⟩
    · intro c hc
      simp only [v4MiniBlocksType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨trivial, .cons (hTyIMk v _) .nil⟩
      · exact ⟨⟨trivial, Or.inl (fun _ => Nat.le_refl _), h1, hTyINm v _, Or.inl rfl,
            trivial, Or.inl (fun _ => Nat.le_refl _), h1, hConsE v, Or.inr (by simp [hPCE]),
            trivial, Or.inl (fun _ => Nat.le_refl _), h1, hConsRest v, Or.inr (by simp [hPCR]),
            trivial⟩, .cons (hConsIdx v) .nil⟩

/-- Concrete `0`-hyp (`isForall = false`) soundness & consistency witness for indexed parametric
`MiniExpr` / `MiniBlocks` over `v3BaseEnv`. -/
theorem v4MiniExprBlocks_wfStd3CastB_and_consistent_zero_hyp :
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v4MiniExprBlocksDecl
      (fun _ => True)
    let env' := v4MiniExprBlocksDecl.addInduct v3BaseEnv
    v4MiniExprBlocksDecl.types.length = 2 ∧ v4MiniExprBlocksDecl.numParams = 1 ∧
    v4MiniExprType.indices.length = 0 ∧ v4MiniBlocksType.indices.length = 1 ∧
    ∃ oc',
      InductWFB (fun k => k ≤ 8) v3BaseBud v3BaseEnv v4MiniExprBlocksDecl (fun _ => True) ∧
      WFStd3CastB (fun k => k ≤ 8) bud' bud' env' oc' ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 bud' env' M ∧
        HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
        OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  obtain ⟨_, hwfBase, hFalseB, hSI, hNm, hStr, _, hOkSI, hOkNm, hOkStr, _⟩ := v3BaseEnv_wfStd3CastB
  obtain ⟨hMk, hOkMk⟩ := v4BaseEnv_miniNameMk_lookup
  have hFresh : ∀ nm ∈ v4MiniExprBlocksDecl.allDeclaredNames, v3BaseEnv.constants nm = none :=
    fun nm hm => (v4MiniExprBlocks_roots nm hm).elim
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
  have hSpec := v4MiniExprBlocks_specOk hFresh hSI hNm hStr hMk hOkSI hOkNm hOkStr hOkMk
  obtain ⟨hwfb, hwf', hMod, hConsC, hConsB, _, _, _, _⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwfBase hSpec v4MiniExprBlocks_respectsStdHooks
      hFalseB
  exact ⟨rfl, rfl, rfl, rfl, _, hwfb, hwf', hMod, hConsC, hConsB⟩

/-! ## 4. Witness 3: Impredicative `Prop` Mutual `MiniWf` / `MiniWfB` (`Wf` / `WfB` Shape) -/

/-- Fresh tag-34 name for `MiniWf` (`LeanQbe.T.Wf` shape, `Prop`, `largeElim = false`). -/
@[expose] def v4NameMiniWf : VName := v3TagName 34 [77, 87, 102]

/-- Fresh tag-35 name for `MiniWfB` (`LeanQbe.T.WfB` shape, `Prop`, `largeElim = false`). -/
@[expose] def v4NameMiniWfB : VName := v3TagName 35 [77, 87, 102, 66]

/-- Mutual `Prop` predicate `MiniWf (rs : MiniSourceInfo) : MiniName → Prop` (`ni_0 = 1`). -/
@[expose] def v4MiniWfType : VInductType :=
  { name := v4NameMiniWf, indices := [.const v3NameMiniName []]
  , ctors :=
    [ { name := v4NameMiniWf.appendStr "base"
      , fields := [], fieldSorts := [], indices := [.const v4NameMiniNameMk []] }
    , { name := v4NameMiniWf.appendStr "step"
      , fields := [.const v3NameMiniName [],
          .app (.app (.const v4NameMiniWfB []) (.bvar 1)) (.bvar 0)]
      , fieldSorts := [.succ .zero, .zero], indices := [.bvar 1] } ] }

/-- Mutual `Prop` predicate `MiniWfB (rs : MiniSourceInfo) : MiniName → Prop` (`ni_1 = 1`). -/
@[expose] def v4MiniWfBType : VInductType :=
  { name := v4NameMiniWfB, indices := [.const v3NameMiniName []]
  , ctors :=
    [ { name := v4NameMiniWfB.appendStr "nil"
      , fields := [], fieldSorts := [], indices := [.const v4NameMiniNameMk []] }
    , { name := v4NameMiniWfB.appendStr "cons"
      , fields := [.const v3NameMiniName [],
          .app (.app (.const v4NameMiniWf []) (.bvar 1)) (.bvar 0),
          .app (.app (.const v4NameMiniWfB []) (.bvar 2)) (.bvar 1)]
      , fieldSorts := [.succ .zero, .zero, .zero], indices := [.bvar 2] } ] }

/-- Concrete impredicative `Prop`-valued 2-type mutual `VInductDecl` (`MiniWf` / `MiniWfB`:
`np = 1, ni = (1, 1), Sort 0, largeElim = false, isK = false`, with `Type 0` index fields). -/
@[expose] def v4MiniWfDecl : VInductDecl :=
  { uvars := 0, params := [.const v3NameMiniSourceInfo []], level := .zero
  , largeElim := false, isK := false
  , types := [v4MiniWfType, v4MiniWfBType] }

/-- All declared names of `v4MiniWfDecl` live under numeric root tags `34` or `35`. -/
theorem v4MiniWf_roots :
    ∀ nm ∈ v4MiniWfDecl.allDeclaredNames,
      v3NameRoot nm = .num .anonymous 34 ∨ v3NameRoot nm = .num .anonymous 35 :=
  v4Mut2_roots_of_tags rfl rfl rfl
    (fun c hc => by simp [v4MiniWfType] at hc; rcases hc with rfl | rfl <;> rfl)
    (fun c hc => by simp [v4MiniWfBType] at hc; rcases hc with rfl | rfl <;> rfl)
    rfl rfl

/-- `RespectsStdHooks` for `v4MiniWfDecl`. -/
theorem v4MiniWf_respectsStdHooks : RespectsStdHooks (.induct v4MiniWfDecl) :=
  v3RespectsStdHooks_of_numRoot fun nm hm =>
    (v4MiniWf_roots nm hm).elim (fun h => ⟨34, h⟩) (fun h => ⟨35, h⟩)

/-- General `V4Mut2IndSpecOk` proof for impredicative `Prop` mutual `MiniWf` / `MiniWfB`. -/
theorem v4MiniWf_specOk {bud : VBudget} {env : Spec.VEnv}
    (hFresh : ∀ nm ∈ v4MiniWfDecl.allDeclaredNames, env.constants nm = none)
    (hSI : env.constants v3NameMiniSourceInfo = some ⟨0, .sort (.succ .zero)⟩)
    (hNm : env.constants v3NameMiniName = some ⟨0, .sort (.succ .zero)⟩)
    (hMk : env.constants v4NameMiniNameMk = some ⟨0, .const v3NameMiniName []⟩)
    (hOkSI : bud.okConst v3NameMiniSourceInfo [])
    (hOkNm : bud.okConst v3NameMiniName [])
    (hOkMk : bud.okConst v4NameMiniNameMk []) :
    V4Mut2IndSpecOk (fun k => k ≤ 8) bud env v4MiniWfDecl v4MiniWfType v4MiniWfBType
      .zero .zero 0 false (fun _ => True) := by
  let envI := v4MiniWfDecl.addIndTypes env
  let budI := addIndTypesBudget bud v4MiniWfDecl (fun _ => True)
  have hMkNe0 : v4NameMiniNameMk ≠ v4MiniWfType.name :=
    v4Mut2_miniNameMk_ne_of_tag (tag := 34) rfl (by decide)
  have hMkNe1 : v4NameMiniNameMk ≠ v4MiniWfBType.name :=
    v4Mut2_miniNameMk_ne_of_tag (tag := 35) rfl (by decide)
  obtain ⟨hLk0, hLk1⟩ := v4Mut2_addIndTypes_lookup (env := env) (decl := v4MiniWfDecl)
    rfl (by decide)
  obtain ⟨hOk0, hOk1, hOkOld⟩ := v4Mut2_addIndTypesBudget_ok (bud := bud)
    (decl := v4MiniWfDecl) (okInd := fun _ => True) rfl
  let mkB := fun {c : VName} {ty : VExpr} {b : VBudget} {e : Spec.VEnv}
      (hL : e.constants c = some ⟨0, ty⟩) (hO : b.okConst c []) v Γ =>
    v4Mut2_hasTypeB_const0 (InBound := fun k => k ≤ 8) (v := v) (Γ := Γ) hL hO
  let hTyBaseSI := mkB hSI hOkSI
  let hTyBaseNm := mkB hNm hOkNm
  let hTyINm := mkB (v4Mut2_addIndTypes_lookup_old (decl := v4MiniWfDecl) rfl hNm
    (by decide) (by decide)) (hOkOld _ [] (by decide) (by decide) hOkNm)
  let hTyIMk := mkB (v4Mut2_addIndTypes_lookup_old (decl := v4MiniWfDecl) rfl hMk
    hMkNe0 hMkNe1) (hOkOld _ [] hMkNe0 hMkNe1 hOkMk)
  let hTyI0 := mkB hLk0 (hOk0 [] trivial)
  let hTyI1 := mkB hLk1 (hOk1 [] trivial)
  let Γ1 : List VExpr := [.const v3NameMiniName [], .const v3NameMiniSourceInfo []]
  let Γ2 : List VExpr := [.app (.app (.const v4NameMiniWf []) (.bvar 1)) (.bvar 0),
    .const v3NameMiniName [], .const v3NameMiniSourceInfo []]
  have hStepF1 : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ1
      (.app (.app (.const v4NameMiniWfB []) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
    fun v => .appDF (.appDF (hTyI1 v Γ1) v4Mut2_hasTypeB_bvar1) v4Mut2_hasTypeB_bvar0
  have hStepIdx : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v
      (.app (.app (.const v4NameMiniWfB []) (.bvar 1)) (.bvar 0) :: Γ1)
      (.bvar 1) (.const v3NameMiniName []) := fun _ => v4Mut2_hasTypeB_bvar1
  have hConsF1 : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ1
      (.app (.app (.const v4NameMiniWf []) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
    fun v => .appDF (.appDF (hTyI0 v Γ1) v4Mut2_hasTypeB_bvar1) v4Mut2_hasTypeB_bvar0
  have hConsF2 : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v Γ2
      (.app (.app (.const v4NameMiniWfB []) (.bvar 2)) (.bvar 1)) (.sort .zero) :=
    fun v => .appDF (.appDF (hTyI1 v Γ2) v4Mut2_hasTypeB_bvar2) v4Mut2_hasTypeB_bvar1
  have hConsIdx : ∀ v, HasTypeB (fun k => k ≤ 8) budI envI 0 v
      (.app (.app (.const v4NameMiniWfB []) (.bvar 2)) (.bvar 1) :: Γ2)
      (.bvar 2) (.const v3NameMiniName []) := fun _ => v4Mut2_hasTypeB_bvar2
  have hMkNoOcc : v4Mut2HasOcc v4MiniWfType v4MiniWfBType (.const v4NameMiniNameMk []) = false := by
    simp [v4Mut2HasOcc, VExpr.hasConst, hMkNe0, hMkNe1]
  have hNodup := v4Mut2_nodup_of_tags (decl := v4MiniWfDecl)
    (t0 := 34) (t1 := 35) (s0 := ["base", "step"]) (s1 := ["nil", "cons"])
    rfl (by decide) rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (by decide) (by decide)
  have hPStep : v4MiniWfDecl.parseRecField 1
      (.app (.app (.const v4NameMiniWfB []) (.bvar 1)) (.bvar 0)) = some ([], 1, [.bvar 0]) :=
    v4Mut2_parseRecField_p1_i1_ni1 (it0 := v4MiniWfType) (it1 := v4MiniWfBType)
      rfl rfl rfl (by decide) rfl rfl
  have hPC1 : v4MiniWfDecl.parseRecField 1
      (.app (.app (.const v4NameMiniWf []) (.bvar 1)) (.bvar 0)) = some ([], 0, [.bvar 0]) :=
    v4Mut2_parseRecField_p1_i0_ni1 (it0 := v4MiniWfType) (it1 := v4MiniWfBType) rfl rfl rfl rfl rfl
  have hPC2 : v4MiniWfDecl.parseRecField 2
      (.app (.app (.const v4NameMiniWfB []) (.bvar 2)) (.bvar 1)) = some ([], 1, [.bvar 1]) :=
    v4Mut2_parseRecField_p1_i1_ni1 (it0 := v4MiniWfType) (it1 := v4MiniWfBType)
      rfl rfl rfl (by decide) rfl rfl
  have hRfStep : v4MiniWfDecl.recFieldsOf v4MiniWfType.ctors[1] = [(1, [], 1, [.bvar 0])] :=
    v4Mut2_recFieldsOf_2 rfl rfl rfl hPStep
  have hRfCons : v4MiniWfDecl.recFieldsOf v4MiniWfBType.ctors[1] =
      [(1, [], 0, [.bvar 0]), (2, [], 1, [.bvar 1])] :=
    v4Mut2_recFieldsOf_3 rfl rfl rfl rfl hPC1 hPC2
  have hSynth : v4MiniWfDecl.SynthClosed :=
    v4Mut2_synthClosed_2x2 rfl rfl rfl rfl rfl hRfStep rfl hRfCons
      rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, trivial, trivial,
    ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero 0 (h (fun _ => 0)))⟩,
    rfl, hNodup, hFresh,
    .cons (hTyBaseSI (fun _ => 0) _).toIsDefEq .nil,
    .cons (hTyBaseNm (fun _ => 0) _).toIsDefEq .nil,
    .cons (hTyBaseNm (fun _ => 0) _).toIsDefEq .nil, ?_, ?_, hSynth, ?_⟩
  · intro c hc
    simp only [v4MiniWfType, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, fun idx hm => by simp at hm; rw [hm]; exact hMkNoOcc,
        .cons (hTyIMk (fun _ => 0) _).toIsDefEq .nil⟩
    · exact ⟨⟨trivial, Or.inr (fun _ => rfl), (hTyINm (fun _ => 0) _).toIsDefEq, Or.inl rfl,
          trivial, Or.inr (fun _ => rfl), (hStepF1 (fun _ => 0)).toIsDefEq,
          Or.inr (by simp [hPStep]), trivial⟩,
        fun idx hm => by simp at hm; rw [hm]; rfl,
        .cons (hStepIdx (fun _ => 0)).toIsDefEq .nil⟩
  · intro c hc
    simp only [v4MiniWfBType, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, fun idx hm => by simp at hm; rw [hm]; exact hMkNoOcc,
        .cons (hTyIMk (fun _ => 0) _).toIsDefEq .nil⟩
    · exact ⟨⟨trivial, Or.inr (fun _ => rfl), (hTyINm (fun _ => 0) _).toIsDefEq, Or.inl rfl,
          trivial, Or.inr (fun _ => rfl), (hConsF1 (fun _ => 0)).toIsDefEq, Or.inr (by simp [hPC1]),
          trivial, Or.inr (fun _ => rfl), (hConsF2 (fun _ => 0)).toIsDefEq, Or.inr (by simp [hPC2]),
          trivial⟩,
        fun idx hm => by simp at hm; rw [hm]; rfl,
        .cons (hConsIdx (fun _ => 0)).toIsDefEq .nil⟩
  · intro us _ _
    let v := fun i => us.getD i 0
    have h0 : VLevel.eval v .zero ≤ 8 := by simp [VLevel.eval]
    have h1 : VLevel.eval v (.succ .zero) ≤ 8 := by simp [VLevel.eval]
    refine ⟨h0, h0, .cons h1 (hTyBaseSI v _) .nil, .cons h1 (hTyBaseNm v _) .nil,
      .cons h1 (hTyBaseNm v _) .nil, ?_, ?_⟩
    · intro c hc
      simp only [v4MiniWfType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨trivial, .cons (hTyIMk v _) .nil⟩
      · exact ⟨⟨trivial, Or.inr (fun _ => rfl), h1, hTyINm v _, Or.inl rfl,
            trivial, Or.inr (fun _ => rfl), h0, hStepF1 v, Or.inr (by simp [hPStep]), trivial⟩,
          .cons (hStepIdx v) .nil⟩
    · intro c hc
      simp only [v4MiniWfBType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨trivial, .cons (hTyIMk v _) .nil⟩
      · exact ⟨⟨trivial, Or.inr (fun _ => rfl), h1, hTyINm v _, Or.inl rfl,
            trivial, Or.inr (fun _ => rfl), h0, hConsF1 v, Or.inr (by simp [hPC1]),
            trivial, Or.inr (fun _ => rfl), h0, hConsF2 v, Or.inr (by simp [hPC2]), trivial⟩,
          .cons (hConsIdx v) .nil⟩

/-! ## 5. Combined Multi-Mutual Environment & Master `0`-Hyp Witness -/

/-- Combined environment containing `False + 4 carriers` AND all three 2-type mutual families
simultaneously: `MiniSigTrie`/`MiniSigTrieList` + `MiniExpr`/`MiniBlocks` + `MiniWf`/`MiniWfB`. -/
@[expose] def v4CombinedMut2Env : Spec.VEnv :=
  v4MiniWfDecl.addInduct
    (v4MiniExprBlocksDecl.addInduct (v4MiniSigTrieDecl.addInduct v3BaseEnv))

/-- Combined universe budget for `v4CombinedMut2Env`. -/
@[expose] def v4CombinedMut2Bud : VBudget :=
  let b1 := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v4MiniSigTrieDecl (fun _ => True)
  let b2 := addInductBudget (InBound := fun k => k ≤ 8) b1 v4MiniExprBlocksDecl (fun _ => True)
  addInductBudget (InBound := fun k => k ≤ 8) b2 v4MiniWfDecl (fun _ => True)

/-- **Combined Coexistence Theorem (`0` hypotheses, `isForall = false`)**:
`MiniSigTrie`/`MiniSigTrieList`, indexed parametric `MiniExpr`/`MiniBlocks`, AND impredicative
`Prop` `MiniWf`/`MiniWfB` ALL coexist simultaneously in `v4CombinedMut2Env` with full
`WFStd3CastB (fun k => k ≤ 8)`, 5-part `EnvModel boundedHierarchy8`, BOTH `HasTypeCastB` and
`HasTypeB` `Sort 0..8` `False`-consistency, and all 6 mutual type formers live! -/
theorem v4CombinedMut2Env_wfStd3CastB_and_consistent :
    ∃ ocC,
      WFStd3CastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Bud v4CombinedMut2Env ocC ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        DefEqSubtermOk boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        HasAllStdHooks boundedHierarchy8 v4CombinedMut2Env M ∧
        DefEqSemHasType boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        OneCtorProjSem boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ocC) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env ocC 0
        (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      v4CombinedMut2Env.constants v4NameMiniSigTrie =
        some ⟨0, v4MiniSigTrieDecl.indTypeExpr v4MiniSigTrieType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniSigTrieList =
        some ⟨0, v4MiniSigTrieDecl.indTypeExpr v4MiniSigTrieListType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniExpr =
        some ⟨0, v4MiniExprBlocksDecl.indTypeExpr v4MiniExprType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniBlocks =
        some ⟨0, v4MiniExprBlocksDecl.indTypeExpr v4MiniBlocksType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniWf =
        some ⟨0, v4MiniWfDecl.indTypeExpr v4MiniWfType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniWfB =
        some ⟨0, v4MiniWfDecl.indTypeExpr v4MiniWfBType⟩ := by
  obtain ⟨_, hwfBase, hFalseB, hSI, hNm, hStr, _, hOkSI, hOkNm, hOkStr, _⟩ := v3BaseEnv_wfStd3CastB
  obtain ⟨hMk, hOkMk⟩ := v4BaseEnv_miniNameMk_lookup
  let env1 := v4MiniSigTrieDecl.addInduct v3BaseEnv
  have hFresh1 : ∀ nm ∈ v4MiniSigTrieDecl.allDeclaredNames, v3BaseEnv.constants nm = none :=
    fun nm hm => (v4MiniSigTrie_roots nm hm).elim
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
      (fun hr => v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
  obtain ⟨hwfb1, hwf1, _, _, _, hST0, hST1, _, _⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwfBase
      (v4MiniSigTrie_specOk hFresh1 hNm hStr hOkNm hOkStr) v4MiniSigTrie_respectsStdHooks hFalseB
  have hLe1 : v3BaseEnv.LE env1 := VInductDecl.le_addInduct hwfb1.wf
  have hNot1Of : ∀ nm tag, v3NameRoot nm = .num .anonymous tag → tag ≠ 30 → tag ≠ 31 →
      nm ∉ v4MiniSigTrieDecl.allDeclaredNames := fun nm tag hNm h30 h31 =>
    v4NotMem_of_tag_ne hNm fun x hx => (v4MiniSigTrie_roots x hx).elim
      (fun hr => ⟨30, hr, h30.symm⟩) (fun hr => ⟨31, hr, h31.symm⟩)
  let p1 := fun {nm : VName} tag (hr : v3NameRoot nm = .num .anonymous tag) (h30 : tag ≠ 30)
      (h31 : tag ≠ 31) (hok : v3BaseBud.okConst nm []) =>
    v3AddInductBudget_okConst_pres (decl := v4MiniSigTrieDecl) (okInd := fun _ => True)
      (hNot1Of nm tag hr h30 h31) hok
  have hOkSI1 := p1 1 rfl (by decide) (by decide) hOkSI
  have hOkNm1 := p1 2 rfl (by decide) (by decide) hOkNm
  have hOkStr1 := p1 3 rfl (by decide) (by decide) hOkStr
  have hOkMk1 := p1 2 rfl (by decide) (by decide) hOkMk
  let env2 := v4MiniExprBlocksDecl.addInduct env1
  have hFresh2 : ∀ nm ∈ v4MiniExprBlocksDecl.allDeclaredNames, env1.constants nm = none :=
    fun nm hm => (v4MiniExprBlocks_roots nm hm).elim
      (fun hr => v3AddInduct_const_none_of_not_mem
        (v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
        (hNot1Of nm 32 hr (by decide) (by decide)))
      (fun hr => v3AddInduct_const_none_of_not_mem
        (v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
        (hNot1Of nm 33 hr (by decide) (by decide)))
  have hSpec2 := v4MiniExprBlocks_specOk hFresh2 (hLe1.1 _ _ hSI) (hLe1.1 _ _ hNm)
    (hLe1.1 _ _ hStr) (hLe1.1 _ _ hMk) hOkSI1 hOkNm1 hOkStr1 hOkMk1
  obtain ⟨hwfb2, hwf2, _, _, _, hEB0, hEB1, _, _⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwf1 hSpec2 v4MiniExprBlocks_respectsStdHooks
      (hLe1.1 _ _ hFalseB)
  have hLe2 : env1.LE env2 := VInductDecl.le_addInduct hwfb2.wf
  have hNot2Of : ∀ nm tag, v3NameRoot nm = .num .anonymous tag → tag ≠ 32 → tag ≠ 33 →
      nm ∉ v4MiniExprBlocksDecl.allDeclaredNames := fun nm tag hNm h32 h33 =>
    v4NotMem_of_tag_ne hNm fun x hx => (v4MiniExprBlocks_roots x hx).elim
      (fun hr => ⟨32, hr, h32.symm⟩) (fun hr => ⟨33, hr, h33.symm⟩)
  let p2 := fun {nm : VName} tag (hr : v3NameRoot nm = .num .anonymous tag) (h32 : tag ≠ 32)
      (h33 : tag ≠ 33) (hok : (addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud
        v4MiniSigTrieDecl (fun _ => True)).okConst nm []) =>
    v3AddInductBudget_okConst_pres (decl := v4MiniExprBlocksDecl) (okInd := fun _ => True)
      (hNot2Of nm tag hr h32 h33) hok
  have hSpec3 := v4MiniWf_specOk
    (fun nm hm => (v4MiniWf_roots nm hm).elim
      (fun hr => v3AddInduct_const_none_of_not_mem
        (v3AddInduct_const_none_of_not_mem (v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
          (hNot1Of nm 34 hr (by decide) (by decide)))
        (hNot2Of nm 34 hr (by decide) (by decide)))
      (fun hr => v3AddInduct_const_none_of_not_mem
        (v3AddInduct_const_none_of_not_mem (v3BaseEnv_const_none_of_tag_ge10 hr (by decide))
          (hNot1Of nm 35 hr (by decide) (by decide)))
        (hNot2Of nm 35 hr (by decide) (by decide))))
    (hLe2.1 _ _ (hLe1.1 _ _ hSI)) (hLe2.1 _ _ (hLe1.1 _ _ hNm)) (hLe2.1 _ _ (hLe1.1 _ _ hMk))
    (p2 1 rfl (by decide) (by decide) hOkSI1) (p2 2 rfl (by decide) (by decide) hOkNm1)
    (p2 2 rfl (by decide) (by decide) hOkMk1)
  obtain ⟨hwfb3, hwf3, hMod3, hConsC3, hConsB3, hWf0, hWf1, _, _⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwf2 hSpec3 v4MiniWf_respectsStdHooks
      (hLe2.1 _ _ (hLe1.1 _ _ hFalseB))
  have hLe3 : env2.LE v4CombinedMut2Env := VInductDecl.le_addInduct hwfb3.wf
  exact ⟨_, hwf3, hMod3, hConsC3, hConsB3,
    hLe3.1 _ _ (hLe2.1 _ _ hST0), hLe3.1 _ _ (hLe2.1 _ _ hST1),
    hLe3.1 _ _ hEB0, hLe3.1 _ _ hEB1, hWf0, hWf1⟩

/-- **Master Stage-4 `0`-Hypothesis (`isForall = false`, `<= std3`) 2-Type Mutual Witness**:
packages the negative-occurrence rejection gate, individual `MiniSigTrie`/`MiniSigTrieList` and
indexed `MiniExpr`/`MiniBlocks` witnesses, AND the combined 3-family coexistence environment
(`MiniSigTrie`/`MiniSigTrieList` + `MiniExpr`/`MiniBlocks` + `MiniWf`/`MiniWfB`) with full
`WFStd3CastB (fun k => k ≤ 8)`, 5-part `EnvModel boundedHierarchy8`, and unconditional `Sort 0..8`
`HasTypeCastB` + `HasTypeB` `False`-consistency. -/
theorem nv_univV4Mutual2Ind_zero_hyp :
    (v4Mut2HasOcc v4NegAType v4NegBType (.forallE (.const v4NameNegB []) (.sort .zero)) = true ∧
      v4Mut2NegMutualDecl.parseRecField 0 (.forallE (.const v4NameNegB []) (.sort .zero)) = none ∧
      ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
          (.forallE (.const v4NameNegB []) (.sort .zero)) ∧
      ¬ v4Mut2NegMutualDecl.IsPosField 0 (.forallE (.const v4NameNegB []) (.sort .zero)) ∧
      (∀ env, ¬ v4Mut2NegMutualDecl.WF env) ∧
      (∀ (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (okInd : List Nat → Prop),
        ¬ V4Mut2IndSpecOk InBound bud env v4Mut2NegMutualDecl v4NegAType v4NegBType
            .zero .zero 0 false okInd)) ∧
    (v4MiniSigTrieDecl.types.length = 2 ∧ v4MiniSigTrieDecl.numParams = 0 ∧
      v4MiniSigTrieType.indices.length = 0 ∧ v4MiniSigTrieListType.indices.length = 0 ∧
      v4MiniSigTrieType.ctors.length = 1 ∧ v4MiniSigTrieListType.ctors.length = 2) ∧
    (v4MiniExprBlocksDecl.types.length = 2 ∧ v4MiniExprBlocksDecl.numParams = 1 ∧
      v4MiniExprType.indices.length = 0 ∧ v4MiniBlocksType.indices.length = 1) ∧
    (v4MiniWfDecl.types.length = 2 ∧ v4MiniWfDecl.numParams = 1 ∧
      v4MiniWfDecl.level = .zero ∧ v4MiniWfDecl.largeElim = false ∧ v4MiniWfDecl.isK = false) ∧
    (∃ ocC,
      WFStd3CastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Bud v4CombinedMut2Env ocC ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        DefEqSubtermOk boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        HasAllStdHooks boundedHierarchy8 v4CombinedMut2Env M ∧
        DefEqSemHasType boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        OneCtorProjSem boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ocC) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env ocC 0
        (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      v4CombinedMut2Env.constants v4NameMiniSigTrie =
        some ⟨0, v4MiniSigTrieDecl.indTypeExpr v4MiniSigTrieType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniSigTrieList =
        some ⟨0, v4MiniSigTrieDecl.indTypeExpr v4MiniSigTrieListType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniExpr =
        some ⟨0, v4MiniExprBlocksDecl.indTypeExpr v4MiniExprType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniBlocks =
        some ⟨0, v4MiniExprBlocksDecl.indTypeExpr v4MiniBlocksType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniWf =
        some ⟨0, v4MiniWfDecl.indTypeExpr v4MiniWfType⟩ ∧
      v4CombinedMut2Env.constants v4NameMiniWfB =
        some ⟨0, v4MiniWfDecl.indTypeExpr v4MiniWfBType⟩) := by
  have ⟨hS1, hS2, hS3, hS4, hS5, hS6, _⟩ := v4MiniSigTrie_wfStd3CastB_and_consistent_zero_hyp
  have ⟨hE1, hE2, hE3, hE4, _⟩ := v4MiniExprBlocks_wfStd3CastB_and_consistent_zero_hyp
  exact ⟨v4Mut2Ind_rejects_neg_mutual, ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩,
    ⟨hE1, hE2, hE3, hE4⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    v4CombinedMut2Env_wfStd3CastB_and_consistent⟩

end

/-! ## 6. Compile-Time `isForall = false` & `100%` Direct `#assert_std3` Guards -/

#eval show Lean.MetaM Unit from do
  for nm in [``nv_univV4Mutual2Ind_zero_hyp, ``v4CombinedMut2Env_wfStd3CastB_and_consistent,
      ``v4MiniSigTrie_wfStd3CastB_and_consistent_zero_hyp,
      ``v4MiniExprBlocks_wfStd3CastB_and_consistent_zero_hyp] do
    let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
    if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
      throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 v4NameMiniSigTrie
#assert_std3 v4NameMiniSigTrieList
#assert_std3 v4MiniSigTrieType
#assert_std3 v4MiniSigTrieListType
#assert_std3 v4MiniSigTrieDecl
#assert_std3 v4MiniSigTrie_roots
#assert_std3 v4MiniSigTrie_respectsStdHooks
#assert_std3 v4MiniSigTrie_specOk
#assert_std3 v4MiniSigTrie_wfStd3CastB_and_consistent_zero_hyp
#assert_std3 v4NameMiniExpr
#assert_std3 v4NameMiniBlocks
#assert_std3 v4MiniExprType
#assert_std3 v4MiniBlocksType
#assert_std3 v4MiniExprBlocksDecl
#assert_std3 v4MiniExprBlocks_roots
#assert_std3 v4MiniExprBlocks_respectsStdHooks
#assert_std3 v4MiniExprBlocks_specOk
#assert_std3 v4MiniExprBlocks_wfStd3CastB_and_consistent_zero_hyp
#assert_std3 v4NameMiniWf
#assert_std3 v4NameMiniWfB
#assert_std3 v4MiniWfType
#assert_std3 v4MiniWfBType
#assert_std3 v4MiniWfDecl
#assert_std3 v4MiniWf_roots
#assert_std3 v4MiniWf_respectsStdHooks
#assert_std3 v4MiniWf_specOk
#assert_std3 v4CombinedMut2Env
#assert_std3 v4CombinedMut2Bud
#assert_std3 v4CombinedMut2Env_wfStd3CastB_and_consistent
#assert_std3 nv_univV4Mutual2Ind_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWitness
