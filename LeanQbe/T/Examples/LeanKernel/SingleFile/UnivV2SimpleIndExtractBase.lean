/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Semantic Extraction Base (`SingleFile/UnivV2SimpleIndExtractBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) foundation for
per-valuation `v2CanLargeElimSem` model soundness and universal `0`-`hwfb` extraction:

1. **Per-Valuation Predicates (`v2CanLargeElimSem`, `v2InductWFSem`, `v2InductWFBSem`,
   `v2DeclOneCtorFieldSem`, `v2LevelOfNat`, `v2DeclMono`, `v2NonRecEnvTyped`)**:
   - Subsumes `decl.CanLargeElim`, `IsNotZero`, `0`-ctor, `IsKTarget`, AND `SimpleInductV2`'s
     `lk_level_is_geq(result_level, field_sort) == 1` check (`v2CanLargeElimSem_of_fieldLe`),
     closing `v2PolyEtaBoxDecl` (`Box.{u}`) unconditionally.
2. **Universal `SynthClosed` Derivation (`v2Ind_synthClosed_of_wf_parts`)**:
   - Derives `decl.SynthClosed` for ANY inductive declaration directly from well-formedness of
     `level`, `params`, `indices`, `fields`, `fieldSorts`, and `c.indices`.
3. **General `PropNode` Subsingleton (`propNode_subsingleton_of_canLargeElimSem`)**:
   - Proves `t1 = t2` for `PropNode` at EVERY valuation `v` with `decl.level.eval v = 0` for ANY
     `decl` satisfying `v2InductWFBSem` (recursive or non-recursive, indexed or non-indexed!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Per-Valuation `v2CanLargeElimSem`, `v2InductWFBSem`, & `v2DeclMono` -/

/-- Exact per-valuation subsingleton / large-elimination criterion satisfied by every
`SimpleInductV2` large-eliminating inductive (including polymorphic `Box.{u} (A : Sort u) : Sort u`,
where `fieldSort = .param 0 ≤ result_level = .param 0` implies `fieldSort.eval v = 0` whenever
`result_level.eval v = 0`). -/
@[expose] def v2CanLargeElimSem (decl : VInductDecl) : Prop :=
  ∀ v : Nat → Nat, decl.level.eval v = 0 →
    match decl.types with
    | [it] =>
      match it.ctors with
      | [] => True
      | [c] =>
        ∀ (i : Nat), i < c.fields.length →
          (c.fieldSorts.getD i .zero).eval v = 0 ∨
          .bvar (c.fields.length - 1 - i) ∈ c.indices
      | _ => False
    | _ => False

/-- Per-valuation relaxation of `VInductDecl.WF`: identical to `Spec/Inductive.lean:625` except
`largeElim_iff` is relaxed to the one-way soundness condition
`decl.largeElim = true → v2CanLargeElimSem decl`. -/
@[expose] def v2InductWFSem (env : Spec.VEnv) (decl : VInductDecl) : Prop :=
  decl.types ≠ [] ∧
  decl.level.WF decl.uvars ∧
  decl.allDeclaredNames.Nodup ∧
  (∀ nm ∈ decl.allDeclaredNames, env.constants nm = none) ∧
  VTelescopeWF env decl.uvars [] decl.params ∧
  (∀ it ∈ decl.types, VTelescopeWF env decl.uvars decl.params.reverse it.indices) ∧
  (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF decl (decl.addIndTypes env) 0 decl.params.reverse c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, decl.hasIndOcc idx = false) ∧
    VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
      (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices) ∧
  (decl.largeElim = true → v2CanLargeElimSem decl) ∧
  (decl.isK = true ↔ decl.IsKTarget) ∧
  decl.SynthClosed

/-- Per-valuation universe-bounded inductive well-formedness (`v2InductWFSem` + `ok_valid`). -/
@[expose] def v2InductWFBSem (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (decl : VInductDecl) (okInd : List Nat → Prop) : Prop :=
  v2InductWFSem env decl ∧
  ∀ us, us.length = decl.uvars → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget bud decl okInd
    InBound (decl.level.eval v) ∧
    VTelescopeWFB InBound bud env decl.uvars v [] decl.params ∧
    (∀ it ∈ decl.types, VTelescopeWFB InBound bud env decl.uvars v decl.params.reverse it.indices) ∧
    (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      VCtorFieldsWFB InBound budInd decl (decl.addIndTypes env) v 0 decl.params.reverse
        c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
        v (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices)

/-- Per-valuation 1-constructor non-recursive field predicate generalizing `DeclOneCtorField` to
polymorphic `Sort u` eta-structures like `Box.{u}`. -/
@[expose] def v2DeclOneCtorFieldSem (decl : VInductDecl) (I : VName)
    (np ni nf nrecs curIdx : Nat) : Prop :=
  ∃ it c,
    decl.types = [it] ∧ it.ctors = [c] ∧
    I = it.name ∧ np = decl.numParams ∧ ni = it.indices.length ∧
    nf = c.fields.length ∧ nrecs = (decl.recFieldsOf c).length ∧
    ∃ hlt : curIdx < c.fields.length,
      decl.hasIndOcc (c.fields[curIdx]'hlt) = false ∧
      (∀ v : Nat → Nat, decl.level.eval v = 0 →
        decl.largeElim = false ∨ (c.fieldSorts.getD curIdx .zero).eval v = 0)

/-- Concrete `VLevel` representing natural number `n`. -/
@[expose] def v2LevelOfNat : Nat → VLevel
  | 0 => .zero
  | n + 1 => .succ (v2LevelOfNat n)

/-- Per-valuation monomorphization of `decl` at concrete universe valuation `us` (`uvars := 0`). -/
@[expose] def v2DeclMono (decl : VInductDecl) (us : List Nat) : VInductDecl :=
  let ls := us.map v2LevelOfNat
  { uvars := 0
  , params := decl.params.map (·.instL ls)
  , types := decl.types.map fun it =>
      { name := it.name
      , indices := it.indices.map (·.instL ls)
      , ctors := it.ctors.map fun c =>
          { name := c.name
          , fields := c.fields.map (·.instL ls)
          , fieldSorts := c.fieldSorts.map (·.inst ls)
          , indices := c.indices.map (·.instL ls) } }
  , level := decl.level.inst ls
  , largeElim := decl.largeElim
  , isK := decl.isK }

/-- Non-recursive `env`-typed fields & indices witness for `decl` (satisfied directly by
`v2PolyEtaBoxDecl` and every `SimpleInductV2` `has_eta = 1` non-recursive structure). -/
@[expose] def v2NonRecEnvTyped (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (decl : VInductDecl) (okInd : List Nat → Prop) : Prop :=
  decl.isRec = false ∧
  (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF decl env 0 decl.params.reverse c.fields c.fieldSorts ∧
    VIndexArgsWF env decl.uvars decl.numParams c.fields.length
      (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices) ∧
  (∀ us, us.length = decl.uvars → okInd us →
    let v := fun i => us.getD i 0
    ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      VCtorFieldsWFB InBound bud decl env v 0 decl.params.reverse c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound bud env decl.uvars decl.numParams c.fields.length
        v (c.fields.reverse ++ decl.params.reverse) [] c.indices it.indices)

theorem v2LevelOfNat_eval (v : Nat → Nat) : ∀ n : Nat, (v2LevelOfNat n).eval v = n
  | 0 => rfl
  | n + 1 => by simp [v2LevelOfNat, VLevel.eval, v2LevelOfNat_eval v n]

theorem v2LevelOfNat_wf (U : Nat) : ∀ n : Nat, (v2LevelOfNat n).WF U
  | 0 => trivial
  | n + 1 => v2LevelOfNat_wf U n

theorem v2CanLargeElimSem_of_canLargeElim {decl : VInductDecl} (h : decl.CanLargeElim) :
    v2CanLargeElimSem decl := by
  intro v h0
  rcases h with hNZ | hM
  · have hpos := hNZ v; omega
  · cases hts : decl.types with
    | nil => rw [hts] at hM; exact False.elim hM
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hM; exact False.elim hM
      | nil =>
        rw [hts] at hM; dsimp only at hM ⊢
        cases hcs : it.ctors with
        | nil => trivial
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hM; exact False.elim hM
          | nil =>
            rw [hcs] at hM; dsimp only at hM ⊢
            intro i hi
            rcases hM i hi with hz | hmem
            · exact Or.inl (hz v)
            · exact Or.inr hmem

theorem v2CanLargeElimSem_of_notZero {decl : VInductDecl} (hNZ : decl.level.IsNotZero) :
    v2CanLargeElimSem decl :=
  v2CanLargeElimSem_of_canLargeElim (Or.inl hNZ)

theorem v2CanLargeElimSem_of_zeroCtors {decl : VInductDecl} {it : VInductType}
    (hts : decl.types = [it]) (hcs : it.ctors = []) : v2CanLargeElimSem decl :=
  fun _ _ => by rw [hts]; dsimp only; rw [hcs]; trivial

theorem v2CanLargeElimSem_of_isK {decl : VInductDecl} (hK : decl.IsKTarget) :
    v2CanLargeElimSem decl := by
  intro _ _
  have h2 := hK.2
  cases hts : decl.types with
  | nil => rw [hts] at h2; exact False.elim h2
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at h2; exact False.elim h2
    | nil =>
      rw [hts] at h2; dsimp only at h2 ⊢
      cases hcs : it.ctors with
      | nil => trivial
      | cons c restC =>
        cases restC with
        | cons _ _ => rw [hcs] at h2; exact False.elim h2
        | nil =>
          rw [hcs] at h2; dsimp only at h2 ⊢
          intro i hi; rw [h2] at hi; exact False.elim (Nat.not_lt_zero i hi)

/-- Direct soundness of `SimpleInductV2`'s `lk_level_is_geq(result_level, field_sort) == 1` check
on 1-constructor inductives: implies `v2CanLargeElimSem` unconditionally (including `Box.{u}`)! -/
theorem v2CanLargeElimSem_of_fieldLe {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hLe : ∀ i < c.fields.length, (c.fieldSorts.getD i .zero).LE decl.level) :
    v2CanLargeElimSem decl := by
  intro v h0
  rw [hts]; dsimp only; rw [hcs]; dsimp only
  intro i hi; left; have h1 := hLe i hi v; omega

theorem v2DeclOneCtorFieldSem_of_declOneCtorField {decl : VInductDecl} {I : VName}
    {np ni nf nrecs curIdx : Nat}
    (h : DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) :
    v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx := by
  obtain ⟨it, c, hts, hcs, hI, hnp, hni, hnf, hnr, hlt, hno, hcond⟩ := h
  refine ⟨it, c, hts, hcs, hI, hnp, hni, hnf, hnr, hlt, hno, fun v h0 => ?_⟩
  rcases hcond with hNZ | hLE | hZ
  · have hpos := hNZ v; omega
  · exact Or.inl hLE
  · exact Or.inr (hZ v)

theorem v2InductWFBSem_of_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (h : InductWFB InBound bud env decl okInd) :
    v2InductWFBSem InBound bud env decl okInd :=
  ⟨⟨h.wf.nonempty, h.wf.level_wf, h.wf.names_nodup, h.wf.names_fresh, h.wf.params_wf,
    h.wf.indices_wf, h.wf.ctors_wf,
    fun hle => v2CanLargeElimSem_of_canLargeElim (h.wf.largeElim_iff.mp hle),
    h.wf.isK_iff, h.wf.synth_closed⟩, h.ok_valid⟩

/-- When `decl.largeElim = true ↔ decl.CanLargeElim`, `v2InductWFBSem` collapses directly to
`InductWFB`! -/
theorem v2InductWFBSem_to_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (h : v2InductWFBSem InBound bud env decl okInd)
    (hLE : decl.largeElim = true ↔ decl.CanLargeElim) :
    InductWFB InBound bud env decl okInd :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1,
    h.1.2.2.2.2.2.2.1, hLE, h.1.2.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.2⟩, h.2⟩

/-- Exact shape forced when `v2CanLargeElimSem decl` holds yet `¬ decl.CanLargeElim`. -/
theorem v2NotCanLargeElim_shape {decl : VInductDecl}
    (hSem : v2CanLargeElimSem decl) (hNo : ¬ decl.CanLargeElim) :
    ∃ it c, decl.types = [it] ∧ it.ctors = [c] ∧ c.fields ≠ [] ∧ ¬ decl.IsKTarget := by
  have hNotNZ : ¬ decl.level.IsNotZero := fun hNZ => hNo (Or.inl hNZ)
  have hEx0 : ∃ v : Nat → Nat, decl.level.eval v = 0 :=
    Classical.byContradiction fun hall => hNotNZ fun v => by
      by_cases h0 : decl.level.eval v = 0
      · exact False.elim (hall ⟨v, h0⟩)
      · omega
  obtain ⟨v0, hv0⟩ := hEx0
  have hS0 := hSem v0 hv0
  cases hts : decl.types with
  | nil => rw [hts] at hS0; exact False.elim hS0
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at hS0; exact False.elim hS0
    | nil =>
      rw [hts] at hS0; dsimp only at hS0
      cases hcs : it.ctors with
      | nil => exact False.elim (hNo (Or.inr (by rw [hts]; dsimp only; rw [hcs]; trivial)))
      | cons c restC =>
        cases restC with
        | cons _ _ => rw [hcs] at hS0; exact False.elim hS0
        | nil =>
          have hFne : c.fields ≠ [] := by
            intro hnil
            apply hNo; right; rw [hts]; dsimp only; rw [hcs]; dsimp only
            intro i hi; rw [hnil] at hi; exact False.elim (Nat.not_lt_zero i hi)
          have hNotK : ¬ decl.IsKTarget := fun hK => by
            have h2 := hK.2; rw [hts] at h2; dsimp only at h2; rw [hcs] at h2
            exact hFne h2
          exact ⟨it, c, rfl, hcs, hFne, hNotK⟩

/-! ## 2. Universal `SynthClosed` Derivation (`v2Ind_synthClosed_of_wf_parts`) -/

private def TeleWF (U n : Nat) (ts : List VExpr) : Prop :=
  ∀ (i : Nat) (hi : i < ts.length), (ts[i]'hi).WF U (n + i)

private theorem teleWF_singleton {U n : Nat} {e : VExpr} (h : e.WF U n) : TeleWF U n [e] := by
  intro i hi; have h0 : i = 0 := by simp at hi; omega
  subst h0; simpa using h

private theorem teleWF_append {U n : Nat} {ts1 ts2 : List VExpr}
    (h1 : TeleWF U n ts1) (h2 : TeleWF U (n + ts1.length) ts2) : TeleWF U n (ts1 ++ ts2) := by
  intro i hi
  by_cases hlt : i < ts1.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hlt2 : i - ts1.length < ts2.length := by simp only [List.length_append] at hi; omega
    have hr := h2 (i - ts1.length) hlt2
    exact ⟨hr.1, VExpr.closedN_mono (by omega) hr.2⟩

private theorem foralls_wf_of_tele {U n : Nat} {ts : List VExpr} {b : VExpr}
    (ht : TeleWF U n ts) (hb : b.WF U (n + ts.length)) : (VExpr.foralls ts b).WF U n :=
  ⟨VExpr.levelWF_foralls (fun t hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm; exact (ht i hi).1) hb.1,
   VExpr.closedN_foralls (fun i hi => (ht i hi).2) hb.2⟩

private theorem lams_wf_of_tele {U n : Nat} {ts : List VExpr} {b : VExpr}
    (ht : TeleWF U n ts) (hb : b.WF U (n + ts.length)) : (VExpr.lams ts b).WF U n :=
  ⟨VExpr.levelWF_lams (fun t hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm; exact (ht i hi).1) hb.1,
   VExpr.closedN_lams (fun i hi => (ht i hi).2) hb.2⟩

private theorem apps_wf_of {U n : Nat} {f : VExpr} {as : List VExpr}
    (hf : f.WF U n) (has : ∀ a ∈ as, a.WF U n) : (VExpr.apps f as).WF U n :=
  ⟨VExpr.levelWF_apps hf.1 (fun a ha => (has a ha).1),
   VExpr.closedN_apps hf.2 (fun a ha => (has a ha).2)⟩

private theorem bvar_wf {U i n : Nat} (h : i < n) : (VExpr.bvar i).WF U n := ⟨trivial, h⟩

private theorem const_wf {U n : Nat} {c : VName} {ls : List VLevel}
    (hl : ∀ l ∈ ls, l.WF U) : (VExpr.const c ls).WF U n := ⟨hl, trivial⟩

private theorem bvars_wf {U n off m : Nat} (a : VExpr) (ha : a ∈ VExpr.bvars n off)
    (h : off + n ≤ m) : a.WF U m :=
  ⟨VExpr.levelWF_bvars U n off a ha, VExpr.closedN_bvars h a ha⟩

private theorem shiftRec_wf {decl : VInductDecl} {e : VExpr} {n : Nat}
    (h : e.WF decl.uvars n) : (decl.shiftRec e).WF decl.recUvars n := by
  unfold VInductDecl.shiftRec VInductDecl.recUvars
  cases hle : decl.largeElim with
  | false => simp; exact h
  | true =>
    simp only [↓reduceIte]
    refine ⟨VExpr.levelWF_instL e (fun l hl => ?_), VExpr.closedN_instL h.2⟩
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (by simpa [VInductDecl.indLvlsInRec, hle] using hl)
    exact VLevel.wf_shift (VLevel.params_wf decl.uvars l0 hl0)

private theorem indLvlsInRec_wf (decl : VInductDecl) :
    ∀ l ∈ decl.indLvlsInRec, l.WF decl.recUvars := by
  intro l hl
  unfold VInductDecl.indLvlsInRec at hl
  unfold VInductDecl.recUvars
  cases hle : decl.largeElim with
  | false =>
    simp only [hle, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    exact VLevel.params_wf _ l hl
  | true =>
    simp only [hle, ↓reduceIte] at hl ⊢
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact VLevel.wf_shift (VLevel.params_wf decl.uvars l0 hl0)

private theorem elimLevel_wf (decl : VInductDecl) : decl.elimLevel.WF decl.recUvars := by
  dsimp only [VInductDecl.elimLevel, VInductDecl.recUvars]
  cases decl.largeElim with | false => trivial | true => exact Nat.zero_lt_succ _

private theorem getAppArgsAcc_wf {U n : Nat} :
    ∀ (t : VExpr) (acc : List VExpr), t.WF U n → (∀ a ∈ acc, a.WF U n) →
      ∀ a ∈ VExpr.getAppArgsAcc t acc, a.WF U n
  | .app f a, acc, ht, hacc, x, hx =>
    getAppArgsAcc_wf f (a :: acc) ⟨ht.1.1, ht.2.1⟩ (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨ht.1.2, ht.2.2⟩
      · exact hacc z hz') x hx
  | .bvar _, _, _, hacc, x, hx | .sort _, _, _, hacc, x, hx
  | .const _ _, _, _, hacc, x, hx | .lam _ _, _, _, hacc, x, hx
  | .forallE _ _, _, _, hacc, x, hx => hacc x hx

private theorem parseValidIndApp_wf {decl : VInductDecl} {d n : Nat} {t : VExpr}
    {j : Nat} {rIdxs : List VExpr} (ht : t.WF decl.uvars n)
    (hp : decl.parseValidIndApp d t = some (j, rIdxs)) :
    j < decl.types.length ∧ ∀ ri ∈ rIdxs, ri.WF decl.uvars n := by
  unfold VInductDecl.parseValidIndApp at hp
  cases hhd : t.getAppFn <;> rw [hhd] at hp
  · cases hp
  · cases hp
  · rename_i nm ls
    by_cases heqL : (ls == decl.indLvls) = true
    · simp only [heqL, ↓reduceIte] at hp
      cases hfi : decl.findIndIdx nm with
      | none => rw [hfi] at hp; cases hp
      | some j0 =>
        rw [hfi] at hp; dsimp only at hp
        cases htj : decl.types[j0]? with
        | none => rw [htj] at hp; cases hp
        | some it =>
          rw [htj] at hp; dsimp only at hp
          split at hp
          · injection hp with hP; injection hP with hj hi; subst hj; subst hi
            exact ⟨(List.getElem?_eq_some_iff.mp htj).1, fun ri hri =>
              getAppArgsAcc_wf t [] ht (fun _ h => nomatch h) ri (List.mem_of_mem_drop hri)⟩
          · cases hp
    · simp only [heqL, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
  · cases hp
  · cases hp
  · cases hp

private theorem parseRecFieldAux_wf {decl : VInductDecl} {fi : Nat} {acc : List VExpr}
    {e : VExpr} {recArgs : List VExpr} {j : Nat} {rIdxs : List VExpr}
    (hacc : TeleWF decl.uvars (decl.numParams + fi) acc)
    (he : e.WF decl.uvars (decl.numParams + fi + acc.length))
    (hp : decl.parseRecFieldAux fi acc e = some (recArgs, j, rIdxs)) :
    j < decl.types.length ∧
    TeleWF decl.uvars (decl.numParams + fi) recArgs ∧
    (∀ ri ∈ rIdxs, ri.WF decl.uvars (decl.numParams + fi + recArgs.length)) := by
  induction e generalizing acc with
  | forallE dom body _ ihB =>
    simp only [VInductDecl.parseRecFieldAux] at hp
    split at hp
    · cases hp
    · exact ihB (teleWF_append hacc (teleWF_singleton ⟨he.1.1, he.2.1⟩))
        (by
          simpa [Nat.add_assoc] using (show body.WF decl.uvars (decl.numParams + fi + acc.length +
            1)
          from ⟨he.1.2, he.2.2⟩)) hp
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    simp only [VInductDecl.parseRecFieldAux] at hp
    cases hpv : decl.parseValidIndApp (fi + acc.length) _ with
    | none => rw [hpv] at hp; cases hp
    | some res =>
      rw [hpv] at hp; injection hp with hEq
      rcases res with ⟨j', rIdxs'⟩
      injection hEq with h1 h2; injection h2 with h2a h2b
      subst h1; subst h2a; subst h2b
      obtain ⟨hj, hr⟩ := parseValidIndApp_wf he hpv
      exact ⟨hj, hacc, hr⟩

private theorem recFieldsOf_wf {decl : VInductDecl} {c : VInductCtor}
    (hFwf : TeleWF decl.uvars decl.numParams c.fields)
    {entry : Nat × List VExpr × Nat × List VExpr} (hm : entry ∈ decl.recFieldsOf c) :
    entry.1 < c.fields.length ∧
    entry.2.2.1 < decl.types.length ∧
    TeleWF decl.uvars (decl.numParams + entry.1) entry.2.1 ∧
    (∀ ri ∈ entry.2.2.2, ri.WF decl.uvars (decl.numParams + entry.1 + entry.2.1.length)) := by
  obtain ⟨k, hk, hr, _, hpr⟩ := recFieldsOf_go_mem 0 c.fields entry hm
  have hrk : entry.1 = k := by omega
  rw [hrk]
  have hpr' : decl.parseRecFieldAux k [] (c.fields[k]'hk) =
      some (entry.2.1, entry.2.2.1, entry.2.2.2) := by simpa [VInductDecl.parseRecField] using hpr
  obtain ⟨hj, ha, hri⟩ := parseRecFieldAux_wf (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (hFwf k hk) hpr'
  exact ⟨hk, hj, ha, hri⟩

private theorem mkStructProjs_wf {U n : Nat} {itName : VName} {fields : List VExpr}
    {fieldSorts : List VLevel} {lvls : List VLevel}
    (hLw : ∀ l ∈ lvls, l.WF U)
    (hFwf : TeleWF U n fields)
    (hSwf : ∀ (k : Nat) (hk : k < fieldSorts.length), (fieldSorts[k]'hk).WF U) :
    ∀ (i : Nat), i ≤ fields.length →
      ∀ (m : Nat) (params : List VExpr) (s : VExpr),
        params.length = n → (∀ p ∈ params, p.WF U m) → s.WF U m →
        (mkStructProjs itName fields fieldSorts params lvls s i).length = i ∧
        ∀ e ∈ mkStructProjs itName fields fieldSorts params lvls s i, e.WF U m := by
  intro i
  induction i with
  | zero => intro _ _ _ _ _ _ _; exact ⟨rfl, fun _ h => nomatch h⟩
  | succ i ih =>
    intro hi m params s hplen hpwf hswf
    have hlt : i < fields.length := Nat.lt_of_succ_le hi
    obtain ⟨hPrevL, hPrevW⟩ := ih (Nat.le_of_lt hlt) m params s hplen hpwf hswf
    have hp1wf : ∀ p ∈ params.map (fun p => p.liftN 1 0), p.WF U (m + 1) := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨VExpr.levelWF_liftN (hpwf q hq).1, VExpr.closedN_liftN (hpwf q hq).2⟩
    obtain ⟨hPrev1L, hPrev1W⟩ := ih (Nat.le_of_lt hlt) (m + 1)
      (params.map (fun p => p.liftN 1 0)) (.bvar 0) (by simpa using hplen) hp1wf
      ⟨trivial, Nat.zero_lt_succ _⟩
    have hFi : (fields.getD i (.sort .zero)).WF U (n + i) := by
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact hFwf i hlt
    have hUiInst : ((fieldSorts.getD i .zero).inst lvls).WF U := by
      have hUi : (fieldSorts.getD i .zero).WF U := by
        rw [List.getD]; cases hget : fieldSorts[i]? with
        | none => trivial
        | some u =>
          have hltS := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.getElem?_eq_getElem hltS] at hget; injection hget with hu; subst hu
          exact hSwf i hltS
      generalize fieldSorts.getD i .zero = u at hUi ⊢
      induction u with
      | zero => trivial | succ _ ihu => exact ihu hUi
      | max _ _ iha ihb | imax _ _ iha ihb => exact ⟨iha hUi.1, ihb hUi.2⟩
      | param k =>
        simp only [VLevel.inst, List.getD]; cases hget : lvls[k]? with
        | none => trivial | some l => exact hLw l (List.mem_of_getElem? hget)
    have hIndApp : (VExpr.apps (.const itName lvls) params).WF U m :=
      apps_wf_of ⟨hLw, trivial⟩ hpwf
    have hMotiveBody : (((fields.getD i (.sort .zero)).instL lvls).instList
        (params.map (fun p => p.liftN 1 0) ++
          mkStructProjs itName fields fieldSorts (params.map (fun p => p.liftN 1 0)) lvls (.bvar 0)
            i)).WF U (m + 1) := by
      have hLenA : (params.map (fun p => p.liftN 1 0) ++
          mkStructProjs itName fields fieldSorts (params.map (fun p => p.liftN 1 0)) lvls (.bvar 0)
            i).length = n + i := by rw [List.length_append, List.length_map, hplen, hPrev1L]
      refine ⟨VExpr.levelWF_instList (VExpr.levelWF_instL _ hLw) (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact (hp1wf a h1).1
          · exact (hPrev1W a h2).1),
        VExpr.closedN_instList (VExpr.closedN_mono (by rw [hLenA]; omega)
          (VExpr.closedN_instL hFi.2)) (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact (hp1wf a h1).2
          · exact (hPrev1W a h2).2)⟩
    have hMinor : (VExpr.lams (fields.mapIdx fun k fk =>
        (fk.instL lvls).instList (params.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0))
        (.bvar (fields.length - 1 - i))).WF U m := by
      apply lams_wf_of_tele
      · intro k hk
        have hk' : k < fields.length := by simpa using hk
        simp only [List.getElem_mapIdx]
        have hLenK : (params.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0).length = n + k := by
          rw [List.length_append, List.length_map, hplen, VExpr.bvars_length]
        refine ⟨VExpr.levelWF_instList (VExpr.levelWF_instL _ hLw) (fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1; exact VExpr.levelWF_liftN (hpwf q hq).1
            · exact VExpr.levelWF_bvars U k 0 a h2),
          VExpr.closedN_instList (VExpr.closedN_mono (by rw [hLenK]; omega)
            (VExpr.closedN_instL (hFwf k hk').2)) (fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1; exact VExpr.closedN_liftN (hpwf q hq).2
            · exact VExpr.closedN_bvars (by omega) a h2)⟩
      · exact bvar_wf (by simp only [List.length_mapIdx]; omega)
    refine ⟨by simp [mkStructProjs, hPrevL], fun e he => ?_⟩
    simp only [mkStructProjs, List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · exact hPrevW e h1
    · refine apps_wf_of (const_wf (fun l hl => ?_)) (fun a ha => ?_)
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact hUiInst
        · exact hLw l hl'
      · rcases List.mem_append.mp ha with h1 | h2
        · exact hpwf a h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · exact ⟨⟨hIndApp.1, hMotiveBody.1⟩, ⟨hIndApp.2, hMotiveBody.2⟩⟩
          · exact hMinor
          · exact hswf

private theorem motiveTele_wf {decl : VInductDecl}
    (hIwf : ∀ it ∈ decl.types, TeleWF decl.uvars decl.numParams it.indices) :
    TeleWF decl.recUvars decl.numParams decl.motiveTele := by
  intro d hd
  have hd' : d < decl.types.length := by simpa [VInductDecl.motiveTele] using hd
  simp only [VInductDecl.motiveTele, List.getElem_mapIdx]
  let it := decl.types[d]'hd'
  have hmb : (decl.motiveBase it).WF decl.recUvars decl.numParams := by
    unfold VInductDecl.motiveBase
    apply foralls_wf_of_tele (fun j hj => by
      have hj' : j < it.indices.length := by simpa using hj
      simp only [List.getElem_map]; exact shiftRec_wf (hIwf it (List.getElem_mem hd') j hj'))
    have hMaj : (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (it.indices.map decl.shiftRec).length ++
          VExpr.bvars (it.indices.map decl.shiftRec).length 0)).WF
        decl.recUvars (decl.numParams + (it.indices.map decl.shiftRec).length) :=
      apps_wf_of (const_wf (indLvlsInRec_wf decl)) (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact bvars_wf a h1 (by omega)
        · exact bvars_wf a h2 (by omega))
    exact ⟨⟨hMaj.1, elimLevel_wf decl⟩, ⟨hMaj.2, trivial⟩⟩
  exact ⟨VExpr.levelWF_liftN hmb.1, VExpr.closedN_liftN hmb.2⟩

private theorem minorBase_wf {decl : VInductDecl}
    (hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      TeleWF decl.uvars decl.numParams c.fields ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length)))
    {d : Nat} (hd : d < decl.types.length) {c : VInductCtor} (hc : c ∈ decl.types[d].ctors) :
    (decl.minorBase d c).WF decl.recUvars (decl.numParams + decl.types.length) := by
  obtain ⟨hFwf, _, hIdxsWf⟩ := hCwf _ (List.getElem_mem hd) c hc
  unfold VInductDecl.minorBase
  let P := decl.numParams; let M := decl.types.length; let F := c.fields.length
  let R := (decl.recFieldsOf c).length
  have hShF : TeleWF decl.recUvars (P + M)
      (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN M i) := fun i hi => by
    have hi' : i < F := by simpa [F] using hi
    simp only [List.getElem_mapIdx]
    have h1 := shiftRec_wf (hFwf i hi')
    exact ⟨VExpr.levelWF_liftN h1.1,
      VExpr.closedN_mono (by omega) (VExpr.closedN_liftN (n := M) (k := i) h1.2)⟩
  have hIhs : TeleWF decl.recUvars (P + M + F)
      ((decl.recFieldsOf c).mapIdx fun t entry =>
        (decl.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0) := fun t ht => by
    have ht' : t < R := by simpa [R] using ht
    simp only [List.getElem_mapIdx]
    let e := (decl.recFieldsOf c)[t]'ht'
    obtain ⟨hrLt, hjLt, hArgW, hIdxW⟩ := recFieldsOf_wf hFwf (List.getElem_mem ht')
    have hBase : (decl.ihBase F e.1 e.2.1 e.2.2.1 e.2.2.2).WF decl.recUvars (P + M + F) := by
      unfold VInductDecl.ihBase
      apply foralls_wf_of_tele (fun i hi => by
        have hi' : i < e.2.1.length := by simpa using hi
        simp only [List.getElem_mapIdx]
        have h1 := shiftRec_wf (hArgW i hi')
        exact ⟨VExpr.levelWF_liftN (VExpr.levelWF_liftN h1.1),
          VExpr.closedN_mono (by dsimp only [P, M, F, e]; omega)
            (VExpr.closedN_liftN (n := F - e.1) (k := i)
              (VExpr.closedN_liftN (n := M) (k := e.1 + i) h1.2))⟩)
      apply apps_wf_of (bvar_wf (by simp only [List.length_mapIdx]; omega))
      intro a ha; simp only [List.length_mapIdx]
      rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨ri, hri, rfl⟩ := List.mem_map.mp h1
        have h1' := shiftRec_wf (hIdxW ri hri)
        exact ⟨VExpr.levelWF_liftN (VExpr.levelWF_liftN h1'.1),
          VExpr.closedN_mono (by dsimp only [P, M, F, e]; omega)
            (VExpr.closedN_liftN (n := F - e.1) (k := e.2.1.length)
              (VExpr.closedN_liftN (n := M) (k := e.1 + e.2.1.length) h1'.2))⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact apps_wf_of (bvar_wf (by omega)) (fun z hz => bvars_wf z hz (by omega))
    exact ⟨VExpr.levelWF_liftN hBase.1, VExpr.closedN_liftN hBase.2⟩
  apply foralls_wf_of_tele (teleWF_append hShF (by simpa [List.length_mapIdx] using hIhs))
  simp only [List.length_append, List.length_mapIdx]
  apply apps_wf_of (bvar_wf (by omega))
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
    have h1' := shiftRec_wf (hIdxsWf idx hidx)
    exact ⟨VExpr.levelWF_liftN (VExpr.levelWF_liftN h1'.1),
      VExpr.closedN_mono (by omega)
        (VExpr.closedN_liftN (n := R) (k := 0) (VExpr.closedN_liftN (n := M) (k := F) h1'.2))⟩
  · simp only [List.mem_singleton] at h2; subst h2
    exact apps_wf_of (const_wf (indLvlsInRec_wf decl)) (fun z hz => by
      rcases List.mem_append.mp hz with z1 | z2
      · exact bvars_wf z z1 (by omega)
      · exact bvars_wf z z2 (by omega))

private theorem minorTele_wf {decl : VInductDecl}
    (hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      TeleWF decl.uvars decl.numParams c.fields ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length))) :
    TeleWF decl.recUvars (decl.numParams + decl.types.length) decl.minorTele := by
  intro mi hmi
  have hmi' : mi < decl.allCtors.length := by simpa [VInductDecl.minorTele] using hmi
  obtain ⟨d, hd, ci, hci, hallEq⟩ := allCtors_getElem_spec decl hmi'
  simp only [VInductDecl.minorTele, List.getElem_mapIdx, hallEq]
  have hmb := minorBase_wf hCwf hd (List.getElem_mem hci)
  exact ⟨VExpr.levelWF_liftN hmb.1, VExpr.closedN_liftN hmb.2⟩

private theorem iotaDefEq_wf {decl : VInductDecl}
    (hPwf : TeleWF decl.uvars 0 decl.params)
    (hIwf : ∀ it ∈ decl.types, TeleWF decl.uvars decl.numParams it.indices)
    (hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      TeleWF decl.uvars decl.numParams c.fields ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length)))
    {d mi : Nat} (hd : d < decl.types.length) (hmi : mi < decl.allCtors.length)
    {c : VInductCtor} (hc : c ∈ decl.types[d].ctors) :
    let df := decl.mkIotaDefEq d mi (decl.types[d]'hd) c
    df.lhs.WF df.uvars 0 ∧ df.rhs.WF df.uvars 0 ∧ df.type.WF df.uvars 0 := by
  let it := decl.types[d]'hd
  obtain ⟨hFwf, _, hIdxsWf⟩ := hCwf it (List.getElem_mem hd) c hc
  let P := decl.numParams; let M := decl.types.length; let N := decl.allCtors.length
  let F := c.fields.length
  have hPR : TeleWF decl.recUvars 0 (decl.params.map decl.shiftRec) := fun i hi => by
    have hi' : i < decl.params.length := by simpa using hi
    simp only [List.getElem_map]; exact shiftRec_wf (hPwf i hi')
  have hShF : TeleWF decl.recUvars (P + M + N)
      (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M + N) i) := fun i hi => by
    have hi' : i < F := by simpa [F] using hi
    simp only [List.getElem_mapIdx]
    have h1 := shiftRec_wf (hFwf i hi')
    exact ⟨VExpr.levelWF_liftN h1.1,
      VExpr.closedN_mono (by omega) (VExpr.closedN_liftN (n := M + N) (k := i) h1.2)⟩
  have hTele : TeleWF decl.recUvars 0
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M + N) i) := by
    refine teleWF_append (teleWF_append (teleWF_append hPR ?_) ?_) ?_
    · simpa [P, VInductDecl.numParams] using motiveTele_wf hIwf
    · simpa [P, M, VInductDecl.numParams, VInductDecl.motiveTele] using minorTele_wf hCwf
    · simpa [P, M, N, VInductDecl.numParams, VInductDecl.motiveTele, VInductDecl.minorTele,
        Nat.add_assoc] using hShF
  have hTLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M + N) i).length = P + M + N + F := by
    simp only [List.length_append, List.length_map, List.length_mapIdx, VInductDecl.motiveTele,
      VInductDecl.minorTele]; rfl
  have hCtorIdxs : ∀ e ∈ c.indices.map (fun idx => (decl.shiftRec idx).liftN (M + N) F),
      e.WF decl.recUvars (P + M + N + F) := fun e he => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he; have h1 := shiftRec_wf (hIdxsWf idx hidx)
    exact ⟨VExpr.levelWF_liftN h1.1,
      VExpr.closedN_mono (by omega) (VExpr.closedN_liftN (n := M + N) (k := F) h1.2)⟩
  have hCtorApp : (VExpr.apps (.const c.name decl.indLvlsInRec)
      (VExpr.bvars P (F + N + M) ++ VExpr.bvars F 0)).WF decl.recUvars (P + M + N + F) :=
    apps_wf_of (const_wf (indLvlsInRec_wf decl)) (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact bvars_wf a h1 (by omega)
      · exact bvars_wf a h2 (by omega))
  have hLhsB : (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
      (VExpr.bvars P (F + N + M) ++ VExpr.bvars M (F + N) ++ VExpr.bvars N F ++
        c.indices.map (fun idx => (decl.shiftRec idx).liftN (M + N) F) ++
        [VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + N + M) ++ VExpr.bvars F 0)])).WF decl.recUvars (P + M + N + F) :=
    apps_wf_of (const_wf (VLevel.params_wf _)) (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · rcases List.mem_append.mp h1a with h1a1 | h1a2
          · rcases List.mem_append.mp h1a1 with hp | hm
            · exact bvars_wf a hp (by omega)
            · exact bvars_wf a hm (by omega)
          · exact bvars_wf a h1a2 (by omega)
        · exact hCtorIdxs a h1b
      · simp only [List.mem_singleton] at h2; subst h2; exact hCtorApp)
  have hRhsB : (VExpr.apps (.bvar (F + (N - 1 - mi)))
      (VExpr.bvars F 0 ++ (decl.recFieldsOf c).map (fun entry =>
        decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2))).WF
      decl.recUvars (P + M + N + F) := by
    apply apps_wf_of (bvar_wf (by omega))
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact bvars_wf a h1 (by omega)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
      obtain ⟨hrLt, _, hArgW, hIdxW⟩ := recFieldsOf_wf hFwf he
      unfold VInductDecl.mkRecCall
      apply lams_wf_of_tele (fun i hi => by
        have hi' : i < e.2.1.length := by simpa using hi
        simp only [List.getElem_mapIdx]
        have h1' := shiftRec_wf (hArgW i hi')
        exact ⟨VExpr.levelWF_liftN (VExpr.levelWF_liftN h1'.1),
          VExpr.closedN_mono (by omega)
            (VExpr.closedN_liftN (n := F - e.1) (k := i)
              (VExpr.closedN_liftN (n := M + N) (k := e.1 + i) h1'.2))⟩)
      apply apps_wf_of (const_wf (VLevel.params_wf _))
      intro z hz; simp only [List.length_mapIdx]
      rcases List.mem_append.mp hz with z1 | z2
      · rcases List.mem_append.mp z1 with z1a | z1b
        · rcases List.mem_append.mp z1a with z1a1 | z1a2
          · rcases List.mem_append.mp z1a1 with zp | zm
            · exact bvars_wf z zp (by omega)
            · exact bvars_wf z zm (by omega)
          · exact bvars_wf z z1a2 (by omega)
        · obtain ⟨ri, hri, rfl⟩ := List.mem_map.mp z1b
          have h1' := shiftRec_wf (hIdxW ri hri)
          exact ⟨VExpr.levelWF_liftN (VExpr.levelWF_liftN h1'.1),
            VExpr.closedN_mono (by omega)
              (VExpr.closedN_liftN (n := F - e.1) (k := e.2.1.length)
                (VExpr.closedN_liftN (n := M + N) (k := e.1 + e.2.1.length) h1'.2))⟩
      · simp only [List.mem_singleton] at z2; subst z2
        exact apps_wf_of (bvar_wf (by omega)) (fun w hw => bvars_wf w hw (by omega))
  have hTyB : (VExpr.apps (.bvar (F + N + (M - 1 - d)))
      (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M + N) F) ++
        [VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + N + M) ++ VExpr.bvars F 0)])).WF decl.recUvars (P + M + N + F) :=
    apps_wf_of (bvar_wf (by omega)) (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact hCtorIdxs a h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hCtorApp)
  dsimp only [VInductDecl.mkIotaDefEq]
  exact ⟨lams_wf_of_tele hTele (by rw [hTLen]; simpa [P, M, N, F] using hLhsB),
    lams_wf_of_tele hTele (by rw [hTLen]; simpa [P, M, N, F] using hRhsB),
    foralls_wf_of_tele hTele (by rw [hTLen]; simpa [P, M, N, F] using hTyB)⟩

private theorem structDefEqs_wf {decl : VInductDecl}
    (hPwf : TeleWF decl.uvars 0 decl.params)
    (hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      TeleWF decl.uvars decl.numParams c.fields ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length)))
    {df : VDefEq}
    (hdf : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
      df ∈ decl.unitEqDefEq?.toList) :
    df.lhs.WF df.uvars 0 ∧ df.rhs.WF df.uvars 0 ∧ df.type.WF df.uvars 0 := by
  simp only [Option.mem_toList] at hdf
  have hPLen : decl.numParams = decl.params.length := rfl
  rcases hdf with hEta | hProj | hUnit
  · unfold VInductDecl.structEtaDefEq? at hEta; split at hEta
    · cases hEta
    · cases hts : decl.types with
      | nil => rw [hts] at hEta; cases hEta
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hEta; cases hEta
        | nil =>
          rw [hts] at hEta; dsimp only at hEta
          cases hcs : it.ctors with
          | nil => rw [hcs] at hEta; cases hEta
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at hEta; cases hEta
            | nil =>
              rw [hcs] at hEta; injection hEta with hEq; subst hEq
              obtain ⟨hFwf, hSwf, _⟩ := hCwf it (by rw [hts]; exact List.mem_cons_self) c
                (by rw [hcs]; exact List.mem_cons_self)
              have hInd : ∀ off m, decl.numParams + off ≤ m →
                  (VExpr.apps (.const it.name decl.indLvls)
                    (VExpr.bvars decl.numParams off)).WF decl.uvars m :=
                fun off m _ => apps_wf_of (const_wf (VLevel.params_wf _))
                  (fun a ha => bvars_wf a ha (by omega))
              have hTele := teleWF_append hPwf (teleWF_singleton (hInd 0 _ (by omega)))
              have hProjs := (mkStructProjs_wf (U := decl.uvars) (n := decl.numParams)
                (itName := it.name) (VLevel.params_wf decl.uvars) hFwf hSwf c.fields.length
                (Nat.le_refl _) (decl.numParams + 1) (VExpr.bvars decl.numParams 1) (.bvar 0)
                (VExpr.bvars_length _ 1) (fun a ha => bvars_wf a ha (by omega))
                (bvar_wf (Nat.zero_lt_succ _))).2
              have hRhs : (VExpr.apps (.const c.name decl.indLvls)
                  (VExpr.bvars decl.numParams 1 ++ mkStructProjs it.name c.fields c.fieldSorts
                    (VExpr.bvars decl.numParams 1) decl.indLvls (.bvar 0) c.fields.length)).WF
                  decl.uvars (decl.numParams + 1) :=
                apps_wf_of (const_wf (VLevel.params_wf _)) (fun a ha => by
                  rcases List.mem_append.mp ha with h1 | h2
                  · exact bvars_wf a h1 (by omega)
                  · exact hProjs a h2)
              exact ⟨lams_wf_of_tele hTele (bvar_wf (by simp)),
                lams_wf_of_tele hTele (by simpa [hPLen] using hRhs),
                foralls_wf_of_tele hTele (by
                  simpa [hPLen] using hInd 1 (decl.numParams + 1) (by omega))⟩
  · unfold VInductDecl.projRedDefEqs at hProj; split at hProj
    · cases hProj
    · cases hts : decl.types with
      | nil => rw [hts] at hProj; cases hProj
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hProj; cases hProj
        | nil =>
          rw [hts] at hProj; dsimp only at hProj
          cases hcs : it.ctors with
          | nil => rw [hcs] at hProj; cases hProj
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at hProj; cases hProj
            | nil =>
              rw [hcs] at hProj; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hProj
              have hiLt : i < c.fields.length := List.mem_range.mp hi
              obtain ⟨hFwf, hSwf, _⟩ := hCwf it (by rw [hts]; exact List.mem_cons_self) c
                (by rw [hcs]; exact List.mem_cons_self)
              have hTele := teleWF_append hPwf (by simpa [hPLen] using hFwf)
              have hCtorApp : (VExpr.apps (.const c.name decl.indLvls)
                  (VExpr.bvars decl.numParams c.fields.length ++ VExpr.bvars c.fields.length 0)).WF
                  decl.uvars (decl.numParams + c.fields.length) :=
                apps_wf_of (const_wf (VLevel.params_wf _)) (fun a ha => by
                  rcases List.mem_append.mp ha with h1 | h2
                  · exact bvars_wf a h1 (by omega)
                  · exact bvars_wf a h2 (by omega))
              have hLhsB : (mkStructProj it.name c.fields c.fieldSorts
                  (VExpr.bvars decl.numParams c.fields.length) decl.indLvls
                  (VExpr.apps (.const c.name decl.indLvls)
                    (VExpr.bvars decl.numParams c.fields.length ++ VExpr.bvars c.fields.length 0))
                  i).WF decl.uvars (decl.numParams + c.fields.length) :=
                (mkStructProjs_wf (U := decl.uvars) (n := decl.numParams) (itName := it.name)
                  (VLevel.params_wf decl.uvars) hFwf hSwf (i + 1) hiLt
                  (decl.numParams + c.fields.length) (VExpr.bvars decl.numParams c.fields.length) _
                  (VExpr.bvars_length _ _) (fun a ha => bvars_wf a ha (by omega)) hCtorApp).2 _
                  (List.mem_append_right _ (List.mem_singleton_self _))
              have hFi : (c.fields.getD i (.sort .zero)).WF decl.uvars (decl.numParams + i) := by
                rw [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]; exact hFwf i hiLt
              have hTyB : ((c.fields.getD i (.sort .zero)).liftN (c.fields.length - i) 0).WF
                  decl.uvars (decl.numParams + c.fields.length) :=
                ⟨VExpr.levelWF_liftN hFi.1,
                 VExpr.closedN_mono (by omega)
                   (VExpr.closedN_liftN (n := c.fields.length - i) (k := 0) hFi.2)⟩
              exact ⟨lams_wf_of_tele hTele (by simpa [hPLen] using hLhsB),
                lams_wf_of_tele hTele (bvar_wf (by simp; omega)),
                foralls_wf_of_tele hTele (by simpa [hPLen] using hTyB)⟩
  · unfold VInductDecl.unitEqDefEq? at hUnit; split at hUnit
    · cases hUnit
    · cases hts : decl.types with
      | nil => rw [hts] at hUnit; cases hUnit
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hUnit; cases hUnit
        | nil =>
          rw [hts] at hUnit; injection hUnit with hEq; subst hEq
          have hInd : ∀ off m, decl.numParams + off ≤ m →
              (VExpr.apps (.const it.name decl.indLvls)
                (VExpr.bvars decl.numParams off)).WF decl.uvars m :=
            fun off m _ => apps_wf_of (const_wf (VLevel.params_wf _))
              (fun a ha => bvars_wf a ha (by omega))
          have hTele : TeleWF decl.uvars 0 (decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0),
               VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)]) := by
            have h2 := teleWF_append (teleWF_singleton (hInd 0 decl.params.length (by omega)))
              (teleWF_singleton (hInd 1 (decl.params.length + 1) (by omega)))
            exact teleWF_append hPwf (by simpa using h2)
          exact ⟨lams_wf_of_tele hTele (bvar_wf (by simp)),
            lams_wf_of_tele hTele (bvar_wf (by simp)),
            foralls_wf_of_tele hTele (by
              simpa [hPLen] using hInd 2 (decl.numParams + 2) (by omega))⟩

/-- **Universal `SynthClosed` Derivation**: proves `decl.SynthClosed` for ANY inductive declaration
`decl` directly from well-formedness of `level`, `params`, `indices`, `fields`, `fieldSorts`,
`c.indices`, and K-target 0-field guard (`isK = true → IsKTarget`)! -/
theorem v2Ind_synthClosed_of_wf_parts {decl : VInductDecl}
    (hLwf : decl.level.WF decl.uvars)
    (hPwf : ∀ (i : Nat) (hi : i < decl.params.length), (decl.params[i]'hi).WF decl.uvars i)
    (hIwf : ∀ it ∈ decl.types, ∀ (j : Nat) (hj : j < it.indices.length),
      (it.indices[j]'hj).WF decl.uvars (decl.numParams + j))
    (hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      (∀ (k : Nat) (hk : k < c.fields.length),
        (c.fields[k]'hk).WF decl.uvars (decl.numParams + k)) ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length)))
    (hIsK : decl.isK = true → decl.IsKTarget) :
    decl.SynthClosed := by
  have hPT : TeleWF decl.uvars 0 decl.params := fun i hi => by simpa using hPwf i hi
  have hPLen : decl.numParams = decl.params.length := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro it hit; unfold VInductDecl.indTypeExpr
    have hIT : TeleWF decl.uvars (0 + decl.params.length) it.indices := fun j hj => by
      simpa [hPLen] using hIwf it hit j hj
    exact foralls_wf_of_tele (teleWF_append hPT hIT) ⟨hLwf, trivial⟩
  · intro it hit c hc; obtain ⟨hFwf, _, hIdxsWf⟩ := hCwf it hit c hc
    unfold VInductDecl.ctorTypeExpr
    have hFT : TeleWF decl.uvars (0 + decl.params.length) c.fields := fun k hk => by
      simpa [hPLen] using hFwf k hk
    refine foralls_wf_of_tele (teleWF_append hPT hFT) ?_
    refine apps_wf_of (const_wf (VLevel.params_wf _)) (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact bvars_wf a h1 (by simp only [List.length_append, hPLen]; omega)
    · have h := hIdxsWf a h2
      exact ⟨h.1, VExpr.closedN_mono (by simp only [List.length_append, hPLen]; omega) h.2⟩
  · intro d hd; let it := decl.types[d]'hd
    unfold VInductDecl.recTypeExpr
    let P := decl.numParams; let M := decl.types.length; let N := decl.allCtors.length
    let J := it.indices.length
    have hPR : TeleWF decl.recUvars 0 (decl.params.map decl.shiftRec) := fun i hi => by
      have hi' : i < decl.params.length := by simpa using hi
      simp only [List.getElem_map]; exact shiftRec_wf (hPT i hi')
    have hShI : TeleWF decl.recUvars (P + M + N)
        (it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M + N) j) := fun j hj => by
      have hj' : j < J := by simpa [J] using hj
      simp only [List.getElem_mapIdx]
      have h1 := shiftRec_wf (hIwf it (List.getElem_mem hd) j hj')
      exact ⟨VExpr.levelWF_liftN h1.1,
        VExpr.closedN_mono (by omega) (VExpr.closedN_liftN (n := M + N) (k := j) h1.2)⟩
    have hMaj : (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars P (J + M + N) ++ VExpr.bvars J 0)).WF decl.recUvars (P + M + N + J) :=
      apps_wf_of (const_wf (indLvlsInRec_wf decl)) (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact bvars_wf a h1 (by omega)
        · exact bvars_wf a h2 (by omega))
    have hTele : TeleWF decl.recUvars 0
        (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          (it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M + N) j) ++
          [VExpr.apps (.const it.name decl.indLvlsInRec)
            (VExpr.bvars P (J + M + N) ++ VExpr.bvars J 0)]) := by
      refine teleWF_append (teleWF_append (teleWF_append (teleWF_append hPR ?_) ?_) ?_) ?_
      · simpa [P, hPLen] using motiveTele_wf hIwf
      · simpa [P, M, hPLen, VInductDecl.motiveTele] using minorTele_wf hCwf
      · simpa [P, M, N, hPLen, VInductDecl.motiveTele, VInductDecl.minorTele,
          Nat.add_assoc] using hShI
      · simpa [P, M, N, J, hPLen, VInductDecl.motiveTele, VInductDecl.minorTele,
          Nat.add_assoc] using
          teleWF_singleton hMaj
    refine foralls_wf_of_tele hTele (apps_wf_of (bvar_wf (by
      simp [VInductDecl.motiveTele, VInductDecl.minorTele]; omega)) (fun a ha => by
      simp only [List.length_append, List.length_map, List.length_mapIdx, List.length_singleton,
        VInductDecl.motiveTele, VInductDecl.minorTele]
      rcases List.mem_append.mp ha with h1 | h2
      · exact bvars_wf a h1 (by omega)
      · simp only [List.mem_singleton] at h2; subst h2; exact bvar_wf (by omega)))
  · intro df hdf
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hdf
    rcases hdf with (((hIota | hK) | hEta) | hProj) | hUnit
    · have hGo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
          mi + cs.length ≤ decl.allCtors.length →
          (∀ p ∈ cs, ∀ it, decl.types[p.1]? = some it → p.2 ∈ it.ctors) →
          df ∈ VInductDecl.iotaDefEqs.go decl mi cs →
          ∃ (d : Nat) (hd : d < decl.types.length) (c : VInductCtor), c ∈ decl.types[d].ctors ∧
            ∃ mi', mi' < decl.allCtors.length ∧
              df = decl.mkIotaDefEq d mi' (decl.types[d]'hd) c := by
        intro mi cs; induction cs generalizing mi with
        | nil => intro _ _ h; cases h
        | cons p rest ih =>
          intro hlen hmem h; rcases p with ⟨d, c⟩; simp only [VInductDecl.iotaDefEqs.go] at h
          cases htd : decl.types[d]? with
          | none =>
            rw [htd] at h; exact ih (mi + 1) (by simp at hlen; omega)
              (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) h
          | some it =>
            rw [htd] at h
            rcases List.mem_cons.mp h with rfl | hrest
            · have hd : d < decl.types.length := (List.getElem?_eq_some_iff.mp htd).1
              have hit : decl.types[d]'hd = it := by
                rw [List.getElem?_eq_getElem hd] at htd; exact Option.some.inj htd
              exact ⟨d, hd, c, hit ▸ hmem (d, c) List.mem_cons_self it htd, mi,
                by simp at hlen; omega, by rw [hit]⟩
            · exact ih (mi + 1) (by simp at hlen; omega)
                (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hrest
      have hAllC : ∀ (d0 : Nat) (ts : List VInductType) (p : Nat × VInductCtor),
          p ∈ VInductDecl.allCtors.go d0 ts →
          ∀ it, ts[p.1 - d0]? = some it → p.2 ∈ it.ctors := by
        intro d0 ts; induction ts generalizing d0 with
        | nil => intro _ h; cases h
        | cons it rest ih =>
          intro p hp it' hit'
          simp only [VInductDecl.allCtors.go, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨c, hc, rfl⟩ | hrest
          · simp only [Nat.sub_self, List.getElem?_cons_zero] at hit'
            injection hit' with heq; subst heq; exact hc
          · have hge : d0 + 1 ≤ p.1 := by
              have hgeAux : ∀ (k : Nat) (l : List VInductType) (q : Nat × VInductCtor),
                  q ∈ VInductDecl.allCtors.go k l → k ≤ q.1 := by
                intro k l; induction l generalizing k with
                | nil => intro _ h; cases h
                | cons _ tl ihL =>
                  intro q hq
                  simp only [VInductDecl.allCtors.go, List.mem_append, List.mem_map] at hq
                  rcases hq with ⟨_, _, rfl⟩ | htl
                  · exact Nat.le_refl _
                  · exact Nat.le_trans (Nat.le_succ k) (ihL (k + 1) q htl)
              exact hgeAux (d0 + 1) rest p hrest
            rw [show p.1 - d0 = (p.1 - (d0 + 1)) + 1 by omega, List.getElem?_cons_succ] at hit'
            exact ih (d0 + 1) p hrest it' hit'
      obtain ⟨d, hd, c, hc, mi, hmi, rfl⟩ := hGo 0 decl.allCtors (by simp)
        (fun p hp it hit => hAllC 0 decl.types p hp it (by simpa using hit)) hIota
      exact iotaDefEq_wf hPT hIwf hCwf hd hmi hc
    · unfold VInductDecl.kDefEq? at hK
      cases hkd : decl.isK with
      | false => simp [hkd] at hK
      | true =>
        simp only [hkd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK
        have hKT := hIsK hkd
        cases hts : decl.types with
        | nil => rw [hts] at hK; cases hK
        | cons it rest =>
          cases rest with
          | cons _ _ => rw [hts] at hK; cases hK
          | nil =>
            rw [hts] at hK; dsimp only at hK
            cases hcs : it.ctors with
            | nil => rw [hcs] at hK; cases hK
            | cons c restC =>
              cases restC with
              | cons _ _ => rw [hcs] at hK; cases hK
              | nil =>
                rw [hcs] at hK; injection hK with hEq; subst hEq
                have hFn : c.fields = [] := by
                  have h2 := hKT.2; rw [hts] at h2; dsimp only at h2; rw [hcs] at h2; exact h2
                have hit : it ∈ decl.types := by rw [hts]; exact List.mem_cons_self
                obtain ⟨_, _, hIdxsWf⟩ := hCwf it hit c (by rw [hcs]; exact List.mem_cons_self)
                have hPR : TeleWF decl.recUvars 0 (decl.params.map decl.shiftRec) := fun i hi => by
                  have hi' : i < decl.params.length := by simpa using hi
                  simp only [List.getElem_map]; exact shiftRec_wf (hPT i hi')
                have hM0 : (decl.motiveBase it).WF decl.recUvars decl.numParams := by
                  have hd0 : 0 < decl.motiveTele.length := by simp [VInductDecl.motiveTele, hts]
                  simpa [VInductDecl.motiveTele, hts, VExpr.liftN_zero] using
                    motiveTele_wf hIwf 0 hd0
                have hMn0 : (decl.minorBase 0 c).WF decl.recUvars (decl.numParams + 1) := by
                  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
                  simpa [hts] using minorBase_wf hCwf hd0 (by simp [hts, hcs])
                have hI2 : ∀ e ∈ c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0),
                    e.WF decl.recUvars (decl.numParams + 2) := fun e he => by
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
                  have h1 := shiftRec_wf (hIdxsWf idx hidx)
                  rw [hFn, List.length_nil, Nat.add_zero] at h1
                  exact ⟨VExpr.levelWF_liftN h1.1, VExpr.closedN_liftN h1.2⟩
                have hMaj : (VExpr.apps (.const it.name decl.indLvlsInRec)
                    (VExpr.bvars decl.numParams 2 ++
                      c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))).WF
                    decl.recUvars (decl.numParams + 2) :=
                  apps_wf_of (const_wf (indLvlsInRec_wf decl)) (fun a ha => by
                    rcases List.mem_append.mp ha with h1 | h2
                    · exact bvars_wf a h1 (by omega)
                    · exact hI2 a h2)
                have hI3 : ∀ e ∈ (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                    (fun idx => idx.liftN 1 0), e.WF decl.recUvars (decl.numParams + 3) :=
                  fun e he => by
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
                    exact ⟨VExpr.levelWF_liftN (hI2 x hx).1, VExpr.closedN_liftN (hI2 x hx).2⟩
                have hTele : TeleWF decl.recUvars 0 (decl.params.map decl.shiftRec ++
                    [decl.motiveBase it, decl.minorBase 0 c,
                     VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))]) := by
                  have h3 := teleWF_append (teleWF_append (teleWF_singleton hM0)
                    (teleWF_singleton hMn0)) (teleWF_singleton hMaj)
                  exact teleWF_append hPR (by simpa [hPLen] using h3)
                have hLhsB : (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                    (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                      (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                        (fun idx => idx.liftN 1 0) ++ [.bvar 0])).WF
                    decl.recUvars (decl.numParams + 3) :=
                  apps_wf_of (const_wf (VLevel.params_wf _)) (fun a ha => by
                    rcases List.mem_append.mp ha with h1 | h2
                    · rcases List.mem_append.mp h1 with h1a | h1b
                      · rcases List.mem_append.mp h1a with h1a1 | h1a2
                        · exact bvars_wf a h1a1 (by omega)
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a2
                          rcases h1a2 with rfl | rfl <;> exact bvar_wf (by omega)
                      · exact hI3 a h1b
                    · simp only [List.mem_singleton] at h2; subst h2; exact bvar_wf (by omega))
                have hTyB : (VExpr.apps (.bvar 2)
                    ((c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                      (fun idx => idx.liftN 1 0) ++ [.bvar 0])).WF
                    decl.recUvars (decl.numParams + 3) :=
                  apps_wf_of (bvar_wf (by omega)) (fun a ha => by
                    rcases List.mem_append.mp ha with h1 | h2
                    · exact hI3 a h1
                    · simp only [List.mem_singleton] at h2; subst h2; exact bvar_wf (by omega))
                exact ⟨lams_wf_of_tele hTele (by simpa [hPLen] using hLhsB),
                  lams_wf_of_tele hTele (bvar_wf (by simp)),
                  foralls_wf_of_tele hTele (by simpa [hPLen] using hTyB)⟩
    · exact structDefEqs_wf hPT hCwf (Or.inl (Option.mem_toList.mpr hEta))
    · exact structDefEqs_wf hPT hCwf (Or.inr (Or.inl hProj))
    · exact structDefEqs_wf hPT hCwf (Or.inr (Or.inr (Option.mem_toList.mpr hUnit)))

private theorem foralls_wf_parts {U n : Nat} : ∀ {ts : List VExpr} {b : VExpr},
    (VExpr.foralls ts b).WF U n → TeleWF U n ts ∧ b.WF U (n + ts.length)
  | [], _, h => ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi), h⟩
  | _ :: _, _, ⟨⟨hAL, hRL⟩, ⟨hAC, hRC⟩⟩ => by
    obtain ⟨hR, hB⟩ := foralls_wf_parts (n := n + 1) ⟨hRL, hRC⟩
    refine ⟨fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hB⟩
    cases i with
    | zero => exact ⟨hAL, hAC⟩
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using hR j (Nat.lt_of_succ_lt_succ hi)

private theorem apps_wf_args {U n : Nat} : ∀ {f : VExpr} {as : List VExpr},
    (VExpr.apps f as).WF U n → ∀ a ∈ as, a.WF U n
  | _, [], _, _, h => nomatch h
  | f, a :: r, h, x, hx => by
    have hfa : (VExpr.app f a).WF U n := by
      have h1 : ∀ (g : VExpr) (bs : List VExpr), (VExpr.apps g bs).WF U n → g.WF U n := by
        intro g bs; induction bs generalizing g with
        | nil => exact id
        | cons b rb ih => intro hb; have hgb := ih (.app g b) hb; exact ⟨hgb.1.1, hgb.2.1⟩
      exact h1 (.app f a) r h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hfa.1.2, hfa.2.2⟩
    · exact apps_wf_args (f := .app f a) h x hx'

private theorem vCtorFieldsWF_sorts_wf {decl : VInductDecl} {envInd : Spec.VEnv} :
    ∀ {fi Γ fs us}, VCtorFieldsWF decl envInd fi Γ fs us →
      ∀ (k : Nat) (hk : k < us.length), (us[k]'hk).WF decl.uvars
  | _, _, _, _, .nil, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _, _, _, _, .cons hu _ _ _ hrest, k, hk => by
    cases k with
    | zero => exact hu
    | succ j => exact vCtorFieldsWF_sorts_wf hrest j (Nat.lt_of_succ_lt_succ hk)

/-- Extract componentwise `WF` of `params`, `indices`, `fields`, `fieldSorts`, and `c.indices`
directly from `v2InductWFSem`. -/
theorem v2InductWFSem_wf_parts {env : Spec.VEnv} {decl : VInductDecl}
    (h : v2InductWFSem env decl) :
    (∀ (i : Nat) (hi : i < decl.params.length), (decl.params[i]'hi).WF decl.uvars i) ∧
    (∀ it ∈ decl.types, ∀ (j : Nat) (hj : j < it.indices.length),
      (it.indices[j]'hj).WF decl.uvars (decl.numParams + j)) ∧
    (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      (∀ (k : Nat) (hk : k < c.fields.length),
        (c.fields[k]'hk).WF decl.uvars (decl.numParams + k)) ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length))) := by
  rcases h with ⟨hNe, _, _, _, _, _, hCtors, _, _, hSC⟩
  have hExIt : ∃ it0, it0 ∈ decl.types := by
    cases hts : decl.types with
    | nil => exact False.elim (hNe hts)
    | cons it0 _ => exact ⟨it0, List.mem_cons_self⟩
  obtain ⟨it0, hit0⟩ := hExIt
  have hPwf : ∀ (i : Nat) (hi : i < decl.params.length), (decl.params[i]'hi).WF decl.uvars i := by
    intro i hi
    have h1 := (foralls_wf_parts (hSC.1 it0 hit0)).1 i (by simp [List.length_append]; omega)
    rw [List.getElem_append_left hi] at h1; simpa using h1
  have hIwf : ∀ it ∈ decl.types, ∀ (j : Nat) (hj : j < it.indices.length),
      (it.indices[j]'hj).WF decl.uvars (decl.numParams + j) := by
    intro it hit j hj
    have h1 := (foralls_wf_parts (hSC.1 it hit)).1 (decl.params.length + j)
      (by simp [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
    simpa [VInductDecl.numParams] using h1
  have hCwf : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      (∀ (k : Nat) (hk : k < c.fields.length),
        (c.fields[k]'hk).WF decl.uvars (decl.numParams + k)) ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF decl.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF decl.uvars (decl.numParams + c.fields.length)) := by
    intro it hit c hc
    have hct := foralls_wf_parts (hSC.2.1 it hit c hc)
    refine ⟨fun k hk => ?_, vCtorFieldsWF_sorts_wf (hCtors it hit c hc).1, fun idx hidx => ?_⟩
    · have h1 := hct.1 (decl.params.length + k) (by simp [List.length_append]; omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
      simpa [VInductDecl.numParams] using h1
    · have h2 := apps_wf_args hct.2 idx (List.mem_append_right _ hidx)
      simpa [VInductDecl.numParams] using h2
  exact ⟨hPwf, hIwf, hCwf⟩

/-! ## 3. General `PropNode` Subsingleton under `v2CanLargeElimSem` -/

private theorem parseRecFieldAux_eq_small (decl : VInductDecl) (fi : Nat) (acc : List VExpr) :
    ∀ e : VExpr,
      ({ decl with largeElim := false } : VInductDecl).parseRecFieldAux fi acc e =
        decl.parseRecFieldAux fi acc e
  | .forallE dom body => by
    simp only [VInductDecl.parseRecFieldAux]
    have hOcc : ({ decl with largeElim := false } : VInductDecl).hasIndOcc dom =
        decl.hasIndOcc dom := rfl
    rw [hOcc]
    cases decl.hasIndOcc dom with
    | true => rfl
    | false => exact parseRecFieldAux_eq_small decl fi (acc ++ [dom]) body
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ => rfl

private theorem vCtorFieldsWF_eq_small {decl : VInductDecl} {envInd : Spec.VEnv} :
    ∀ {fi Γ fs us}, VCtorFieldsWF decl envInd fi Γ fs us →
      VCtorFieldsWF { decl with largeElim := false } envInd fi Γ fs us
  | _, _, _, _, .nil => .nil
  | fi, _, F :: _, _, .cons hu hle hty hpos hrest => by
    have hpos' : ({ decl with largeElim := false } : VInductDecl).IsPosField fi F := by
      rcases hpos with hno | hsome
      · exact Or.inl hno
      · right; simpa [VInductDecl.parseRecField, parseRecFieldAux_eq_small] using hsome
    exact .cons hu hle hty hpos' (vCtorFieldsWF_eq_small hrest)

private theorem vCtorFieldsWFB_eq_small {InBound : Nat → Prop} {bud : VBudget} {decl : VInductDecl}
    {envInd : Spec.VEnv} {v : Nat → Nat} :
    ∀ {fi Γ fs us}, VCtorFieldsWFB InBound bud decl envInd v fi Γ fs us →
      VCtorFieldsWFB InBound bud { decl with largeElim := false } envInd v fi Γ fs us
  | _, _, _, _, .nil => .nil
  | fi, _, F :: _, _, .cons hu hle hBu hty hpos hrest => by
    have hpos' : ({ decl with largeElim := false } : VInductDecl).IsPosField fi F := by
      rcases hpos with hno | hsome
      · exact Or.inl hno
      · right; simpa [VInductDecl.parseRecField, parseRecFieldAux_eq_small] using hsome
    exact .cons hu hle hBu hty hpos' (vCtorFieldsWFB_eq_small hrest)

/-- When `¬ decl.CanLargeElim` and `v2InductWFBSem` holds, `{ decl with largeElim := false }`
satisfies literal `InductWFB` (with `decl.isK = false`)! -/
theorem v2InductWFBSem_to_small_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hSem : v2InductWFBSem InBound bud env decl okInd) (hNo : ¬ decl.CanLargeElim) :
    decl.isK = false ∧
    InductWFB InBound bud env { decl with largeElim := false } okInd := by
  rcases hSem with ⟨hWf, hOk⟩
  have hIsK : decl.isK = false := by
    cases hk : decl.isK with
    | false => rfl
    | true =>
      have hK := hWf.2.2.2.2.2.2.2.2.1.mp hk
      apply False.elim (hNo (Or.inr _))
      have h2 := hK.2
      cases hts : decl.types with
      | nil => rw [hts] at h2; exact False.elim h2
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at h2; exact False.elim h2
        | nil =>
          rw [hts] at h2; dsimp only at h2 ⊢
          cases hcs : it.ctors with
          | nil => trivial
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at h2; exact False.elim h2
            | nil =>
              rw [hcs] at h2; dsimp only at h2 ⊢
              intro i hi; rw [h2] at hi; exact False.elim (Nat.not_lt_zero i hi)
  obtain ⟨hPwf, hIwf, hCwf⟩ := v2InductWFSem_wf_parts hWf
  have hSC : ({ decl with largeElim := false } : VInductDecl).SynthClosed :=
    v2Ind_synthClosed_of_wf_parts hWf.2.1 hPwf hIwf hCwf (fun hk => hWf.2.2.2.2.2.2.2.2.1.mp hk)
  refine ⟨hIsK, ⟨⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
    fun it hit c hc =>
      let hC := hWf.2.2.2.2.2.2.1 it hit c hc
      ⟨vCtorFieldsWF_eq_small hC.1, hC.2.1, hC.2.2⟩,
    ⟨(fun h => by cases h), (fun h => False.elim (hNo h))⟩,
    hWf.2.2.2.2.2.2.2.2.1, hSC⟩, fun us hlen hok =>
      let h := hOk us hlen hok
      ⟨h.1, h.2.1, h.2.2.1, fun it hit c hc =>
        ⟨vCtorFieldsWFB_eq_small (h.2.2.2 it hit c hc).1, (h.2.2.2 it hit c hc).2⟩⟩⟩⟩

/-- **Unconditional General `PropNode` Subsingleton under `v2CanLargeElimSem`**:
holds for ANY `decl` satisfying `v2InductWFBSem` (even recursive, even indexed, including
polymorphic `Box.{u}`) at EVERY valuation `v = fun i => us.getD i 0` with `decl.level.eval v = 0`!
-/
theorem propNode_subsingleton_of_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    (hlev0 : decl.level.eval (fun i => us.getD i 0) = 0)
    (hle : decl.largeElim = true)
    {ps : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hpsCan : ps = canonTele H M (fun i => us.getD i 0) [] decl.params ps) :
    let v := fun i => us.getD i 0
    ∀ {d : Nat} {idxs : List H.Val}
      (t1 t2 : PropNode H M decl v ps.reverse d idxs), t1 = t2 := by
  intro v d idxs t1 t2
  by_cases hCan : decl.CanLargeElim
  · have hwfb := v2InductWFBSem_to_inductWFB hwfbSem ⟨fun _ => hCan, fun _ => hle⟩
    exact propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlen hok hlev0 hle hps hpsCan t1 t2
  · have hSem := hwfbSem.1.2.2.2.2.2.2.2.1 hle
    obtain ⟨_, hwfbSmall⟩ := v2InductWFBSem_to_small_inductWFB hwfbSem hCan
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape hSem hCan
    have hmatch := hSem v hlev0
    rw [hts] at hmatch; dsimp only at hmatch; rw [hcs] at hmatch; dsimp only at hmatch
    let ds : VInductDecl := { decl with largeElim := false }
    have hd0 : 0 < ds.types.length := by simp [ds, hts]
    have hci0 : 0 < ds.types[0].ctors.length := by simp [ds, hts, hcs]
    have hcEq : ds.types[0].ctors[0] = c := by simp [ds, hts, hcs]
    let M_tot := addIndTypesInterp H M ds (totalFamilyXAt H M ds)
    have hcl1 : (ds.addIndTypes env).Closed :=
      VInductDecl.closed_addIndTypes hcl hwfbSmall.wf.synth_closed
    have hMtot : EnvModel H (addIndTypesBudget bud ds okInd) (ds.addIndTypes env) M_tot :=
      envModel_addIndTypes_totalAt hcl huses hM hwfbSmall
    have hctorsWfb := (hwfbSmall.ok_valid us hlen hok).2.2.2 it (by simp [hts]) c
      (by simp [hcs])
    apply PropNode.subsingleton_of_canLargeElim hts hcs
    intro i hi hno
    rcases hmatch i hi with hzero | hmemIdx
    · left
      intro nrRev hnr
      have hnr' : ValidNR H M ds v ps.reverse ds.types[0].ctors[0] nrRev := by
        rw [hcEq]; exact hnr
      have hctxFull := validNR_to_ctxRel_totalAt hcl huses hM hwfbSmall hlen hok hd0 hci0
        hps hpsCan hnr'
      rw [hcEq] at hctxFull
      obtain ⟨hiS, _, hFty⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hi
      have hdropCtx : (c.fields.reverse ++ ds.params.reverse).drop (c.fields.length - i) =
          (c.fields.take i).reverse ++ ds.params.reverse := by
        rw [List.drop_append_of_le_length (by simp), List.drop_reverse,
          Nat.sub_sub_self (Nat.le_of_lt hi)]
      have hdropNR : (nrRev ++ ps.reverse).drop (c.fields.length - i) =
          nrRev.drop (c.fields.length - i) ++ ps.reverse :=
        List.drop_append_of_le_length (by rw [hnr.1]; exact Nat.sub_le _ _)
      have hctxFi : Spec.Model.CtxRel H M_tot v ((c.fields.take i).reverse ++ ds.params.reverse)
          (nrRev.drop (c.fields.length - i) ++ ps.reverse)
          (nrRev.drop (c.fields.length - i) ++ ps.reverse) := by
        have h := ctxRel_drop (n := c.fields.length - i) hctxFull
        rwa [hdropCtx, hdropNR] at h
      have hs0 : c.fieldSorts[i].eval v = 0 := by
        have hget : c.fieldSorts.getD i .zero = c.fieldSorts[i] := by
          rw [List.getD, List.getElem?_eq_getElem hiS, Option.getD_some]
        rw [← hget]; exact hzero
      have hFsd := (hFty.sound hcl1 hMtot hctxFi).2.2
      have hsort0 : evalExpr H M_tot v (nrRev.drop (c.fields.length - i) ++ ps.reverse)
          (.sort c.fieldSorts[i]) = H.USetoid 0 H.inBound_zero := by
        have h1 := evalExpr_sort_inBound H M_tot v
          (nrRev.drop (c.fields.length - i) ++ ps.reverse)
          c.fieldSorts[i] (hs0.symm ▸ H.inBound_zero)
        simpa [hs0] using h1
      rw [hsort0, H.sEq_USetoid, H.mem_USetoid_zero (h0 := H.inBound_zero),
        evalExpr_addIndTypesInterp_noOcc v _ (show ds.hasIndOcc c.fields[i] = false from hno),
        H.mem_propSet] at hFsd
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hFsd.1
    · right
      obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hmemIdx
      refine ⟨k, hk, hck, fun nrRev hnr => ?_⟩
      have hnr' : ValidNR H M ds v ps.reverse ds.types[0].ctors[0] nrRev := by
        rw [hcEq]; exact hnr
      have hctxFull := validNR_to_ctxRel_totalAt hcl huses hM hwfbSmall hlen hok hd0 hci0
        hps hpsCan hnr'
      rw [hcEq] at hctxFull
      have hExtract : ∀ {prev args Js : List VExpr},
          VIndexArgsWFB InBound (addIndTypesBudget bud ds okInd) (ds.addIndTypes env)
            ds.uvars ds.numParams c.fields.length v
            (c.fields.reverse ++ ds.params.reverse) prev args Js →
          ∀ (m : Nat) (hm : m < args.length),
            ∃ (hmJ : m < Js.length),
              HasTypeB InBound (addIndTypesBudget bud ds okInd) (ds.addIndTypes env)
                ds.uvars v (c.fields.reverse ++ ds.params.reverse)
                args[m] (Js[m].instList (VExpr.bvars ds.numParams c.fields.length ++
                  prev ++ args.take m)) := by
        intro prev args Js hia; induction hia with
        | nil => intro m hm; exact False.elim (Nat.not_lt_zero m hm)
        | @cons prev a as J Js ha _ ih =>
          intro m hm; cases m with
          | zero => exact ⟨Nat.zero_lt_succ _, by simpa using ha⟩
          | succ m' =>
            obtain ⟨hmJ', hty'⟩ := ih m' (Nat.lt_of_succ_lt_succ hm)
            exact ⟨Nat.succ_lt_succ hmJ', by simpa [List.append_assoc] using hty'⟩
      obtain ⟨hkJ, htyK⟩ := hExtract hctorsWfb.2 k hk
      have hIdxL : c.indices.length = it.indices.length := by
        have hL : ∀ {prev args Js : List VExpr},
            VIndexArgsWFB InBound (addIndTypesBudget bud ds okInd) (ds.addIndTypes env)
              ds.uvars ds.numParams c.fields.length v
              (c.fields.reverse ++ ds.params.reverse) prev args Js →
            args.length = Js.length := by
          intro prev args Js hia; induction hia with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        exact hL hctorsWfb.2
      rw [hck] at htyK
      have hLookup : VLookup (c.fields.reverse ++ ds.params.reverse) (c.fields.length - 1 - i)
          ((c.fields[i]'hi).liftN (c.fields.length - i) 0) := by
        rw [VLookup.iff_getElem?]
        have hlt : c.fields.length - 1 - i < c.fields.reverse.length := by simp; omega
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_reverse]
        have hidx : c.fields.length - 1 - (c.fields.length - 1 - i) = i := by omega
        exact ⟨c.fields[i]'hi, by simp [hidx], by
          have : c.fields.length - 1 - i + 1 = c.fields.length - i := by omega
          rw [this]⟩
      have hTyEq := htyK.bvar_type_eq hcl1 hMtot hctxFull hLookup (Or.inl rfl)
      have hRhs : evalExpr H M_tot v (nrRev ++ ps.reverse)
          ((c.fields[i]'hi).liftN (c.fields.length - i) 0) =
          evalExpr H M v (nrRev.drop (c.fields.length - i) ++ ps.reverse) (c.fields[i]'hi) := by
        have htakeLen : (nrRev.take (c.fields.length - i)).length = c.fields.length - i := by
          rw [List.length_take, hnr.1]; exact Nat.min_eq_left (Nat.sub_le _ _)
        have h1 := evalExpr_liftN H M_tot v (c.fields[i]'hi) []
          (nrRev.take (c.fields.length - i)) (nrRev.drop (c.fields.length - i) ++ ps.reverse)
        rw [htakeLen, List.nil_append, List.nil_append, List.length_nil, ← List.append_assoc,
          List.take_append_drop] at h1
        rw [h1, evalExpr_addIndTypesInterp_noOcc v _
          (show ds.hasIndOcc (c.fields[i]'hi) = false from hno)]
      have hCIdxsNo : ∀ e ∈ c.indices, ds.hasIndOcc e = false :=
        (hwfbSmall.wf.ctors_wf it (by simp [hts]) c (by simp [hcs])).2.1
      have hItIndNo : ∀ e ∈ it.indices, ds.hasIndOcc e = false := fun e he =>
        hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
          have hmem : n ∈ ds.allDeclaredNames := by
            simp only [VInductDecl.allDeclaredNames, List.mem_append]
            exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
          rw [hwfbSmall.wf.names_fresh n hmem]; rfl)
          (vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
            vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
              hwfbSmall.wf.params_wf T (List.mem_reverse.mp hT))
            (hwfbSmall.wf.indices_wf it (by simp [hts])) e he)
      have hLhs : evalExpr H M_tot v (nrRev ++ ps.reverse)
          ((it.indices[k]'hkJ).instList (VExpr.bvars ds.numParams c.fields.length ++ [] ++
            c.indices.take k)) =
          evalExpr H M v (((c.indices.map (evalExpr H M v (nrRev ++ ps.reverse))).take k).reverse ++
            ps.reverse) (it.indices[k]'hkJ) := by
        rw [List.append_nil, evalExpr_instList, List.map_append]
        have hbvs : (VExpr.bvars ds.numParams c.fields.length).map
            (evalExpr H M_tot v (nrRev ++ ps.reverse)) = ps := by
          rw [evalExpr_bvars H M_tot v _ ds.numParams c.fields.length (by
            rw [List.length_append, hnr.1, List.length_reverse, hps.length_left]
            exact Nat.le_refl _),
            List.drop_left' hnr.1,
            List.take_of_length_le
              (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
            List.reverse_reverse]
        rw [hbvs, List.reverse_append, List.append_assoc]
        have hJcl : (it.indices[k]'hkJ).ClosedN ((((c.indices.take k).map
            (evalExpr H M_tot v (nrRev ++ ps.reverse))).reverse ++ ps.reverse).length) := by
          have hcl0 := vTelescopeWF_closedN hcl (hwfbSmall.wf.indices_wf it (by simp [hts])) k hkJ
          have hlenEq : ((((c.indices.take k).map
              (evalExpr H M_tot v (nrRev ++ ps.reverse))).reverse ++ ps.reverse).length) =
              ds.params.reverse.length + k := by
            rw [List.length_append, List.length_reverse, List.length_map, List.length_take,
              List.length_reverse, hps.length_left, Nat.min_eq_left (Nat.le_of_lt hk),
              List.length_reverse, Nat.add_comm]
          rwa [hlenEq]
        rw [← List.append_assoc, evalExpr_closedN H M_tot v hJcl,
          evalExpr_addIndTypesInterp_noOcc v _ (hItIndNo _ (List.getElem_mem hkJ))]
        congr 1; congr 1; congr 1
        rw [← List.map_take]
        exact List.map_congr_left fun e he =>
          evalExpr_addIndTypesInterp_noOcc v _ (hCIdxsNo e (List.mem_of_mem_take he))
      rw [canonTele_getElem_eq (by rw [List.length_map]; exact hIdxL) k hkJ, ← hLhs, hTyEq, hRhs]
      congr 1
      rw [List.getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hk),
        List.getElem_map, Option.getD_some, hck]
      have hlt : c.fields.length - 1 - i < nrRev.length := by rw [hnr.1]; omega
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt]

end

#assert_std3 v2CanLargeElimSem
#assert_std3 v2InductWFSem
#assert_std3 v2InductWFBSem
#assert_std3 v2DeclOneCtorFieldSem
#assert_std3 v2LevelOfNat
#assert_std3 v2DeclMono
#assert_std3 v2NonRecEnvTyped
#assert_std3 v2LevelOfNat_eval
#assert_std3 v2LevelOfNat_wf
#assert_std3 v2CanLargeElimSem_of_canLargeElim
#assert_std3 v2CanLargeElimSem_of_notZero
#assert_std3 v2CanLargeElimSem_of_zeroCtors
#assert_std3 v2CanLargeElimSem_of_isK
#assert_std3 v2CanLargeElimSem_of_fieldLe
#assert_std3 v2DeclOneCtorFieldSem_of_declOneCtorField
#assert_std3 v2InductWFBSem_of_inductWFB
#assert_std3 v2InductWFBSem_to_inductWFB
#assert_std3 v2NotCanLargeElim_shape
#assert_std3 v2Ind_synthClosed_of_wf_parts
#assert_std3 v2InductWFSem_wf_parts
#assert_std3 v2InductWFBSem_to_small_inductWFB
#assert_std3 propNode_subsingleton_of_canLargeElimSem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
