/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.VLevel
public import LeanQbe.T.Examples.LeanKernel.Spec.VExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure CIC Substitution, `LevelEquivDen`, & Metatheory Base (`SingleFile/UnivTcInferCoreWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) mathematical foundation for `UnivTcInferCoreWp.lean`:
1. **Level & Expression Raw-vs-Simplified Substitution (`LkExprLevelEquiv`)** and concrete
   `SingleFile/UnivHeapDen`-backed `toLevelEquivTcDen` aligning `LkLevel.mkMax` / `LkLevel.mkIMax`
   simplification with `TcCheckRule.{const,forallE}`.
2. **Pure `TrExprS` Commutation Theorems (`0` extra axioms)**:
   `trExprS_liftLooseBVars_prefix`, `trExprS_instantiate1_lam`, `trExprS_instantiate1_let`,
   `trExprS_instantiateLParamsRaw`, `lkExpr_instantiatePure_rev_snoc`,
   `trExprS_instantiateRev_fvars`, `trExprS_abstract_fvars`, `trExprS_lowerLooseBVars_deadLet`,
   and `trExprS_noLooseBVar0_inst_eq`.
3. **Declarative CIC Inversion & `hasProjections` Environment Bundle** (`TcInferCicMeta`,
   `TrProjFieldPrefix`, `TrProjPeelPrefix`, `TcEnvProjMeta`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pointwise List Relation, Raw Level/Expr Substitution, & `LkExprLevelEquiv` -/

/-- Pointwise relation between two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem listRel_length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : as.length = bs.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]

theorem listRel_refl {α : Type} {R : α → α → Prop} (hr : ∀ a, R a a) :
    ∀ as : List α, ListRel R as as
  | [] => .nil
  | a :: as => .cons (hr a) (listRel_refl hr as)

theorem listRel_trans {α β γ : Type} {R1 : α → β → Prop} {R2 : β → γ → Prop} {R3 : α → γ → Prop}
    (ht : ∀ a b c, R1 a b → R2 b c → R3 a c) {as : List α} {bs : List β} {cs : List γ}
    (h1 : ListRel R1 as bs) (h2 : ListRel R2 bs cs) : ListRel R3 as cs := by
  induction h1 generalizing cs with
  | nil => cases h2; exact .nil
  | cons hab _ ih => cases h2 with | cons hbc h2' => exact .cons (ht _ _ _ hab hbc) (ih h2')

theorem listRel_getElem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) {i : Nat} (ha : i < as.length) (hb : i < bs.length) :
    R as[i] bs[i] := by
  induction h generalizing i with
  | nil => exact absurd ha (Nat.not_lt_zero _)
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ _ => exact ih (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

/-- Unsimplified universe-parameter substitution on `LkLevel` (matching `VLevel.inst` verbatim). -/
@[expose] def lkLevelSubstParamsRaw (u : LkLevel) (ps : List LkName) (vs : List LkLevel) :
    LkLevel :=
  match u with
  | .zero => .zero
  | .succ v => .succ (lkLevelSubstParamsRaw v ps vs)
  | .max v1 v2 => .max (lkLevelSubstParamsRaw v1 ps vs) (lkLevelSubstParamsRaw v2 ps vs)
  | .imax v1 v2 => .imax (lkLevelSubstParamsRaw v1 ps vs) (lkLevelSubstParamsRaw v2 ps vs)
  | .param n => (lkLookupParam ps vs n).getD (.param n)
  | .mvar n => .mvar n

/-- Unsimplified universe-parameter substitution on `LkExpr` (matching `VExpr.instL` verbatim). -/
@[expose] def lkExprInstantiateLParamsRaw (e : LkExpr) (ps : List LkName) (vs : List LkLevel) :
    LkExpr :=
  match e with
  | .sort u => .sort (lkLevelSubstParamsRaw u ps vs)
  | .const n us => .const n (us.map (fun u => lkLevelSubstParamsRaw u ps vs))
  | .bvar i => .bvar i
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .app f a => .app (lkExprInstantiateLParamsRaw f ps vs) (lkExprInstantiateLParamsRaw a ps vs)
  | .lam n t b bi =>
    .lam n (lkExprInstantiateLParamsRaw t ps vs) (lkExprInstantiateLParamsRaw b ps vs) bi
  | .forallE n t b bi =>
    .forallE n (lkExprInstantiateLParamsRaw t ps vs) (lkExprInstantiateLParamsRaw b ps vs) bi
  | .letE n t v b nd =>
    .letE n (lkExprInstantiateLParamsRaw t ps vs) (lkExprInstantiateLParamsRaw v ps vs)
      (lkExprInstantiateLParamsRaw b ps vs) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (lkExprInstantiateLParamsRaw e' ps vs)
  | .proj sn idx e' => .proj sn idx (lkExprInstantiateLParamsRaw e' ps vs)

/-- Semantic universe-level equivalence witnessing well-scopedness of `u2` in `lps`. -/
@[expose] def LkLevelEquivIn (lps : List LkName) (u1 u2 : LkLevel) : Prop :=
  u1 = u2 ∨ ((∀ ρ, u1.eval ρ = u2.eval ρ) ∧ ∃ u2', lkLevelToVLevel lps u2 = some u2')

theorem lkLevelEquivIn_refl (lps : List LkName) (u : LkLevel) : LkLevelEquivIn lps u u :=
  Or.inl rfl

theorem lkLevelEquivIn_trans {lps : List LkName} {u1 u2 u3 : LkLevel}
    (h12 : LkLevelEquivIn lps u1 u2) (h23 : LkLevelEquivIn lps u2 u3) :
    LkLevelEquivIn lps u1 u3 := by
  rcases h12 with rfl | ⟨he12, hw2⟩
  · exact h23
  · rcases h23 with rfl | ⟨he23, hw3⟩
    · exact Or.inr ⟨he12, hw2⟩
    · exact Or.inr ⟨fun ρ => (he12 ρ).trans (he23 ρ), hw3⟩

/-- Structural expression congruence allowing `LkLevelEquivIn lps` at every `.sort` / `.const`. -/
inductive LkExprLevelEquiv (lps : List LkName) : LkExpr → LkExpr → Prop where
  | bvar (i : Nat) : LkExprLevelEquiv lps (.bvar i) (.bvar i)
  | fvar (id : LkName) : LkExprLevelEquiv lps (.fvar id) (.fvar id)
  | mvar (id : LkName) : LkExprLevelEquiv lps (.mvar id) (.mvar id)
  | sort {u1 u2 : LkLevel} : LkLevelEquivIn lps u1 u2 → LkExprLevelEquiv lps (.sort u1) (.sort u2)
  | const (nm : LkName) {us1 us2 : List LkLevel} :
      ListRel (LkLevelEquivIn lps) us1 us2 → LkExprLevelEquiv lps (.const nm us1) (.const nm us2)
  | app {f1 f2 a1 a2 : LkExpr} :
      LkExprLevelEquiv lps f1 f2 → LkExprLevelEquiv lps a1 a2 →
      LkExprLevelEquiv lps (.app f1 a1) (.app f2 a2)
  | lam (nm : LkName) {t1 t2 b1 b2 : LkExpr} (bi : LkBinderInfo) :
      LkExprLevelEquiv lps t1 t2 → LkExprLevelEquiv lps b1 b2 →
      LkExprLevelEquiv lps (.lam nm t1 b1 bi) (.lam nm t2 b2 bi)
  | forallE (nm : LkName) {t1 t2 b1 b2 : LkExpr} (bi : LkBinderInfo) :
      LkExprLevelEquiv lps t1 t2 → LkExprLevelEquiv lps b1 b2 →
      LkExprLevelEquiv lps (.forallE nm t1 b1 bi) (.forallE nm t2 b2 bi)
  | letE (nm : LkName) {t1 t2 v1 v2 b1 b2 : LkExpr} (nd : Bool) :
      LkExprLevelEquiv lps t1 t2 → LkExprLevelEquiv lps v1 v2 → LkExprLevelEquiv lps b1 b2 →
      LkExprLevelEquiv lps (.letE nm t1 v1 b1 nd) (.letE nm t2 v2 b2 nd)
  | lit (l : LkLiteral) : LkExprLevelEquiv lps (.lit l) (.lit l)
  | mdata (md : LkMData) {e1 e2 : LkExpr} :
      LkExprLevelEquiv lps e1 e2 → LkExprLevelEquiv lps (.mdata md e1) (.mdata md e2)
  | proj (sn : LkName) (idx : Nat) {e1 e2 : LkExpr} :
      LkExprLevelEquiv lps e1 e2 → LkExprLevelEquiv lps (.proj sn idx e1) (.proj sn idx e2)

theorem lkExprLevelEquiv_refl (lps : List LkName) (e : LkExpr) : LkExprLevelEquiv lps e e := by
  induction e with
  | bvar i => exact .bvar i
  | fvar id => exact .fvar id
  | mvar id => exact .mvar id
  | sort u => exact .sort (lkLevelEquivIn_refl lps u)
  | const nm us => exact .const nm (listRel_refl (lkLevelEquivIn_refl lps) us)
  | app _ _ ihf iha => exact .app ihf iha
  | lam nm _ _ bi iht ihb => exact .lam nm bi iht ihb
  | forallE nm _ _ bi iht ihb => exact .forallE nm bi iht ihb
  | letE nm _ _ _ nd iht ihv ihb => exact .letE nm nd iht ihv ihb
  | lit l => exact .lit l
  | mdata md _ ih => exact .mdata md ih
  | proj sn idx _ ih => exact .proj sn idx ih

theorem lkExprLevelEquiv_trans {lps : List LkName} {e1 e2 e3 : LkExpr}
    (h12 : LkExprLevelEquiv lps e1 e2) (h23 : LkExprLevelEquiv lps e2 e3) :
    LkExprLevelEquiv lps e1 e3 := by
  induction h12 generalizing e3 with
  | bvar _ => cases h23; exact .bvar _
  | fvar _ => cases h23; exact .fvar _
  | mvar _ => cases h23; exact .mvar _
  | sort h1 => cases h23 with | sort h2 => exact .sort (lkLevelEquivIn_trans h1 h2)
  | const nm h1 =>
    cases h23 with
    | const _ h2 =>
      exact .const nm (listRel_trans (R1 := LkLevelEquivIn lps) (R2 := LkLevelEquivIn lps)
        (R3 := LkLevelEquivIn lps) (fun _ _ _ => lkLevelEquivIn_trans) h1 h2)
  | app _ _ ihf iha => cases h23 with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam nm bi _ _ iht ihb => cases h23 with | lam _ _ ht hb => exact .lam nm bi (iht ht) (ihb hb)
  | forallE nm bi _ _ iht ihb =>
    cases h23 with | forallE _ _ ht hb => exact .forallE nm bi (iht ht) (ihb hb)
  | letE nm nd _ _ _ iht ihv ihb =>
    cases h23 with | letE _ _ ht hv hb => exact .letE nm nd (iht ht) (ihv hv) (ihb hb)
  | lit _ => cases h23; exact .lit _
  | mdata md _ ih => cases h23 with | mdata _ he => exact .mdata md (ih he)
  | proj sn idx _ ih => cases h23 with | proj _ _ he => exact .proj sn idx (ih he)

theorem lkExprLevelEquiv_mdataDepth {lps : List LkName} {e1 e2 : LkExpr}
    (h : LkExprLevelEquiv lps e1 e2) : lkMDataDepth e1 = lkMDataDepth e2 := by
  induction h with | mdata _ _ ih => simp [lkMDataDepth, ih] | _ => rfl

end

private theorem lkLevelSubstParamsRaw_of_noParam {u : LkLevel} {ps : List LkName}
    {vs : List LkLevel} (h : u.structHasParam = false) :
    lkLevelSubstParamsRaw u ps vs = u := by
  induction u with
  | zero | mvar _ => rfl
  | succ _ ih => exact congrArg LkLevel.succ (ih h)
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 =>
    simp only [LkLevel.structHasParam, Bool.or_eq_false_iff] at h
    simp [lkLevelSubstParamsRaw, ih1 h.1, ih2 h.2]
  | param _ => cases h

private theorem lkLevelSubstParamsRaw_nil_l (u : LkLevel) (vs : List LkLevel) :
    lkLevelSubstParamsRaw u [] vs = u := by
  induction u with
  | zero | mvar _ | param _ => rfl
  | succ _ ih => exact congrArg LkLevel.succ ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]

private theorem lkLevelSubstParamsRaw_nil_r (u : LkLevel) (ps : List LkName) :
    lkLevelSubstParamsRaw u ps [] = u := by
  induction u with
  | zero | mvar _ => rfl
  | succ _ ih => exact congrArg LkLevel.succ ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]
  | param n =>
    have hn : lkLookupParam ps [] n = none := by cases ps <;> rfl
    simp [lkLevelSubstParamsRaw, hn]

public section

theorem lkLevel_substParams_eval_eq_raw (ρ : LkName → Nat) (u : LkLevel)
    (ps : List LkName) (vs : List LkLevel) :
    (u.substParams ps vs).eval ρ = (lkLevelSubstParamsRaw u ps vs).eval ρ := by
  have hcond_eq : ∀ v : LkLevel, (!v.structHasParam || ps.isEmpty || vs.isEmpty) = true →
      lkLevelSubstParamsRaw v ps vs = v := fun v h => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (hnp | hp) | hv
    · exact lkLevelSubstParamsRaw_of_noParam hnp
    · rw [List.isEmpty_iff.mp hp, lkLevelSubstParamsRaw_nil_l]
    · rw [List.isEmpty_iff.mp hv, lkLevelSubstParamsRaw_nil_r]
  induction u with
  | zero | mvar _ => simp [LkLevel.substParams, lkLevelSubstParamsRaw]
  | param n =>
    unfold LkLevel.substParams
    by_cases hc : (!((LkLevel.param n).structHasParam) || ps.isEmpty || vs.isEmpty) = true
    · rw [ite_eq_left hc, hcond_eq _ hc]
    · rw [ite_eq_right hc]; rfl
  | succ v ih =>
    unfold LkLevel.substParams
    by_cases hc : (!(LkLevel.succ v).structHasParam || ps.isEmpty || vs.isEmpty) = true
    · rw [ite_eq_left hc, hcond_eq _ hc]
    · rw [ite_eq_right hc]; simp [LkLevel.eval, lkLevelSubstParamsRaw, ih]
  | max v1 v2 ih1 ih2 =>
    unfold LkLevel.substParams
    by_cases hc : (!(LkLevel.max v1 v2).structHasParam || ps.isEmpty || vs.isEmpty) = true
    · rw [ite_eq_left hc, hcond_eq _ hc]
    · rw [ite_eq_right hc]; simp [lkLevelSubstParamsRaw, LkLevel.eval, lkLevel_mkMax_sem, ih1, ih2]
  | imax v1 v2 ih1 ih2 =>
    unfold LkLevel.substParams
    by_cases hc : (!(LkLevel.imax v1 v2).structHasParam || ps.isEmpty || vs.isEmpty) = true
    · rw [ite_eq_left hc, hcond_eq _ hc]
    · rw [ite_eq_right hc]
      simp [lkLevelSubstParamsRaw, LkLevel.eval, lkLevel_mkIMax_sem, ih1, ih2]

end

private theorem lkLookupParam_of_idx :
    ∀ {ps : List LkName} {vs : List LkLevel} {nm : LkName} {i : Nat},
      ps.length = vs.length → lkLookupParamIdx ps nm = some i → lkLookupParam ps vs nm = vs[i]?
  | [], _, _, _, _, hi => by cases hi
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, nm, i, hlen, hi => by
    simp only [lkLookupParamIdx] at hi
    by_cases hpn : (p == nm) = true
    · simp only [hpn, ↓reduceIte, Option.some.injEq] at hi; subst hi; simp [lkLookupParam, hpn]
    · simp only [hpn, Bool.false_eq_true, ↓reduceIte] at hi
      cases hj : lkLookupParamIdx ps nm with
      | none => rw [hj] at hi; cases hi
      | some j =>
        rw [hj] at hi; simp only [Option.map_some, Option.some.injEq] at hi; subst hi
        simp only [lkLookupParam, hpn, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
        exact lkLookupParam_of_idx (by simpa using hlen) hj

private theorem lkLevelsToVLevels_getElem? :
    ∀ {lps : List LkName} {us : List LkLevel} {us' : List VLevel} {i : Nat} {u : LkLevel},
      lkLevelsToVLevels lps us = some us' → us[i]? = some u →
      ∃ u', us'[i]? = some u' ∧ lkLevelToVLevel lps u = some u'
  | _, [], _, _, _, _, hget => by cases hget
  | lps, u0 :: us, us', i, u, h, hget => by
    simp only [lkLevelsToVLevels] at h
    cases hu0 : lkLevelToVLevel lps u0 with
    | none => rw [hu0] at h; cases h
    | some u0' =>
      cases hus : lkLevelsToVLevels lps us with
      | none => rw [hu0, hus] at h; cases h
      | some us0' =>
        rw [hu0, hus] at h; cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨u0', rfl, hu0⟩
        | succ _ => exact lkLevelsToVLevels_getElem? (lps := lps) (us := us) (us' := us0') hus hget

public section

theorem lkLevelToVLevel_substParamsRaw {ps lps : List LkName} {us : List LkLevel}
    {us' : List VLevel} {u : LkLevel} {u' : VLevel} (hlen : us.length = ps.length)
    (hus : lkLevelsToVLevels lps us = some us') (hu : lkLevelToVLevel ps u = some u') :
    lkLevelToVLevel lps (lkLevelSubstParamsRaw u ps us) = some (u'.inst us') := by
  induction u generalizing u' with
  | zero => cases hu; rfl
  | succ v ih =>
    simp only [lkLevelToVLevel] at hu
    cases hv : lkLevelToVLevel ps v with
    | none => rw [hv] at hu; cases hu
    | some v' =>
      rw [hv] at hu; cases hu; simp [lkLevelSubstParamsRaw, lkLevelToVLevel, VLevel.inst, ih hv]
  | max v1 v2 ih1 ih2 | imax v1 v2 ih1 ih2 =>
    simp only [lkLevelToVLevel] at hu
    cases hv1 : lkLevelToVLevel ps v1 with
    | none => rw [hv1] at hu; cases hu
    | some v1' =>
      cases hv2 : lkLevelToVLevel ps v2 with
      | none => rw [hv1, hv2] at hu; cases hu
      | some v2' =>
        rw [hv1, hv2] at hu; cases hu
        simp [lkLevelSubstParamsRaw, lkLevelToVLevel, VLevel.inst, ih1 hv1, ih2 hv2]
  | param n =>
    simp only [lkLevelToVLevel] at hu
    cases hi : lkLookupParamIdx ps n with
    | none => rw [hi] at hu; cases hu
    | some i =>
      rw [hi] at hu; cases hu
      have hlt : i < us.length := by rw [hlen]; exact lkLookupParamIdx_lt hi
      have hget : us[i]? = some (us[i]'hlt) := List.getElem?_eq_getElem hlt
      obtain ⟨w', hw'get, hw'tr⟩ := lkLevelsToVLevels_getElem? hus hget
      simp only [lkLevelSubstParamsRaw, lkLookupParam_of_idx hlen.symm hi, hget, Option.getD_some,
        VLevel.inst, List.getD, hw'get]
      exact hw'tr
  | mvar _ => cases hu

theorem lkLevelsToVLevels_map_substParamsRaw {ps lps : List LkName} {us lvls : List LkLevel}
    {us' lvls' : List VLevel} (hlen : us.length = ps.length)
    (hus : lkLevelsToVLevels lps us = some us') (hlv : lkLevelsToVLevels ps lvls = some lvls') :
    lkLevelsToVLevels lps (lvls.map (fun u => lkLevelSubstParamsRaw u ps us)) =
      some (lvls'.map (VLevel.inst us')) := by
  induction lvls generalizing lvls' with
  | nil => cases hlv; rfl
  | cons u rest ih =>
    simp only [lkLevelsToVLevels] at hlv
    cases hu : lkLevelToVLevel ps u with
    | none => rw [hu] at hlv; cases hlv
    | some u' =>
      cases hr : lkLevelsToVLevels ps rest with
      | none => rw [hu, hr] at hlv; cases hlv
      | some rest' =>
        rw [hu, hr] at hlv; cases hlv
        simp [lkLevelsToVLevels, lkLevelToVLevel_substParamsRaw hlen hus hu, ih hr]

theorem lkLevelsToVLevels_of_forall {lps : List LkName} {us : List LkLevel}
    (h : ∀ u ∈ us, ∃ u', lkLevelToVLevel lps u = some u') :
    ∃ us', lkLevelsToVLevels lps us = some us' := by
  induction us with
  | nil => exact ⟨[], rfl⟩
  | cons u _ ih =>
    obtain ⟨u', hu'⟩ := h u List.mem_cons_self
    obtain ⟨rest', hrest'⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨u' :: rest', by simp [lkLevelsToVLevels, hu', hrest']⟩

end

private theorem lkLevelToVLevel_eval_inv (lps : List LkName) (σ : Nat → Nat)
    {u : LkLevel} {u' : VLevel} (h : lkLevelToVLevel lps u = some u') :
    u'.eval σ =
      u.eval (fun nm => match lkLookupParamIdx lps nm with | some i => σ i | none => 0) := by
  induction u generalizing u' with
  | zero => cases h; rfl
  | succ v ih =>
    simp only [lkLevelToVLevel] at h
    cases hv : lkLevelToVLevel lps v with
    | none => rw [hv] at h; cases h
    | some v' => rw [hv] at h; cases h; simp [VLevel.eval, LkLevel.eval, ih hv]
  | max v1 v2 ih1 ih2 =>
    simp only [lkLevelToVLevel] at h
    cases hv1 : lkLevelToVLevel lps v1 with
    | none => rw [hv1] at h; cases h
    | some v1' =>
      cases hv2 : lkLevelToVLevel lps v2 with
      | none => rw [hv1, hv2] at h; cases h
      | some v2' =>
        rw [hv1, hv2] at h; cases h; simp [VLevel.eval, LkLevel.eval, ih1 hv1, ih2 hv2]
  | imax v1 v2 ih1 ih2 =>
    simp only [lkLevelToVLevel] at h
    cases hv1 : lkLevelToVLevel lps v1 with
    | none => rw [hv1] at h; cases h
    | some v1' =>
      cases hv2 : lkLevelToVLevel lps v2 with
      | none => rw [hv1, hv2] at h; cases h
      | some v2' =>
        rw [hv1, hv2] at h; cases h; simp [VLevel.eval, LkLevel.eval, lkNatIMax, ih1 hv1, ih2 hv2]
  | param nm =>
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps nm with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; cases h; simp [VLevel.eval, LkLevel.eval, hi]
  | mvar _ => cases h

public section

theorem lkLevelToVLevel_eval_equiv {lps : List LkName} {u v : LkLevel} {u' v' : VLevel}
    (hu : lkLevelToVLevel lps u = some u') (hv : lkLevelToVLevel lps v = some v')
    (heq : ∀ ρ, u.eval ρ = v.eval ρ) : u'.Equiv v' := fun σ => by
  rw [lkLevelToVLevel_eval_inv lps σ hu, lkLevelToVLevel_eval_inv lps σ hv, heq]

/-- Every level appearing in `e` translates under `lkLevelToVLevel ps`. -/
@[expose] def LkExprLevelsValid (ps : List LkName) : LkExpr → Prop
  | .sort u => ∃ u', lkLevelToVLevel ps u = some u'
  | .const _ us => ∃ us', lkLevelsToVLevels ps us = some us'
  | .app f a => LkExprLevelsValid ps f ∧ LkExprLevelsValid ps a
  | .lam _ t b _ => LkExprLevelsValid ps t ∧ LkExprLevelsValid ps b
  | .forallE _ t b _ => LkExprLevelsValid ps t ∧ LkExprLevelsValid ps b
  | .letE _ t v b _ =>
    LkExprLevelsValid ps t ∧ LkExprLevelsValid ps v ∧ LkExprLevelsValid ps b
  | .mdata _ e' => LkExprLevelsValid ps e'
  | .proj _ _ e' => LkExprLevelsValid ps e'
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => True

theorem trExprS_levelsValid {env : SpecVEnv} {lkenv : LkEnv} {ps : List LkName} {Δ : VLCtx}
    {e : LkExpr} {e' : VExpr} (h : TrExprS env lkenv ps Δ e e') : LkExprLevelsValid ps e := by
  induction h with
  | sort hu => exact ⟨_, hu⟩
  | const hus => exact ⟨_, hus⟩
  | app _ _ ihf iha | lam _ _ ihf iha | forallE _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih | proj _ _ _ ih => exact ih
  | bvar _ | fvar _ | lit => trivial

end

private theorem lkExprInstantiateLParamsRaw_nil_l (e : LkExpr) (us : List LkLevel) :
    lkExprInstantiateLParamsRaw e [] us = e := by
  induction e with
  | sort u => exact congrArg LkExpr.sort (lkLevelSubstParamsRaw_nil_l u us)
  | const _ lvls =>
    simp only [lkExprInstantiateLParamsRaw]; congr 1
    induction lvls with | nil => rfl | cons _ _ _ => simp [lkLevelSubstParamsRaw_nil_l]
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [lkExprInstantiateLParamsRaw, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 => simp [lkExprInstantiateLParamsRaw, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => simp [lkExprInstantiateLParamsRaw, ih]
  | bvar _ | fvar _ | mvar _ | lit _ => rfl

private theorem lkExprInstantiateLParamsRaw_nil_r (e : LkExpr) (ps : List LkName) :
    lkExprInstantiateLParamsRaw e ps [] = e := by
  induction e with
  | sort u => exact congrArg LkExpr.sort (lkLevelSubstParamsRaw_nil_r u ps)
  | const _ lvls =>
    simp only [lkExprInstantiateLParamsRaw]; congr 1
    induction lvls with | nil => rfl | cons _ _ _ => simp [lkLevelSubstParamsRaw_nil_r]
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [lkExprInstantiateLParamsRaw, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 => simp [lkExprInstantiateLParamsRaw, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => simp [lkExprInstantiateLParamsRaw, ih]
  | bvar _ | fvar _ | mvar _ | lit _ => rfl

public section

theorem lkExpr_instantiateLParamsPure_levelEquiv_raw {ps lps : List LkName} {us : List LkLevel}
    {us' : List VLevel} {e : LkExpr} (hlen : us.length = ps.length)
    (hus : lkLevelsToVLevels lps us = some us') (hv : LkExprLevelsValid ps e) :
    LkExprLevelEquiv lps (e.instantiateLParamsPure ps us)
      (lkExprInstantiateLParamsRaw e ps us) := by
  by_cases hne : ps.isEmpty ∨ us.isEmpty
  · unfold LkExpr.instantiateLParamsPure; rw [ite_eq_left hne]
    rcases hne with hp | hu
    · rw [List.isEmpty_iff.mp hp, lkExprInstantiateLParamsRaw_nil_l]
      exact lkExprLevelEquiv_refl lps e
    · rw [List.isEmpty_iff.mp hu, lkExprInstantiateLParamsRaw_nil_r]
      exact lkExprLevelEquiv_refl lps e
  · induction e with
    | bvar i => unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .bvar i
    | fvar id => unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .fvar id
    | mvar id => unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .mvar id
    | lit l => unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .lit l
    | sort u =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]
      obtain ⟨_, hu'⟩ := hv
      exact .sort (Or.inr ⟨fun ρ => lkLevel_substParams_eval_eq_raw ρ u ps us,
        _, lkLevelToVLevel_substParamsRaw hlen hus hu'⟩)
    | const nm lvls =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]
      obtain ⟨lvls', hlvls⟩ := hv; refine .const nm ?_; clear hne
      induction lvls generalizing lvls' with
      | nil => exact .nil
      | cons u rest ih =>
        simp only [lkLevelsToVLevels] at hlvls
        cases hu : lkLevelToVLevel ps u with
        | none => rw [hu] at hlvls; cases hlvls
        | some u' =>
          cases hr : lkLevelsToVLevels ps rest with
          | none => rw [hu, hr] at hlvls; cases hlvls
          | some rest' =>
            rw [hu, hr] at hlvls; cases hlvls
            exact .cons (Or.inr ⟨fun ρ => lkLevel_substParams_eval_eq_raw ρ u ps us,
              _, lkLevelToVLevel_substParamsRaw hlen hus hu⟩) (ih (lvls' := rest') hr)
    | app _ _ ihf iha =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .app (ihf hv.1) (iha hv.2)
    | lam nm _ _ bi iht ihb =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]
      exact .lam nm bi (iht hv.1) (ihb hv.2)
    | forallE nm _ _ bi iht ihb =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]
      exact .forallE nm bi (iht hv.1) (ihb hv.2)
    | letE nm _ _ _ nd iht ihv ihb =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]
      exact .letE nm nd (iht hv.1) (ihv hv.2.1) (ihb hv.2.2)
    | mdata md _ ih =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .mdata md (ih hv)
    | proj sn idx _ ih =>
      unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hne]; exact .proj sn idx (ih hv)

/-! ## 2. Pure `VExpr`, `VLCtx`, & `TrExprS` Commutation Theorems -/

theorem vExpr_inst_of_hasBVar_false {e : VExpr} {k : Nat} (a b : VExpr)
    (h : e.hasBVar k = false) : e.inst a k = e.inst b k := by
  induction e generalizing k with
  | bvar _ => simp only [VExpr.hasBVar, beq_eq_false_iff_ne] at h; simp [VExpr.inst, h]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at h; simp [VExpr.inst, ih1 h.1, ih2 h.2]

end

private theorem vExpr_hasBVar_liftN_gt {e : VExpr} {n k j : Nat} (hjk : j < k) :
    (e.liftN n k).hasBVar j = e.hasBVar j := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hki : k ≤ i
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i + n ≠ j by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
    · simp [VExpr.liftN, hki, VExpr.hasBVar]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.liftN, VExpr.hasBVar, ih1 hjk, ih2 hjk]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.liftN, VExpr.hasBVar, ih1 hjk, ih2 (Nat.succ_lt_succ hjk)]

private theorem vExpr_hasBVar_liftN_in {e : VExpr} {n k j : Nat} (hkj : k ≤ j) (hjn : j < k + n) :
    (e.liftN n k).hasBVar j = false := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hki : k ≤ i
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i + n ≠ j by omega)]
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.liftN, VExpr.hasBVar, ih1 hkj hjn, ih2 hkj hjn]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.liftN, VExpr.hasBVar, ih1 hkj hjn, ih2 (by omega : k + 1 ≤ j + 1) (by omega)]

private theorem vExpr_hasBVar_inst_gt {e e0 : VExpr} {k j : Nat} (hjk : j < k) :
    (e.inst e0 k).hasBVar j = e.hasBVar j := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hik : i < k
    · simp [VExpr.inst, hik, VExpr.hasBVar]
    · by_cases heq : i = k
      · subst heq
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.hasBVar,
          beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
        exact vExpr_hasBVar_liftN_in (Nat.zero_le j) (by omega)
      · simp [VExpr.inst, hik, heq, VExpr.hasBVar,
          beq_eq_false_iff_ne.mpr (show i - 1 ≠ j by omega),
          beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.inst, VExpr.hasBVar, ih1 hjk, ih2 hjk]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.inst, VExpr.hasBVar, ih1 hjk, ih2 (Nat.succ_lt_succ hjk)]

private theorem vExpr_hasBVar_instL (ls : List VLevel) (e : VExpr) (j : Nat) :
    (e.instL ls).hasBVar j = e.hasBVar j := by
  induction e generalizing j with
  | bvar _ | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.instL, VExpr.hasBVar, ih1, ih2]

private def vLiftTel (n : Nat) : List VExpr → Nat → List VExpr
  | [], _ => []
  | d :: ds, k => d.liftN n k :: vLiftTel n ds (k + 1)

private theorem vLiftTel_len (n : Nat) (ds : List VExpr) (k : Nat) :
    (vLiftTel n ds k).length = ds.length := by
  induction ds generalizing k with | nil => rfl | cons _ _ ih => simp [vLiftTel, ih]

private theorem vLiftTel_app (n : Nat) (as bs : List VExpr) (k : Nat) :
    vLiftTel n (as ++ bs) k = vLiftTel n as k ++ vLiftTel n bs (k + as.length) := by
  induction as generalizing k with
  | nil => simp [vLiftTel]
  | cons _ _ ih =>
    simp only [List.cons_append, vLiftTel, List.length_cons]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_liftN_lams (n : Nat) (ds : List VExpr) (body : VExpr) (k : Nat) :
    (VExpr.lams ds body).liftN n k =
      VExpr.lams (vLiftTel n ds k) (body.liftN n (k + ds.length)) := by
  induction ds generalizing k with
  | nil => simp [VExpr.lams, vLiftTel]
  | cons d rest ih =>
    change VExpr.lam (d.liftN n k) ((VExpr.lams rest body).liftN n (k + 1)) =
      VExpr.lam (d.liftN n k)
        (VExpr.lams (vLiftTel n rest (k + 1)) (body.liftN n (k + (rest.length + 1))))
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private def vInstTel (e0 : VExpr) : List VExpr → Nat → List VExpr
  | [], _ => []
  | d :: ds, k => d.inst e0 k :: vInstTel e0 ds (k + 1)

private theorem vInstTel_len (e0 : VExpr) (ds : List VExpr) (k : Nat) :
    (vInstTel e0 ds k).length = ds.length := by
  induction ds generalizing k with | nil => rfl | cons _ _ ih => simp [vInstTel, ih]

private theorem vInstTel_app (e0 : VExpr) (as bs : List VExpr) (k : Nat) :
    vInstTel e0 (as ++ bs) k = vInstTel e0 as k ++ vInstTel e0 bs (k + as.length) := by
  induction as generalizing k with
  | nil => simp [vInstTel]
  | cons _ _ ih =>
    simp only [List.cons_append, vInstTel, List.length_cons]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_inst_lams (e0 : VExpr) (ds : List VExpr) (body : VExpr) (k : Nat) :
    (VExpr.lams ds body).inst e0 k =
      VExpr.lams (vInstTel e0 ds k) (body.inst e0 (k + ds.length)) := by
  induction ds generalizing k with
  | nil => simp [VExpr.lams, vInstTel]
  | cons d rest ih =>
    change VExpr.lam (d.inst e0 k) ((VExpr.lams rest body).inst e0 (k + 1)) =
      VExpr.lam (d.inst e0 k)
        (VExpr.lams (vInstTel e0 rest (k + 1)) (body.inst e0 (k + (rest.length + 1))))
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_instL_lams (ls : List VLevel) (ds : List VExpr) (body : VExpr) :
    (VExpr.lams ds body).instL ls = VExpr.lams (ds.map (VExpr.instL ls)) (body.instL ls) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    change VExpr.lam (d.instL ls) ((VExpr.lams rest body).instL ls) =
      VExpr.lam (d.instL ls) (VExpr.lams (rest.map (VExpr.instL ls)) (body.instL ls))
    exact congrArg (VExpr.lam (d.instL ls)) ih

private theorem vExpr_liftN_trNat (n k m : Nat) : (trNatLit m).liftN n k = trNatLit m := by
  induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]
private theorem vExpr_inst_trNat (e0 : VExpr) (k m : Nat) :
    (trNatLit m).inst e0 k = trNatLit m := by
  induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]
private theorem vExpr_instL_trNat (ls : List VLevel) (m : Nat) :
    (trNatLit m).instL ls = trNatLit m := by
  induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]

private theorem vExpr_liftN_trLit (n k : Nat) (l : LkLiteral) : (trLit l).liftN n k = trLit l := by
  cases l with
  | natVal m => exact vExpr_liftN_trNat n k m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.liftN]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.liftN, vExpr_liftN_trNat, ih]

private theorem vExpr_inst_trLit (e0 : VExpr) (k : Nat) (l : LkLiteral) :
    (trLit l).inst e0 k = trLit l := by
  cases l with
  | natVal m => exact vExpr_inst_trNat e0 k m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.inst]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.inst, vExpr_inst_trNat, ih]

private theorem vExpr_instL_trLit (ls : List VLevel) (l : LkLiteral) :
    (trLit l).instL ls = trLit l := by
  cases l with
  | natVal m => exact vExpr_instL_trNat ls m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.instL, List.map_nil]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with
    | nil => rfl
    | cons _ _ ih => simp [VExpr.instL, VLevel.inst, vExpr_instL_trNat, ih]

/-! ### `TrProj` Commutation (`liftN`, `inst`, `instL`, `append_tail`) -/

private theorem trProjPeelParams_liftN {env : SpecVEnv} {U n k : Nat} {Γ Γ' : List VExpr}
    {r rOut : VExpr} {ps : List VExpr} (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProjPeelParams env U Γ r ps rOut) :
    TrProjPeelParams env U Γ' (r.liftN n k) (ps.map (fun p => p.liftN n k)) (rOut.liftN n k) := by
  induction h with
  | nil => exact .nil
  | @cons _ dom body p _ _ _ hdeq hp _ ih =>
    have h1 := hdeq.liftN hcl hl; simp only [VExpr.liftN] at h1
    have h3 : (body.inst p 0).liftN n k = (body.liftN n (k + 1)).inst (p.liftN n k) 0 := by
      simpa [Nat.sub_zero] using VExpr.liftN_inst_le body p n 0 k (Nat.zero_le k)
    rw [h3] at ih; exact .cons h1 (hp.liftN hcl hl) ih

private theorem trProjPeelParams_inst {env : SpecVEnv} {U k : Nat} {e0 A0 : VExpr}
    {Γ Γ' : List VExpr} {r rOut : VExpr} {ps : List VExpr} (hcl : env.Closed)
    (hs : CtxSubst env U e0 A0 k Γ Γ') (h : TrProjPeelParams env U Γ r ps rOut) :
    TrProjPeelParams env U Γ' (r.inst e0 k) (ps.map (fun p => p.inst e0 k)) (rOut.inst e0 k) := by
  induction h with
  | nil => exact .nil
  | @cons _ dom body p _ _ _ hdeq hp _ ih =>
    have h1 := hdeq.subst hcl hs; simp only [VExpr.inst] at h1
    have h3 : (body.inst p 0).inst e0 k = (body.inst e0 (k + 1)).inst (p.inst e0 k) 0 := by
      simpa [Nat.sub_zero] using VExpr.inst_inst body p e0 0 k (Nat.zero_le k)
    rw [h3] at ih; exact .cons h1 (hp.subst hcl hs) ih

private theorem trProjPeelParams_instL {env : SpecVEnv} {U U' : Nat} {Γ : List VExpr}
    {ls : List VLevel} {r rOut : VExpr} {ps : List VExpr} (hwf : ∀ l ∈ ls, l.WF U')
    (h : TrProjPeelParams env U Γ r ps rOut) :
    TrProjPeelParams env U' (Γ.map (VExpr.instL ls)) (r.instL ls)
      (ps.map (VExpr.instL ls)) (rOut.instL ls) := by
  induction h with
  | nil => exact .nil
  | cons hdeq hp _ ih =>
    have h1 := hdeq.instL hwf; simp only [VExpr.instL] at h1
    rw [VExpr.instL_inst] at ih; exact .cons h1 (hp.instL hwf) ih

private theorem isRecProjApp_liftN {env : SpecVEnv} {U n k : Nat} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx : Nat} {s : VLevel} {projE projTy : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE projTy) :
    IsRecProjApp env U Γ' I ls (params.map (fun p => p.liftN n k))
      (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields curIdx s
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs, motive.liftN n k, minor.liftN n k,
    vLiftTel n mDom k, mBody.liftN n (k + mDom.length),
    vLiftTel n fTys k, vLiftTel n ihTys (k + fTys.length),
    hrc, hls, hlen, hwf, by rw [vLiftTel_len, List.length_map, hmd],
    by rw [hmeq, vExpr_liftN_lams],
    by simpa [VExpr.liftN, VExpr.liftN_apps, List.map_append] using hmdef.liftN hcl hl,
    hlt, by rw [vLiftTel_len, hft], fun hnr => by simp [hih hnr, vLiftTel], ?_,
    by rw [heq, VExpr.liftN_apps]; simp [VExpr.liftN, List.map_append], hty.liftN hcl hl⟩
  rw [hmin, vExpr_liftN_lams, vLiftTel_app]
  simp [VExpr.liftN, List.length_append, vLiftTel_len,
    show ¬ (k + (fTys.length + ihTys.length) ≤ ihTys.length + (nfields - 1 - curIdx)) by omega]

private theorem isRecProjApp_inst {env : SpecVEnv} {U k : Nat} {e0 A0 : VExpr} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx : Nat} {s : VLevel} {projE projTy : VExpr}
    (hcl : env.Closed) (hs : CtxSubst env U e0 A0 k Γ Γ')
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE projTy) :
    IsRecProjApp env U Γ' I ls (params.map (fun p => p.inst e0 k))
      (idxs.map (fun p => p.inst e0 k)) (e'.inst e0 k) isRec nfields curIdx s
      (projE.inst e0 k) (projTy.inst e0 k) := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs, motive.inst e0 k, minor.inst e0 k,
    vInstTel e0 mDom k, mBody.inst e0 (k + mDom.length),
    vInstTel e0 fTys k, vInstTel e0 ihTys (k + fTys.length),
    hrc, hls, hlen, hwf, by rw [vInstTel_len, List.length_map, hmd],
    by rw [hmeq, vExpr_inst_lams],
    by simpa [VExpr.inst, VExpr.inst_apps, List.map_append] using hmdef.subst hcl hs,
    hlt, by rw [vInstTel_len, hft], fun hnr => by simp [hih hnr, vInstTel], ?_,
    by rw [heq, VExpr.inst_apps]; simp [VExpr.inst, List.map_append], hty.subst hcl hs⟩
  rw [hmin, vExpr_inst_lams, vInstTel_app]
  simp [VExpr.inst, List.length_append, vInstTel_len,
    show ihTys.length + (nfields - 1 - curIdx) < k + (fTys.length + ihTys.length) by omega]

private theorem isRecProjApp_instL {env : SpecVEnv} {U U' : Nat} {Γ : List VExpr}
    {us' : List VLevel}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx : Nat} {s : VLevel} {projE projTy : VExpr}
    (hwf : ∀ l ∈ us', l.WF U')
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE projTy) :
    IsRecProjApp env U' (Γ.map (VExpr.instL us')) I (ls.map (VLevel.inst us'))
      (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us')) (e'.instL us') isRec nfields
      curIdx (s.inst us') (projE.instL us') (projTy.instL us') := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, _, hmd, hmeq, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs.map (VLevel.inst us'), motive.instL us', minor.instL us',
    mDom.map (VExpr.instL us'), mBody.instL us', fTys.map (VExpr.instL us'),
    ihTys.map (VExpr.instL us'), hrc, ?_, by simp [hlen],
    fun l hl => by obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf l0 hwf,
    by simp [hmd], by rw [hmeq, vExpr_instL_lams],
    by simpa [VExpr.instL, VExpr.instL_apps, List.map_append] using hmdef.instL hwf,
    hlt, by simp [hft], fun hnr => by simp [hih hnr],
    by rw [hmin, vExpr_instL_lams, List.map_append]; simp [VExpr.instL],
    by rw [heq, VExpr.instL_apps]; simp [VExpr.instL, List.map_append], hty.instL hwf⟩
  rcases hls with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem trProjFields_liftN {env : SpecVEnv} {U n k : Nat} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isProp : Prop} {r : VExpr} {curIdx rem : Nat}
    {projE projTy : VExpr} (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isProp r curIdx rem projE projTy) :
    TrProjFields env U Γ' I ls (params.map (fun p => p.liftN n k))
      (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields isProp
      (r.liftN n k) curIdx rem (projE.liftN n k) (projTy.liftN n k) := by
  induction h with
  | done hdeq hdom hguard hrec =>
    exact .done (by simpa [VExpr.liftN] using hdeq.liftN hcl hl)
      (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl) (isRecProjApp_liftN hcl hl hrec)
  | @stepNonDep _ _ body _ _ _ _ _ hdeq hnb _ ih =>
    have h1 := hdeq.liftN hcl hl; simp only [VExpr.liftN] at h1
    have h2 : (body.inst (.sort .zero) 0).liftN n k =
        (body.liftN n (k + 1)).inst (.sort .zero) 0 := by
      simpa [VExpr.liftN, Nat.sub_zero] using
        VExpr.liftN_inst_le body (.sort .zero) n 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepNonDep h1 (by rw [vExpr_hasBVar_liftN_gt (Nat.zero_lt_succ k)]; exact hnb) ih
  | @stepDep _ _ body projCur _ _ _ _ _ _ hdeq hb hdom hguard hrec _ ih =>
    have h1 := hdeq.liftN hcl hl; simp only [VExpr.liftN] at h1
    have h2 : (body.inst projCur 0).liftN n k =
        (body.liftN n (k + 1)).inst (projCur.liftN n k) 0 := by
      simpa [Nat.sub_zero] using VExpr.liftN_inst_le body projCur n 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepDep h1 (by rw [vExpr_hasBVar_liftN_gt (Nat.zero_lt_succ k)]; exact hb)
      (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl) (isRecProjApp_liftN hcl hl hrec) ih

private theorem trProjFields_inst {env : SpecVEnv} {U k : Nat} {e0 A0 : VExpr} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isProp : Prop} {r : VExpr} {curIdx rem : Nat}
    {projE projTy : VExpr} (hcl : env.Closed) (hs : CtxSubst env U e0 A0 k Γ Γ')
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isProp r curIdx rem projE projTy) :
    TrProjFields env U Γ' I ls (params.map (fun p => p.inst e0 k))
      (idxs.map (fun p => p.inst e0 k)) (e'.inst e0 k) isRec nfields isProp
      (r.inst e0 k) curIdx rem (projE.inst e0 k) (projTy.inst e0 k) := by
  induction h with
  | done hdeq hdom hguard hrec =>
    exact .done (by simpa [VExpr.inst] using hdeq.subst hcl hs)
      (hdom.subst hcl hs) (fun hp => (hguard hp).subst hcl hs) (isRecProjApp_inst hcl hs hrec)
  | @stepNonDep _ _ body _ _ _ _ _ hdeq hnb _ ih =>
    have h1 := hdeq.subst hcl hs; simp only [VExpr.inst] at h1
    have h2 : (body.inst (.sort .zero) 0).inst e0 k =
        (body.inst e0 (k + 1)).inst (.sort .zero) 0 := by
      simpa [VExpr.inst, Nat.sub_zero] using
        VExpr.inst_inst body (.sort .zero) e0 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepNonDep h1 (by rw [vExpr_hasBVar_inst_gt (Nat.zero_lt_succ k)]; exact hnb) ih
  | @stepDep _ _ body projCur _ _ _ _ _ _ hdeq hb hdom hguard hrec _ ih =>
    have h1 := hdeq.subst hcl hs; simp only [VExpr.inst] at h1
    have h2 : (body.inst projCur 0).inst e0 k =
        (body.inst e0 (k + 1)).inst (projCur.inst e0 k) 0 := by
      simpa [Nat.sub_zero] using VExpr.inst_inst body projCur e0 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepDep h1 (by rw [vExpr_hasBVar_inst_gt (Nat.zero_lt_succ k)]; exact hb)
      (hdom.subst hcl hs) (fun hp => (hguard hp).subst hcl hs) (isRecProjApp_inst hcl hs hrec) ih

private theorem trProj_liftN {env : SpecVEnv} {lkenv : LkEnv} {U n k : Nat} {Γ Γ' : List VExpr}
    {sn : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProj env lkenv U Γ sn idx e' eTy projE projTy) :
    TrProj env lkenv U Γ' sn idx (e'.liftN n k) (eTy.liftN n k)
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hdeq, hpeel, hfields⟩
  have hclC : (cci.type.instL ls).ClosedN k :=
    VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 _ _ hcc).2)
  refine ⟨iv, cNm, cv, cci, ls, params.map (fun p => p.liftN n k),
    idxs.map (fun p => p.liftN n k), uTy, rF.liftN n k,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, by simp [hpl], by simp [hil],
    by simpa [VExpr.liftN, VExpr.liftN_apps, List.map_append] using hdeq.liftN hcl hl,
    by have hp := trProjPeelParams_liftN hcl hl hpeel; rwa [VExpr.liftN_closed hclC] at hp,
    trProjFields_liftN hcl hl hfields⟩

private theorem trProj_inst {env : SpecVEnv} {lkenv : LkEnv} {U k : Nat} {e0 A0 : VExpr}
    {Γ Γ' : List VExpr} {sn : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hcl : env.Closed) (hs : CtxSubst env U e0 A0 k Γ Γ')
    (h : TrProj env lkenv U Γ sn idx e' eTy projE projTy) :
    TrProj env lkenv U Γ' sn idx (e'.inst e0 k) (eTy.inst e0 k)
      (projE.inst e0 k) (projTy.inst e0 k) := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hdeq, hpeel, hfields⟩
  have hclC : (cci.type.instL ls).ClosedN k :=
    VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 _ _ hcc).2)
  refine ⟨iv, cNm, cv, cci, ls, params.map (fun p => p.inst e0 k),
    idxs.map (fun p => p.inst e0 k), uTy, rF.inst e0 k,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, by simp [hpl], by simp [hil],
    by simpa [VExpr.inst, VExpr.inst_apps, List.map_append] using hdeq.subst hcl hs,
    by have hp := trProjPeelParams_inst hcl hs hpeel; rwa [VExpr.inst_closed hclC] at hp,
    trProjFields_inst hcl hs hfields⟩

private theorem trProjFields_instL {env : SpecVEnv} {U U' : Nat} {Γ : List VExpr}
    {us' : List VLevel}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {P1 P2 : Prop} {r : VExpr} {curIdx rem : Nat}
    {projE projTy : VExpr} (hwf : ∀ l ∈ us', l.WF U') (hP : P2 → P1)
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields P1 r curIdx rem projE projTy) :
    TrProjFields env U' (Γ.map (VExpr.instL us')) I (ls.map (VLevel.inst us'))
      (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us')) (e'.instL us') isRec nfields P2
      (r.instL us') curIdx rem (projE.instL us') (projTy.instL us') := by
  induction h with
  | done hdeq hdom hguard hrec =>
    exact .done (by simpa [VExpr.instL] using hdeq.instL hwf)
      (by simpa [VEnv.HasType, VExpr.instL] using hdom.instL hwf)
      (fun hp => by simpa [VEnv.HasType, VExpr.instL, VLevel.inst] using (hguard (hP hp)).instL hwf)
      (isRecProjApp_instL hwf hrec)
  | stepNonDep hdeq hnb _ ih =>
    have h1 := hdeq.instL hwf; simp only [VExpr.instL] at h1; rw [VExpr.instL_inst] at ih
    exact .stepNonDep h1 (by rw [vExpr_hasBVar_instL]; exact hnb) ih
  | stepDep hdeq hb hdom hguard hrec _ ih =>
    have h1 := hdeq.instL hwf; simp only [VExpr.instL] at h1; rw [VExpr.instL_inst] at ih
    exact .stepDep h1 (by rw [vExpr_hasBVar_instL]; exact hb)
      (by simpa [VEnv.HasType, VExpr.instL] using hdom.instL hwf)
      (fun hp => by simpa [VEnv.HasType, VExpr.instL, VLevel.inst] using (hguard (hP hp)).instL hwf)
      (isRecProjApp_instL hwf hrec) ih

private theorem vLookup_append_tail {Γ0 Γtail : List VExpr} {i : Nat} {A : VExpr}
    (h : VLookup Γ0 i A) : VLookup (Γ0 ++ Γtail) i A := by
  induction h with | zero => exact .zero | succ _ ih => exact .succ ih

public section

theorem vEnv_isDefEq_append_tail {env : SpecVEnv} {U : Nat} {Γ0 Γtail : List VExpr}
    {e1 e2 A : VExpr} (h : env.IsDefEq U Γ0 e1 e2 A) : env.IsDefEq U (Γ0 ++ Γtail) e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar (vLookup_append_tail hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq
  | constDF hc h1 h2 w1 w2 heq => exact .constDF hc h1 h2 w1 w2 heq
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq ihAB ihe
  | beta _ _ _ ihA ihb iha => exact .beta ihA ihb iha
  | eta _ _ ihf ihA => exact .eta ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf => exact .extra hdf hlen hwf

end

private theorem trProj_append_tail {env : SpecVEnv} {lkenv : LkEnv} {U : Nat}
    {Γ0 Γtail : List VExpr}
    {sn : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (h : TrProj env lkenv U Γ0 sn idx e' eTy projE projTy) :
    TrProj env lkenv U (Γ0 ++ Γtail) sn idx e' eTy projE projTy := by
  have hpeel : ∀ {r rOut ps}, TrProjPeelParams env U Γ0 r ps rOut →
      TrProjPeelParams env U (Γ0 ++ Γtail) r ps rOut := fun hp => by
    induction hp with
    | nil => exact .nil
    | cons hd h1 _ ih => exact .cons (vEnv_isDefEq_append_tail hd) (vEnv_isDefEq_append_tail h1) ih
  have hrec : ∀ {I ls ps ids x ir nf ci s pE pT},
      IsRecProjApp env U Γ0 I ls ps ids x ir nf ci s pE pT →
      IsRecProjApp env U (Γ0 ++ Γtail) I ls ps ids x ir nf ci s pE pT := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨rci, rl, mot, min, md, mb, ft, iht,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨rci, rl, mot, min, md, mb, ft, iht, h1, h2, h3, h4, h5, h6,
      vEnv_isDefEq_append_tail h7, h8, h9, h10, h11, h12, vEnv_isDefEq_append_tail h13⟩
  have hfld : ∀ {I ls ps ids x ir nf P r ci rm pE pT},
      TrProjFields env U Γ0 I ls ps ids x ir nf P r ci rm pE pT →
      TrProjFields env U (Γ0 ++ Γtail) I ls ps ids x ir nf P r ci rm pE pT := fun hf => by
    induction hf with
    | done h1 h2 h3 h4 =>
      exact .done (vEnv_isDefEq_append_tail h1) (vEnv_isDefEq_append_tail h2)
        (fun hp => vEnv_isDefEq_append_tail (h3 hp)) (hrec h4)
    | stepNonDep h1 h2 _ ih => exact .stepNonDep (vEnv_isDefEq_append_tail h1) h2 ih
    | stepDep h1 h2 h3 h4 h5 _ ih =>
      exact .stepDep (vEnv_isDefEq_append_tail h1) h2 (vEnv_isDefEq_append_tail h3)
        (fun hp => vEnv_isDefEq_append_tail (h4 hp)) (hrec h5) ih
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hdeq, hp, hf⟩
  exact ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF, hfi, hct, hfc, hci, hnp, hidx, hcc, hlen,
    hwf, hpl, hil, vEnv_isDefEq_append_tail hdeq, hpeel hp, hfld hf⟩

/-! ### `LkExpr` Operation Reduction Helpers (Private) -/

private theorem liftB_zero (e : LkExpr) (s : Nat) : e.liftLooseBVarsPure s 0 = e := by
  unfold LkExpr.liftLooseBVarsPure; rfl
private theorem liftB_app (f a : LkExpr) (s d : Nat) :
    (LkExpr.app f a).liftLooseBVarsPure s d =
      .app (f.liftLooseBVarsPure s d) (a.liftLooseBVarsPure s d) := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl
private theorem liftB_lam (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (s d : Nat) :
    (LkExpr.lam nm t b bi).liftLooseBVarsPure s d =
      .lam nm (t.liftLooseBVarsPure s d) (b.liftLooseBVarsPure (s + 1) d) bi := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl
private theorem liftB_forallE (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (s d : Nat) :
    (LkExpr.forallE nm t b bi).liftLooseBVarsPure s d =
      .forallE nm (t.liftLooseBVarsPure s d) (b.liftLooseBVarsPure (s + 1) d) bi := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl
private theorem liftB_letE (nm : LkName) (t v b : LkExpr) (nd : Bool) (s d : Nat) :
    (LkExpr.letE nm t v b nd).liftLooseBVarsPure s d =
      .letE nm (t.liftLooseBVarsPure s d) (v.liftLooseBVarsPure s d)
        (b.liftLooseBVarsPure (s + 1) d) nd := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl
private theorem liftB_mdata (md : LkMData) (e : LkExpr) (s d : Nat) :
    (LkExpr.mdata md e).liftLooseBVarsPure s d = .mdata md (e.liftLooseBVarsPure s d) := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl
private theorem liftB_proj (sn : LkName) (idx : Nat) (e : LkExpr) (s d : Nat) :
    (LkExpr.proj sn idx e).liftLooseBVarsPure s d = .proj sn idx (e.liftLooseBVarsPure s d) := by
  cases d with | zero => simp [liftB_zero] | succ _ => rfl

private theorem instP_nil (e : LkExpr) (o : Nat) (r : Bool) : e.instantiatePure o [] r = e := by
  unfold LkExpr.instantiatePure; rfl
private theorem instP_app (f a : LkExpr) (o : Nat) (su : List LkExpr) (r : Bool) :
    (LkExpr.app f a).instantiatePure o su r =
      .app (f.instantiatePure o su r) (a.instantiatePure o su r) := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl
private theorem instP_lam (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (su : List LkExpr) (r : Bool) :
    (LkExpr.lam nm t b bi).instantiatePure o su r =
      .lam nm (t.instantiatePure o su r) (b.instantiatePure (o + 1) su r) bi := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl
private theorem instP_forallE (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (su : List LkExpr) (r : Bool) :
    (LkExpr.forallE nm t b bi).instantiatePure o su r =
      .forallE nm (t.instantiatePure o su r) (b.instantiatePure (o + 1) su r) bi := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl
private theorem instP_letE (nm : LkName) (t v b : LkExpr) (nd : Bool) (o : Nat)
    (su : List LkExpr) (r : Bool) :
    (LkExpr.letE nm t v b nd).instantiatePure o su r =
      .letE nm (t.instantiatePure o su r) (v.instantiatePure o su r)
        (b.instantiatePure (o + 1) su r) nd := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl
private theorem instP_mdata (md : LkMData) (e : LkExpr) (o : Nat) (su : List LkExpr) (r : Bool) :
    (LkExpr.mdata md e).instantiatePure o su r = .mdata md (e.instantiatePure o su r) := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl
private theorem instP_proj (sn : LkName) (idx : Nat) (e : LkExpr) (o : Nat)
    (su : List LkExpr) (r : Bool) :
    (LkExpr.proj sn idx e).instantiatePure o su r = .proj sn idx (e.instantiatePure o su r) := by
  cases su with | nil => simp [instP_nil] | cons _ _ => rfl

private theorem absP_nil (e : LkExpr) (o : Nat) : e.abstractPure o [] = e := by
  unfold LkExpr.abstractPure; rfl
private theorem absP_app (f a : LkExpr) (o : Nat) (su : List LkExpr) :
    (LkExpr.app f a).abstractPure o su = .app (f.abstractPure o su) (a.abstractPure o su) := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl
private theorem absP_lam (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (su : List LkExpr) :
    (LkExpr.lam nm t b bi).abstractPure o su =
      .lam nm (t.abstractPure o su) (b.abstractPure (o + 1) su) bi := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl
private theorem absP_forallE (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (su : List LkExpr) :
    (LkExpr.forallE nm t b bi).abstractPure o su =
      .forallE nm (t.abstractPure o su) (b.abstractPure (o + 1) su) bi := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl
private theorem absP_letE (nm : LkName) (t v b : LkExpr) (nd : Bool) (o : Nat)
    (su : List LkExpr) :
    (LkExpr.letE nm t v b nd).abstractPure o su =
      .letE nm (t.abstractPure o su) (v.abstractPure o su) (b.abstractPure (o + 1) su) nd := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl
private theorem absP_mdata (md : LkMData) (e : LkExpr) (o : Nat) (su : List LkExpr) :
    (LkExpr.mdata md e).abstractPure o su = .mdata md (e.abstractPure o su) := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl
private theorem absP_proj (sn : LkName) (idx : Nat) (e : LkExpr) (o : Nat) (su : List LkExpr) :
    (LkExpr.proj sn idx e).abstractPure o su = .proj sn idx (e.abstractPure o su) := by
  cases su with | nil => simp [absP_nil] | cons _ _ => rfl

/-! ### `VLCtx` Prefix Helpers & `trExprS_liftLooseBVars_prefix` -/

public section

/-- Number of `.vlam` binders in a `VLCtx` entry list (`= (vLCtxToVCtx es).length`). -/
@[expose] def vlamCount (es : List (Option LkName × VLocalDecl)) : Nat :=
  (vLCtxToVCtx es).length

theorem vLCtxToVCtx_append (es1 es2 : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (es1 ++ es2) = vLCtxToVCtx es1 ++ vLCtxToVCtx es2 := by
  induction es1 with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

/-- Predicate stating that `e` contains no `.fvar` whose name matches any entry of `esMid`. -/
@[expose] def LkExprFVarsDisj (esMid : List (Option LkName × VLocalDecl)) : LkExpr → Prop
  | .fvar id => ∀ entry ∈ esMid, entry.1 ≠ some id
  | .app f a => LkExprFVarsDisj esMid f ∧ LkExprFVarsDisj esMid a
  | .lam _ t b _ => LkExprFVarsDisj esMid t ∧ LkExprFVarsDisj esMid b
  | .forallE _ t b _ => LkExprFVarsDisj esMid t ∧ LkExprFVarsDisj esMid b
  | .letE _ t v b _ =>
    LkExprFVarsDisj esMid t ∧ LkExprFVarsDisj esMid v ∧ LkExprFVarsDisj esMid b
  | .mdata _ e' => LkExprFVarsDisj esMid e'
  | .proj _ _ e' => LkExprFVarsDisj esMid e'
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True

end

private theorem vLCtxLookupBVar_prefix_lt (esPre es1 es2 : List (Option LkName × VLocalDecl))
    {i : Nat} (hlt : i < esPre.length) :
    vLCtxLookupBVar (esPre ++ es1) i = vLCtxLookupBVar (esPre ++ es2) i := by
  induction esPre generalizing i with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> cases i with
    | zero => rfl
    | succ j => simp only [List.cons_append, vLCtxLookupBVar]; rw [ih (Nat.lt_of_succ_lt_succ hlt)]

private theorem vLCtxLookupBVar_skip_prefix (esPre esTail : List (Option LkName × VLocalDecl))
    (rel : Nat) :
    vLCtxLookupBVar (esPre ++ esTail) (esPre.length + rel) =
      (vLCtxLookupBVar esTail rel).map (fun e => e.liftN (vlamCount esPre) 0) := by
  induction esPre with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_add, vlamCount, vLCtxToVCtx]
    cases vLCtxLookupBVar esTail rel <;> simp [VExpr.liftN_zero]
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩
    cases d with
    | vlam _ =>
      rw [List.length_cons, show rest.length + 1 + rel = (rest.length + rel) + 1 by omega]
      simp only [List.cons_append, vLCtxLookupBVar, ih, Option.map_map, vlamCount, vLCtxToVCtx,
        List.length_cons]
      cases vLCtxLookupBVar esTail rel with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [VExpr.liftN_liftN_same]
    | vlet _ _ =>
      rw [List.length_cons, show rest.length + 1 + rel = (rest.length + rel) + 1 by omega]
      simpa [List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using ih

private theorem vLCtxLookupFVar_skip_none_prefix (esPre esTail : List (Option LkName × VLocalDecl))
    (hn : ∀ entry ∈ esPre, entry.1 = none) (id : LkName) :
    vLCtxLookupFVar (esPre ++ esTail) id =
      (vLCtxLookupFVar esTail id).map (fun e => e.liftN (vlamCount esPre) 0) := by
  induction esPre with
  | nil =>
    simp only [List.nil_append, vlamCount, vLCtxToVCtx]
    cases vLCtxLookupFVar esTail id <;> simp [VExpr.liftN_zero]
  | cons entry rest ih =>
    have h0 : entry.1 = none := hn entry List.mem_cons_self
    have hrest := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d with
    | vlam _ =>
      simp only [List.cons_append, vLCtxLookupFVar, hrest, Option.map_map, vlamCount, vLCtxToVCtx,
        List.length_cons]
      cases vLCtxLookupFVar esTail id with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        rw [VExpr.liftN_liftN_same]
    | vlet _ _ => simpa [List.cons_append, vLCtxLookupFVar, vlamCount, vLCtxToVCtx] using hrest

private def vLCtxLiftEntries (n : Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.liftN n (vlamCount rest))) :: vLCtxLiftEntries n rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.liftN n (vlamCount rest)) (val.liftN n (vlamCount rest))) ::
      vLCtxLiftEntries n rest

private theorem vLCtxLiftEntries_len (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxLiftEntries n es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxLiftEntries, ih]

private theorem vLCtxLiftEntries_vlam (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxLiftEntries n es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxLiftEntries, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem ctxLift_vLCtxLiftEntries (esPre esMid esTail : List (Option LkName × VLocalDecl)) :
    CtxLift (vlamCount esPre) (vlamCount esMid)
      (vLCtxToVCtx (esPre ++ esTail))
      (vLCtxToVCtx (vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxLiftEntries,
      vLCtxToVCtx_append]
    exact CtxLift.zero rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxLiftEntries]
      exact CtxLift.succ ih
    | vlet _ _ => simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxLiftEntries]; exact ih

private theorem vLCtxLookupBVar_lift_pre (n : Nat)
    (esPre es1 es2 : List (Option LkName × VLocalDecl))
    {i : Nat} (hlt : i < esPre.length) {e' : VExpr}
    (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntries n esPre ++ es2) i = some (e'.liftN n (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntries, vLCtxLookupBVar, VExpr.liftN, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxLiftEntries, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact (VExpr.liftN_liftN_comm r 1 n 0 (vlamCount rest) (Nat.zero_le _)).symm
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntries, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxLiftEntries, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem vLCtxLookupBVar_lift_insert
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar (esPre ++ esTail) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid ++ esTail)
      (if esPre.length ≤ i then i + esMid.length else i) =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  by_cases hle : esPre.length ≤ i
  · rw [ite_eq_left hle]
    rw [show i = esPre.length + (i - esPre.length) by omega, vLCtxLookupBVar_skip_prefix esPre] at h
    cases hm : vLCtxLookupBVar esTail (i - esPre.length) with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have hidx : i + esMid.length =
          (vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid).length + (i - esPre.length) := by
        simp [vLCtxLiftEntries_len]; omega
      rw [hidx, vLCtxLookupBVar_skip_prefix, hm, Option.map_some, Option.some.injEq]
      have hvc : vlamCount (vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid) =
          vlamCount esPre + vlamCount esMid := by
        simp only [vlamCount, vLCtxToVCtx_append, List.length_append]
        have hv := vLCtxLiftEntries_vlam (vlamCount esMid) esPre
        simp only [vlamCount] at hv; rw [hv]
      rw [hvc, VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega)]
  · rw [ite_eq_right hle, List.append_assoc]
    exact vLCtxLookupBVar_lift_pre (vlamCount esMid) esPre esTail (esMid ++ esTail) (by omega) h

private theorem vLCtxLiftEntries_none (n : Nat) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxLiftEntries n es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem vLCtxLookupFVar_skip_disj (esMid esTail : List (Option LkName × VLocalDecl))
    (id : LkName) (hfresh : ∀ entry ∈ esMid, entry.1 ≠ some id) :
    vLCtxLookupFVar (esMid ++ esTail) id =
      (vLCtxLookupFVar esTail id).map (fun e => e.liftN (vlamCount esMid) 0) := by
  induction esMid with
  | nil =>
    simp only [List.nil_append, vlamCount, vLCtxToVCtx]
    cases vLCtxLookupFVar esTail id <;> simp [VExpr.liftN_zero]
  | cons entry rest ih =>
    have hne := hfresh entry List.mem_cons_self
    have hr := ih fun x hx => hfresh x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; cases d with
    | vlam ty =>
      have hstep : vLCtxLookupFVar ((fv?, .vlam ty) :: (rest ++ esTail)) id =
          (vLCtxLookupFVar (rest ++ esTail) id).map (fun e => e.liftN 1 0) := by
        cases fv? with
        | none => rfl
        | some fv =>
          have hbf : (fv == id) = false := beq_eq_false_iff_ne.mpr (fun heq => hne (heq ▸ rfl))
          simp [vLCtxLookupFVar, hbf]
      rw [List.cons_append, hstep, hr, Option.map_map]
      simp only [vlamCount, vLCtxToVCtx, List.length_cons]
      cases vLCtxLookupFVar esTail id with
      | none => rfl
      | some r => simp [Function.comp_def, VExpr.liftN_liftN_same]
    | vlet _ _ =>
      cases fv? with
      | none => simpa [List.cons_append, vLCtxLookupFVar, vlamCount, vLCtxToVCtx] using hr
      | some fv =>
        have hbf : (fv == id) = false := beq_eq_false_iff_ne.mpr (fun heq => hne (heq ▸ rfl))
        simpa [List.cons_append, vLCtxLookupFVar, hbf, vlamCount, vLCtxToVCtx] using hr

private theorem vLCtxLookupFVar_lift_insert
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (id : LkName) {e' : VExpr}
    (hnone : ∀ y ∈ esPre, y.1 = none) (hfresh : ∀ entry ∈ esMid, entry.1 ≠ some id)
    (h : vLCtxLookupFVar (esPre ++ esTail) id = some e') :
    vLCtxLookupFVar (vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid ++ esTail) id =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  rw [vLCtxLookupFVar_skip_none_prefix esPre esTail hnone] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [List.append_assoc, vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxLiftEntries_none _ hnone),
      vLCtxLookupFVar_skip_disj esMid esTail id hfresh, hm, Option.map_some, Option.map_some,
      Option.some.injEq, vLCtxLiftEntries_vlam, VExpr.liftN_liftN_same,
      VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega), Nat.add_comm]

private theorem trExprS_liftLooseBVars_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) {esMid : List (Option LkName × VLocalDecl)}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps Δ e e') :
    ∀ (esPre esTail : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ esTail⟩ → LkExprFVarsDisj esMid e →
      TrExprS env lkenv lps ⟨vLCtxLiftEntries (vlamCount esMid) esPre ++ esMid ++ esTail⟩
        (e.liftLooseBVarsPure esPre.length esMid.length)
        (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro esPre esTail _ hΔ _; subst hΔ; unfold LkExpr.liftLooseBVarsPure
    by_cases h0 : esMid.length = 0
    · rw [ite_eq_left h0]; have hnil := List.eq_nil_of_length_eq_zero h0; subst hnil
      have h1 := vLCtxLookupBVar_lift_insert esPre [] esTail i _ hlu
      simpa using TrExprS.bvar h1
    · rw [ite_eq_right h0]; dsimp only
      have h1 := vLCtxLookupBVar_lift_insert esPre esMid esTail i _ hlu
      by_cases hle : esPre.length ≤ i
      · rw [ite_eq_left hle] at h1 ⊢; exact .bvar h1
      · rw [ite_eq_right hle] at h1 ⊢; exact .bvar h1
  | fvar hlu =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ
    have hlf := vLCtxLookupFVar_lift_insert esPre esMid esTail _ hnone hdisj hlu
    unfold LkExpr.liftLooseBVarsPure; split <;> exact .fvar hlf
  | sort hu => intro _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .sort hu
  | const hus => intro _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .const hus
  | app _ _ ihf iha =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_app]
    exact .app (ihf esPre esTail hnone hΔ hdisj.1) (iha esPre esTail hnone hΔ hdisj.2)
  | lam _ _ iht ihb =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_lam]
    exact .lam (iht esPre esTail hnone hΔ hdisj.1)
      (ihb ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | forallE _ _ iht ihb =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_forallE]
    exact .forallE (iht esPre esTail hnone hΔ hdisj.1)
      (ihb ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ; rw [liftB_letE]
    have hl := ctxLift_vLCtxLiftEntries esPre esMid esTail
    exact .letE (iht esPre esTail hnone rfl hdisj.1) (ihv esPre esTail hnone rfl hdisj.2.1)
      (htyT.liftN hcl hl) (hvalT.liftN hcl hl)
      (ihb ((none, .vlet _ _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y)) rfl hdisj.2.2)
  | lit =>
    intro _ _ _ _ _; rw [vExpr_liftN_trLit]; unfold LkExpr.liftLooseBVarsPure; split <;> exact .lit
  | mdata _ ih =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_mdata]
    exact .mdata (ih esPre esTail hnone hΔ hdisj)
  | proj _ heT htrP ih =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ; rw [liftB_proj]
    have hl := ctxLift_vLCtxLiftEntries esPre esMid esTail
    exact .proj (ih esPre esTail hnone rfl hdisj) (heT.liftN hcl hl) (trProj_liftN hcl hl htrP)

public section

theorem trExprS_liftLooseBVars_prefix {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) {esMid : List (Option LkName × VLocalDecl)} {Δ : VLCtx}
    {e : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps Δ e e')
    (hdisj : LkExprFVarsDisj esMid e) :
    TrExprS env lkenv lps ⟨esMid ++ Δ.entries⟩
      (e.liftLooseBVarsPure 0 esMid.length) (e'.liftN (vlamCount esMid) 0) :=
  trExprS_liftLooseBVars_aux hcl htr [] Δ.entries (fun _ h => nomatch h) (by cases Δ; rfl) hdisj

end

/-! ### `trExprS_instantiate1_lam` & `trExprS_instantiate1_let` -/

private def vLCtxInstEntries (a' : VExpr) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.inst a' (vlamCount rest))) :: vLCtxInstEntries a' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.inst a' (vlamCount rest)) (val.inst a' (vlamCount rest))) ::
      vLCtxInstEntries a' rest

private theorem vLCtxInstEntries_len (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxInstEntries a' es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxInstEntries, ih]

private theorem vLCtxInstEntries_vlam (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxInstEntries a' es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxInstEntries, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem ctxSubst_vLCtxInstEntries {env : SpecVEnv} {U : Nat} {a' A' : VExpr}
    (esPre esTail : List (Option LkName × VLocalDecl))
    (ha : env.HasType U (vLCtxToVCtx esTail) a' A') :
    CtxSubst env U a' A' (vlamCount esPre)
      (vLCtxToVCtx (esPre ++ (none, .vlam A') :: esTail))
      (vLCtxToVCtx (vLCtxInstEntries a' esPre ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxInstEntries]
    exact CtxSubst.zero ha
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxInstEntries]
      exact CtxSubst.succ ih
    | vlet _ _ => simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxInstEntries]; exact ih

private theorem vLCtxLookupBVar_inst_pre (a' : VExpr)
    (esPre es1 es2 : List (Option LkName × VLocalDecl)) {i : Nat} (hlt : i < esPre.length)
    {e' : VExpr} (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxInstEntries a' esPre ++ es2) i = some (e'.inst a' (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntries, vLCtxLookupBVar, VExpr.inst, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxInstEntries, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact VExpr.liftN_inst_ge r a' 1 0 (vlamCount rest) (Nat.zero_le _)
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntries, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxInstEntries, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem vLCtxLookupBVar_inst_lam {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) (esPre esTail : List (Option LkName × VLocalDecl))
    {A' a' : VExpr} {aE : LkExpr} (htrA : TrExprS env lkenv lps ⟨esTail⟩ aE a')
    (hdisj : LkExprFVarsDisj (vLCtxInstEntries a' esPre) aE) {i : Nat} {e' : VExpr}
    (hlu : vLCtxLookupBVar (esPre ++ (none, .vlam A') :: esTail) i = some e') :
    TrExprS env lkenv lps ⟨vLCtxInstEntries a' esPre ++ esTail⟩
      ((LkExpr.bvar i).instantiatePure esPre.length [aE] false)
      (e'.inst a' (vlamCount esPre)) := by
  by_cases hlt : i < esPre.length
  · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
    exact .bvar (vLCtxLookupBVar_inst_pre a' esPre ((none, .vlam A') :: esTail) esTail hlt hlu)
  · by_cases heq : i = esPre.length
    · subst heq
      have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlam A') :: esTail) 0
      simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some, VExpr.liftN, Nat.zero_le,
        ↓reduceIte] at h0
      rw [h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
      have hlift := trExprS_liftLooseBVars_prefix (esMid := vLCtxInstEntries a' esPre)
        hcl htrA hdisj
      rw [vLCtxInstEntries_len, vLCtxInstEntries_vlam] at hlift
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
        List.getD, List.getElem?_cons_zero, Option.getD_some, VExpr.inst]
      by_cases h0p : esPre.length = 0
      · rw [ite_eq_left h0p]; rw [h0p, liftB_zero] at hlift; exact hlift
      · rw [ite_eq_right h0p]; exact hlift
    · have hrel : ¬ (i - esPre.length < 1) := by omega
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
        List.length_singleton, hrel]
      have hi1 : i = esPre.length + ((i - 1 - esPre.length) + 1) := by omega
      have hi2 : i - 1 = (vLCtxInstEntries a' esPre).length + (i - 1 - esPre.length) := by
        rw [vLCtxInstEntries_len]; omega
      rw [hi1, vLCtxLookupBVar_skip_prefix] at hlu; simp only [vLCtxLookupBVar] at hlu
      cases hm : vLCtxLookupBVar esTail (i - 1 - esPre.length) with
      | none => rw [hm] at hlu; cases hlu
      | some r =>
        rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        apply TrExprS.bvar
        rw [VLCtx.lookupBVar, hi2, vLCtxLookupBVar_skip_prefix, hm, Option.map_some,
          Option.some.injEq, vLCtxInstEntries_vlam, VExpr.liftN_liftN_same, Nat.add_comm 1,
          VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre) (Nat.zero_le _) (by omega)]

private theorem vLCtxInstEntries_none (a' : VExpr) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxInstEntries a' es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem vLCtxLookupFVar_inst_lam (esPre esTail : List (Option LkName × VLocalDecl))
    (A' a' : VExpr) (id : LkName) {e' : VExpr} (hnone : ∀ y ∈ esPre, y.1 = none)
    (h : vLCtxLookupFVar (esPre ++ (none, .vlam A') :: esTail) id = some e') :
    vLCtxLookupFVar (vLCtxInstEntries a' esPre ++ esTail) id =
      some (e'.inst a' (vlamCount esPre)) := by
  rw [vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at h
  simp only [vLCtxLookupFVar] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxInstEntries_none a' hnone), hm,
      Option.map_some, Option.some.injEq, vLCtxInstEntries_vlam, VExpr.liftN_liftN_same,
      Nat.add_comm 1, VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega)]

private theorem lkExprFVarsDisj_nil (e : LkExpr) : LkExprFVarsDisj [] e := by
  induction e with
  | fvar _ => intro _ hm; cases hm
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private theorem lkExprFVarsDisj_cons_none {d : VLocalDecl} {es : List (Option LkName × VLocalDecl)}
    {e : LkExpr} (h : LkExprFVarsDisj es e) : LkExprFVarsDisj ((none, d) :: es) e := by
  induction e with
  | fvar _ =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · intro hc; cases hc
    · exact h x hx'
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih h
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private theorem trExprS_inst1_lam_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) {esTail : List (Option LkName × VLocalDecl)} {aE : LkExpr} {A' a' : VExpr}
    (htrA : TrExprS env lkenv lps ⟨esTail⟩ aE a')
    (haT : env.HasType lps.length (vLCtxToVCtx esTail) a' A')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps Δ e e') :
    ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ (none, .vlam A') :: esTail⟩ →
      LkExprFVarsDisj (vLCtxInstEntries a' esPre) aE →
      TrExprS env lkenv lps ⟨vLCtxInstEntries a' esPre ++ esTail⟩
        (e.instantiatePure esPre.length [aE] false) (e'.inst a' (vlamCount esPre)) := by
  induction htr with
  | bvar hlu =>
    intro esPre _ hΔ hd; subst hΔ; exact vLCtxLookupBVar_inst_lam hcl esPre esTail htrA hd hlu
  | fvar hlu =>
    intro esPre hn hΔ _; subst hΔ
    exact .fvar (vLCtxLookupFVar_inst_lam esPre esTail A' a' _ hn hlu)
  | sort hu => intro _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro esPre hn hΔ hd; rw [instP_app]; exact .app (ihf esPre hn hΔ hd) (iha esPre hn hΔ hd)
  | lam _ _ iht ihb =>
    intro esPre hn hΔ hd; rw [instP_lam]
    exact .lam (iht esPre hn hΔ hd)
      (ihb ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_none hd))
  | forallE _ _ iht ihb =>
    intro esPre hn hΔ hd; rw [instP_forallE]
    exact .forallE (iht esPre hn hΔ hd)
      (ihb ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_none hd))
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    intro esPre hn hΔ hd; subst hΔ; rw [instP_letE]
    have hs := ctxSubst_vLCtxInstEntries esPre esTail haT
    exact .letE (iht esPre hn rfl hd) (ihv esPre hn rfl hd) (htyT.subst hcl hs) (hvalT.subst hcl hs)
      (ihb ((none, .vlet _ _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        rfl (lkExprFVarsDisj_cons_none hd))
  | lit => intro _ _ _ _; rw [vExpr_inst_trLit]; exact .lit
  | mdata _ ih => intro esPre hn hΔ hd; rw [instP_mdata]; exact .mdata (ih esPre hn hΔ hd)
  | proj _ heT htrP ih =>
    intro esPre hn hΔ hd; subst hΔ; rw [instP_proj]
    have hs := ctxSubst_vLCtxInstEntries esPre esTail haT
    exact .proj (ih esPre hn rfl hd) (heT.subst hcl hs) (trProj_inst hcl hs htrP)

public section

/-- Exact `instantiate1` commutation for `lam` / `forallE` binders (`body[a/0] ↦ B'.inst a' 0`). -/
theorem trExprS_instantiate1_lam {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {bodyE aE : LkExpr} {A' B' a' : VExpr} (hcl : env.Closed)
    (hbody : TrExprS env lkenv lps (Δ.pushLam none A') bodyE B')
    (htrA : TrExprS env lkenv lps Δ aE a') (haT : env.HasType lps.length Δ.toVCtx a' A') :
    TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 [aE] false) (B'.inst a' 0) :=
  trExprS_inst1_lam_aux hcl htrA haT hbody [] (fun _ h => nomatch h) (by cases Δ; rfl)
    (lkExprFVarsDisj_nil aE)

end

private theorem vLCtxToVCtx_drop_let (esPre esTail : List (Option LkName × VLocalDecl))
    (ty' val' : VExpr) :
    vLCtxToVCtx (esPre ++ (none, .vlet ty' val') :: esTail) = vLCtxToVCtx (esPre ++ esTail) := by
  rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; rfl

private theorem vLCtxLookupFVar_drop_let (esPre esTail : List (Option LkName × VLocalDecl))
    (ty' val' : VExpr) (id : LkName) :
    vLCtxLookupFVar (esPre ++ (none, .vlet ty' val') :: esTail) id =
      vLCtxLookupFVar (esPre ++ esTail) id := by
  induction esPre with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨fv?, d⟩; cases d <;> cases fv? <;> simp [vLCtxLookupFVar, ih]

private theorem vLCtxLookupBVar_inst_let {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) (esPre esTail : List (Option LkName × VLocalDecl))
    {ty' val' : VExpr} {valE : LkExpr} (htrV : TrExprS env lkenv lps ⟨esTail⟩ valE val')
    (hdisj : LkExprFVarsDisj esPre valE) {i : Nat} {e' : VExpr}
    (hlu : vLCtxLookupBVar (esPre ++ (none, .vlet ty' val') :: esTail) i = some e') :
    TrExprS env lkenv lps ⟨esPre ++ esTail⟩
      ((LkExpr.bvar i).instantiatePure esPre.length [valE] false) e' := by
  by_cases hlt : i < esPre.length
  · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
    rw [vLCtxLookupBVar_prefix_lt esPre ((none, .vlet ty' val') :: esTail) esTail hlt] at hlu
    exact .bvar hlu
  · by_cases heq : i = esPre.length
    · subst heq
      have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlet ty' val') :: esTail) 0
      simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some] at h0
      rw [h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
      have hlift := trExprS_liftLooseBVars_prefix (esMid := esPre) hcl htrV hdisj
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      by_cases h0p : esPre.length = 0
      · rw [ite_eq_left h0p]; rw [h0p, liftB_zero] at hlift; exact hlift
      · rw [ite_eq_right h0p]; exact hlift
    · have hrel : ¬ (i - esPre.length < 1) := by omega
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
        List.length_singleton, hrel]
      rw [show i = esPre.length + ((i - 1 - esPre.length) + 1) by omega,
        vLCtxLookupBVar_skip_prefix] at hlu
      simp only [vLCtxLookupBVar] at hlu
      exact .bvar (by
        rw [VLCtx.lookupBVar, show i - 1 = esPre.length + (i - 1 - esPre.length) by omega,
          vLCtxLookupBVar_skip_prefix]; exact hlu)

private theorem trExprS_inst1_let_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) {esTail : List (Option LkName × VLocalDecl)} {valE : LkExpr}
    {ty' val' : VExpr} (htrV : TrExprS env lkenv lps ⟨esTail⟩ valE val')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps Δ e e') :
    ∀ (esPre : List (Option LkName × VLocalDecl)),
      Δ = ⟨esPre ++ (none, .vlet ty' val') :: esTail⟩ → LkExprFVarsDisj esPre valE →
      TrExprS env lkenv lps ⟨esPre ++ esTail⟩
        (e.instantiatePure esPre.length [valE] false) e' := by
  induction htr with
  | bvar hlu =>
    intro esPre hΔ hd; subst hΔ; exact vLCtxLookupBVar_inst_let hcl esPre esTail htrV hd hlu
  | fvar hlu =>
    intro esPre hΔ _; subst hΔ
    rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
  | sort hu => intro _ _ _; exact .sort hu
  | const hus => intro _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro esPre hΔ hd; rw [instP_app]; exact .app (ihf esPre hΔ hd) (iha esPre hΔ hd)
  | lam _ _ iht ihb =>
    intro esPre hΔ hd; rw [instP_lam]
    exact .lam (iht esPre hΔ hd)
      (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_none hd))
  | forallE _ _ iht ihb =>
    intro esPre hΔ hd; rw [instP_forallE]
    exact .forallE (iht esPre hΔ hd)
      (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_none hd))
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    intro esPre hΔ hd; subst hΔ; rw [instP_letE]
    simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
    exact .letE (iht esPre rfl hd) (ihv esPre rfl hd) htyT hvalT
      (ihb ((none, .vlet _ _) :: esPre) rfl (lkExprFVarsDisj_cons_none hd))
  | lit => intro _ _ _; exact .lit
  | mdata _ ih => intro esPre hΔ hd; rw [instP_mdata]; exact .mdata (ih esPre hΔ hd)
  | proj _ heT htrP ih =>
    intro esPre hΔ hd; subst hΔ; rw [instP_proj]
    simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at heT htrP
    exact .proj (ih esPre rfl hd) heT htrP

public section

/-- Exact `instantiate1` commutation for `letE` binders (`body[val/0] ↦ e'`). -/
theorem trExprS_instantiate1_let {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {bodyE valE : LkExpr} {ty' val' e' : VExpr} (hcl : env.Closed)
    (hbody : TrExprS env lkenv lps (Δ.pushLet none ty' val') bodyE e')
    (htrV : TrExprS env lkenv lps Δ valE val') :
    TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 [valE] false) e' :=
  trExprS_inst1_let_aux hcl htrV hbody [] (by cases Δ; rfl) (lkExprFVarsDisj_nil valE)

end

/-! ### `trExprS_instantiateLParamsRaw` (Universe-Level Instantiation + Weakening) -/

private def vLCtxMapInstL (us' : List VLevel) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest => (fv?, .vlam (ty.instL us')) :: vLCtxMapInstL us' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.instL us') (val.instL us')) :: vLCtxMapInstL us' rest

private theorem vLCtxToVCtx_mapInstL (us' : List VLevel) (es : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (vLCtxMapInstL us' es) = (vLCtxToVCtx es).map (VExpr.instL us') := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxMapInstL, vLCtxToVCtx, ih]

private theorem vLCtxLookupBVar_mapInstL_append (us' : List VLevel)
    (es0 esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar es0 i = some e') :
    vLCtxLookupBVar (vLCtxMapInstL us' es0 ++ esTail) i = some (e'.instL us') := by
  induction es0 generalizing i e' with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstL, vLCtxLookupBVar, VExpr.instL]
      | succ j =>
        simp only [vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar rest j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp [vLCtxMapInstL, vLCtxLookupBVar, ih j r hm, VExpr.instL_liftN]
    | vlet _ _ =>
      cases i with
      | zero => simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstL, vLCtxLookupBVar]
      | succ j => simp only [vLCtxLookupBVar] at h; exact ih j e' h

public section

/-- Projection non-collapsing safety under universe-level instantiation `us'`. -/
@[expose] def TrProjInstLSafe (env : SpecVEnv) (lkenv : LkEnv) (U U' : Nat) (us' : List VLevel) :
    Prop :=
  ∀ {Γ sn idx e' eTy projE projTy},
    TrProj env lkenv U Γ sn idx e' eTy projE projTy →
    TrProj env lkenv U' (Γ.map (VExpr.instL us')) sn idx (e'.instL us') (eTy.instL us')
      (projE.instL us') (projTy.instL us')

theorem trProj_instL_of_noCollapse {env : SpecVEnv} {lkenv : LkEnv} {U U' : Nat} {Γ : List VExpr}
    {us' : List VLevel} {sn : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hwf : ∀ l ∈ us', l.WF U') (h : TrProj env lkenv U Γ sn idx e' eTy projE projTy)
    (hnc : ∀ (iv : LkInductiveVal) (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant)
        (ls : List VLevel) (params idxs : List VExpr) (uTy : VLevel) (rF : VExpr),
      lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
      lkenv.find? cNm = some (.ctorInfo cv) →
      env.IsDefEq U Γ eTy (VExpr.apps (.const (lkNameToVName sn) ls) (params ++ idxs))
        (.sort uTy) →
      TrProjPeelParams env U Γ (cci.type.instL ls) params rF →
      (uTy.inst us').IsZero → uTy.IsZero) :
    TrProj env lkenv U' (Γ.map (VExpr.instL us')) sn idx (e'.instL us') (eTy.instL us')
      (projE.instL us') (projTy.instL us') := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, _, hpl, hil, hdeq, hpeel, hfields⟩
  refine ⟨iv, cNm, cv, cci, ls.map (VLevel.inst us'), params.map (VExpr.instL us'),
    idxs.map (VExpr.instL us'), uTy.inst us', rF.instL us',
    hfi, hct, hfc, hci, hnp, hidx, hcc, by simp [hlen],
    fun l hl => by obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf l0 hwf,
    by simp [hpl], by simp [hil],
    by simpa [VExpr.instL, VExpr.instL_apps, List.map_append] using hdeq.instL hwf,
    by have hp := trProjPeelParams_instL hwf hpeel; rwa [VExpr.instL_instL] at hp,
    trProjFields_instL hwf (hnc iv cNm cv cci ls params idxs uTy rF hfi hct hfc hdeq hpeel) hfields⟩

end

private theorem trExprS_instL_raw_aux {env : SpecVEnv} {lkenv : LkEnv} {ps lps : List LkName}
    {us : List LkLevel} {us' : List VLevel} {Δtail : VLCtx}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hproj : TrProjInstLSafe env lkenv ps.length lps.length us')
    {Δ0 : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env lkenv ps Δ0 e e') (hnf : Δ0.NoFVars) :
    TrExprS env lkenv lps ⟨vLCtxMapInstL us' Δ0.entries ++ Δtail.entries⟩
      (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have hwf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
  induction htr with
  | bvar hlu => exact .bvar (vLCtxLookupBVar_mapInstL_append us' _ Δtail.entries _ _ hlu)
  | @fvar _ id _ hlu =>
    have hnone := vLCtxLookupFVar_none_of_noFVars (id := id) hnf
    rw [VLCtx.lookupFVar, hnone] at hlu; cases hlu
  | sort hu => exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
  | const hlv => exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
  | app _ _ ihf iha => exact .app (ihf hnf) (iha hnf)
  | lam _ _ iht ihb =>
    exact .lam (iht hnf) (ihb fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hnf x))
  | forallE _ _ iht ihb =>
    exact .forallE (iht hnf) (ihb fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hnf x))
  | @letE Δc _ _ _ _ _ ty' val' _ u' _ _ htyT hvalT _ iht ihv ihb =>
    have ht1 : env.HasType lps.length
        (vLCtxToVCtx (vLCtxMapInstL us' Δc.entries ++ Δtail.entries))
        (ty'.instL us') (.sort (u'.inst us')) := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstL]
      exact vEnv_isDefEq_append_tail (Γtail := Δtail.toVCtx) (htyT.instL hwf)
    have hv1 : env.HasType lps.length
        (vLCtxToVCtx (vLCtxMapInstL us' Δc.entries ++ Δtail.entries))
        (val'.instL us') (ty'.instL us') := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstL]
      exact vEnv_isDefEq_append_tail (Γtail := Δtail.toVCtx) (hvalT.instL hwf)
    exact .letE (iht hnf) (ihv hnf) ht1 hv1
      (ihb fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hnf x))
  | lit => rw [vExpr_instL_trLit]; exact .lit
  | mdata _ ih => exact .mdata (ih hnf)
  | @proj Δc sn idx _ e0' eTy projE projTy _ heT htrP ih =>
    have he1 : env.HasType lps.length
        (vLCtxToVCtx (vLCtxMapInstL us' Δc.entries ++ Δtail.entries))
        (e0'.instL us') (eTy.instL us') := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstL]
      exact vEnv_isDefEq_append_tail (Γtail := Δtail.toVCtx) (heT.instL hwf)
    have hp1 : TrProj env lkenv lps.length
        (vLCtxToVCtx (vLCtxMapInstL us' Δc.entries ++ Δtail.entries)) sn idx
        (e0'.instL us') (eTy.instL us') (projE.instL us') (projTy.instL us') := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstL]
      exact trProj_append_tail (Γtail := Δtail.toVCtx) (hproj htrP)
    exact .proj (ih hnf) he1 hp1

public section

/-- Exact `lkExprInstantiateLParamsRaw` + weakening from `(ps, .empty)` into `(lps, Δ)`. -/
theorem trExprS_instantiateLParamsRaw {env : SpecVEnv} {lkenv : LkEnv} {ps lps : List LkName}
    {us : List LkLevel} {us' : List VLevel} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hproj : TrProjInstLSafe env lkenv ps.length lps.length us')
    (htr : TrExprS env lkenv ps .empty e e') :
    TrExprS env lkenv lps Δ (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have h := trExprS_instL_raw_aux (Δtail := Δ) hlen hus hproj htr (fun _ hm => nomatch hm)
  simpa [VLCtx.empty, vLCtxMapInstL] using h

/-! ### Algebraic `instantiatePure` & `lkApps` Spine Lemmas -/

/-- Left-associated kernel application spine `lkApps f [a_0, ..., a_{n-1}]`. -/
@[expose] def lkApps (f : LkExpr) (args : List LkExpr) : LkExpr :=
  args.foldl LkExpr.app f

theorem lkApps_nil (f : LkExpr) : lkApps f [] = f := rfl

theorem lkApps_append (f : LkExpr) (as bs : List LkExpr) :
    lkApps f (as ++ bs) = lkApps (lkApps f as) bs := by
  simp [lkApps, List.foldl_append]

theorem lkApps_snoc (f : LkExpr) (as : List LkExpr) (a : LkExpr) :
    lkApps f (as ++ [a]) = .app (lkApps f as) a := by rw [lkApps_append]; rfl

theorem trExprS_lkApps_iff {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {f : LkExpr} {args : List LkExpr} {e' : VExpr} :
    TrExprS env lkenv lps Δ (lkApps f args) e' ↔
      ∃ f' args', TrExprS env lkenv lps Δ f f' ∧
        ListRel (TrExprS env lkenv lps Δ) args args' ∧ e' = VExpr.apps f' args' := by
  induction args generalizing f with
  | nil =>
    constructor
    · intro h; exact ⟨e', [], h, .nil, rfl⟩
    · rintro ⟨_, _, hf, hfa, rfl⟩; cases hfa; exact hf
  | cons a rest ih =>
    constructor
    · intro h
      obtain ⟨fa', rest', hfa, hrel, rfl⟩ := ih.mp h
      cases hfa with | app hf ha => exact ⟨_, _ :: rest', hf, .cons ha hrel, rfl⟩
    · rintro ⟨f', args', hf, hrel, rfl⟩
      cases hrel with | cons ha hrel' => exact ih.mpr ⟨.app f' _, _, .app hf ha, hrel', rfl⟩

theorem lkExpr_instantiatePure_nil (e : LkExpr) (off : Nat) (rev : Bool) :
    e.instantiatePure off [] rev = e := by unfold LkExpr.instantiatePure; rfl

theorem lkExpr_instantiatePure_singleton_rev (e : LkExpr) (off : Nat) (a : LkExpr) :
    e.instantiatePure off [a] true = e.instantiatePure off [a] false := by
  induction e generalizing off with
  | bvar i =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton]
    by_cases h1 : i < off
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i - off < 1
      · simp [show i - off = 0 by omega]
      · simp [h2]
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [LkExpr.instantiatePure, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 => simp [LkExpr.instantiatePure, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => simp [LkExpr.instantiatePure, ih]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl

end

private theorem lkExpr_inst1_liftB (v a : LkExpr) (off : Nat) :
    (v.liftLooseBVarsPure 0 (off + 1)).instantiatePure off [a] false =
      if off = 0 then v else v.liftLooseBVarsPure 0 off := by
  have aux : ∀ (e : LkExpr) (s off : Nat), s ≤ off →
      (e.liftLooseBVarsPure s (off - s + 1)).instantiatePure off [a] false =
        e.liftLooseBVarsPure s (off - s) := by
    intro e; induction e with
    | bvar i =>
      intro s off hle; have hne1 : off - s + 1 ≠ 0 := Nat.succ_ne_zero _
      unfold LkExpr.liftLooseBVarsPure; rw [ite_eq_right hne1]; dsimp only
      by_cases hsi : s ≤ i
      · rw [ite_eq_left hsi]
        have h1 : ¬ (i + (off - s + 1) < off) := by omega
        have h2 : ¬ (i + (off - s + 1) - off < 1) := by omega
        have h3 : i + (off - s + 1) - 1 = i + (off - s) := by omega
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          h1, List.length_singleton, h2, h3]
        by_cases h0 : off - s = 0
        · rw [ite_eq_left h0, h0, Nat.add_zero]
        · rw [ite_eq_right h0, ite_eq_left hsi]
      · rw [ite_eq_right hsi]
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          show i < off by omega]
        by_cases h0 : off - s = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right hsi]
    | app _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_app, instP_app, liftB_app, ih1 s off hle, ih2 s off hle]
    | lam _ _ _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_lam, instP_lam, liftB_lam, ih1 s off hle]
      have h2 := ih2 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h2; rw [h2]
    | forallE _ _ _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_forallE, instP_forallE, liftB_forallE, ih1 s off hle]
      have h2 := ih2 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h2; rw [h2]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      intro s off hle; rw [liftB_letE, instP_letE, liftB_letE, ih1 s off hle, ih2 s off hle]
      have h3 := ih3 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h3; rw [h3]
    | mdata _ _ ih => intro s off hle; rw [liftB_mdata, instP_mdata, liftB_mdata, ih s off hle]
    | proj _ _ _ ih => intro s off hle; rw [liftB_proj, instP_proj, liftB_proj, ih s off hle]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro s off _
      by_cases h0 : off - s = 0 <;> simp [LkExpr.liftLooseBVarsPure, h0, LkExpr.instantiatePure]
  have h := aux v 0 off (Nat.zero_le off); simp only [Nat.sub_zero] at h
  by_cases h0 : off = 0
  · subst h0; rw [ite_eq_left rfl]; simpa [liftB_zero] using h
  · rw [ite_eq_right h0]; exact h

public section

/-- Exact algebraic spine-instantiation identity powering `lean__tc_infer_app` (`io = true`). -/
theorem lkExpr_instantiatePure_rev_snoc (e : LkExpr) (off : Nat) (s : List LkExpr) (a : LkExpr) :
    (e.instantiatePure (off + 1) s true).instantiatePure off [a] false =
      e.instantiatePure off (s ++ [a]) true := by
  by_cases hs : s.isEmpty = true
  · rw [List.isEmpty_iff.mp hs, lkExpr_instantiatePure_nil, List.nil_append,
      lkExpr_instantiatePure_singleton_rev]
  · have hne : (s ++ [a]).isEmpty = false := by simp
    induction e generalizing off with
    | bvar i =>
      simp only [LkExpr.instantiatePure, hs, hne, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_singleton]
      by_cases h1 : i < off
      · simp [h1, show i < off + 1 by omega, LkExpr.instantiatePure]
      · by_cases h2 : i = off
        · subst h2
          simp [show i < i + 1 by omega, Nat.lt_irrefl, LkExpr.instantiatePure, List.getD]
        · have h1' : ¬ (i < off + 1) := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases hrel1 : i - (off + 1) < s.length
          · have hrel2 : i - off < s.length + 1 := by omega
            have hidx : s.length + 1 - 1 - (i - off) = s.length - 1 - (i - (off + 1)) := by omega
            have hget : (s ++ [a]).getD (s.length - 1 - (i - (off + 1))) (.bvar 0) =
                s.getD (s.length - 1 - (i - (off + 1))) (.bvar 0) := by
              have hltS : s.length - 1 - (i - (off + 1)) < s.length := by omega
              simp [List.getD, List.getElem?_append_left hltS]
            simp only [hrel1, hrel2, ↓reduceIte, Nat.succ_ne_zero, hidx, hget]
            exact lkExpr_inst1_liftB _ a off
          · simp [hrel1, show ¬ (i - off < s.length + 1) by omega, LkExpr.instantiatePure,
              show ¬ (i - s.length < off) by omega, show ¬ (i - s.length - off < 1) by omega,
              show i - s.length - 1 = i - (s.length + 1) by omega]
    | app _ _ ih1 ih2 => rw [instP_app, instP_app, instP_app, ih1 off, ih2 off]
    | lam _ _ _ _ ih1 ih2 => rw [instP_lam, instP_lam, instP_lam, ih1 off, ih2 (off + 1)]
    | forallE _ _ _ _ ih1 ih2 =>
      rw [instP_forallE, instP_forallE, instP_forallE, ih1 off, ih2 (off + 1)]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      rw [instP_letE, instP_letE, instP_letE, ih1 off, ih2 off, ih3 (off + 1)]
    | mdata _ _ ih => rw [instP_mdata, instP_mdata, instP_mdata, ih off]
    | proj _ _ _ ih => rw [instP_proj, instP_proj, instP_proj, ih off]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [LkExpr.instantiatePure, hs, hne]

/-! ### Multi-Binder Fresh-`fvar` Opening, Abstraction, & Dead-Let Lowering -/

/-- Check that `fid` does not occur as any `.fvar fid` inside `e`. -/
@[expose] def lkExprNoFVar (fid : LkName) : LkExpr → Prop
  | .fvar id => id ≠ fid
  | .app f a => lkExprNoFVar fid f ∧ lkExprNoFVar fid a
  | .lam _ t b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid b
  | .forallE _ t b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid b
  | .letE _ t v b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid v ∧ lkExprNoFVar fid b
  | .mdata _ e' => lkExprNoFVar fid e'
  | .proj _ _ e' => lkExprNoFVar fid e'
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True

/-- Named `VLCtx` binder slice from outermost-first `bs`. -/
@[expose] def vLCtxOfBinders (bs : List (LkName × VLocalDecl)) :
    List (Option LkName × VLocalDecl) :=
  bs.reverse.map fun p => (some p.1, p.2)

/-- Anonymous counterpart of `vLCtxOfBinders bs`. -/
@[expose] def vLCtxAnonOfBinders (bs : List (LkName × VLocalDecl)) :
    List (Option LkName × VLocalDecl) :=
  bs.reverse.map fun p => (none, p.2)

theorem vLCtxToVCtx_ofBinders (bs : List (LkName × VLocalDecl)) :
    vLCtxToVCtx (vLCtxOfBinders bs) = vLCtxToVCtx (vLCtxAnonOfBinders bs) := by
  unfold vLCtxOfBinders vLCtxAnonOfBinders; generalize bs.reverse = bsR
  induction bsR with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

end

private theorem vLCtxLookupFVar_ofBinders_eq_bvar (esTail : List (Option LkName × VLocalDecl)) :
    ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ esTail) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ esTail) rel
  | [], _, _, hrel => absurd hrel (Nat.not_lt_zero _)
  | (fid, d) :: rest, hnd, rel, hrel => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases rel with
    | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
    | succ j =>
      have hj := Nat.lt_of_succ_lt_succ hrel
      have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
        (fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
      have ih := vLCtxLookupFVar_ofBinders_eq_bvar esTail rest hnd.2 j hj
      cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, ih]

private theorem vLCtxLookupFVar_ofBinders_other (esTail : List (Option LkName × VLocalDecl))
    (bs : List (LkName × VLocalDecl)) (id : LkName) (hnot : ∀ p ∈ bs, p.1 ≠ id) :
    vLCtxLookupFVar (vLCtxOfBinders bs ++ esTail) id =
      vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ esTail) id := by
  unfold vLCtxOfBinders vLCtxAnonOfBinders
  have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
  generalize bs.reverse = bsR at hnotR ⊢
  induction bsR with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨fid, d⟩
    have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
    have hr := ih (fun x hx => hnotR x (List.mem_cons_of_mem _ hx))
    cases d <;> simp [vLCtxLookupFVar, hne, hr]

private theorem lkExpr_liftB_fvar (id : LkName) (s d : Nat) :
    (LkExpr.fvar id).liftLooseBVarsPure s d = .fvar id := by
  unfold LkExpr.liftLooseBVarsPure; split <;> rfl

private theorem nodup_reverse {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | a :: xs, h => by
    simp only [List.nodup_cons] at h; rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse h.2, by simp, ?_⟩
    intro x hx y hy heq
    have hya : y = a := List.mem_singleton.mp hy
    subst heq; subst hya; exact h.1 (List.mem_reverse.mp hx)

public section

/-- Multi-binder `instantiate_rev` soundness for `infer_{lambda,pi,let}`. -/
theorem trExprS_instantiateRev_fvars {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 e)
    (hbvr : e.structLooseBVarRange ≤ bs.length)
    (htr : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprS env lkenv lps ⟨vLCtxOfBinders bs ++ Δ.entries⟩
      (e.instantiatePure 0 (bs.map (fun p => LkExpr.fvar p.1)) true) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact nodup_reverse hnd
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ →
        (∀ p ∈ bs, lkExprNoFVar p.1 x) → x.structLooseBVarRange ≤ esPre.length + bs.length →
        TrExprS env lkenv lps ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩
          (x.instantiatePure esPre.length fvs true) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hnone hΔ _ hb; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.instantiatePure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprS.bvar hlu
      · unfold LkExpr.instantiatePure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hlt : i < esPre.length
        · rw [ite_eq_left hlt]; rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxAnonOfBinders bs ++ Δ.entries)
            (vLCtxOfBinders bs ++ Δ.entries) hlt] at hlu
          exact .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
        · rw [ite_eq_right hlt]
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hrel : i - esPre.length < fvs.length := by
            have : i + 1 ≤ esPre.length + bs.length := hb; omega
          rw [ite_eq_left hrel]; simp only [↓reduceIte]
          have hidxLt : bs.length - 1 - (i - esPre.length) < bs.length := by omega
          have hget : fvs.getD (fvs.length - 1 - (i - esPre.length)) (.bvar 0) =
              .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            simp only [fvs, hfl, List.getD, List.getElem?_map,
              List.getElem?_eq_getElem hidxLt, Option.map_some, Option.getD_some,
              List.getElem_reverse]
          rw [hget]
          have hlfv : (if esPre.length = 0 then
              LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1
            else (LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1).liftLooseBVarsPure
              0 esPre.length) = .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            split <;> simp [lkExpr_liftB_fvar]
          rw [hlfv]; apply TrExprS.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            vLCtxOfBinders, vLCtxLookupFVar_ofBinders_eq_bvar Δ.entries bs.reverse hndR
              (i - esPre.length) (by simp; omega)]
          rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [← show esPre.length + (i - esPre.length) = i by omega,
            vLCtxLookupBVar_skip_prefix esPre] at hlu
          exact hlu
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ hfr _; subst hΔ
      have hsame : vLCtxLookupFVar (esPre ++ vLCtxOfBinders bs ++ Δ.entries) id =
          vLCtxLookupFVar (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) id := by
        rw [List.append_assoc, List.append_assoc,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          vLCtxLookupFVar_ofBinders_other Δ.entries bs id (fun p hp => Ne.symm (hfr p hp))]
      have hres : TrExprS env lkenv lps ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ (.fvar id) x' :=
        .fvar (by rw [VLCtx.lookupFVar, hsame]; exact hlu)
      unfold LkExpr.instantiatePure; split <;> exact hres
    | sort hu => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .sort hu
    | const hus => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_app]
      exact .app (ihf esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (iha esPre hnone hΔ (fun p hp => (hfr p hp).2) hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_lam]
      exact .lam (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_forallE]
      exact .forallE (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl (fun p hp => (hfr p hp).1) hb.1.1)
        (ihv esPre hnone rfl (fun p hp => (hfr p hp).2.1) hb.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (fun p hp => (hfr p hp).2.2) (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .lit
    | mdata _ ih =>
      intro esPre hnone hΔ hfr hb; rw [instP_mdata]; exact .mdata (ih esPre hnone hΔ hfr hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hfr hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl hfresh (by simpa using hbvr)

end

private theorem lkAbstractScan_fvars_some (off n : Nat) (id : LkName) :
    ∀ (bs : List (LkName × VLocalDecl)) (i : Nat),
      (bs.map Prod.fst).Nodup → i + bs.length = n →
      ∀ (j : Nat) (hj : j < bs.length), bs[j].1 = id →
        lkAbstractScan off n (.fvar id) (bs.map fun p => LkExpr.fvar p.1) i =
          some (off + n - (i + j) - 1)
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | (fid, _) :: rest, i, hnd, hlen, j, hj, hEq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hEq; subst hEq
      have hnone : lkAbstractScan off n (.fvar fid) (rest.map fun p => LkExpr.fvar p.1) (i + 1) =
          none := by
        have hnot : fid ∉ rest.map Prod.fst := hnd.1
        clear hlen hj hnd; generalize i + 1 = k
        induction rest generalizing k with
        | nil => rfl
        | cons q _ ihq =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
      simp [lkAbstractScan, hnone]
    | succ k =>
      simp only [List.getElem_cons_succ] at hEq
      have hrec := lkAbstractScan_fvars_some off n id rest (i + 1) hnd.2 (by simp at hlen; omega)
        k (Nat.lt_of_succ_lt_succ hj) hEq
      simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]

private theorem lkAbstractScan_fvars_none (off n : Nat) (id : LkName) :
    ∀ (bs : List (LkName × VLocalDecl)) (i : Nat), (∀ p ∈ bs, p.1 ≠ id) →
      lkAbstractScan off n (.fvar id) (bs.map fun p => LkExpr.fvar p.1) i = none
  | [], _, _ => rfl
  | (fid, _) :: rest, i, hnot => by
    have hbf : (id == fid) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (hnot (fid, _) List.mem_cons_self))
    simp [lkAbstractScan, lkAbstractScan_fvars_none off n id rest (i + 1)
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]

public section

/-- Multi-binder `abstract` soundness (powering `lk_lctx_mk_pi` in `infer_lambda`/`infer_let`). -/
theorem trExprS_abstract_fvars {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps ⟨vLCtxOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩
      (e.abstractPure 0 (bs.map (fun p => LkExpr.fvar p.1))) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact nodup_reverse hnd
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ → x.structLooseBVarRange ≤ esPre.length →
        TrExprS env lkenv lps ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (x.abstractPure esPre.length fvs) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre _ hΔ hb; subst hΔ
      rw [VLCtx.lookupBVar, List.append_assoc] at hlu
      rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxOfBinders bs ++ Δ.entries)
        (vLCtxAnonOfBinders bs ++ Δ.entries) hb] at hlu
      have hres : TrExprS env lkenv lps ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (.bvar i) x' := .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
      unfold LkExpr.abstractPure; split <;> exact hres
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ _; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.abstractPure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprS.fvar hlu
      · unfold LkExpr.abstractPure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hmem : id ∈ bs.map Prod.fst
        · obtain ⟨⟨p1, p2⟩, hp, hpid⟩ := List.mem_map.mp hmem
          dsimp only at hpid; subst hpid
          obtain ⟨j, hjB, hEq⟩ := List.mem_iff_getElem.mp hp
          have hEqB : bs[j].1 = p1 := by rw [hEq]
          rw [lkAbstractScan_fvars_some esPre.length fvs.length p1 bs 0 hnd (by simp [fvs])
            j hjB hEqB]; dsimp only
          apply TrExprS.bvar
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hidxEq : esPre.length + fvs.length - (0 + j) - 1 =
              esPre.length + (bs.length - 1 - j) := by rw [hfl]; omega
          rw [hidxEq, VLCtx.lookupBVar, List.append_assoc, vLCtxLookupBVar_skip_prefix esPre]
          have hrelLt : bs.length - 1 - j < bs.reverse.length := by simp; omega
          have hrevEq : (bs.reverse[bs.length - 1 - j]'hrelLt).1 = p1 := by
            simp only [List.getElem_reverse,
              show bs.length - 1 - (bs.length - 1 - j) = j by omega, hEqB]
          have hfv := vLCtxLookupFVar_ofBinders_eq_bvar Δ.entries bs.reverse hndR
            (bs.length - 1 - j) hrelLt
          rw [hrevEq] at hfv
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          rw [vLCtxAnonOfBinders, ← hfv]; exact hlu
        · have hnot : ∀ p ∈ bs, p.1 ≠ id := fun p hp heq =>
            hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
          rw [lkAbstractScan_fvars_none esPre.length fvs.length id bs 0 hnot]; dsimp only
          apply TrExprS.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            ← vLCtxLookupFVar_ofBinders_other Δ.entries bs id hnot]
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          exact hlu
    | sort hu => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .sort hu
    | const hus => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_app]; exact .app (ihf esPre hnone hΔ hb.1) (iha esPre hnone hΔ hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_lam]
      exact .lam (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_forallE]
      exact .forallE (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl hb.1.1) (ihv esPre hnone rfl hb.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .lit
    | mdata _ ih => intro esPre hnone hΔ hb; rw [absP_mdata]; exact .mdata (ih esPre hnone hΔ hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl (by omega)

/-- Dead-let lowering (`lk_lctx_mk_pi` with `remove_dead_let = 1`). -/
theorem trExprS_lowerLooseBVars_deadLet {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {ty' val' e' : VExpr} {e : LkExpr} (hnb : e.hasLooseBVar 0 = false)
    (htr : TrExprS env lkenv lps (Δ.pushLet none ty' val') e e') :
    TrExprS env lkenv lps Δ (e.lowerLooseBVarsPure 1 1) e' := by
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨esPre ++ (none, .vlet ty' val') :: Δ.entries⟩ →
        x.hasLooseBVar esPre.length = false →
        TrExprS env lkenv lps ⟨esPre ++ Δ.entries⟩
          (x.lowerLooseBVarsPure (esPre.length + 1) 1) x' := by
    have hc : ∀ n : Nat, ¬ ((1 : Nat) = 0 ∨ n + 1 < 1) := fun _ => by omega
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, beq_eq_false_iff_ne] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; dsimp only
      by_cases hle : esPre.length + 1 ≤ i
      · rw [ite_eq_left hle]; apply TrExprS.bvar
        rw [VLCtx.lookupBVar, show i - 1 = esPre.length + ((i - 1) - esPre.length) by omega,
          vLCtxLookupBVar_skip_prefix esPre]
        rw [VLCtx.lookupBVar, show i = esPre.length + ((i - 1) - esPre.length + 1) by omega,
          vLCtxLookupBVar_skip_prefix esPre] at hlu
        simpa [vLCtxLookupBVar] using hlu
      · rw [ite_eq_right hle]
        rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt esPre
          ((none, .vlet ty' val') :: Δ.entries) Δ.entries (by omega)] at hlu
        exact .bvar hlu
    | fvar hlu =>
      intro esPre hΔ _; subst hΔ; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
    | sort hu =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .sort hu
    | const hus =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .const hus
    | app _ _ ihf iha =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .app (ihf esPre hΔ hnb0.1) (iha esPre hΔ hnb0.2)
    | lam _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .lam (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | forallE _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .forallE (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .letE (iht esPre rfl hnb0.1.1) (ihv esPre rfl hnb0.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre) rfl hnb0.2)
    | lit => intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .lit
    | mdata _ ih =>
      intro esPre hΔ hnb0; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .mdata (ih esPre hΔ hnb0)
    | proj _ heT htrP ih =>
      intro esPre hΔ hnb0; subst hΔ; simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at heT htrP
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .proj (ih esPre rfl hnb0) heT htrP
  exact haux htr [] (by cases Δ; rfl) hnb

/-- If `e.structLooseBVarRange ≤ off`, `instantiatePure off subst rev` is the identity on `e`. -/
theorem lkExpr_instantiatePure_of_bvr_le {e : LkExpr} {off : Nat} {subst : List LkExpr}
    {rev : Bool} (hb : e.structLooseBVarRange ≤ off) :
    e.instantiatePure off subst rev = e := by
  by_cases hs : subst.isEmpty = true
  · unfold LkExpr.instantiatePure; rw [ite_eq_left hs]
  · induction e generalizing off with
    | bvar idx =>
      have hlt : idx < off := hb
      unfold LkExpr.instantiatePure; rw [ite_eq_right hs]; dsimp only; rw [ite_eq_left hlt]
    | app _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_app, ih1 hb.1, ih2 hb.2]
    | lam _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_lam, ih1 hb.1, ih2 (by omega)]
    | forallE _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_forallE, ih1 hb.1, ih2 (by omega)]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_letE, ih1 hb.1.1, ih2 hb.1.2, ih3 (by omega)]
    | mdata _ _ ih => rw [instP_mdata, ih hb]
    | proj _ _ _ ih => rw [instP_proj, ih hb]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.instantiatePure; rw [ite_eq_right hs]

/-- For `infer_proj` non-dependent step: if `bodyE.structLooseBVarRange = 0`, `bodyE` translates
in `Δ` directly to `B'.inst projCur 0`! -/
theorem trExprS_noLooseBVar0_inst_eq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {A' B' projCur : VExpr} {bodyE projE : LkExpr}
    (hcl : env.Closed) (hb0 : bodyE.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A') bodyE B')
    (htrP : TrExprS env lkenv lps Δ projE projCur)
    (hPT : env.HasType lps.length Δ.toVCtx projCur A') :
    TrExprS env lkenv lps Δ bodyE (B'.inst projCur 0) := by
  have h1 := trExprS_instantiate1_lam hcl htr htrP hPT
  rwa [lkExpr_instantiatePure_of_bvr_le (by omega)] at h1

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 ListRel
#assert_std3 listRel_length
#assert_std3 listRel_refl
#assert_std3 listRel_trans
#assert_std3 listRel_getElem
#assert_std3 lkLevelSubstParamsRaw
#assert_std3 lkExprInstantiateLParamsRaw
#assert_std3 LkLevelEquivIn
#assert_std3 lkLevelEquivIn_refl
#assert_std3 lkLevelEquivIn_trans
#assert_std3 LkExprLevelEquiv
#assert_std3 lkExprLevelEquiv_refl
#assert_std3 lkExprLevelEquiv_trans
#assert_std3 lkExprLevelEquiv_mdataDepth
#assert_std3 lkLevel_substParams_eval_eq_raw
#assert_std3 lkLevelToVLevel_substParamsRaw
#assert_std3 lkLevelsToVLevels_map_substParamsRaw
#assert_std3 lkLevelsToVLevels_of_forall
#assert_std3 lkLevelToVLevel_eval_equiv
#assert_std3 LkExprLevelsValid
#assert_std3 trExprS_levelsValid
#assert_std3 lkExpr_instantiateLParamsPure_levelEquiv_raw
#assert_std3 vExpr_inst_of_hasBVar_false
#assert_std3 vEnv_isDefEq_append_tail
#assert_std3 vlamCount
#assert_std3 vLCtxToVCtx_append
#assert_std3 LkExprFVarsDisj
#assert_std3 trExprS_liftLooseBVars_prefix
#assert_std3 trExprS_instantiate1_lam
#assert_std3 trExprS_instantiate1_let
#assert_std3 TrProjInstLSafe
#assert_std3 trProj_instL_of_noCollapse
#assert_std3 trExprS_instantiateLParamsRaw
#assert_std3 lkApps
#assert_std3 lkApps_nil
#assert_std3 lkApps_append
#assert_std3 lkApps_snoc
#assert_std3 trExprS_lkApps_iff
#assert_std3 lkExpr_instantiatePure_nil
#assert_std3 lkExpr_instantiatePure_singleton_rev
#assert_std3 lkExpr_instantiatePure_rev_snoc
#assert_std3 lkExprNoFVar
#assert_std3 vLCtxOfBinders
#assert_std3 vLCtxAnonOfBinders
#assert_std3 vLCtxToVCtx_ofBinders
#assert_std3 trExprS_instantiateRev_fvars
#assert_std3 trExprS_abstract_fvars
#assert_std3 trExprS_lowerLooseBVars_deadLet
#assert_std3 lkExpr_instantiatePure_of_bvr_le
#assert_std3 trExprS_noLooseBVar0_inst_eq

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
