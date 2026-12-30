/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Meta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Relational `instantiate_lparams` Semantics & RepCache
(`SingleFile/UnivV2Tc4Part2PolyRel`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new `structure`/`inductive`/`class`**):

Eliminates `u.IsReduced` / `lkExprLevelsReduced` UNCONDITIONALLY so polymorphic
`lk_expr_instantiate_lparams` applies to **100% of `.l4f`-decoded declarations** (even raw
unreduced `.max`/`.imax` levels from `sfDecodeLevelPure`!):
1. **`v2LevelInstRel` & `v2ExprInstRel`**: exact relational semantics of C0 `lk_level_instantiate`
   and `lk_expr_instantiate_lparams`, preserving `LkLevelNatsBound`, `LkExprNatsBound`,
   `lkMDataDepth`, `LkExprEmptyMData`, `lkExprNoFVar`, `tcNoLitProjMData`, `lkExprLC`,
   `v2Sort6Bound`, AND exact **`LkExprLevelEquiv lps r (lkExprInstantiateLParamsRaw e ps us)`**!
2. **`v2RepCacheWfOn` & `v2RepCacheBuf_le_{init,lookup,destroy,insert}`**: relational
   `LkAlgHeapInvLe` + `LkHeapPin` replacement-cache algebra parameterized by arbitrary
   `Rel : LkExpr → LkExpr → Prop`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Level Core.Expr Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsExpr
open Core.ProofsCoreAlgCommon
open Core.ProofsCoreAlgReplace (lkRepProbeInsert)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Spec Spec.Model
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (rcUnit)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
  liveFootprint_reach)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcInferCoreWpBase (LkExprLevelsValid LkExprLevelEquiv lkLevelSubstParamsRaw
  lkExprInstantiateLParamsRaw lkLevelToVLevel_substParamsRaw)
open UnivAlgExprWpBase (LkPinBase LkHeapPin lkHeapPin_refl lkHeapPin_incAtN)
open UnivAlgExprWpCache (lkRepSlotRc lkRepCacheDestroyExtSpec lkRepCacheInsertRcSpec
  lkRepDestroySlotsExtSpec lkRepInsertAfterGrowRcSpec)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec_pin)
open UnivMpzBoundLeNats (LkLevelNatsBound LkExprNatsBound lkLevelNatsBound_mkMax
  lkLevelNatsBound_mkIMax)
open UnivPolyInstStrictBase (lkLookupParam_mem_p)
open UnivV2TcTriadCloseInv (tcEvalLevel3 tcBound8Expr lkExprNoFVar)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta (v2Sort6Bound)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyRel leaked arch imports: {arch.toList}"

/-! ## 1. Relational Universe-Parameter Instantiation (`0` `IsReduced`!) -/

public section

/-- Exact relational semantics of C0 `lk_level_instantiate` on ALL `LkLevel`s (`0` `IsReduced`!). -/
@[expose] def v2LevelInstRel (ps : List LkName) (vs : List LkLevel) : LkLevel → LkLevel → Prop
  | .zero, r => r = .zero
  | .mvar n, r => r = .mvar n
  | .param n, r =>
      if ps.isEmpty || vs.isEmpty then r = .param n
      else r = (lkLookupParam ps vs n).getD (.param n)
  | .succ u, r =>
      if !u.structHasParam || ps.isEmpty || vs.isEmpty then r = .succ u
      else ∃ ru, v2LevelInstRel ps vs u ru ∧ r = .succ ru
  | .max a b, r =>
      if (!a.structHasParam && !b.structHasParam) || ps.isEmpty || vs.isEmpty then r = .max a b
      else ∃ ra rb, v2LevelInstRel ps vs a ra ∧ v2LevelInstRel ps vs b rb ∧
        (r = LkLevel.mkMax ra rb ∨ (ra = a ∧ rb = b ∧ r = .max a b))
  | .imax a b, r =>
      if (!a.structHasParam && !b.structHasParam) || ps.isEmpty || vs.isEmpty then r = .imax a b
      else ∃ ra rb, v2LevelInstRel ps vs a ra ∧ v2LevelInstRel ps vs b rb ∧
        (r = LkLevel.mkIMax ra rb ∨ (ra = a ∧ rb = b ∧ r = .imax a b))

/-- Pointwise relational universe-parameter substitution on `List LkLevel`. -/
@[expose] def v2LevelListInstRel (ps : List LkName) (vs : List LkLevel) :
    List LkLevel → List LkLevel → Prop
  | [], [] => True
  | u :: us, r :: rs => v2LevelInstRel ps vs u r ∧ v2LevelListInstRel ps vs us rs
  | _, _ => False

/-- Exact relational semantics of C0 `lk_expr_instantiate_lparams`
on ALL `LkExpr`s (`0` `IsReduced`!). -/
@[expose] def v2ExprInstRel (ps : List LkName) (vs : List LkLevel) : LkExpr → LkExpr → Prop
  | .bvar i, r => r = .bvar i
  | .fvar n, r => r = .fvar n
  | .mvar n, r => r = .mvar n
  | .lit l, r => r = .lit l
  | .sort u, r => ∃ ru, v2LevelInstRel ps vs u ru ∧ r = .sort ru
  | .const nm us, r => ∃ rus, v2LevelListInstRel ps vs us rus ∧ r = .const nm rus
  | .app f a, r => ∃ rf ra, v2ExprInstRel ps vs f rf ∧ v2ExprInstRel ps vs a ra ∧ r = .app rf ra
  | .lam nm t b bi, r =>
      ∃ rt rb, v2ExprInstRel ps vs t rt ∧ v2ExprInstRel ps vs b rb ∧ r = .lam nm rt rb bi
  | .forallE nm t b bi, r =>
      ∃ rt rb, v2ExprInstRel ps vs t rt ∧ v2ExprInstRel ps vs b rb ∧ r = .forallE nm rt rb bi
  | .letE nm t v b nd, r =>
      ∃ rt rv rb, v2ExprInstRel ps vs t rt ∧ v2ExprInstRel ps vs v rv ∧
        v2ExprInstRel ps vs b rb ∧ r = .letE nm rt rv rb nd
  | .mdata md c, r => ∃ rc, v2ExprInstRel ps vs c rc ∧ r = .mdata md rc
  | .proj sn idx c, r => ∃ rc, v2ExprInstRel ps vs c rc ∧ r = .proj sn idx rc

theorem v2LevelInstRel_self {ps : List LkName} {vs : List LkLevel} :
    ∀ (u : LkLevel), (u.structHasParam = false ∨ ps = [] ∨ vs = []) →
      v2LevelInstRel ps vs u u
  | .zero, _ => rfl
  | .mvar _, _ => rfl
  | .param _, h => by
    unfold v2LevelInstRel; rcases h with h1 | rfl | rfl
    · simp [LkLevel.structHasParam] at h1
    · simp
    · simp
  | .succ a, h => by
    unfold v2LevelInstRel; rcases h with h1 | rfl | rfl
    · simp [LkLevel.structHasParam] at h1; simp [h1]
    · simp
    · simp
  | .max a b, h => by
    unfold v2LevelInstRel; rcases h with h1 | rfl | rfl
    · simp [LkLevel.structHasParam] at h1; simp [h1.1, h1.2]
    · simp
    · simp
  | .imax a b, h => by
    unfold v2LevelInstRel; rcases h with h1 | rfl | rfl
    · simp [LkLevel.structHasParam] at h1; simp [h1.1, h1.2]
    · simp
    · simp

theorem v2ExprInstRel_self {ps : List LkName} {vs : List LkLevel} :
    ∀ (e : LkExpr), (e.structHasLevelParam = false ∨ ps = [] ∨ vs = []) →
      v2ExprInstRel ps vs e e
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => rfl
  | .sort u, h =>
    ⟨u, v2LevelInstRel_self u (h.imp (fun h1 => by simpa [LkExpr.structHasLevelParam] using h1) id),
     rfl⟩
  | .const nm us, h => by
    refine ⟨us, ?_, rfl⟩
    have haux : ∀ (xs : List LkLevel), (xs.any LkLevel.structHasParam = false ∨ ps = [] ∨ vs = []) →
        v2LevelListInstRel ps vs xs xs := by
      intro xs; induction xs with
      | nil => intro _; trivial
      | cons u rest ih =>
        intro hx; refine ⟨v2LevelInstRel_self u ?_, ih ?_⟩
        · rcases hx with h1 | h2 | h3
          · left; simp at h1; exact h1.1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · rcases hx with h1 | h2 | h3
          · left; simp at h1; exact List.any_eq_false.mpr fun x hx => by simp [h1.2 x hx]
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
    exact haux us (h.imp (fun h1 => by simpa [LkExpr.structHasLevelParam] using h1) id)
  | .app f a, h =>
    ⟨f, a,
     v2ExprInstRel_self f (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.1) id),
     v2ExprInstRel_self a (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.2) id),
     rfl⟩
  | .lam _ t b _, h | .forallE _ t b _, h =>
    ⟨t, b,
     v2ExprInstRel_self t (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.1) id),
     v2ExprInstRel_self b (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.2) id),
     rfl⟩
  | .letE _ t v b _, h =>
    ⟨t, v, b,
     v2ExprInstRel_self t (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.1.1) id),
     v2ExprInstRel_self v (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.1.2) id),
     v2ExprInstRel_self b (h.imp (fun h1 => by
       simp [LkExpr.structHasLevelParam] at h1; exact h1.2) id),
     rfl⟩
  | .mdata _ c, h | .proj _ _ c, h =>
    ⟨c, v2ExprInstRel_self c (h.imp (fun h1 => by simpa [LkExpr.structHasLevelParam] using h1) id),
     rfl⟩

theorem v2LevelInstRel_natsBound {ps : List LkName} {vs : List LkLevel}
    (hvs : ∀ v ∈ vs, LkLevelNatsBound v) :
    ∀ {u : LkLevel} {r : LkLevel}, LkLevelNatsBound u → v2LevelInstRel ps vs u r →
      LkLevelNatsBound r := by
  intro u; induction u with
  | zero => intro r _ hr; subst hr; trivial
  | mvar _ => intro r h hr; subst hr; exact h
  | param nm =>
    intro r h hr; unfold v2LevelInstRel at hr; split at hr
    · subst hr; exact h
    · subst hr; cases hlk : lkLookupParam ps vs nm with
      | none => exact h
      | some v => exact hvs v (lkLookupParam_mem_p hlk)
  | succ a ih =>
    intro r h hr; unfold v2LevelInstRel at hr; split at hr
    · subst hr; exact h
    · rcases hr with ⟨ra, hra, rfl⟩; exact ih (r := ra) h hra
  | max a b iha ihb =>
    intro r ⟨ha, hb⟩ hr; unfold v2LevelInstRel at hr; split at hr
    · subst hr; exact ⟨ha, hb⟩
    · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
      · exact lkLevelNatsBound_mkMax (iha (r := ra) ha hra) (ihb (r := rb) hb hrb)
      · exact ⟨ha, hb⟩
  | imax a b iha ihb =>
    intro r ⟨ha, hb⟩ hr; unfold v2LevelInstRel at hr; split at hr
    · subst hr; exact ⟨ha, hb⟩
    · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
      · exact lkLevelNatsBound_mkIMax (iha (r := ra) ha hra) (ihb (r := rb) hb hrb)
      · exact ⟨ha, hb⟩

theorem v2ExprInstRel_natsBound {ps : List LkName} {vs : List LkLevel}
    (hvs : ∀ v ∈ vs, LkLevelNatsBound v) :
    ∀ {e r : LkExpr}, LkExprNatsBound e → v2ExprInstRel ps vs e r → LkExprNatsBound r := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r h hr; subst hr; exact h
  | sort u =>
    intro r h hr; rcases hr with ⟨ru, hru, rfl⟩; exact v2LevelInstRel_natsBound hvs h hru
  | const nm us =>
    intro r ⟨hnm, hus⟩ hr; rcases hr with ⟨rus, hrus, rfl⟩
    refine ⟨hnm, fun w hw => ?_⟩
    have haux : ∀ {xs ys}, v2LevelListInstRel ps vs xs ys →
        (∀ u ∈ xs, LkLevelNatsBound u) → ∀ y ∈ ys, LkLevelNatsBound y := by
      intro xs; induction xs with
      | nil =>
        intro ys hall; cases ys with
        | nil => intro _ _ h; cases h
        | cons _ _ => exact False.elim hall
      | cons u rest ih =>
        intro ys hall; cases ys with
        | nil => exact False.elim hall
        | cons r rrest =>
          intro hxs y hy; rcases List.mem_cons.mp hy with rfl | htl
          · exact v2LevelInstRel_natsBound hvs (hxs _ List.mem_cons_self) hall.1
          · exact ih hall.2 (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) y htl
    exact haux hrus hus w hw
  | app f a ihf iha =>
    intro r ⟨hf, ha⟩ hr; rcases hr with ⟨rf, ra, hrf, hra, rfl⟩; exact ⟨ihf hf hrf, iha ha hra⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro r ⟨hnm, ht, hb⟩ hr; rcases hr with ⟨rt, rb, hrt, hrb, rfl⟩
    exact ⟨hnm, iht ht hrt, ihb hb hrb⟩
  | letE _ t v b _ iht ihv ihb =>
    intro r ⟨hnm, ht, hv, hb⟩ hr; rcases hr with ⟨rt, rv, rb, hrt, hrv, hrb, rfl⟩
    exact ⟨hnm, iht ht hrt, ihv hv hrv, ihb hb hrb⟩
  | mdata _ ch ih =>
    intro r h hr; rcases hr with ⟨rc, hrc, rfl⟩; exact ih (r := rc) h hrc
  | proj _ _ ch ih =>
    intro r ⟨h1, h2, h3⟩ hr; rcases hr with ⟨rc, hrc, rfl⟩; exact ⟨h1, h2, ih (r := rc) h3 hrc⟩

theorem v2ExprInstRel_mdataDepth {ps : List LkName} {vs : List LkLevel} :
    ∀ {e r : LkExpr}, v2ExprInstRel ps vs e r → lkMDataDepth r = lkMDataDepth e := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r hr; subst hr; rfl
  | sort _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | const _ _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | app _ _ _ _ => intro r hr; rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ => intro r hr; rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  | letE _ _ _ _ _ _ _ _ => intro r hr; rcases hr with ⟨_, _, _, _, _, _, rfl⟩; rfl
  | mdata _ _ ih =>
    intro r hr; rcases hr with ⟨rc, hc, rfl⟩; simp only [lkMDataDepth, ih (r := rc) hc]
  | proj _ _ _ _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; rfl

theorem v2ExprInstRel_emptyMData {ps : List LkName} {vs : List LkLevel} :
    ∀ {e r : LkExpr}, v2ExprInstRel ps vs e r → (LkExprEmptyMData e ↔ LkExprEmptyMData r) := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r hr; subst hr; exact Iff.rfl
  | sort _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; exact Iff.rfl
  | const _ _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; exact Iff.rfl
  | app _ _ ihf iha =>
    intro r hr; rcases hr with ⟨rf, ra, hf, ha, rfl⟩
    exact and_congr (ihf (r := rf) hf) (iha (r := ra) ha)
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro r hr; rcases hr with ⟨rt, rb, ht, hb, rfl⟩
    exact and_congr (iht (r := rt) ht) (ihb (r := rb) hb)
  | letE _ _ _ _ _ iht ihv ihb =>
    intro r hr; rcases hr with ⟨rt, rv, rb, ht, hv, hb, rfl⟩
    exact and_congr (iht (r := rt) ht) (and_congr (ihv (r := rv) hv) (ihb (r := rb) hb))
  | mdata _ _ ih =>
    intro r hr; rcases hr with ⟨rc, hc, rfl⟩; exact and_congr Iff.rfl (ih (r := rc) hc)
  | proj _ _ _ ih => intro r hr; rcases hr with ⟨rc, hc, rfl⟩; exact ih (r := rc) hc

theorem v2ExprInstRel_noFVar {ps : List LkName} {vs : List LkLevel} :
    ∀ {e r : LkExpr}, lkExprNoFVar e = true → v2ExprInstRel ps vs e r → lkExprNoFVar r = true := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r h hr; subst hr; exact h
  | sort _ => intro r _ hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | const _ _ => intro r _ hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | app _ _ ihf iha =>
    intro r h hr; rcases hr with ⟨rf, ra, hf, ha, rfl⟩
    simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
    exact ⟨ihf (r := rf) h.1 hf, iha (r := ra) h.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro r h hr; rcases hr with ⟨rt, rb, ht, hb, rfl⟩
    simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
    exact ⟨iht (r := rt) h.1 ht, ihb (r := rb) h.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro r h hr; rcases hr with ⟨rt, rv, rb, ht, hv, hb, rfl⟩
    simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht (r := rt) h.1.1 ht, ihv (r := rv) h.1.2 hv⟩, ihb (r := rb) h.2 hb⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro r h hr; rcases hr with ⟨rc, hc, rfl⟩; exact ih (r := rc) h hc

theorem v2ExprInstRel_noLitProjMData {ps : List LkName} {vs : List LkLevel} :
    ∀ {e r : LkExpr}, tcNoLitProjMData e = true → v2ExprInstRel ps vs e r →
      tcNoLitProjMData r = true := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r h hr; subst hr; exact h
  | sort _ => intro r _ hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | const _ _ => intro r _ hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | app _ _ ihf iha =>
    intro r h hr; rcases hr with ⟨_, _, hf, ha, rfl⟩
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1 hf, iha h.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro r h hr; rcases hr with ⟨_, _, ht, hb, rfl⟩
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1 ht, ihb h.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro r h hr; rcases hr with ⟨_, _, _, ht, hv, hb, rfl⟩
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1 ht, ihv h.1.2 hv⟩, ihb h.2 hb⟩
  | mdata _ _ _ | proj _ _ _ _ => intro _ h _; simp [tcNoLitProjMData] at h

theorem v2ExprInstRel_lkExprLC {ps : List LkName} {vs : List LkLevel} :
    ∀ {e r : LkExpr}, v2ExprInstRel ps vs e r →
      r.structLooseBVarRange = e.structLooseBVarRange := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro r hr; subst hr; rfl
  | sort _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | const _ _ => intro r hr; rcases hr with ⟨_, _, rfl⟩; rfl
  | app _ _ ihf iha =>
    intro r hr; rcases hr with ⟨_, _, hf, ha, rfl⟩
    simp [LkExpr.structLooseBVarRange, ihf hf, iha ha]
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro r hr; rcases hr with ⟨_, _, ht, hb, rfl⟩
    simp [LkExpr.structLooseBVarRange, iht ht, ihb hb]
  | letE _ _ _ _ _ iht ihv ihb =>
    intro r hr; rcases hr with ⟨_, _, _, ht, hv, hb, rfl⟩
    simp [LkExpr.structLooseBVarRange, iht ht, ihv hv, ihb hb]
  | mdata _ _ ih | proj _ _ _ ih =>
    intro r hr; rcases hr with ⟨_, hc, rfl⟩; simp [LkExpr.structLooseBVarRange, ih hc]

private theorem pr_substRaw_of_noParam {ps : List LkName} {vs : List LkLevel} :
    ∀ {u : LkLevel}, u.structHasParam = false → lkLevelSubstParamsRaw u ps vs = u
  | .zero, _ => rfl
  | .mvar _, _ => rfl
  | .param _, h => by simp [LkLevel.structHasParam] at h
  | .succ a, h => congrArg LkLevel.succ (pr_substRaw_of_noParam h)
  | .max a b, h => by
    simp only [LkLevel.structHasParam, Bool.or_eq_false_iff] at h
    simp [lkLevelSubstParamsRaw, pr_substRaw_of_noParam h.1, pr_substRaw_of_noParam h.2]
  | .imax a b, h => by
    simp only [LkLevel.structHasParam, Bool.or_eq_false_iff] at h
    simp [lkLevelSubstParamsRaw, pr_substRaw_of_noParam h.1, pr_substRaw_of_noParam h.2]

private theorem pr_substRaw_nil_l (u : LkLevel) (vs : List LkLevel) :
    lkLevelSubstParamsRaw u [] vs = u := by
  induction u with
  | zero | mvar _ => rfl
  | param _ => rfl
  | succ _ ih => simp [lkLevelSubstParamsRaw, ih]
  | max _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]
  | imax _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]

private theorem pr_substRaw_nil_r (u : LkLevel) (ps : List LkName) :
    lkLevelSubstParamsRaw u ps [] = u := by
  induction u with
  | zero | mvar _ => rfl
  | param _ => cases ps <;> rfl
  | succ _ ih => simp [lkLevelSubstParamsRaw, ih]
  | max _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]
  | imax _ _ ih1 ih2 => simp [lkLevelSubstParamsRaw, ih1, ih2]

private theorem v2LevelInstRel_eval_eq_raw (ρ : LkName → Nat) (ps : List LkName)
    (vs : List LkLevel) :
    ∀ {u r : LkLevel}, v2LevelInstRel ps vs u r →
      r.eval ρ = (lkLevelSubstParamsRaw u ps vs).eval ρ := by
  have hcond_eq : ∀ v : LkLevel, (!v.structHasParam || ps.isEmpty || vs.isEmpty) = true →
      lkLevelSubstParamsRaw v ps vs = v := fun v h => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h1 | h2) | h3
    · exact pr_substRaw_of_noParam h1
    · rw [List.isEmpty_iff.mp h2]; exact pr_substRaw_nil_l _ _
    · rw [List.isEmpty_iff.mp h3]; exact pr_substRaw_nil_r _ _
  intro u; induction u with
  | zero => intro r hr; subst hr; rfl
  | mvar _ => intro r hr; subst hr; rfl
  | param nm =>
    intro r hr; unfold v2LevelInstRel at hr; split at hr
    · rename_i hc; subst hr
      have hc' : (!((LkLevel.param nm).structHasParam) || ps.isEmpty || vs.isEmpty) = true := by
        simpa [LkLevel.structHasParam] using hc
      rw [hcond_eq (.param nm) hc']
    · rename_i hc; subst hr
      have hp : ps ≠ [] := fun h => hc (by simp [h])
      have hv : vs ≠ [] := fun h => hc (by simp [h])
      cases ps with
      | nil => exact absurd rfl hp
      | cons _ _ =>
        cases vs with
        | nil => exact absurd rfl hv
        | cons _ _ => rfl
  | succ a ih =>
    intro r hr; unfold v2LevelInstRel at hr; split at hr
    · rename_i hc; subst hr; rw [hcond_eq (.succ a) (by simpa [LkLevel.structHasParam] using hc)]
    · rcases hr with ⟨ra, hra, rfl⟩
      simp only [lkLevelSubstParamsRaw, LkLevel.eval, ih hra]
  | max a b iha ihb =>
    intro r hr; unfold v2LevelInstRel at hr; split at hr
    · rename_i hc; subst hr
      have hc' : (!((LkLevel.max a b).structHasParam) || ps.isEmpty || vs.isEmpty) = true := by
        simpa [LkLevel.structHasParam, Bool.not_or] using hc
      rw [hcond_eq (.max a b) hc']
    · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
      · rw [lkLevel_mkMax_sem, iha hra, ihb hrb]; rfl
      · simp only [lkLevelSubstParamsRaw, LkLevel.eval, iha hra, ihb hrb]
  | imax a b iha ihb =>
    intro r hr; unfold v2LevelInstRel at hr; split at hr
    · rename_i hc; subst hr
      have hc' : (!((LkLevel.imax a b).structHasParam) || ps.isEmpty || vs.isEmpty) = true := by
        simpa [LkLevel.structHasParam, Bool.not_or] using hc
      rw [hcond_eq (.imax a b) hc']
    · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
      · rw [lkLevel_mkIMax_sem, iha hra, ihb hrb]; rfl
      · simp only [lkLevelSubstParamsRaw, LkLevel.eval, iha hra, ihb hrb]

private theorem pr_lkLevelToVLevel_mkMax {lps : List LkName} {u v : LkLevel} {u' v' : VLevel}
    (hu : lkLevelToVLevel lps u = some u') (hv : lkLevelToVLevel lps v = some v') :
    ∃ w', lkLevelToVLevel lps (LkLevel.mkMax u v) = some w' := by
  unfold LkLevel.mkMax
  split; · exact ⟨u', hu⟩
  split; · exact ⟨v', hv⟩
  split; · exact ⟨u', hu⟩
  split; · exact ⟨u', hu⟩
  split; · exact ⟨v', hv⟩
  split
  · split
    · exact ⟨u', hu⟩
    · exact ⟨v', hv⟩
  · exact ⟨.max u' v', by simp [lkLevelToVLevel, hu, hv]⟩

private theorem pr_lkLevelToVLevel_mkIMax {lps : List LkName} {u v : LkLevel} {u' v' : VLevel}
    (hu : lkLevelToVLevel lps u = some u') (hv : lkLevelToVLevel lps v = some v') :
    ∃ w', lkLevelToVLevel lps (LkLevel.mkIMax u v) = some w' := by
  unfold LkLevel.mkIMax
  split; · exact pr_lkLevelToVLevel_mkMax hu hv
  split; · exact ⟨.zero, rfl⟩
  split; · exact ⟨v', hv⟩
  split; · exact ⟨u', hu⟩
  exact ⟨.imax u' v', by simp [lkLevelToVLevel, hu, hv]⟩

private theorem v2LevelInstRel_toVLevel {ps lps : List LkName} {us : List LkLevel}
    {us' : List VLevel} (hlen : us.length = ps.length)
    (hus : lkLevelsToVLevels lps us = some us') :
    ∀ {u r : LkLevel} {u' : VLevel}, lkLevelToVLevel ps u = some u' →
      v2LevelInstRel ps us u r → ∃ w', lkLevelToVLevel lps r = some w' := by
  have hcond_eq : ∀ v : LkLevel, (!v.structHasParam || ps.isEmpty || us.isEmpty) = true →
      lkLevelSubstParamsRaw v ps us = v := fun v h => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h1 | h2) | h3
    · exact pr_substRaw_of_noParam h1
    · rw [List.isEmpty_iff.mp h2]; exact pr_substRaw_nil_l _ _
    · rw [List.isEmpty_iff.mp h3]; exact pr_substRaw_nil_r _ _
  intro u; induction u with
  | zero => intro r _ _ hr; subst hr; exact ⟨.zero, rfl⟩
  | mvar _ => intro _ _ h; cases h
  | param nm =>
    intro r u' h0 hr; unfold v2LevelInstRel at hr; split at hr
    · rename_i hc; subst hr
      have hraw := lkLevelToVLevel_substParamsRaw hlen hus h0
      have hc' : (!((LkLevel.param nm).structHasParam) || ps.isEmpty || us.isEmpty) = true := by
        simpa [LkLevel.structHasParam] using hc
      rw [hcond_eq (.param nm) hc'] at hraw; exact ⟨_, hraw⟩
    · rename_i hc; subst hr
      have hraw := lkLevelToVLevel_substParamsRaw hlen hus h0
      have hp : ps ≠ [] := fun h => hc (by simp [h])
      have hv : us ≠ [] := fun h => hc (by simp [h])
      cases ps with
      | nil => exact absurd rfl hp
      | cons _ _ =>
        cases us with
        | nil => exact absurd rfl hv
        | cons _ _ => exact ⟨_, hraw⟩
  | succ a ih =>
    intro r u' h0 hr; have h := h0; simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel ps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      unfold v2LevelInstRel at hr; split at hr
      · rename_i hc; subst hr
        have hraw := lkLevelToVLevel_substParamsRaw hlen hus h0
        rw [hcond_eq (.succ a) (by simpa [LkLevel.structHasParam] using hc)] at hraw
        exact ⟨_, hraw⟩
      · rcases hr with ⟨ra, hra, rfl⟩
        obtain ⟨wa, hwa⟩ := ih ha hra; exact ⟨.succ wa, by simp [lkLevelToVLevel, hwa]⟩
  | max a b iha ihb =>
    intro r u' h0 hr; have h := h0; simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel ps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel ps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        unfold v2LevelInstRel at hr; split at hr
        · rename_i hc; subst hr
          have hraw := lkLevelToVLevel_substParamsRaw hlen hus h0
          have hc' : (!((LkLevel.max a b).structHasParam) || ps.isEmpty || us.isEmpty) = true := by
            simpa [LkLevel.structHasParam, Bool.not_or] using hc
          rw [hcond_eq (.max a b) hc'] at hraw; exact ⟨_, hraw⟩
        · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
          · obtain ⟨wa, hwa⟩ := iha ha hra; obtain ⟨wb, hwb⟩ := ihb hb hrb
            exact pr_lkLevelToVLevel_mkMax hwa hwb
          · obtain ⟨wa, hwa⟩ := iha ha hra; obtain ⟨wb, hwb⟩ := ihb hb hrb
            exact ⟨.max wa wb, by simp [lkLevelToVLevel, hwa, hwb]⟩
  | imax a b iha ihb =>
    intro r u' h0 hr; have h := h0; simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel ps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel ps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        unfold v2LevelInstRel at hr; split at hr
        · rename_i hc; subst hr
          have hraw := lkLevelToVLevel_substParamsRaw hlen hus h0
          have hc' : (!((LkLevel.imax a b).structHasParam) || ps.isEmpty || us.isEmpty) = true := by
            simpa [LkLevel.structHasParam, Bool.not_or] using hc
          rw [hcond_eq (.imax a b) hc'] at hraw; exact ⟨_, hraw⟩
        · rcases hr with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
          · obtain ⟨wa, hwa⟩ := iha ha hra; obtain ⟨wb, hwb⟩ := ihb hb hrb
            exact pr_lkLevelToVLevel_mkIMax hwa hwb
          · obtain ⟨wa, hwa⟩ := iha ha hra; obtain ⟨wb, hwb⟩ := ihb hb hrb
            exact ⟨.imax wa wb, by simp [lkLevelToVLevel, hwa, hwb]⟩

/-- **Crown-Jewel Level-Equiv Theorem for `v2ExprInstRel` (`0` `IsReduced`!):**
every `r` produced by C0 `lk_expr_instantiate_lparams` is level-equivalent to raw substitution! -/
theorem v2ExprInstRel_levelEquiv_raw {ps lps : List LkName} {us : List LkLevel}
    {us' : List VLevel} {e r : LkExpr} (hlen : us.length = ps.length)
    (hus : lkLevelsToVLevels lps us = some us') (hv : LkExprLevelsValid ps e)
    (hr : v2ExprInstRel ps us e r) :
    LkExprLevelEquiv lps r (lkExprInstantiateLParamsRaw e ps us) := by
  induction e generalizing r with
  | bvar i => subst hr; exact .bvar i
  | fvar id => subst hr; exact .fvar id
  | mvar id => subst hr; exact .mvar id
  | lit l => subst hr; exact .lit l
  | sort u =>
    obtain ⟨_, hu'⟩ := hv; rcases hr with ⟨ru, hru, rfl⟩
    exact .sort (Or.inr ⟨fun ρ => v2LevelInstRel_eval_eq_raw ρ ps us hru,
      v2LevelInstRel_toVLevel hlen hus hu' hru, _, lkLevelToVLevel_substParamsRaw hlen hus hu'⟩)
  | const nm lvls =>
    obtain ⟨lvls', hlvls⟩ := hv; rcases hr with ⟨rus, hrus, rfl⟩
    refine .const nm ?_
    induction lvls generalizing rus lvls' with
    | nil => cases rus with | nil => exact .nil | cons _ _ => exact False.elim hrus
    | cons u rest ih =>
      cases rus with
      | nil => exact False.elim hrus
      | cons ru rrest =>
        simp only [lkLevelsToVLevels] at hlvls
        cases hu' : lkLevelToVLevel ps u with
        | none => rw [hu'] at hlvls; cases hlvls
        | some u0 =>
          cases hrt : lkLevelsToVLevels ps rest with
          | none => rw [hu', hrt] at hlvls; cases hlvls
          | some rest' =>
            rw [hu', hrt] at hlvls; cases hlvls
            exact .cons (Or.inr ⟨fun ρ => v2LevelInstRel_eval_eq_raw ρ ps us hrus.1,
              v2LevelInstRel_toVLevel hlen hus hu' hrus.1, _,
                lkLevelToVLevel_substParamsRaw hlen hus hu'⟩)
              (ih rest' hrt rrest hrus.2)
  | app _ _ ih1 ih2 =>
    rcases hr with ⟨_, _, h1, h2, rfl⟩; exact .app (ih1 hv.1 h1) (ih2 hv.2 h2)
  | lam nm _ _ bi ih1 ih2 =>
    rcases hr with ⟨_, _, h1, h2, rfl⟩; exact .lam nm bi (ih1 hv.1 h1) (ih2 hv.2 h2)
  | forallE nm _ _ bi ih1 ih2 =>
    rcases hr with ⟨_, _, h1, h2, rfl⟩; exact .forallE nm bi (ih1 hv.1 h1) (ih2 hv.2 h2)
  | letE nm _ _ _ nd ih1 ih2 ih3 =>
    rcases hr with ⟨_, _, _, h1, h2, h3, rfl⟩
    exact .letE nm nd (ih1 hv.1 h1) (ih2 hv.2.1 h2) (ih3 hv.2.2 h3)
  | mdata md _ ih => rcases hr with ⟨_, h1, rfl⟩; exact .mdata md (ih hv h1)
  | proj sn idx _ ih => rcases hr with ⟨_, h1, rfl⟩; exact .proj sn idx (ih hv h1)

private theorem pr_lkLevelToVLevel_eval_inv (lps : List LkName) (v : Nat → Nat) :
    ∀ {u : LkLevel} {u' : VLevel}, lkLevelToVLevel lps u = some u' →
      u'.eval v = u.eval (fun nm => match lkLookupParamIdx lps nm with | some i => v i | none => 0)
  | .zero, _, h => by cases h; rfl
  | .succ a, _, h => by
    simp only [lkLevelToVLevel] at h; cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' => rw [ha] at h; cases h; simp [VLevel.eval, LkLevel.eval,
      pr_lkLevelToVLevel_eval_inv lps v ha]
  | .max a b, _, h => by
    simp only [lkLevelToVLevel] at h; cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; cases h
        simp [VLevel.eval, LkLevel.eval, pr_lkLevelToVLevel_eval_inv lps v ha,
          pr_lkLevelToVLevel_eval_inv lps v hb]
  | .imax a b, _, h => by
    simp only [lkLevelToVLevel] at h; cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; cases h
        simp [VLevel.eval, LkLevel.eval, lkNatIMax, pr_lkLevelToVLevel_eval_inv lps v ha,
          pr_lkLevelToVLevel_eval_inv lps v hb]
  | .param nm, _, h => by
    simp only [lkLevelToVLevel] at h; cases hi : lkLookupParamIdx lps nm with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; cases h; simp [VLevel.eval, LkLevel.eval, hi]
  | .mvar _, _, h => by cases h

theorem v2Sort6Bound_of_v2ExprInstRel {lps : List LkName} {v : Nat → Nat}
    (hv3 : ∀ i, v i ≤ 3) {ps : List LkName} {vs : List LkLevel}
    (hvs : ∀ l ∈ vs, ∃ l', lkLevelToVLevel lps l = some l' ∧ l'.eval v ≤ 3) :
    ∀ {e r : LkExpr}, tcBound8Expr e = true → v2ExprInstRel ps vs e r →
      v2Sort6Bound lps v r := by
  let ρ : LkName → Nat := fun nm => match lkLookupParamIdx lps nm with | some i => v i | none => 0
  have hSub3 : ∀ {u ru : LkLevel} {u' : VLevel},
      v2LevelInstRel ps vs u ru → lkLevelToVLevel lps ru = some u' →
      u'.eval v ≤ tcEvalLevel3 u := by
    intro u ru u' hrel htr
    rw [pr_lkLevelToVLevel_eval_inv lps v htr,
        v2LevelInstRel_eval_eq_raw ρ ps vs hrel]
    have hRaw : ∀ (w : LkLevel), (lkLevelSubstParamsRaw w ps vs).eval ρ ≤ tcEvalLevel3 w := by
      intro w; induction w with
      | zero => exact Nat.le_refl 0
      | succ a ih => simp [lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3]; omega
      | max a b iha ihb =>
        simp only [lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3]
        exact Nat.max_le.mpr ⟨Nat.le_trans iha (Nat.le_max_left _ _),
          Nat.le_trans ihb (Nat.le_max_right _ _)⟩
      | imax a b iha ihb =>
        simp only [lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3, lkNatIMax]
        split
        · exact Nat.zero_le _
        · exact Nat.max_le.mpr ⟨Nat.le_trans iha (Nat.le_max_left _ _),
            Nat.le_trans ihb (Nat.le_max_right _ _)⟩
      | param nm =>
        simp only [lkLevelSubstParamsRaw, tcEvalLevel3]
        cases hlk : lkLookupParam ps vs nm with
        | none =>
          simp only [Option.getD]; dsimp only [LkLevel.eval, ρ]
          cases lkLookupParamIdx lps nm with
          | none => exact Nat.zero_le 3
          | some i => exact hv3 i
        | some lv =>
          simp only [Option.getD]
          obtain ⟨l', hl', hle⟩ := hvs lv (lkLookupParam_mem_p hlk)
          rw [← pr_lkLevelToVLevel_eval_inv lps v hl']; exact hle
      | mvar nm =>
        simp only [lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3]
        dsimp only [ρ]
        cases lkLookupParamIdx lps nm with
        | none => exact Nat.zero_le 99
        | some i => dsimp only; have := hv3 i; omega
    exact hRaw u
  intro e; induction e with
  | bvar _ => intro r _ hr; subst hr; trivial
  | sort u =>
    intro r h hr; rcases hr with ⟨ru, hru, rfl⟩; intro u' hu'
    simp only [tcBound8Expr, decide_eq_true_eq] at h
    exact Nat.le_trans (hSub3 hru hu') h
  | const nm ls =>
    intro r h hr; rcases hr with ⟨rus, hrus, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have haux : ∀ {xs ys}, v2LevelListInstRel ps vs xs ys →
        (∀ x ∈ xs, tcEvalLevel3 x ≤ 3) →
        ∀ y ∈ ys, ∀ y', lkLevelToVLevel lps y = some y' → y'.eval v ≤ 3 := by
      intro xs; induction xs with
      | nil =>
        intro ys hall; cases ys with
        | nil => intro _ _ hm; cases hm
        | cons _ _ => exact False.elim hall
      | cons x rest ih =>
        intro ys hall; cases ys with
        | nil => exact False.elim hall
        | cons y rrest =>
          intro hxs z hz z' hz'
          rcases List.mem_cons.mp hz with rfl | htl
          · exact Nat.le_trans (hSub3 hall.1 hz') (hxs _ List.mem_cons_self)
          · exact ih hall.2 (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) z htl z' hz'
    exact haux hrus h.2
  | app _ _ ihf iha =>
    intro r h hr; rcases hr with ⟨_, _, hf, ha, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨ihf h.1 hf, iha h.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro r h hr; rcases hr with ⟨_, _, ht, hb, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨iht h.1 ht, ihb h.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro r h hr; rcases hr with ⟨_, _, _, ht, hv, hb, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨iht h.1.1 ht, ihv h.1.2 hv, ihb h.2 hb⟩
  | fvar _ | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro _ h _; simp [tcBound8Expr] at h

/-! ## 2. Relational `LkAlgHeapInvLe` + `LkHeapPin` Replacement Cache Algebra -/

/-- Relational replacement-cache invariant (`0` functional `f` restriction!). -/
@[expose] def v2RepCacheWfOn {craw : BitVec 64} (cb : LkRepCacheBuf craw) (ext : AllocMap)
    (H : LkHeapMap) (Rel : LkExpr → LkExpr → Prop) : Prop :=
  cb.mask.toNat + 1 = cb.slots.length ∧
  (∃ k, cb.slots.length = 2 ^ k) ∧ 16 ≤ cb.slots.length ∧ cb.slots.length ≤ 0x04000000 ∧
  cb.es ≠ 0#64 ∧
  (cb.es = craw → cb.slots.length = 16) ∧
  (cb.es ≠ craw → cb.slots.length * 24 ≤ cb.spilledCap ∧ cb.spilledCap < 2 ^ 64 ∧
    ext cb.es = some cb.spilledCap) ∧
  (∀ ent ∈ cb.slots, ent.key ≠ 0#64 →
    ∃ kE rE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val rE ∧ Rel kE rE)

theorem v2RepCacheWfOn_mono_ext {craw : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext' : AllocMap} {H H' : LkHeapMap} {Rel : LkExpr → LkExpr → Prop}
    (hle : H ⊆_heap H') (hext : cb.es ≠ craw → ext' cb.es = ext cb.es)
    (hcb : v2RepCacheWfOn cb ext H Rel) : v2RepCacheWfOn cb ext' H' Rel :=
  ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcb.2.2.2.2.2.1,
   fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, (hext hne).trans c⟩,
   fun ent hE hk => let ⟨kE, rE, hkL, hrL, hR⟩ := hcb.2.2.2.2.2.2.2 ent hE hk
     ⟨kE, rE, liveExprIn_mono hle hkL, liveExprIn_mono hle hrL, hR⟩⟩

theorem v2RepCacheWfOn_mono_pin {craw : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext : AllocMap} {H0 H H' : LkHeapMap} {R : BitVec 64 → Nat} {Rel : LkExpr → LkExpr → Prop}
    (hwf : LkHeapWf H) (hPin : LkHeapPin H0 H) (hPin' : LkHeapPin H0 H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (fun q => R q + lkRepSlotRc cb.slots q))) H H')
    (hKeys0 : ∀ ent ∈ cb.slots, ent.key ≠ 0#64 → ∃ kE, LiveExprIn H0 ent.key kE)
    (hcb : v2RepCacheWfOn cb ext H Rel) : v2RepCacheWfOn cb ext H' Rel := by
  have hValPos : ∀ (xs : List LkRepEntryVal) (ent : LkRepEntryVal),
      ent ∈ xs → ent.key ≠ 0#64 → 0 < lkRepSlotRc xs ent.val := by
    intro xs ent; induction xs with
    | nil => intro h; cases h
    | cons x rest ih =>
      intro hmem hk; simp only [lkRepSlotRc]
      rcases List.mem_cons.mp hmem with rfl | htl
      · rw [ite_eq_right hk]; simp only [rcUnit, ↓reduceIte]; omega
      · have := ih htl hk; omega
  refine ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcb.2.2.2.2.2.1,
    hcb.2.2.2.2.2.2.1, fun ent hE hk => ?_⟩
  obtain ⟨kE, rE, hkH, hrH, hRel⟩ := hcb.2.2.2.2.2.2.2 ent hE hk
  obtain ⟨kE0, hk0⟩ := hKeys0 ent hE hk
  have hEqK : kE = kE0 := liveExprIn_func hwf hkH (liveExprIn_mono hPin.1 hk0)
  subst hEqK
  have hRval : HeapReach H (rcSupp (fun q => R q + lkRepSlotRc cb.slots q)) ent.val :=
    TwoZoneReach.root (by unfold rcSupp; dsimp only; have := hValPos cb.slots ent hE hk; omega)
  exact ⟨kE, rE, liveExprIn_mono hPin'.1 hk0,
    liveExprIn_mono_on hle (heapClosed_reach H _) hRval hrH, hRel⟩

end

private theorem pr_lkRepSlotRc_replicate_zero (n : Nat) (q : BitVec 64) :
    lkRepSlotRc (List.replicate n ⟨0#64, 0#32, 0#32, 1#64⟩) q = 0 := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ, lkRepSlotRc, ih]

private theorem pr_lkRepSlotRc_set_zero :
    ∀ {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
      (hlt : idx < xs.length) (_ : xs[idx].key = 0#64) (q : BitVec 64),
      lkRepSlotRc (xs.set idx ent) q =
        lkRepSlotRc xs q + if ent.key = 0#64 then 0 else rcUnit ent.val q
  | [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    simp only [List.set_cons_zero, lkRepSlotRc, h0, ↓reduceIte, Nat.zero_add]; omega
  | _ :: _, idx + 1, _, hlt, h0, q => by
    simp only [List.getElem_cons_succ] at h0
    simp only [List.set_cons_succ, lkRepSlotRc,
      pr_lkRepSlotRc_set_zero (Nat.lt_of_succ_lt_succ hlt) h0 q]; omega

private theorem pr_list_mem_set {α : Type} :
    ∀ {xs : List α} {idx : Nat} {v x : α}, x ∈ xs.set idx v → x ∈ xs ∨ x = v
  | [], _, _, _, h => by simp at h
  | a :: as, 0, v, x, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | htl; exact Or.inr rfl; exact Or.inl (List.mem_cons_of_mem a htl)
  | a :: as, k + 1, v, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | htl
    · exact Or.inl List.mem_cons_self
    · exact (pr_list_mem_set htl).imp (List.mem_cons_of_mem a) id

private theorem pr_lkRepProbeInsert_some_none {slots : List LkRepEntryVal} {mask : Nat}
    {key : BitVec 64} {off : BitVec 32} :
    ∀ {idx fuel j : Nat}, lkRepProbeInsert slots mask key off idx fuel = some (j, none) →
      ∃ hlt : j < slots.length, (slots[j]'hlt).key = 0#64 := by
  intro idx fuel; induction fuel generalizing idx with
  | zero => intro j h; simp [lkRepProbeInsert] at h
  | succ fl ih =>
    intro j h; unfold lkRepProbeInsert at h
    cases hg : slots[idx]? with
    | none => rw [hg] at h; cases h
    | some ent =>
      rw [hg] at h; dsimp only at h
      have hlt : idx < slots.length := by
        cases Nat.lt_or_ge idx slots.length with
        | inl h1 => exact h1
        | inr h2 => rw [List.getElem?_eq_none h2] at hg; cases hg
      have hent : slots[idx]'hlt = ent :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hg)
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0] at h
        have hj : idx = j := congrArg Prod.fst (Option.some.inj h)
        subst hj; exact ⟨hlt, hent.symm ▸ hk0⟩
      · rw [ite_eq_right hk0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h; exact ih h

private theorem pr_cell_to_reg8 {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (P := cell64 p v)
    (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hc.symm⟩) h

private theorem pr_cell_to_reg4 {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (P := cell (t := i32) p v)
    (fun _ hc => ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, hc.symm⟩) h

private theorem pr_craw_reg408 {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h1 : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have a1 := pr_cell_to_reg8 (by fperm h1 : (cell64 (craw + 384#64) a ⋆ _) m)
  have a2 := pr_cell_to_reg8 (by fperm a1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have a3 := pr_cell_to_reg8 (by fperm a2 : (cell64 (craw + 400#64) c ⋆ _) m)
  rw [region_split_at (p := craw) (a := 384) (b := 408) (by decide) (by decide),
    show (408 - 384 : Nat) = 24 from rfl,
    region_split_at (p := craw + 384#64) (a := 8) (b := 24) (by decide) (by decide),
    show craw + 384#64 + BitVec.ofNat 64 8 = craw + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := craw + 392#64) (a := 8) (b := 16) (by decide) (by decide),
    show craw + 392#64 + BitVec.ofNat 64 8 = craw + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 8 : Nat) = 8 from rfl]
  fperm a3

private theorem pr_reg24_split (p : BitVec 64) :
    region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
  rw [region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide),
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide),
    show p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 4 : Nat) = 12 from rfl,
    region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide),
    show p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (12 - 4 : Nat) = 8 from rfl]; ac_rfl

private theorem pr_lkRepEntriesMem_to_reg :
    ∀ {p : BitVec 64} {xs : List LkRepEntryVal} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 24 < 2 ^ 64 → (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [lkRepEntriesMem, region_zero] using hm
  | p, e :: rest, F, m, hlt, hm => by
    simp only [lkRepEntriesMem] at hm; simp only [List.length_cons] at hlt ⊢
    have h1 : (region p 24 ⋆ (lkRepEntriesMem (p + 24#64) rest ⋆ F)) m := by
      unfold LkRepEntryVal.atPtr at hm
      have a1 := pr_cell_to_reg8 (by fperm hm : (cell64 p e.key ⋆ _) m)
      have a2 := pr_cell_to_reg4 (by fperm a1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
      have a3 := pr_cell_to_reg4 (by fperm a2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
      have a4 := pr_cell_to_reg8 (by fperm a3 : (cell64 (p + 16#64) e.val ⋆ _) m)
      rw [pr_reg24_split]; fperm a4
    have h2 := pr_lkRepEntriesMem_to_reg (p := p + 24#64) (xs := rest) (F := region p 24 ⋆ F)
      (by omega) (by fperm h1)
    rw [region_split_at (p := p) (a := 24) (b := (rest.length + 1) * 24) (by omega) (by omega),
      show (rest.length + 1) * 24 - 24 = rest.length * 24 by omega,
      show p + BitVec.ofNat 64 24 = p + 24#64 from rfl]
    fperm h2

public section

theorem v2RepCacheBuf_le_init {craw : BitVec 64} {ext : AllocMap} {H : LkHeapMap}
    {Rel : LkExpr → LkExpr → Prop} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hcraw0 : craw ≠ 0#64) (hm : (region craw 408 ⋆ F) m)
    (hQ : ∀ cb0 : LkRepCacheBuf craw, cb0.es = craw →
      (∀ q, lkRepSlotRc cb0.slots q = 0) →
      (∀ ent ∈ cb0.slots, ent.key = 0#64) →
      v2RepCacheWfOn cb0 ext H Rel → ∀ m', (cb0.mem ⋆ F) m' → Q () m') :
    lkRepCacheInitSpec (craw, ()) m Q X := by
  dsimp only [lkRepCacheInitSpec]; refine ⟨F, hm, fun m' hm' => ?_⟩
  let cb0 : LkRepCacheBuf craw := ⟨craw, 15#64, 0#64, List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩, 0⟩
  have hmem : (cb0.mem ⋆ F) m' := by
    unfold LkRepCacheBuf.mem; unfold lkRepCacheInlineMem at hm'
    rcases sep_pure_l.mp hm' with ⟨_, hm''⟩; dsimp only [cb0]; rw [ite_eq_left rfl]; fperm hm''
  exact hQ cb0 rfl (pr_lkRepSlotRc_replicate_zero 16)
    (fun ent he => by rw [List.mem_replicate] at he; rw [he.2])
    ⟨by dsimp only [cb0]; decide, ⟨4, by dsimp only [cb0]; decide⟩,
      by dsimp only [cb0]; decide, by dsimp only [cb0]; decide, hcraw0, fun _ => rfl,
      fun h => absurd rfl h,
      fun ent he hk => by rw [List.mem_replicate] at he; rw [he.2] at hk; exact absurd rfl hk⟩
    m' hmem

theorem v2RepCacheBuf_le_lookup {craw key : BitVec 64} {off : BitVec 32} {ext : AllocMap}
    {H : LkHeapMap} {cb : LkRepCacheBuf craw} {e : LkExpr} {Rel : LkExpr → LkExpr → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfH : LkHeapWf H) (hcb : v2RepCacheWfOn cb ext H Rel) (he : LiveExprIn H key e)
    (hm : (cb.mem ⋆ F) m)
    (hQ : ∀ r, (r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ rE, LiveExprIn H r rE ∧ Rel e rE)) → Q (r, ()) m) :
    lkRepCacheLookupSpec (craw, key, off, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheLookupSpec]; rw [ite_eq_right hk0]
  have hmem : ∃ R, (cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
      cell64 (craw + 400#64) cb.len ⋆ lkRepEntriesMem cb.es cb.slots ⋆ R) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm; exact ⟨F, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R, hR⟩ := hmem
  refine ⟨cb.es, cb.mask, cb.len, cb.slots, R, hcb.1, by have := hcb.2.2.2.1; omega, hR, ?_⟩
  have hprobe : ∀ (idx fuel : Nat),
      let r := lkRepProbeLookup cb.slots cb.mask.toNat key off idx fuel
      r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ rE, LiveExprIn H r rE ∧ Rel e rE) := by
    intro idx fuel; induction fuel generalizing idx with
    | zero => exact Or.inl rfl
    | succ fl ih =>
      dsimp only [lkRepProbeLookup]
      cases hg : cb.slots[idx]? with
      | none => exact Or.inl rfl
      | some ent =>
        dsimp only; by_cases h0 : ent.key = 0#64
        · rw [ite_eq_left h0]; exact Or.inl rfl
        · rw [ite_eq_right h0]; by_cases hm0 : ent.key = key ∧ ent.offset = off
          · rw [ite_eq_left hm0]
            have hmemE : ent ∈ cb.slots := List.mem_of_getElem? hg
            obtain ⟨kE, rE, hkH, hrH, hRel⟩ := hcb.2.2.2.2.2.2.2 ent hmemE h0
            have hEq := liveExprIn_func hwfH (hm0.1 ▸ hkH) he; subst hEq
            exact Or.inr ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hrH).1, rE, hrH, hRel⟩
          · rw [ite_eq_right hm0]; exact ih _
  exact hQ _ (hprobe _ _)

theorem v2RepCacheBuf_le_destroy {M : Nat} {rt craw : BitVec 64}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {Rel : LkExpr → LkExpr → Prop} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed (if cb.es = craw then ext else ext.erase cb.es)
      (region craw 408 ⋆ F))
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : v2RepCacheWfOn cb ext H Rel)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if cb.es = craw then ext else ext.erase cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroyExtSpec (rt, craw, ()) m Q X := by
  let Fc := cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
    cell64 (craw + 400#64) cb.len
  let Rrest : Mem 64 → Prop :=
    if cb.es = craw then F
    else region craw 384 ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSp : ∀ {H1 : LkHeapMap} {m1}, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cb.mem ⋆ F) m1 → (lkRepEntriesMem cb.es cb.slots ⋆ Fc ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest)) m1 := fun {H1 m1} hm1 => by
    unfold LkRepCacheBuf.mem at hm1; dsimp only [Fc, Rrest]
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1 ⊢
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm1; fperm hm1
    · rw [ite_eq_right hc] at hm1 ⊢; fperm hm1
  have hFrLoop : ∀ (xs : List LkRepEntryVal), xs.length = cb.slots.length →
      LkExtFramed ext (lkRepEntriesMem cb.es xs ⋆ Fc ⋆ Rrest) := fun xs hlen => by
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hFr; dsimp only [Rrest]; rw [ite_eq_left hc]
      intro p c hp m1 hm1
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := pr_lkRepEntriesMem_to_reg (p := cb.es) (xs := xs) (by omega)
        (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ (Fc ⋆ F)) m1)
      rw [hc, hlen, h16] at hreg
      exact hFr p c hp m1 (pr_craw_reg408 (by dsimp only [Fc] at hreg; fperm hreg))
    · rw [ite_eq_right hc] at hFr; dsimp only [Rrest]; rw [ite_eq_right hc]
      obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
      have hExtEq : ext = (ext.erase cb.es).insert cb.es cb.spilledCap := by
        funext q; by_cases hq : q = cb.es
        · subst hq; simp [AllocMap.insert, hspExt]
        · simp [AllocMap.insert, AllocMap.erase, hq]
      rw [hExtEq]; intro p c hp m1 hm1
      by_cases hpe : p = cb.es
      · subst hpe
        have hr1 := pr_lkRepEntriesMem_to_reg (p := cb.es) (xs := xs)
          (by have := hcb.2.2.2.1; omega) (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ _) m1)
        rw [hlen] at hr1
        have hr2 : (region cb.es cb.spilledCap ⋆ (region craw 384 ⋆ Fc ⋆ F)) m1 := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hr1
        exact sep_mem_of_left hr2 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · rw [AllocMap.insert_ne _ hpe] at hp
        have hr408 := pr_craw_reg408 (P := F ⋆ lkRepEntriesMem cb.es xs ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24)) (by dsimp only [Fc] at hm1; fperm hm1)
        exact sep_mem_of_left (by fperm hr408 : ((region craw 408 ⋆ F) ⋆ _) m1) (hFr p c hp)
  dsimp only [lkRepCacheDestroyExtSpec]
  refine ⟨cb.es, cb.mask, cb.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rrest, ?_⟩
  rw [ite_eq_right hcb.2.2.2.2.1]
  refine ⟨cb.slots, hcb.1, by have := hcb.2.2.2.1; omega, hcbSp hm, ?_⟩
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hloop : ∀ (pref rest : List LkRepEntryVal) (Hk : LkHeapMap) (mk : Mem 64),
      pref.length + rest.length = cb.slots.length →
      LkHeapPin H0 Hk → LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
      LkAlgHeapInvLe M Hk (fun q => R q + lkRepSlotRc rest q) →
      (lkRepEntriesMem cb.es (pref ++ rest) ⋆ Fc ⋆
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Rrest)) mk →
      lkRepDestroySlotsExtSpec rt cb.es Fc pref rest mk fun m1 =>
        if cb.es = craw then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
           cell64 (craw + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, cb.es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
            cell64 (craw + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False) := by
    intro pref rest; induction rest generalizing pref with
    | nil =>
      intro Hk mk hlen hPink hlek hStk hmk
      have hR0 : (fun q => R q + lkRepSlotRc [] q) = R := by funext q; simp [lkRepSlotRc]
      rw [hR0] at hStk; rw [List.append_nil] at hmk
      unfold lkRepDestroySlotsExtSpec; dsimp only; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]
        have h16 := hcb.2.2.2.2.2.1 hc; dsimp only [Rrest] at hmk; rw [ite_eq_left hc] at hmk
        have hreg := pr_lkRepEntriesMem_to_reg (p := cb.es) (xs := pref) (by omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [hc, show pref.length = 16 by simp at hlen; omega] at hreg
        refine ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region craw 384 ⋆ F,
          by fperm hreg, fun m' hm' => ?_⟩
        exact hQ Hk m' hPink hlek hStk
          (by rw [ite_eq_left hc]; have := pr_craw_reg408 (by fperm hm'); fperm this)
      · rw [ite_eq_right hc]; obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
        dsimp only [Rrest] at hmk; rw [ite_eq_right hc] at hmk
        have hreg := pr_lkRepEntriesMem_to_reg (p := cb.es) (xs := pref)
          (by have := hcb.2.2.2.1; simp at hlen; omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [show pref.length = cb.slots.length by simp at hlen; omega] at hreg
        have hregSp : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region cb.es cb.spilledCap ⋆
            (Fc ⋆ region craw 384 ⋆ F)) mk := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hreg
        have hFrF : LkExtFramed (ext.erase cb.es) (Fc ⋆ region craw 384 ⋆ F) := by
          rw [ite_eq_right hc] at hFr; intro p c hp m1 hm1
          exact hFr p c hp m1 (pr_craw_reg408 (by dsimp only [Fc] at hm1; fperm hm1))
        refine lkTwoZoneExt_free_buf hcb.2.2.2.2.1 (by have := hcb.2.2.1; omega) hspExt hFrF
          hregSp fun m2 hm2 => ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.erase cb.es) ⋆
            region craw 384 ⋆ F, by fperm hm2, fun m' hm' =>
            hQ Hk m' hPink hlek hStk
              (by rw [ite_eq_right hc]; have := pr_craw_reg408 (by fperm hm'); fperm this)⟩
    | cons ent rest ih =>
      intro Hk mk hlen hPink hlek hStk hmk; unfold lkRepDestroySlotsExtSpec
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            (fun q => R q + lkRepSlotRc rest q) := by
          funext q; simp [lkRepSlotRc, hk0]
        rw [hEqRc] at hStk
        exact ih (pref ++ [ent]) Hk mk (by simp at hlen ⊢; omega) hPink hlek hStk
          (by simpa [List.append_assoc] using hmk)
      · rw [ite_eq_right hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            rcAdd1 (fun q => R q + lkRepSlotRc rest q) ent.val := by
          funext q; simp only [lkRepSlotRc, ite_eq_right hk0, rcAdd1, rcUnit]; omega
        refine lkAlgLe_dec_pin (hFrLoop (pref ++ ent :: rest) (by simp at hlen ⊢; omega))
          hPinBase hPink (fun q => Nat.le_trans (hRge q) (Nat.le_add_right _ _))
          (hEqRc ▸ hStk) (by fperm hmk) fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => by unfold rcSupp at h ⊢; dsimp only at h ⊢; omega) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest, by fperm hm1, fun m2 hm2 =>
          ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) H1 m2 (by simp at hlen ⊢; omega)
            hPin1 (hlek.trans hle1') hSt1 (by simpa [List.append_assoc] using hm2)⟩
  exact hloop [] cb.slots H m (by simp) hPin (LkHeapLeOn.refl _ H) hSt (by simpa using hcbSp hm)

theorem v2RepCacheBuf_le_insert {M : Nat} {rt craw key val : BitVec 64} {off : BitVec 32}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e rE : LkExpr} {Rel : LkExpr → LkExpr → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcExt : ext craw ≠ none)
    (hFrSpill : cb.es ≠ craw → LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len ⋆ F))
    (hSt : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : v2RepCacheWfOn cb ext H Rel)
    (he : LiveExprIn H key e) (hv : LiveExprIn H val rE) (hRel : Rel e rE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r H' ext' (cb' : LkRepCacheBuf craw) m',
      LkHeapPin H H' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
        (cb'.es ≠ craw ∧ ext cb'.es = none ∧
         ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) →
      v2RepCacheWfOn cb' ext' H' Rel →
      (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
        (∃ e' ∈ cb.slots, e'.key = ent.key) ∨ ent.key = key) →
      LkAlgHeapInvLe M H' (fun q => R q + lkRepSlotRc cb'.slots q) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') :
    lkRepCacheInsertRcSpec (rt, craw, key, off, val, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheInsertRcSpec]; rw [ite_eq_right hk0]
  have hAfter : ∀ (ext1 : AllocMap) (cb1 : LkRepCacheBuf craw) (m1 : Mem 64),
      ((cb1.es = cb.es ∧ ext1 = ext) ∨
        (cb1.es ≠ craw ∧ ext cb1.es = none ∧
         ext1 = (if cb.es = craw then ext else ext.erase cb.es).insert cb1.es cb1.spilledCap)) →
      v2RepCacheWfOn cb1 ext1 H Rel →
      (∀ ent ∈ cb1.slots, ent.key ≠ 0#64 → ∃ e' ∈ cb.slots, e'.key = ent.key) →
      (∀ q, lkRepSlotRc cb1.slots q = lkRepSlotRc cb.slots q) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ cb1.mem ⋆ F) m1 →
      lkRepInsertAfterGrowRcSpec rt craw key off val m1 Q :=
    fun ext1 cb1 m1 hExt1 hcb1 hKsub hRc1 hm1 => by
    let R1 : Mem 64 → Prop :=
      if cb1.es = craw then F
      else region craw 384 ⋆
        region (cb1.es + BitVec.ofNat 64 (cb1.slots.length * 24))
          (cb1.spilledCap - cb1.slots.length * 24) ⋆ F
    have hsp1 : ∀ {H' : LkHeapMap} {slots' : List LkRepEntryVal} {len' : BitVec 64} {m'},
        slots'.length = cb1.slots.length →
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
          ({ cb1 with slots := slots', len := len' } : LkRepCacheBuf craw).mem ⋆ F) m' ↔
         (cell64 (craw + 384#64) cb1.es ⋆ cell64 (craw + 392#64) cb1.mask ⋆
          cell64 (craw + 400#64) len' ⋆ lkRepEntriesMem cb1.es slots' ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ R1)) m') :=
      fun {H' slots' len' m'} hsl => by
      unfold LkRepCacheBuf.mem; dsimp only [R1]; by_cases hc : cb1.es = craw
      · rw [ite_eq_left hc, ite_eq_left hc, hc]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · rw [ite_eq_right hc, ite_eq_right hc, hsl]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hSt1 : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb1.slots q) := by
      have hEq : (fun q => R q + lkRepSlotRc cb1.slots q) =
          (fun q => R q + lkRepSlotRc cb.slots q) := by funext q; rw [hRc1 q]
      exact hEq ▸ hSt
    refine ⟨cb1.es, cb1.mask, cb1.len, cb1.slots,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ R1,
      hcb1.1, by have := hcb1.2.2.2.1; omega, (hsp1 rfl).mp hm1, ?_⟩
    cases hp : lkRepProbeInsert cb1.slots cb1.mask.toNat key off
        ((lkRepHash key off &&& cb1.mask).toNat) cb1.slots.length with
    | none =>
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
        (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
    | some p =>
      rcases p with ⟨idx, mv⟩; cases mv with
      | some _ =>
        exact hQ 1#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
          (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
      | none =>
        obtain ⟨hidxLt, hkey0⟩ := pr_lkRepProbeInsert_some_none hp
        refine lkAlgLe_inc hSt1 (liveExprIn_liveObjAtH hv) (by fperm hm1) fun m2 hle2 hSt2 hm2 => ?_
        refine ⟨LkTwoZoneExtInv rt _ LkPersistMap.empty ext1 ⋆ R1,
          (hsp1 rfl).mp (by fperm hm2), fun m3 hm3 => ?_⟩
        let cb2 : LkRepCacheBuf craw :=
          { cb1 with len := cb1.len + 1#64, slots := cb1.slots.set idx ⟨key, off, 0#32, val⟩ }
        have hRc2 : rcAdd1 (fun q => R q + lkRepSlotRc cb1.slots q) val =
            (fun q => R q + lkRepSlotRc cb2.slots q) := by
          funext q; dsimp only [cb2]; rw [pr_lkRepSlotRc_set_zero hidxLt hkey0 q, ite_eq_right hk0]
          simp only [rcAdd1, rcUnit]; omega
        have hcb2 : v2RepCacheWfOn cb2 ext1 (H.incAtN val 1) Rel := by
          rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          refine ⟨by simpa [cb2] using a1, by simpa [cb2] using a2, by simpa [cb2] using a3,
            by simpa [cb2] using a4, a5, by simpa [cb2] using a6, by simpa [cb2] using a7,
            fun ent hE hk => (pr_list_mem_set hE).elim (fun h0 =>
              let ⟨kE', rE', heK, heV, hR'⟩ := a8 ent h0 hk
              ⟨kE', rE', liveExprIn_mono hle2 heK, liveExprIn_mono hle2 heV, hR'⟩)
              fun he' => he' ▸ ⟨e, rE, liveExprIn_mono hle2 he, liveExprIn_mono hle2 hv, hRel⟩⟩
        exact hQ 1#64 _ ext1 cb2 m3 (lkHeapPin_incAtN val (lkHeapPin_refl H)) hExt1 hcb2
          (fun ent hE hk => (pr_list_mem_set hE).elim
            (fun h0 => Or.inl (hKsub ent h0 hk)) (fun he => Or.inr (he ▸ rfl)))
          (hRc2 ▸ hSt2) ((hsp1 (by simp)).mpr hm3)
  have hHdr0 : ∃ R0, (cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ R0) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm; exact ⟨_, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hR0⟩ := hHdr0; refine ⟨cb.mask, cb.len, R0, hR0, ?_⟩
  by_cases hneed : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
  · rw [ite_eq_left hneed]
    refine ⟨H, ext, cb, F, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcExt,
      hcb.2.2.2.2.2.1, fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, c, hFrSpill hne⟩,
      hm, fun gr ext1 cb1 m1 hgr0 hgr1 hm1 => ?_⟩
    dsimp only; by_cases hg0 : gr = 0#64
    · rw [ite_eq_left hg0]; obtain ⟨rfl, rfl⟩ := hgr0 hg0
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) (Or.inl ⟨rfl, rfl⟩) hcb
        (fun ent hE _ => Or.inl ⟨ent, hE, rfl⟩) hSt hm1
    · rw [ite_eq_right hg0]
      obtain ⟨_, hes1, hneC1, hExtNone1, hm1', hpow1, hlen1, hmax1, _, hspLe1, hspLt1, hExtEq1,
        hsub1, hrc1⟩ := hgr1 hg0
      have hcb1 : v2RepCacheWfOn cb1 ext1 H Rel :=
        ⟨hm1', hpow1, by have := hcb.2.2.1; omega, hmax1, hes1, fun h => absurd h hneC1,
          fun _ => ⟨hspLe1, hspLt1, by rw [hExtEq1, AllocMap.insert_self]⟩,
          fun ent hE hk => let ⟨e', he'M, hkE, _, hvE⟩ := hsub1 ent hE hk
            let ⟨kE0, rE0, h1, h2, hR0⟩ := hcb.2.2.2.2.2.2.2 e' he'M (by rw [hkE]; exact hk)
            ⟨kE0, rE0, hkE ▸ h1, hvE ▸ h2, hR0⟩⟩
      exact hAfter ext1 cb1 m1 (Or.inr ⟨hneC1, hExtNone1, hExtEq1⟩) hcb1
        (fun ent hE hk => let ⟨e', hm', hk', _, _⟩ := hsub1 ent hE hk; ⟨e', hm', hk'⟩) hrc1 hm1
  · rw [ite_eq_right hneed]
    exact hAfter ext cb m (Or.inl ⟨rfl, rfl⟩) hcb (fun ent hE _ => ⟨ent, hE, rfl⟩) (fun _ => rfl) hm

end

#assert_std3 v2LevelInstRel
#assert_std3 v2LevelListInstRel
#assert_std3 v2ExprInstRel
#assert_std3 v2LevelInstRel_self
#assert_std3 v2ExprInstRel_self
#assert_std3 v2LevelInstRel_natsBound
#assert_std3 v2ExprInstRel_natsBound
#assert_std3 v2ExprInstRel_mdataDepth
#assert_std3 v2ExprInstRel_emptyMData
#assert_std3 v2ExprInstRel_noFVar
#assert_std3 v2ExprInstRel_noLitProjMData
#assert_std3 v2ExprInstRel_lkExprLC
#assert_std3 v2ExprInstRel_levelEquiv_raw
#assert_std3 v2Sort6Bound_of_v2ExprInstRel
#assert_std3 v2RepCacheWfOn
#assert_std3 v2RepCacheWfOn_mono_ext
#assert_std3 v2RepCacheWfOn_mono_pin
#assert_std3 v2RepCacheBuf_le_init
#assert_std3 v2RepCacheBuf_le_lookup
#assert_std3 v2RepCacheBuf_le_destroy
#assert_std3 v2RepCacheBuf_le_insert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
