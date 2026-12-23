/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified `LkTwoZoneExtInv` + `LkRcAcc` + `IsDefEqCastB` Foundation
(`SingleFile/UnivTcCicUnifiedWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) unified foundation combining:

1. **19-Rule `IsDefEqCastB` Metatheory & Alpha-Equiv Bridges (`SfUnifiedCicMeta`,
   `SfTcInferPostCastB`, `SfCtxCompatCastB`, `LiveVLCtxChainWfCastB`)**:
   - Extends `SF-C2`'s `TcCastMeta` with env-scoped `Nat`/`String`/`Bool` CastB typing and
     universe-polymorphic delta-unfold lemmas (`lkUnfoldConst_isDefEqCastB`,
     `lkUnfoldAppSpine_isDefEqCastB`).
   - Proves `LkExpr.eqv` invariance for `lkExprLC`, `lkStripMData`, `LkExprLevelsBound`,
     `TrExprCohSub`, `TcInferPreCastB`, and alpha-equiv-invariant `SfTcInferPostCastB`.
2. **Exact ST RC Accounting (`LkRcAcc`) for `SfTcCaches`, `LkFreshRcOk`, & Stealing Ctors**:
   - `rcUnit`, `sfMapSlotRc`, `sfTcCachesMapRc` with exact empty-slot and overwrite update laws
     (`sfTcCaches_mapRc_overwrite`), eliminating `SfMapEvictSafe` completely!
   - `lkFreshRcOk_to_lkRcAcc` lifting any `LkFreshRcOk H0 H roots` subheap into global `LkRcAcc`.
   - `lkRcAcc_alloc_steal1` & `lkRcAcc_alloc_steal2` for stealing 1-child (`lk_level_mk_succ`,
     `lk_expr_mk_sort`) and 2-child (`lk_expr_mk_app`) constructors.
3. **Unified `SfUnifiedTcInvAt` / `SfUnifiedTcInvH` & `SF-4a` Mode-V Accel Bridge**:
   - Polymorphic scratch+RC frame
     `SfUnifiedFrame := (BitVec 64 → Nat) × AllocMap × (Mem 64 → Prop)`.
   - Combines `LkTwoZoneExtInv` + `LkRcAcc H addrs (R_loc + R_env + R_caller)` +
     `(lps, fvSt)`-scoped
     19-rule `IsDefEqCastB` caches (`SfUnifiedCachesWf`) + `lkEnvLiveMemVerCov` +
     `SfUnifiedModeVAccelSound` wired directly to `SF-4a`'s `lk_sf_native_bin_cb_sound_bounded8`
     (`sfUnifiedModeVAccelSound_of_nativeBinCb8`) and concrete miss witness
     (`sfUnifiedModeVAccelSound_miss_witness`).
   - Discharges ALL `13` structural `inv_*` fields (`sfu_inv_mono` .. `sfu_inv_lctx_save`) with
     exact `LkRcAcc` ownership swap on `inv_lctx_save` (ZERO double-free, ZERO `Δ'` mismatch!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpBase leaked arch imports: {arch.toList}"

private theorem lkSyntax_beq_trans_aux :
    (∀ s1 s2 s3 : LkSyntax, s1.beq s2 = true → s2.beq s3 = true → s1.beq s3 = true) ∧
    (∀ xs ys zs : List LkSyntax, LkSyntax.beqList xs ys = true →
      LkSyntax.beqList ys zs = true → LkSyntax.beqList xs zs = true) := by
  have hsub : ∀ r1 r2 r3 : LkSubstringRaw,
      r1.beq r2 = true → r2.beq r3 = true → r1.beq r3 = true := by
    intro r1 r2 r3 h1 h2; unfold LkSubstringRaw.beq at h1 h2 ⊢
    simp only [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2
  suffices ∀ n : Nat,
      (∀ s1 s2 s3 : LkSyntax, sizeOf s1 ≤ n →
        s1.beq s2 = true → s2.beq s3 = true → s1.beq s3 = true) ∧
      (∀ xs ys zs : List LkSyntax, sizeOf xs ≤ n →
        LkSyntax.beqList xs ys = true → LkSyntax.beqList ys zs = true →
        LkSyntax.beqList xs zs = true) from
    ⟨fun s1 s2 s3 => (this (sizeOf s1)).1 s1 s2 s3 (Nat.le_refl _),
     fun xs ys zs => (this (sizeOf xs)).2 xs ys zs (Nat.le_refl _)⟩
  intro n; induction n with
  | zero =>
    exact ⟨fun s1 _ _ h => by cases s1 <;> simp at h, fun xs _ _ h => by cases xs <;> simp at h⟩
  | succ k ih =>
    refine ⟨fun s1 s2 s3 hsz h12 h23 => ?_, fun xs ys zs hsz h12 h23 => ?_⟩
    · cases s1 with
      | missing =>
        cases s2 <;> try cases h12
        cases s3 <;> first | rfl | cases h23
      | node _ k1 as1 =>
        cases s2 <;> try cases h12
        cases s3 <;> try cases h23
        simp only [LkSyntax.beq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
        exact ⟨h12.1.trans h23.1, ih.2 as1 _ _ (by simp at hsz; omega) h12.2 h23.2⟩
      | atom _ v1 =>
        cases s2 <;> try cases h12
        cases s3 <;> try cases h23
        simp only [LkSyntax.beq, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
      | ident _ r1 v1 p1 =>
        cases s2 <;> try cases h12
        cases s3 <;> try cases h23
        simp only [LkSyntax.beq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
        exact ⟨⟨hsub _ _ _ h12.1.1 h23.1.1, h12.1.2.trans h23.1.2⟩, h12.2.trans h23.2⟩
    · cases xs with
      | nil =>
        cases ys with
        | nil => cases zs with | nil => rfl | cons _ _ => cases h23
        | cons _ _ => cases h12
      | cons x xs' =>
        cases ys <;> try cases h12
        cases zs <;> try cases h23
        simp only [LkSyntax.beqList, Bool.and_eq_true] at h12 h23 ⊢
        exact ⟨ih.1 x _ _ (by simp at hsz; omega) h12.1 h23.1,
               ih.2 xs' _ _ (by simp at hsz; omega) h12.2 h23.2⟩

private theorem lkMDataBeq_trans : ∀ {m1 m2 m3 : LkMData},
    lkMDataBeq m1 m2 = true → lkMDataBeq m2 m3 = true → lkMDataBeq m1 m3 = true
  | [], [], [], _, _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, (k3, v3) :: zs, h12, h23 => by
    simp only [lkMDataBeq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    have hv : v1.beq v3 = true := by
      cases v1 <;> cases v2 <;> try cases h12.1.2
      all_goals cases v3 <;> try cases h23.1.2
      all_goals try (simp only [LkDataValue.beq, beq_iff_eq] at h12 h23 ⊢;
                     exact h12.1.2.trans h23.1.2)
      exact lkSyntax_beq_trans_aux.1 _ _ _ h12.1.2 h23.1.2
    exact ⟨⟨h12.1.1.trans h23.1.1, hv⟩, lkMDataBeq_trans h12.2 h23.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by
    cases h

public section

/-! ## 1. 19-Rule `IsDefEqCastB` Metatheory & Alpha-Equiv Invariance -/

/-- Transitivity of `LkExpr.eqv` (structural equality ignoring binder names & binder info). -/
theorem lkExpr_eqv_trans : ∀ {a b c : LkExpr},
    a.eqv b = true → b.eqv c = true → a.eqv c = true := by
  intro a; induction a with
  | bvar _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
  | fvar _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
  | mvar _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
  | sort _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
  | lit _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23
  | const _ _ =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    exact ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩
  | app _ _ ihf iha =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h12 h23 ⊢
    exact ⟨ihf h12.1 h23.1, iha h12.2 h23.2⟩
  | lam _ _ _ _ ihT ihB | forallE _ _ _ _ ihT ihB =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at h12 h23 ⊢
    exact ⟨ihT h12.1 h23.1, ihB h12.2 h23.2⟩
  | letE _ _ _ _ _ ihT ihV ihB =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    exact ⟨⟨⟨h12.1.1.1.trans h23.1.1.1, ihT h12.1.1.2 h23.1.1.2⟩, ihV h12.1.2 h23.1.2⟩,
      ihB h12.2 h23.2⟩
  | mdata _ _ ih =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h12 h23 ⊢
    exact ⟨lkMDataBeq_trans h12.1 h23.1, ih h12.2 h23.2⟩
  | proj _ _ _ ih =>
    intro b c h12 h23
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h12)
    cases c <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h23)
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    exact ⟨⟨h12.1.1.trans h23.1.1, h12.1.2.trans h23.1.2⟩, ih h12.2 h23.2⟩

theorem lkExpr_structLooseBVarRange_of_eqv : ∀ {a b : LkExpr},
    a.eqv b = true → a.structLooseBVarRange = b.structLooseBVarRange := by
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    subst h; rfl
  | const _ _ =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    rfl
  | app _ _ ihf iha =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    simp [LkExpr.structLooseBVarRange, ihf h.1, iha h.2]
  | lam _ _ _ _ ihT ihB | forallE _ _ _ _ ihT ihB =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    simp [LkExpr.structLooseBVarRange, ihT h.1, ihB h.2]
  | letE _ _ _ _ _ ihT ihV ihB =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    simp [LkExpr.structLooseBVarRange, ihT h.1.1.2, ihV h.1.2, ihB h.2]
  | mdata _ _ ih =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    simp [LkExpr.structLooseBVarRange, ih h.2]
  | proj _ _ _ ih =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    simp [LkExpr.structLooseBVarRange, ih h.2]

theorem lkExprLC_of_eqv {a b : LkExpr} (heq : a.eqv b = true) (h : lkExprLC a) : lkExprLC b := by
  unfold lkExprLC at *; rw [← lkExpr_structLooseBVarRange_of_eqv heq]; exact h

theorem lkStripMData_of_eqv : ∀ {a b : LkExpr},
    a.eqv b = true → (lkStripMData a).eqv (lkStripMData b) = true := by
  intro a; induction a with
  | mdata _ ch ih =>
    intro b h; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    rename_i _ e2; exact ih (b := e2) h.2
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | proj _ _ _ =>
    intro b h; cases b <;> first | exact h | simp [LkExpr.eqv, LkExpr.eqWith] at h

theorem lkStripMData_sort_of_eqv {a b : LkExpr} {uE : LkLevel}
    (heq : a.eqv b = true) (hs : lkStripMData a = .sort uE) : lkStripMData b = .sort uE := by
  have h := lkStripMData_of_eqv heq; rw [hs] at h
  cases hb : lkStripMData b <;> rw [hb] at h <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  rw [h]

theorem lkExprLevelsBound_of_eqv {InBound bud env lps v} : ∀ {a b : LkExpr},
    a.eqv b = true → LkExprLevelsBound InBound bud env lps v a →
    LkExprLevelsBound InBound bud env lps v b := by
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | lit _ =>
    intro b h _; cases b <;> first | trivial | simp [LkExpr.eqv, LkExpr.eqWith] at h
  | sort _ =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    subst h; exact hB
  | const _ _ =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    rcases h with ⟨rfl, rfl⟩; exact hB
  | app _ _ ihf iha =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    exact ⟨ihf h.1 hB.1, iha h.2 hB.2⟩
  | lam _ _ _ _ ihT ihB | forallE _ _ _ _ ihT ihB =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    exact ⟨ihT h.1 hB.1, ihB h.2 hB.2⟩
  | letE _ _ _ _ _ ihT ihV ihB =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    exact ⟨ihT h.1.1.2 hB.1, ihV h.1.2 hB.2.1, ihB h.2 hB.2.2⟩
  | mdata _ _ ih =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    rename_i _ e2; exact ih (b := e2) h.2 hB
  | proj _ _ _ ih =>
    intro b h hB; cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at h)
    rename_i _ _ e2; exact ih (b := e2) h.2 hB

theorem trExprSCohB_of_eqv {InBound bud env oc lkenv lps v Δ1 Δ2}
    {a b : LkExpr} {e1 e2 : VExpr}
    (heq : a.eqv b = true)
    (hcoh : TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 a e1 e2) :
    TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 b e1 e2 := by
  induction hcoh generalizing b with
  | same => exact .same
  | bvar => cases b <;> first | exact .bvar | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | fvar => cases b <;> first | exact .fvar | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | sort => cases b <;> first | exact .sort | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | const => cases b <;> first | exact .const | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lit => cases b <;> first | exact .lit | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | mdata _ ih =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .mdata (ih heq.2)
  | app _ _ ihf iha =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .app (ihf heq.1) (iha heq.2)
  | forallE _ _ ihT ihB =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .forallE (ihT heq.1) (ihB heq.2)
  | lamDom hBu hT _ ihT =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .lamDom hBu hT (ihT heq.1)
  | lamFull hBu hT hB _ _ ihT ihB =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .lamFull hBu hT hB (ihT heq.1) (ihB heq.2)
  | letEq hvalEq hbody ihB =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .letEq
      (fun ty1 ty2 val1 val2 hv1 hv2 hb1 hb2 =>
        hvalEq ty1 ty2 val1 val2 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv2)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb2))
      (fun ty1 ty2 val1 hv1 hb1 hb2 =>
        ihB ty1 ty2 val1 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb2) heq.2)
  | letConv hvalT hvalC hbody ihV ihB =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    exact .letConv
      (fun ty1 ty2 val1 val2 hv1 hv2 hb1 hb2 =>
        hvalT ty1 ty2 val1 val2 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv2)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb2))
      (fun ty1 ty2 val1 val2 hv1 hv2 hb1 hb2 =>
        ihV ty1 ty2 val1 val2 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv2)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb2) heq.1.2)
      (fun ty1 ty2 val1 val2 hv1 hv2 hb1 hb2 =>
        ihB ty1 ty2 val1 val2 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.1.2) hv2)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq.2) hb2) heq.2)
  | proj hcE hcP ihE =>
    cases b <;> try (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
    rcases heq with ⟨⟨rfl, rfl⟩, hch⟩
    exact .proj
      (fun e1' e2' eTy1 eTy2 pTy1 pTy2 h1 h2 hp1 hp2 =>
        ihE e1' e2' eTy1 eTy2 pTy1 pTy2
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ hch) h1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ hch) h2) hp1 hp2 hch)
      (fun e1' e2' eTy1 eTy2 pTy1 pTy2 h1 h2 hp1 hp2 =>
        hcP e1' e2' eTy1 eTy2 pTy1 pTy2
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ hch) h1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ hch) h2) hp1 hp2)

theorem trExprCohSub_of_eqv {InBound bud env oc lkenv lps v Δ} :
    ∀ {a b : LkExpr}, a.eqv b = true →
      TrExprCohSub InBound bud env oc lkenv lps v Δ a →
      TrExprCohSub InBound bud env oc lkenv lps v Δ b := by
  have htop : ∀ {a b : LkExpr}, a.eqv b = true →
      (∀ e1 e2, TrExprS env lkenv lps Δ a e1 → TrExprS env lkenv lps Δ a e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ a e1 e2) →
      ∀ e1 e2, TrExprS env lkenv lps Δ b e1 → TrExprS env lkenv lps Δ b e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ b e1 e2 :=
    fun heq h e1 e2 h1 h2 =>
      trExprSCohB_of_eqv heq
        (h e1 e2 (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq) h1)
          (trExprS_of_eqv (lkExpr_eqv_symm _ _ heq) h2))
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro b heq h; cases b <;> try cases heq
    exact ⟨htop heq h.1, trivial⟩
  | app _ _ ihf iha =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq; simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ihf hs.1 h.2.1, iha hs.2 h.2.2⟩
  | mdata _ _ ih =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq; simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ih hs.2 h.2⟩
  | proj _ _ _ ih =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq; simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ih hs.2 h.2⟩
  | forallE _ _ _ _ ihD _ =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ihD hs.1 h.2⟩
  | lam _ _ _ _ ihD _ =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ihD hs.1 h.2⟩
  | letE _ _ _ _ _ ihT ihV _ =>
    intro b heq h; cases b <;> try cases heq
    have hs := heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true] at hs
    exact ⟨htop heq h.1, ihT hs.1.1.2 h.2.1, ihV hs.1.2 h.2.2⟩

theorem tcInferPreCastB_of_eqv {InBound bud env oc lkenv lps v Δ io} {a b : LkExpr}
    (heq : a.eqv b = true) (h : TcInferPreCastB InBound bud env oc lkenv lps v Δ io a) :
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io b := by
  refine ⟨fun hio => lkExprLevelsBound_of_eqv heq (h.1 hio), fun hio => ?_⟩
  obtain ⟨⟨e', T, htr, hT⟩, hsort⟩ := h.2 hio
  exact ⟨⟨e', T, trExprS_of_eqv heq htr, hT⟩, fun uE u' hsb huL =>
    hsort uE u' (lkStripMData_sort_of_eqv (lkExpr_eqv_symm _ _ heq) hsb) huL⟩

/-- Alpha-equiv-invariant 19-rule CIC inference postcondition: preserves `LiveExprIn`, `lkExprLC`,
`TrExprCohSub`, `TcCheckRuleCastB` up to `LkExpr.eqv` (rejecting `.mvar` and preserving `.sort`
inversion without `lam` outer-binder-name obstruction), `TrExprS`, `HasTypeCastB e' r'`, and
`HasTypeCastB r' (.sort u)` with `InBound (u.eval v)`! -/
@[expose] def SfTcInferPostCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) (Δ : VLCtx)
    (eE : LkExpr) (r : BitVec 64) : Prop :=
  ∃ rE e' r' u,
    LiveExprIn H r rE ∧
    lkExprLC rE ∧
    TrExprCohSub InBound bud env oc lkenv lps v Δ rE ∧
    (∃ e0, e0.eqv eE = true ∧ TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e0 rE) ∧
    TrExprS env lkenv lps Δ eE e' ∧
    TrExprS env lkenv lps Δ rE r' ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' r' ∧
    InBound (u.eval v) ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r' (.sort u)

theorem TcInferPostCastB.toSf {InBound bud env oc lkenv lps v H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r :=
  let ⟨rE, e', r', u, hdr, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩ := h
  ⟨rE, e', r', u, hdr, hlc, hcoh, ⟨eE, lkExpr_eqWith_refl false eE, hchk⟩,
    htrE, htrR, hT, hBu, hrS⟩

theorem sfTcInferPostCastB_of_eqv {InBound bud env oc lkenv lps v H Δ a b r}
    (heq : a.eqv b = true) (h : SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ a r) :
    SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ b r :=
  let ⟨rE, e', r', u, hdr, hlc, hcoh, ⟨e0, he0, hchk⟩, htrE, htrR, hT, hBu, hrS⟩ := h
  ⟨rE, e', r', u, hdr, hlc, hcoh, ⟨e0, lkExpr_eqv_trans he0 heq, hchk⟩,
    trExprS_of_eqv heq htrE, htrR, hT, hBu, hrS⟩

theorem SfTcInferPostCastB.mono_on {InBound bud env oc lkenv lps v S H H' Δ eE r}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S r)
    (h : SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    SfTcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r :=
  let ⟨rE, e', r', u, hdr, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩ := h
  ⟨rE, e', r', u, liveExprIn_mono_on hm hcl hS hdr, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩

theorem sfTcInferPostCastB_mvar_rejected {InBound bud env oc lkenv lps v H Δ id r} :
    ¬ SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ (.mvar id) r := by
  rintro ⟨_, _, _, _, _, _, _, ⟨e0, he0, hchk⟩, _⟩
  cases e0 <;> try cases he0
  exact tcCheckRuleCastB_mvar_rejected hchk

private theorem tcCheckRuleCastB_stripMData_sort {InBound bud env oc lkenv lps v Δ} :
    ∀ {e0 rE : LkExpr} {uE : LkLevel},
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e0 rE →
      lkStripMData e0 = .sort uE → rE = .sort (.succ uE) := by
  intro e0 rE uE hchk hst
  induction hchk with
  | mdata _ ih => exact ih hst
  | sort _ _ => cases hst; rfl
  | bvar _ _ _ | fvar _ _ _ | const _ _ _ _ _ _ | app _ _ _ _ _ _ _
  | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ _ _ | letE _ _ _ _ _ _ _ | lit _ _ | proj _ _ _ _ _ =>
    cases hst

theorem sfTcInferPostCastB_stripMData_sort {InBound bud env oc lkenv lps v H Δ eE uE r}
    (h : SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r)
    (hst : lkStripMData eE = .sort uE) : LiveExprIn H r (.sort (.succ uE)) := by
  obtain ⟨rE, _, _, _, hdr, _, _, ⟨e0, he0, hchk⟩, _⟩ := h
  have hst0 := lkStripMData_sort_of_eqv (lkExpr_eqv_symm _ _ he0) hst
  rw [tcCheckRuleCastB_stripMData_sort hchk hst0] at hdr
  exact hdr

/-- Unified 19-rule `IsDefEqCastB` declarative metatheory bundle extending `SF-C2`'s `TcCastMeta`
with `TrEnv'`, env-scoped `Nat`/`String`/`Bool` CastB typing (`0` prelude assumptions on empty
environments!), and universe-polymorphic delta-unfold coherence. -/
structure SfUnifiedCicMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  trEnv : TrEnv' lkenv env
  defEqs_const_inv : DefEqsConstInvB bud env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  nat_const_of_lit : ∀ {U v Γ n A},
    HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n v, HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : env.constants vNameString ≠ none →
    ∀ bs v, HasTypeCastB InBound bud env oc 0 v [] (trStrLit bs) (.const vNameString [])
  nat_type : env.constants vNameNat ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    ∀ v, HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat []))
  nat_succ_arg_ty : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])
  bool_true_no_us : ∀ {U v Γ us' A},
    HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us') A → us' = []
  delta_defn_castB : ∀ {lps v nm dv us us' A},
    lkenv.find? nm = some (.defnInfo dv) →
    us.length = dv.toConstantVal.levelParams.length →
    lkLevelsToVLevels lps us = some us' →
    HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') A →
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      (∀ Δ, TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us)) ∧
      TrExprS env lkenv lps .empty
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') r' A

private theorem vlevel_wf_mono {U1 U2 : Nat} (hle : U1 ≤ U2) :
    ∀ (l : VLevel), l.WF U1 → l.WF U2
  | .zero, _ => trivial
  | .succ l, h => vlevel_wf_mono hle l h
  | .max l1 l2, ⟨h1, h2⟩ => ⟨vlevel_wf_mono hle l1 h1, vlevel_wf_mono hle l2 h2⟩
  | .imax l1 l2, ⟨h1, h2⟩ => ⟨vlevel_wf_mono hle l1 h1, vlevel_wf_mono hle l2 h2⟩
  | .param _, h => Nat.lt_of_lt_of_le h hle

theorem isDefEqCastB_mono_u {InBound bud env oc U1 U2 v Γ e1 e2 A}
    (hle : U1 ≤ U2) (h : IsDefEqCastB InBound bud env oc U1 v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oc U2 v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB =>
    exact .sortDF (vlevel_wf_mono hle _ h1) (vlevel_wf_mono hle _ h2) heq hB
  | constDF hc hl1 hl2 h1 h2 heq hok =>
    exact .constDF hc hl1 hl2 (fun l hl => vlevel_wf_mono hle l (h1 l hl))
      (fun l hl => vlevel_wf_mono hle l (h2 l hl)) heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf hok =>
    exact .extra hdf hlen (fun l hl => vlevel_wf_mono hle l (hwf l hl)) hok
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | ctx_conv hB _ _ ihA ihe => exact .ctx_conv hB ihA ihe
  | lam_congr_dom hB _ _ ihA ihL => exact .lam_congr_dom hB ihA ihL
  | proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 _ _ _ _ _
      ihe1 iheTy1 ihT1 ihT2 ihp1 ihp2 =>
    exact .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      ihe1 hBu1 iheTy1 ihT1 ihT2 ihp1 ihp2
  | proj_coherence_sort h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _
      h21 h22 h23 _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .proj_coherence_sort h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
      ih1 h21 h22 h23 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | proj_coherence_eqTy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _
      h21 h22 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    exact .proj_coherence_eqTy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
      ih1 h21 h22 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9

theorem hasTypeCastB_lift_closed0 {InBound bud env oc}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr}
    (hT : HasTypeCastB InBound bud env oc 0 v [] e T) (hClT : T.ClosedN 0) :
    HasTypeCastB InBound bud env oc U v Γ e T := by
  have hm := isDefEqCastB_mono_u (Nat.zero_le U) hT
  have hclE : e.ClosedN 0 := by
    have h0 := (IsDefEqCastB.closedN hcl hm).1; simpa using h0
  have hw := IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := Γ) rfl) hm
  simp only [List.append_nil, VExpr.liftN_closed hclE, VExpr.liftN_closed hClT] at hw
  exact hw

theorem isDefEqCastB_lift_closed0 {InBound bud env oc}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (hD : IsDefEqCastB InBound bud env oc U v [] e1 e2 T) (hClT : T.ClosedN 0) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 T := by
  have hcl12 := IsDefEqCastB.closedN hcl hD
  simp only [List.length_nil] at hcl12
  have hw := IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := Γ) rfl) hD
  simp only [List.append_nil, VExpr.liftN_closed hcl12.1, VExpr.liftN_closed hcl12.2,
    VExpr.liftN_closed hClT] at hw
  exact hw

theorem lkUnfoldConst_isDefEqCastB {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMeta InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {dv : LkDefinitionVal} {e' A : VExpr}
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hlen : us.length = dv.toConstantVal.levelParams.length)
    (htr : TrExprS env lkenv lps Δ (.const nm us) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) :
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      TrExprS env lkenv lps Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A := by
  cases htr with
  | const hus =>
    rename_i us'
    have hcl := hm.castMeta.metaCast.closed
    have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
      hm.castMeta.curIdx_lt
    obtain ⟨vc, hvc, hlenV, hconstOk⟩ := isDefEqCastB_const_inv hm.defEqs_const_inv heT
    have hwfUs := lkLevelsToVLevels_wf hus
    have hT0 : HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us')
        (vc.type.instL us') :=
      .constDF hvc hlenV hlenV hwfUs.2 hwfUs.2 (VLevel.listEquiv_refl _) hconstOk
    obtain ⟨r', hlc, hcoh, hrTr0, hdef0⟩ := hm.delta_defn_castB hfind hlen hus hT0
    have hclT : (vc.type.instL us').ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hvc).2
    have hdef := isDefEqCastB_lift_closed0 hcl hcur (Γ := Δ.toVCtx) hdef0 hclT
    exact ⟨r', hlc, hcoh Δ, trExprS_weaken_empty hcl hrTr0 Δ,
      hm.castMeta.metaCast.defeq_cast hdef heT⟩

theorem lkUnfoldAppSpine_isDefEqCastB {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMeta InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {fn0 fn1 : LkExpr}
    (hHead : ∀ fn0' B, TrExprS env lkenv lps Δ fn0 fn0' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn0' B →
      ∃ fn1', lkExprLC fn1 ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ fn1 ∧
        TrExprS env lkenv lps Δ fn1 fn1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx fn0' fn1' B) :
    ∀ (revArgs : List LkExpr) {e' A : VExpr},
      (∀ a ∈ revArgs, lkExprLC a ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ a) →
      TrExprS env lkenv lps Δ (lkMkAppSpine fn0 revArgs.reverse) e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      ∃ r', lkExprLC (lkMkAppSpine fn1 revArgs.reverse) ∧
        TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine fn1 revArgs.reverse) ∧
        TrExprS env lkenv lps Δ (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A := by
  intro revArgs; induction revArgs with
  | nil => intro e' A _ htr heT; exact hHead e' A htr heT
  | cons a rest ih =>
    intro e' A hargs htr heT
    have hsp : ∀ g, lkMkAppSpine g (a :: rest).reverse = .app (lkMkAppSpine g rest.reverse) a :=
      fun g => by simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp fn0] at htr; rw [hsp fn1]
    cases htr with
    | app hf ha =>
      rename_i f' a'
      obtain ⟨Dom, Cod, hfT, haT⟩ := hm.castMeta.metaCast.app_inv heT
      obtain ⟨f1', hlcF, hcohF, hf1Tr, hfeq⟩ :=
        ih (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) hf hfT
      obtain ⟨hlcA, hcohA⟩ := hargs a List.mem_cons_self
      have hcohApp : TrExprCohSub InBound bud env oc lkenv lps v Δ
          (.app (lkMkAppSpine fn1 rest.reverse) a) := by
        refine ⟨fun e1 e2 h1 h2 => ?_, hcohF, hcohA⟩
        cases h1 with
        | app h1f h1a =>
          cases h2 with
          | app h2f h2a =>
            exact .app (hcohF.top _ _ h1f h2f) (hcohA.top _ _ h1a h2a)
      exact ⟨.app f1' a', (lkExprLC_app_iff _ _).mpr ⟨hlcF, hlcA⟩, hcohApp,
        .app hf1Tr ha, hm.castMeta.metaCast.defeq_cast (.appDF hfeq haT) heT⟩

/-- 19-rule `IsDefEqCastB` context compatibility with monotonic `fvar` store `fvSt`. -/
@[expose] def SfCtxCompatCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (Δ : VLCtx) : Prop :=
  ∀ id d e', fvSt id = some d → Δ.lookupFVar id = some e' →
    match d with
    | .cdecl tyE =>
      lkExprLC tyE ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ tyE ∧
      ∃ ty' u, TrExprS env lkenv lps Δ tyE ty' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
        InBound (u.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u)
    | .ldecl tyE valE =>
      lkExprLC tyE ∧ lkExprLC valE ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ tyE ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ valE ∧
      ∃ ty' val' u, TrExprS env lkenv lps Δ tyE ty' ∧
        TrExprS env lkenv lps Δ valE val' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
        InBound (u.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u) ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' val' ty'

theorem sfCtxCompatCastB_of_storeLe {InBound bud env oc lkenv lps v fvSt1 fvSt2 Δ}
    (hle : SfFVarStore.Le fvSt1 fvSt2)
    (h : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt2 Δ) :
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt1 Δ :=
  fun id d e' h1 hlu => h id d e' (hle id d h1) hlu

theorem sfCtxCompatCastB_empty {InBound bud env oc lkenv lps v fvSt} :
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt .empty :=
  fun _ _ _ _ hlu => by cases hlu

/-- 19-rule `IsDefEqCastB` well-formed local-context chain matching `LkLocalCtx`:
carries `LiveVLCtxChainWf` plus `TrExprCohSub` and `HasTypeCastB` typing on every entry so
`lctxFindDeclFvar_ok` and `lctxWhnfFvar_ok` yield full `TcInferPostCastB` / `denVOfHC`! -/
@[expose] def LiveVLCtxChainWfCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) :
    BitVec 64 → List (Option LkName × VLocalDecl) → Prop
  | p, [] => p = 1#64
  | p, (fv?, .vlam ty') :: rest =>
    ∃ (dp np idxp fidp unp typ : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE : LkExpr) (bi : LkBinderInfo) (u : VLevel),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 0
        [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ fv? = some fid ∧
      lkExprLC tyE ∧
      (∀ pref, VLCtx.FVarsNodup (pref ++ rest) →
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ rest⟩ tyE) ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧
      InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v (VLCtx.toVCtx ⟨rest⟩) ty' (.sort u) ∧
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H np rest
  | p, (fv?, .vlet ty' val') :: rest =>
    ∃ (dp np idxp fidp unp typ valp : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE valE : LkExpr) (u : VLevel),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ LiveExprIn H valp valE ∧ fv? = some fid ∧
      lkExprLC tyE ∧ lkExprLC valE ∧
      (∀ pref, VLCtx.FVarsNodup (pref ++ rest) →
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ rest⟩ tyE) ∧
      (∀ pref, VLCtx.FVarsNodup (pref ++ rest) →
        TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ rest⟩ valE) ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ TrExprS env lkenv lps ⟨rest⟩ valE val' ∧
      InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v (VLCtx.toVCtx ⟨rest⟩) ty' (.sort u) ∧
      HasTypeCastB InBound bud env oc lps.length v (VLCtx.toVCtx ⟨rest⟩) val' ty' ∧
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H np rest

theorem liveVLCtxChainWfCastB_to_chainWf {InBound bud env oc lkenv lps v H} :
    ∀ {p es}, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      LiveVLCtxChainWf env lkenv lps H p es
  | _, [], h => h
  | _, (_, .vlam _) :: _, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, _,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, _, htr, _, _, hr⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, hc, hdc, hi, hf, hu, ht, hfv, hlc,
      htr, liveVLCtxChainWfCastB_to_chainWf hr⟩
  | _, (_, .vlet _ _) :: _, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, _,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, _, _, htrt, htrv, _, _, _, hr⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, hc, hdc, hi, hf, hu, ht, hv,
      hfv, hlc1, hlc2, htrt, htrv, liveVLCtxChainWfCastB_to_chainWf hr⟩

theorem liveVLCtxChainWfCastB_mono_on {InBound bud env oc lkenv lps v S H H'}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {p es}, S p → LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p es
  | _, [], _, h => h
  | p, (_, .vlam _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, hcoh, htr, hBu, htyS, hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨0, [idxp, fidp, unp, typ], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      hfv, hlc, hcoh, htr, hBu, htyS, liveVLCtxChainWfCastB_mono_on hm hcl hnp hr⟩
  | p, (_, .vlet _ _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, hcoh1, hcoh2, htrt, htrv, hBu, htyS, hvalT,
      hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ, valp], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      liveExprIn_mono_on hm hcl (ch _ (by simp)) hv, hfv, hlc1, hlc2, hcoh1, hcoh2, htrt, htrv,
      hBu, htyS, hvalT, liveVLCtxChainWfCastB_mono_on hm hcl hnp hr⟩

/-! ## 2. Exact `LkRcAcc` Accounting for `SfTcCaches`, `LkFreshRcOk`, & Stealing Ctors -/

/-- Singleton external refcount contribution (`1` at `x`, `0` elsewhere). -/
@[expose] def rcUnit (x : BitVec 64) : BitVec 64 → Nat :=
  fun p => if p = x then 1 else 0

/-- Exact reference-count multiset held by all occupied `(key, val)` slots of one `LkExprMap`. -/
@[expose] def sfMapSlotRc : List LkExprMapEntryVal → BitVec 64 → Nat
  | [], _ => 0
  | e :: rest, p =>
    (if e.state ≠ 0#32 then rcUnit e.key p + rcUnit e.val p else 0) + sfMapSlotRc rest p

/-- Combined exact refcount multiset held by all `5` `LkExprMap` caches inside `SfTcCaches`. -/
@[expose] def sfTcCachesMapRc (cs : SfTcCaches) (p : BitVec 64) : Nat :=
  sfMapSlotRc cs.mInfer.es p + sfMapSlotRc cs.mInferOnly.es p +
  sfMapSlotRc cs.mWhnf.es p + sfMapSlotRc cs.mWhnfCore.es p +
  sfMapSlotRc cs.mUnfold.es p

theorem sfMapSlotRc_empty_list (n : Nat) (p : BitVec 64) :
    sfMapSlotRc (List.replicate n LkExprMapEntryVal.empty) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, sfMapSlotRc, ih]; rfl

theorem sfMapSlotRc_pos_of_mem {es : List LkExprMapEntryVal} {e : LkExprMapEntryVal}
    (he : e ∈ es) (hst : e.state ≠ 0#32) :
    0 < sfMapSlotRc es e.key ∧ 0 < sfMapSlotRc es e.val := by
  induction es with
  | nil => cases he
  | cons a rest ih =>
    rcases List.mem_cons.mp he with rfl | htl
    · simp only [sfMapSlotRc, hst, ne_eq, not_false_eq_true, ↓reduceIte, rcUnit]
      constructor <;> omega
    · obtain ⟨h1, h2⟩ := ih htl
      simp only [sfMapSlotRc]; omega

theorem sfMapSlotRc_set_empty {es : List LkExprMapEntryVal} {dst : Nat}
    (hdst : dst < es.length) (hemp : (es[dst]'hdst).state = 0#32)
    (key val : BitVec 64) (kh : BitVec 32) (p : BitVec 64) :
    sfMapSlotRc (es.set dst ⟨key, val, kh, 1#32⟩) p =
    sfMapSlotRc es p + rcUnit key p + rcUnit val p := by
  induction es generalizing dst with
  | nil => cases hdst
  | cons a rest ih =>
    cases dst with
    | zero =>
      simp only [List.getElem_cons_zero] at hemp
      simp only [List.set_cons_zero, sfMapSlotRc, hemp, ne_eq, not_true_eq_false, ↓reduceIte]
      have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
      rw [ite_eq_left h10]; omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hemp
      simp only [List.set_cons_succ, sfMapSlotRc]
      rw [ih (by simp at hdst; omega) hemp]; omega

theorem sfMapSlotRc_set_overwrite {es : List LkExprMapEntryVal} {dst : Nat}
    (hdst : dst < es.length) (hocc : (es[dst]'hdst).state ≠ 0#32)
    (vNew : BitVec 64) (p : BitVec 64) :
    sfMapSlotRc (es.set dst { es[dst]'hdst with val := vNew }) p + rcUnit (es[dst]'hdst).val p =
    sfMapSlotRc es p + rcUnit vNew p := by
  induction es generalizing dst with
  | nil => cases hdst
  | cons a rest ih =>
    cases dst with
    | zero =>
      simp only [List.getElem_cons_zero] at hocc ⊢
      simp only [List.set_cons_zero, sfMapSlotRc, hocc, ne_eq, not_false_eq_true, ↓reduceIte]
      omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hocc ⊢
      simp only [List.set_cons_succ, sfMapSlotRc]
      have h := ih (by simp at hdst; omega) hocc
      dsimp only at h ⊢; omega

theorem sfTcCaches_mapRc_set (cs : SfTcCaches) (slot : SfCacheSlot) (ms' : SfMapState)
    (p : BitVec 64) :
    sfTcCachesMapRc (sfSetMap cs slot ms') p + sfMapSlotRc (sfGetMap cs slot).es p =
    sfTcCachesMapRc cs p + sfMapSlotRc ms'.es p := by
  cases slot <;> dsimp only [sfTcCachesMapRc, sfSetMap, sfGetMap] <;> omega

/-- Exact reference-count multiset held by all occupied (`state = 1#64`) slots of one
`LkExprPairSet`. -/
@[expose] def sfPsetSlotRc : List LkExprPairEntryVal → BitVec 64 → Nat
  | [], _ => 0
  | e :: rest, p =>
    (if e.state = 1#64 then rcUnit e.a p + rcUnit e.b p else 0) + sfPsetSlotRc rest p

theorem sfPsetSlotRc_empty_list (n : Nat) (p : BitVec 64) :
    sfPsetSlotRc (List.replicate n LkExprPairEntryVal.empty) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, sfPsetSlotRc, ih]; rfl

theorem sfPsetSlotRc_pos_of_mem {es : List LkExprPairEntryVal} {e : LkExprPairEntryVal}
    (he : e ∈ es) (hst : e.state = 1#64) :
    0 < sfPsetSlotRc es e.a ∧ 0 < sfPsetSlotRc es e.b := by
  induction es with
  | nil => cases he
  | cons a rest ih =>
    rcases List.mem_cons.mp he with rfl | htl
    · simp only [sfPsetSlotRc, hst, ↓reduceIte, rcUnit]
      constructor <;> omega
    · obtain ⟨h1, h2⟩ := ih htl
      simp only [sfPsetSlotRc]; omega

theorem sfPsetSlotRc_set_empty {es : List LkExprPairEntryVal} {dst : Nat}
    (hdst : dst < es.length) (hemp : (es[dst]'hdst).state = 0#64)
    (a b : BitVec 64) (ha hb : BitVec 32) (p : BitVec 64) :
    sfPsetSlotRc (es.set dst ⟨a, b, ha, hb, 1#64⟩) p =
    sfPsetSlotRc es p + rcUnit a p + rcUnit b p := by
  induction es generalizing dst with
  | nil => cases hdst
  | cons x rest ih =>
    cases dst with
    | zero =>
      simp only [List.getElem_cons_zero] at hemp
      simp only [List.set_cons_zero, sfPsetSlotRc, hemp, show (0#64 : BitVec 64) ≠ 1#64 by decide,
        ↓reduceIte]
      omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hemp
      simp only [List.set_cons_succ, sfPsetSlotRc]
      rw [ih (by simp at hdst; omega) hemp]; omega

/-- Power-of-two capacity and exact slab `allocCap` sizing invariant for an `LkExprMap`. -/
@[expose] def SfMapSlabWf (ms : SfMapState) : Prop :=
  ms.entries ≠ 0#64 →
    (ms.cap &&& (ms.cap - 1#64)) = 0#64 ∧
    ms.allocCap = LeanQbe.T.Std.Alloc.Spec.Slab.allocCap (ms.cap.toNat * 24)

/-- Power-of-two capacity and exact slab `allocCap` sizing invariant for an `LkExprPairSet`. -/
@[expose] def SfPsetSlabWf (ps : SfPsetState) : Prop :=
  ps.entries ≠ 0#64 →
    (ps.cap &&& (ps.cap - 1#64)) = 0#64 ∧
    ps.allocCap = LeanQbe.T.Std.Alloc.Spec.Slab.allocCap (ps.cap.toNat * 32)

/-- Combined power-of-two capacity, exact slab `allocCap`, and exact `pDefEq`/`pFail` per-slot RC
ownership (`sfPsetSlotRc cs.pDefEq.es p + sfPsetSlotRc cs.pFail.es p ≤ R_pin p`) invariant across
all `7` `SfTcCaches` tables (ruling out cache-teardown double-free and slab-size drift!). -/
@[expose] def SfCachesSlabRcWf (R_pin : BitVec 64 → Nat) (cs : SfTcCaches) : Prop :=
  SfMapSlabWf cs.mInfer ∧ SfMapSlabWf cs.mInferOnly ∧ SfMapSlabWf cs.mWhnf ∧
  SfMapSlabWf cs.mWhnfCore ∧ SfMapSlabWf cs.mUnfold ∧
  SfPsetSlabWf cs.pDefEq ∧ SfPsetSlabWf cs.pFail ∧
  (∀ p, sfPsetSlotRc cs.pDefEq.es p + sfPsetSlotRc cs.pFail.es p ≤ R_pin p)

theorem sfCachesSlabRcWf_pin_mono {R1 R2 : BitVec 64 → Nat} {cs : SfTcCaches}
    (hle : ∀ p, R1 p ≤ R2 p) (h : SfCachesSlabRcWf R1 cs) : SfCachesSlabRcWf R2 cs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   fun p => Nat.le_trans (h.2.2.2.2.2.2.2 p) (hle p)⟩

theorem sfCachesSlabRcWf_empty {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (h1 : cs.mInfer.entries = 0#64) (h2 : cs.mInferOnly.entries = 0#64)
    (h3 : cs.mWhnf.entries = 0#64) (h4 : cs.mWhnfCore.entries = 0#64)
    (h5 : cs.mUnfold.entries = 0#64) (h6 : cs.pDefEq.entries = 0#64)
    (h7 : cs.pFail.entries = 0#64) (he6 : cs.pDefEq.es = []) (he7 : cs.pFail.es = []) :
    SfCachesSlabRcWf R_pin cs :=
  ⟨fun h => absurd h1 h, fun h => absurd h2 h, fun h => absurd h3 h, fun h => absurd h4 h,
   fun h => absurd h5 h, fun h => absurd h6 h, fun h => absurd h7 h,
   fun _ => by rw [he6, he7]; exact Nat.zero_le _⟩

theorem sfCachesSlabRcWf_of_bufLive_empty {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (hbuf : ∀ q, cs.bufLive q = none) (hw6 : cs.pDefEq.Wf) (hw7 : cs.pFail.Wf) :
    SfCachesSlabRcWf R_pin cs := by
  have hIns : ∀ {A : AllocMap} {b : BitVec 64} {c : Nat},
      (∀ q, (if b = 0#64 then A else AllocMap.insert A b c) q = none) →
      b = 0#64 ∧ ∀ q, A q = none := by
    intro A b c hall
    by_cases hb : b = 0#64
    · exact ⟨hb, fun q => by simpa [hb] using hall q⟩
    · have := hall b; simp [hb, AllocMap.insert] at this
  unfold SfTcCaches.bufLive at hbuf
  obtain ⟨h7, hbuf⟩ := hIns hbuf
  obtain ⟨h6, hbuf⟩ := hIns hbuf
  obtain ⟨h5, hbuf⟩ := hIns hbuf
  obtain ⟨h4, hbuf⟩ := hIns hbuf
  obtain ⟨h3, hbuf⟩ := hIns hbuf
  obtain ⟨h2, hbuf⟩ := hIns hbuf
  obtain ⟨h1, _⟩ := hIns hbuf
  exact sfCachesSlabRcWf_empty h1 h2 h3 h4 h5 h6 h7 (hw6.2.2.1 h6) (hw7.2.2.1 h7)

theorem sfTcCaches_mapRc_update_empty (cs : SfTcCaches) (slot : SfCacheSlot)
    {msA : SfMapState} {dst : Nat} (hdst : dst < msA.es.length)
    (hemp : (msA.es[dst]'hdst).state = 0#32) (key val : BitVec 64) (kh : BitVec 32)
    (hEq : ∀ p, sfMapSlotRc msA.es p = sfMapSlotRc (sfGetMap cs slot).es p) :
    sfTcCachesMapRc (sfSetMap cs slot { msA with es := msA.es.set dst ⟨key, val, kh, 1#32⟩ }) =
    rcAdd1 (rcAdd1 (sfTcCachesMapRc cs) key) val := by
  funext p
  have h1 := sfTcCaches_mapRc_set cs slot { msA with es := msA.es.set dst ⟨key, val, kh, 1#32⟩ } p
  have h2 := sfMapSlotRc_set_empty hdst hemp key val kh p
  have h3 := hEq p
  simp only [rcAdd1, rcUnit] at h1 h2 h3 ⊢; omega

/-- Exact overwrite RC conservation law: incrementing `vNew` and overwriting slot `dst` transfers
exact refcount ownership from `oldV := msA.es[dst].val` out to `rcAdd1 ... oldV` so `lk_dec(oldV)`
succeeds unconditionally via `lkRcAcc_drop_oom_safe` (ZERO `SfMapEvictSafe`!)! -/
theorem sfTcCaches_mapRc_update_overwrite (cs : SfTcCaches) (slot : SfCacheSlot)
    {msA : SfMapState} {dst : Nat} (hdst : dst < msA.es.length)
    (hocc : (msA.es[dst]'hdst).state ≠ 0#32) (vNew : BitVec 64)
    (hEq : ∀ p, sfMapSlotRc msA.es p = sfMapSlotRc (sfGetMap cs slot).es p) :
    rcAdd1 (sfTcCachesMapRc
      (sfSetMap cs slot { msA with es := msA.es.set dst { msA.es[dst]'hdst with val := vNew } }))
      (msA.es[dst]'hdst).val =
    rcAdd1 (sfTcCachesMapRc cs) vNew := by
  funext p
  have h1 := sfTcCaches_mapRc_set cs slot
    { msA with es := msA.es.set dst { msA.es[dst]'hdst with val := vNew } } p
  have h2 := sfMapSlotRc_set_overwrite hdst hocc vNew p
  have h3 := hEq p
  simp only [rcAdd1, rcUnit] at h1 h2 h3 ⊢; omega

private theorem lkInDeg_perm {H : LkHeapMap} {xs ys : List (BitVec 64)}
    (hperm : xs.Perm ys) (p : BitVec 64) : lkInDeg H xs p = lkInDeg H ys p := by
  induction hperm with
  | nil => rfl
  | cons a _ ih => simp only [lkInDeg, ih]
  | swap a b _ => simp only [lkInDeg]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_perm_of_iff {α : Type} {xs ys : List α}
    (h1 : xs.Nodup) (h2 : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr hiff

/-- **Universal `LkFreshRcOk → LkRcAcc` Lift Theorem**:
Any fresh self-contained allocation DAG satisfying `LkFreshRcOk H0 H roots` (as produced by
`lk_lit_type`, `lk_str_lit_to_ctor`, and `lk_tc_is_nat_succ`) preserves exact `LkRcAcc` over
`R0 + roots.count`, `LkHeapWf H`, `LkHeapNoDanglingH H`, `LkHeapMpzWf H`, and `LkHeapMpzBoundWf H`!
-/
theorem lkFreshRcOk_to_lkRcAcc {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat} {roots : List (BitVec 64)}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0)
    (hmpz0 : LkHeapMpzWf H0) (hmpzB0 : LkHeapMpzBoundWf H0)
    (hrc0 : LkRcInv H0 R0) (hR0live : ∀ p, rcSupp R0 p → LkLiveObjAtH H0 p)
    (hfr : LkFreshRcOk H0 H roots) :
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    LkRcInv H (fun p => R0 p + roots.count p) ∧
    (∀ p, rcSupp (fun q => R0 q + roots.count q) p → LkLiveObjAtH H p) := by
  obtain ⟨addrs0, hacc0⟩ := hrc0
  obtain ⟨h0Sub, _, _, _, _, hFrObj, _, _, hRootsFr, addrs, hndA, hdomA, hFrRc⟩ := hfr
  have hwfH : LkHeapWf H := fun p o hp => by
    cases h0 : H0 p with
    | some o0 => exact hwf0 p o0 h0
    | none => exact ⟨(hFrObj p o hp h0).1, (hFrObj p o hp h0).2.1⟩
  have hliveUp : ∀ p, LkLiveObjAtH H0 p → LkLiveObjAtH H p := fun p hp =>
    hp.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, (h0Sub p o ho).2.2⟩)
  have hndH : LkHeapNoDanglingH H := fun p o hp c hc => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hliveUp c (hnd0 p o h0 c hc)
    | none =>
      rcases (hFrObj p o hp h0).2.2.2.2.2 c hc with rfl | hsc | ⟨_, oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, hoc⟩)
  have hmpzH : LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpz0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hmpzBH : LkHeapMpzBoundWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpzB0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hInDegFresh : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (op : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H p = some op → H0 p = none →
      lkInDeg H xs p = lkFreshMapRefs H0 H xs p := by
    intro xs p op hdom hp hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, lkFreshMapRefs, List.map_cons, List.sum_cons, lkFreshObjRefs, hoa]
      cases ha0 : H0 a with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        rw [ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]; rfl
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases hnd0 a oa ha0 p hmem with h0 | hsc | ⟨_, hop0⟩
          · exact (hFrObj p op hp hp0).1 h0
          · rw [(hFrObj p op hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hop0; cases hop0
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hcnt0, Nat.zero_add]
        exact ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
  have hInDegOld : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (o0 : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H0 p = some o0 →
      lkInDeg H xs p = lkInDeg H0 (xs.filter fun q => (H0 q).isSome) p := by
    intro xs p o0 hdom hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, hoa, List.filter_cons]
      cases ha0 : H0 a with
      | none =>
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases (hFrObj a oa hoa ha0).2.2.2.2.2 p hmem with h0 | hsc | ⟨hnone, _⟩
          · exact (hwf0 p o0 hp0).1 h0
          · rw [(hwf0 p o0 hp0).2] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hnone; cases hnone
        simp [Option.isSome_none, hcnt0, ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        simp only [Option.isSome_some, ↓reduceIte, lkInDeg, ha0,
          ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
  have hFiltPerm : (addrs.filter fun q => (H0 q).isSome).Perm addrs0 := by
    refine nodup_perm_of_iff (hndA.filter _) hacc0.1 fun q => ?_
    simp only [List.mem_filter, Option.isSome_iff_exists, ← hdomA q, ← hacc0.2.1 q]
    exact ⟨fun ⟨_, h0⟩ => h0, fun ⟨o0, ho0⟩ => ⟨⟨o0, (h0Sub q o0 ho0).2.2⟩, ⟨o0, ho0⟩⟩⟩
  refine ⟨hwfH, hndH, hmpzH, hmpzBH, ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩, fun p hsupp => ?_⟩
  · cases hp0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 hp0).2.2)
      subst hoEq
      have hrcCnt0 : roots.count p = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hRootsFr p hmem with h0 | hsc | ⟨hnone, _⟩
        · exact (hwf0 p o hp0).1 h0
        · rw [(hwf0 p o hp0).2] at hsc; exact Bool.noConfusion hsc
        · rw [hp0] at hnone; cases hnone
      have hindEq : lkInDeg H addrs p = lkInDeg H0 addrs0 p :=
        (hInDegOld addrs p o (fun x hx => (hdomA x).mpr hx) hp0).trans (lkInDeg_perm hFiltPerm p)
      dsimp only
      rw [hindEq, hrcCnt0, Nat.add_zero]
      exact hacc0.2.2 p o hp0
    | none =>
      have hR0z : R0 p = 0 := by
        by_cases hz : R0 p = 0
        · exact hz
        · exfalso
          rcases hR0live p (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨o0, ho0⟩
          · exact (hFrObj p o hp hp0).1 h0
          · rw [(hFrObj p o hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at ho0; cases ho0
      have hindEq := hInDegFresh addrs p o (fun x hx => (hdomA x).mpr hx) hp hp0
      rcases hFrRc p o hp hp0 with hsk | ⟨h1, hlt, heq⟩
      · exact Or.inl hsk
      · right; dsimp only; rw [hindEq, hR0z, Nat.zero_add]
        simp only [List.count_nil, Nat.add_zero, lkFreshMapRefs, List.map_nil, List.sum_nil] at heq
        unfold lkFreshMapRefs; omega
  · unfold rcSupp at hsupp; dsimp only at hsupp
    by_cases h1 : 0 < R0 p
    · exact hliveUp p (hR0live p h1)
    · have h2 : 0 < roots.count p := by omega
      rcases hRootsFr p (List.count_pos_iff.mp h2) with rfl | hsc | ⟨_, o, ho⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨o, ho⟩)

private theorem lkInDeg_congr_u {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (q : BitVec 64),
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 → ∃ o2, H2 p = some o2 ∧ o2.pay = o1.pay) →
      (∀ p ∈ addrs, H1 p = none → H2 p = none) →
      lkInDeg H1 addrs q = lkInDeg H2 addrs q
  | [], _, _, _ => rfl
  | p :: ps, q, hs, hn => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_u ps q (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
    cases h1 : H1 p with
    | none => rw [hn p List.mem_cons_self h1]
    | some o1 => obtain ⟨o2, h2, hp⟩ := hs p List.mem_cons_self o1 h1; rw [h2]; dsimp only; rw [hp]

private theorem lkInDeg_insert_fresh {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    {addrs : List (BitVec 64)} (hr : r ∉ addrs) (q : BitVec 64) :
    lkInDeg (H.insert r eo) (r :: addrs) q = eo.pay.children.count q + lkInDeg H addrs q := by
  dsimp only [lkInDeg]; simp only [LkHeapMap.insert, ↓reduceIte]; congr 1
  refine lkInDeg_congr_u addrs q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact h1

private theorem lkInDeg_zero_of_fresh {H : LkHeapMap} {addrs : List (BitVec 64)} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false)
    (hfresh : H r = none) : lkInDeg H addrs r = 0 := by
  induction addrs with
  | nil => rfl
  | cons a tl ih =>
    simp only [lkInDeg]; cases ha : H a with
    | none => simp [ih]
    | some oa =>
      have hc0 : oa.pay.children.count r = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hnd a oa ha r hmem with h0 | hsc | ⟨_, hHr⟩
        · exact hr0 h0
        · rw [hrns] at hsc; exact Bool.noConfusion hsc
        · rw [hfresh] at hHr; cases hHr
      simp [hc0, ih]

/-- Exact 1-child stealing allocation under `LkRcAcc`: steals caller's `+1` ref on `u` into the
fresh `rc = 1` object `eo` at `r` (`eo.pay.children = [u]`), yielding `rcAdd1 R r`! -/
theorem lkRcAcc_alloc_steal1 {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {u r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAdd1 R u)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [u]) (huNe : u ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hrNotMem : r ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (h.2.1 r).mpr hm; rw [hfresh] at ho; cases ho
  have hRr0 : R r = 0 := by
    by_cases hz : R r = 0
    · exact hz
    · exfalso
      rcases hRlive r (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, hHr⟩
      · exact hr0 h0
      · rw [hrns] at hsc; exact Bool.noConfusion hsc
      · rw [hfresh] at hHr; cases hHr
  have hindR0 : lkInDeg H addrs r = 0 := lkInDeg_zero_of_fresh hnd hr0 hrns hfresh
  refine ⟨List.nodup_cons.mpr ⟨hrNotMem, h.1⟩, fun p => ?_, fun p o hp => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte, List.mem_cons, false_or]; exact h.2.1 p
  · rw [lkInDeg_insert_fresh hrNotMem p, hch]
    by_cases hpr : p = r
    · subst hpr; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      right; rw [hrc1, hindR0]; unfold rcAdd1
      have hc0 : [u].count p = 0 := List.count_eq_zero.mpr (by simp [Ne.symm huNe])
      rw [hc0, ite_eq_left rfl, hRr0]; decide
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at hp
      rcases h.2.2 p o hp with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inl hsk
      · right; unfold rcAdd1 at hb ⊢; rw [ite_eq_right hpr, Nat.add_zero]
        by_cases hpu : p = u
        · subst hpu; simp only [List.count_singleton_self, ↓reduceIte] at hb ⊢; omega
        · have hc0 : [u].count p = 0 := by simp [Ne.symm hpu]
          rw [hc0]; rw [ite_eq_right hpu] at hb; omega

/-- Exact 2-child stealing allocation under `LkRcAcc`: steals caller's `+1` refs on `a` and `b`
into the fresh `rc = 1` object `eo` at `r` (`eo.pay.children = [a, b]`), yielding `rcAdd1 R r`! -/
theorem lkRcAcc_alloc_steal2 {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {a b r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAdd1 (rcAdd1 R a) b)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [a, b]) (haNe : a ≠ r) (hbNe : b ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hrNotMem : r ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (h.2.1 r).mpr hm; rw [hfresh] at ho; cases ho
  have hRr0 : R r = 0 := by
    by_cases hz : R r = 0
    · exact hz
    · exfalso
      rcases hRlive r (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, hHr⟩
      · exact hr0 h0
      · rw [hrns] at hsc; exact Bool.noConfusion hsc
      · rw [hfresh] at hHr; cases hHr
  have hindR0 : lkInDeg H addrs r = 0 := lkInDeg_zero_of_fresh hnd hr0 hrns hfresh
  refine ⟨List.nodup_cons.mpr ⟨hrNotMem, h.1⟩, fun p => ?_, fun p o hp => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte, List.mem_cons, false_or]; exact h.2.1 p
  · rw [lkInDeg_insert_fresh hrNotMem p, hch]
    by_cases hpr : p = r
    · subst hpr; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      right; rw [hrc1, hindR0]; unfold rcAdd1
      have hc0 : [a, b].count p = 0 :=
        List.count_eq_zero.mpr (by simp [Ne.symm haNe, Ne.symm hbNe])
      rw [hc0, ite_eq_left rfl, hRr0]; decide
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at hp
      rcases h.2.2 p o hp with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inl hsk
      · right; unfold rcAdd1 at hb ⊢; rw [ite_eq_right hpr, Nat.add_zero]
        have hcnt : [a, b].count p = (if p = a then 1 else 0) + (if p = b then 1 else 0) := by
          by_cases h1 : p = a <;> by_cases h2 : p = b
          · subst h1; subst h2; simp
          · subst h1; simp [h2, Ne.symm h2]
          · subst h2; simp [h1, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        rw [hcnt]; omega

/-! ## 3. 19-Rule `(lps, fvSt)`-Scoped Cache Entry Invariants (`SfUnifiedCachesWf`) -/

/-- Scoped 19-rule `infer_cache` (`st+40`, `io = false`) entry invariant. -/
@[expose] def SfUnifiedInferEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap)
    (k val : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H val vE ∧
    ∀ Δ, SfCtxCompatCastB InBound bud env oc lkenv lps vVal fvSt Δ →
      LkExprFVarsIn Δ kE → lkExprLC kE →
      TcInferPreCastB InBound bud env oc lkenv lps vVal Δ false kE →
      SfTcInferPostCastB InBound bud env oc lkenv lps vVal H Δ kE val

/-- Scoped 19-rule `infer_only_cache` (`st+64`, `io = true`) entry invariant, supporting BOTH
standard `SfTcInferPostCastB` entries AND top-boundary sort entries (`Sort 7 : Sort 8`). -/
@[expose] def SfUnifiedInferOnlyEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap)
    (k val : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H val vE ∧
    (∀ uE, lkStripMData kE = .sort uE → LiveExprIn H val (.sort (.succ uE))) ∧
    ((∀ Δ, SfCtxCompatCastB InBound bud env oc lkenv lps vVal fvSt Δ →
        LkExprFVarsIn Δ kE → lkExprLC kE →
        TcInferPreCastB InBound bud env oc lkenv lps vVal Δ true kE →
        SfTcInferPostCastB InBound bud env oc lkenv lps vVal H Δ kE val) ∨
     (∃ uE u', lkStripMData kE = .sort uE ∧ lkLevelToVLevel lps uE = some u' ∧
        LiveExprIn H val (.sort (.succ uE))))

/-- Scoped 19-rule `whnf_cache` / `whnf_core_cache` / `unfold_cache` entry invariant. -/
@[expose] def SfUnifiedWhnfEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap)
    (k val : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H val vE ∧ lkExprLC vE ∧
    ∀ Δ e' A, SfCtxCompatCastB InBound bud env oc lkenv lps vVal fvSt Δ →
      TrExprCohSub InBound bud env oc lkenv lps vVal Δ kE →
      TrExprS env lkenv lps Δ kE e' →
      HasTypeCastB InBound bud env oc lps.length vVal Δ.toVCtx e' A →
      ∃ r', TrExprCohSub InBound bud env oc lkenv lps vVal Δ vE ∧
        TrExprS env lkenv lps Δ vE r' ∧
        IsDefEqCastB InBound bud env oc lps.length vVal Δ.toVCtx e' r' A

/-- Scoped 19-rule symmetric `def_eq_cache` (`st+160`) entry invariant. -/
@[expose] def SfUnifiedDefEqEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap)
    (a b : BitVec 64) : Prop :=
  ∃ aE bE, LiveExprIn H a aE ∧ LiveExprIn H b bE ∧
    ∀ Δ a' b' A, SfCtxCompatCastB InBound bud env oc lkenv lps vVal fvSt Δ →
      TrExprCohSub InBound bud env oc lkenv lps vVal Δ aE →
      TrExprCohSub InBound bud env oc lkenv lps vVal Δ bE →
      ((TrExprS env lkenv lps Δ aE a' ∧ TrExprS env lkenv lps Δ bE b') ∨
       (TrExprS env lkenv lps Δ aE b' ∧ TrExprS env lkenv lps Δ bE a')) →
      (HasTypeCastB InBound bud env oc lps.length vVal Δ.toVCtx a' A ∨
       HasTypeCastB InBound bud env oc lps.length vVal Δ.toVCtx b' A) →
      IsDefEqCastB InBound bud env oc lps.length vVal Δ.toVCtx a' b' A

@[expose] def SfCacheSlot.unifiedEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap) :
    SfCacheSlot → BitVec 64 → BitVec 64 → Prop
  | .infer => SfUnifiedInferEntryOk InBound bud env oc lkenv lps vVal fvSt H
  | .inferOnly => SfUnifiedInferOnlyEntryOk InBound bud env oc lkenv lps vVal fvSt H
  | .whnf | .whnfCore | .unfold => SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H

@[expose] def SfPsetSlot.unifiedEntryOk (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap) :
    SfPsetSlot → BitVec 64 → BitVec 64 → Prop
  | .defEq => SfUnifiedDefEqEntryOk InBound bud env oc lkenv lps vVal fvSt H
  | .fail => SfFailEntryOk H

/-- Every slot in a live `LkExprMap` has `state ∈ {0, 1}` (no tombstones), ensuring
`lk_expr_map_rehash` preserves `sfMapSlotRc` identically across rehashes. -/
@[expose] def SfMapState01 (es : List LkExprMapEntryVal) : Prop :=
  ∀ e ∈ es, e.state = 0#32 ∨ e.state = 1#32

@[expose] def SfPsetState01 (es : List LkExprPairEntryVal) : Prop :=
  ∀ e ∈ es, e.state = 0#64 ∨ e.state = 1#64

/-- Full well-formedness & 19-rule `(lps, fvSt)`-scoped semantic soundness of all `7` `SfTcCaches`
tables (with `pDefEq` & `pFail` roots covered by `R_pin` + `SfPsetState01`, and all `5` `LkExprMap`
slots counted exactly in `sfTcCachesMapRc cs` with `SfMapState01`). -/
@[expose] def SfUnifiedCachesWf (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (vVal : Nat → Nat) (fvSt : SfFVarStore) (H : LkHeapMap)
    (R_pin : BitVec 64 → Nat) (cs : SfTcCaches) : Prop :=
  cs.mInfer.Wf ∧ SfMapState01 cs.mInfer.es ∧
    SfMapSemOk (SfUnifiedInferEntryOk InBound bud env oc lkenv lps vVal fvSt H) cs.mInfer.es ∧
  cs.mInferOnly.Wf ∧ SfMapState01 cs.mInferOnly.es ∧
    SfMapSemOk (SfUnifiedInferOnlyEntryOk InBound bud env oc lkenv lps vVal fvSt H)
      cs.mInferOnly.es ∧
  cs.mWhnf.Wf ∧ SfMapState01 cs.mWhnf.es ∧
    SfMapSemOk (SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H) cs.mWhnf.es ∧
  cs.mWhnfCore.Wf ∧ SfMapState01 cs.mWhnfCore.es ∧
    SfMapSemOk (SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H) cs.mWhnfCore.es ∧
  cs.mUnfold.Wf ∧ SfMapState01 cs.mUnfold.es ∧
    SfMapSemOk (SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H) cs.mUnfold.es ∧
  cs.pDefEq.Wf ∧ SfPsetState01 cs.pDefEq.es ∧
    SfPsetSemOk (SfUnifiedDefEqEntryOk InBound bud env oc lkenv lps vVal fvSt H) cs.pDefEq.es ∧
    (∀ e ∈ cs.pDefEq.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) ∧
  cs.pFail.Wf ∧ SfPsetState01 cs.pFail.es ∧
    SfPsetSemOk (SfFailEntryOk H) cs.pFail.es ∧
    (∀ e ∈ cs.pFail.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b)

theorem sfUnifiedCachesWf_extFramed {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} (hwf : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    LkExtFramed cs.bufLive (cs.mem st) := by
  rcases hwf with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _⟩
  have hM : ∀ (ms : SfMapState) (a : BitVec 64), ms.Wf → ms.entries ≠ 0#64 →
      ∀ m, ms.mem a m → ms.entries ∈ m := fun ms a hw hne _ hm => by
    unfold SfMapState.mem lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
    have hcap0 : ms.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
    have hpos : 0 < ms.es.length := by
      rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
    cases hes : ms.es with
    | nil => rw [hes] at hpos; simp at hpos
    | cons hd tl =>
      rw [hes] at hm; unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm
      exact sep_mem_of_left
        (by fperm hm : (cell64 ms.entries hd.key ⋆ _) _) (fun _ => cell64_mem_base)
  have hP : ∀ (ps : SfPsetState) (a : BitVec 64), ps.Wf → ps.entries ≠ 0#64 →
      ∀ m, ps.mem a m → ps.entries ∈ m := fun ps a hw hne _ hm => by
    unfold SfPsetState.mem lkExprPsetBufFoot at hm; rw [ite_eq_right hne] at hm
    have hcap0 : ps.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
    have hpos : 0 < ps.es.length := by
      rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
    cases hes : ps.es with
    | nil => rw [hes] at hpos; simp at hpos
    | cons hd tl =>
      rw [hes] at hm; unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm
      exact sep_mem_of_left
        (by fperm hm : (cell64 ps.entries hd.a ⋆ _) _) (fun _ => cell64_mem_base)
  have hins : ∀ {ext : AllocMap} {b : BitVec 64} {c : Nat} {P F : Mem 64 → Prop},
      (b ≠ 0#64 → ∀ mP, P mP → b ∈ mP) → LkExtFramed ext F →
      LkExtFramed (if b = 0#64 then ext else AllocMap.insert ext b c) (P ⋆ F) := by
    intro ext b c P F hPb hF; by_cases hb : b = 0#64
    · rw [ite_eq_left hb]; exact lkExtFramed_sep_right hF
    · rw [ite_eq_right hb]; exact lkExtFramed_insert (hPb hb) hF
  have h7 := hins (c := cs.pFail.allocCap) (hP _ (st + 184#64) w7)
    (hins (c := cs.pDefEq.allocCap) (hP _ (st + 160#64) w6)
    (hins (c := cs.mUnfold.allocCap) (hM _ (st + 136#64) w5)
    (hins (c := cs.mWhnfCore.allocCap) (hM _ (st + 112#64) w4)
    (hins (c := cs.mWhnf.allocCap) (hM _ (st + 88#64) w3)
    (hins (c := cs.mInferOnly.allocCap) (hM _ (st + 64#64) w2)
    (hins (c := cs.mInfer.allocCap) (hM _ (st + 40#64) w1) (lkExtFramed_empty emp)))))))
  intro q c hqc m hm
  exact h7 q c hqc m (by unfold SfTcCaches.mem at hm; rw [sep_emp]; fperm hm)

theorem sfUnifiedCachesWf_mono_on {InBound bud env oc lkenv lps vVal fvSt H H' R_pin}
    {cs : SfTcCaches} (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q) p → LkLiveObjAtH H p)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H')
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H' R_pin cs := by
  let S := HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))
  have hcl : HeapClosed H S := heapClosed_reach H _
  have hfp : LiveFootprint H S := liveFootprint_reach hnd hRlive
  have hpinReach : ∀ p, HeapReach H (rcSupp R_pin) p → S p :=
    heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only; omega
  have hpinLift : ∀ p, HeapReach H (rcSupp R_pin) p → HeapReach H' (rcSupp R_pin) p := fun p hp =>
    heapReach_of_heapLeOn (liveFootprint_reach hnd fun q hq =>
      hRlive q (by unfold rcSupp at *; dsimp only; omega))
      (LkHeapLeOn.anti hpinReach hle) (fun _ h => TwoZoneReach.root h) p hp
  have mkM : ∀ {k v}, S k → S v →
      (SfUnifiedInferEntryOk InBound bud env oc lkenv lps vVal fvSt H k v →
        SfUnifiedInferEntryOk InBound bud env oc lkenv lps vVal fvSt H' k v) ∧
      (SfUnifiedInferOnlyEntryOk InBound bud env oc lkenv lps vVal fvSt H k v →
        SfUnifiedInferOnlyEntryOk InBound bud env oc lkenv lps vVal fvSt H' k v) ∧
      (SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H k v →
        SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps vVal fvSt H' k v) := by
    intro k v hSk hSv
    refine ⟨fun ⟨kE, vE, hk, hv, hp⟩ => ⟨kE, vE, liveExprIn_mono_on hle hcl hSk hk,
      liveExprIn_mono_on hle hcl hSv hv, fun Δ hc hfv hlc hpre =>
        (hp Δ hc hfv hlc hpre).mono_on hle hcl hSv⟩,
      fun ⟨kE, vE, hk, hv, hsort, hor⟩ => ⟨kE, vE, liveExprIn_mono_on hle hcl hSk hk,
        liveExprIn_mono_on hle hcl hSv hv,
        fun uE hst => liveExprIn_mono_on hle hcl hSv (hsort uE hst),
        hor.imp
          (fun hp Δ hc hfv hlc hpre => (hp Δ hc hfv hlc hpre).mono_on hle hcl hSv)
          (fun ⟨uE, u', hs, hu, hvS⟩ => ⟨uE, u', hs, hu, liveExprIn_mono_on hle hcl hSv hvS⟩)⟩,
      fun ⟨kE, vE, hk, hv, hlc, hp⟩ => ⟨kE, vE, liveExprIn_mono_on hle hcl hSk hk,
        liveExprIn_mono_on hle hcl hSv hv, hlc, hp⟩⟩
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7⟩
  refine ⟨w1, z1, fun e he hst => ?_, w2, z2, fun e he hst => ?_, w3, z3, fun e he hst => ?_,
    w4, z4, fun e he hst => ?_, w5, z5, fun e he hst => ?_,
    w6, z6, fun e he hst => ?_, fun e he hst => ?_,
    w7, z7, fun e he hst => ?_, fun e he hst => ?_⟩
  · obtain ⟨h1, h2⟩ := sfMapSlotRc_pos_of_mem he hst
    exact (mkM (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))
      (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))).1 (s1 e he hst)
  · obtain ⟨h1, h2⟩ := sfMapSlotRc_pos_of_mem he hst
    exact (mkM (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))
      (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))).2.1 (s2 e he hst)
  · obtain ⟨h1, h2⟩ := sfMapSlotRc_pos_of_mem he hst
    exact (mkM (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))
      (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))).2.2 (s3 e he hst)
  · obtain ⟨h1, h2⟩ := sfMapSlotRc_pos_of_mem he hst
    exact (mkM (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))
      (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))).2.2 (s4 e he hst)
  · obtain ⟨h1, h2⟩ := sfMapSlotRc_pos_of_mem he hst
    exact (mkM (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))
      (TwoZoneReach.root (by unfold rcSupp sfTcCachesMapRc; dsimp only; omega))).2.2 (s5 e he hst)
  · obtain ⟨aE, bE, ha, hb, hp⟩ := s6 e he hst
    obtain ⟨ra, rb⟩ := r6 e he hst
    exact ⟨aE, bE, liveExprIn_mono_on hle hcl (hpinReach _ ra) ha,
      liveExprIn_mono_on hle hcl (hpinReach _ rb) hb, hp⟩
  · obtain ⟨ra, rb⟩ := r6 e he hst; exact ⟨hpinLift _ ra, hpinLift _ rb⟩
  · obtain ⟨⟨aE, ha⟩, ⟨bE, hb⟩⟩ := s7 e he hst
    obtain ⟨ra, rb⟩ := r7 e he hst
    exact ⟨⟨aE, liveExprIn_mono_on hle hcl (hpinReach _ ra) ha⟩,
           ⟨bE, liveExprIn_mono_on hle hcl (hpinReach _ rb) hb⟩⟩
  · obtain ⟨ra, rb⟩ := r7 e he hst; exact ⟨hpinLift _ ra, hpinLift _ rb⟩

theorem sfUnifiedCachesWf_mono_Rpin {InBound bud env oc lkenv lps vVal fvSt H R1 R2 cs}
    (hle : ∀ p, R1 p ≤ R2 p)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R1 cs) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R2 cs := by
  have hsub := heapReach_mono_root (H := H) (R1 := rcSupp R1) (R2 := rcSupp R2)
    fun p hp => Nat.lt_of_lt_of_le hp (hle p)
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7⟩
  exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, fun e he hst => ⟨hsub _ (r6 e he hst).1, hsub _ (r6 e he hst).2⟩,
    w7, z7, s7, fun e he hst => ⟨hsub _ (r7 e he hst).1, hsub _ (r7 e he hst).2⟩⟩

theorem sfUnifiedCachesWf_storeLe {InBound bud env oc lkenv lps vVal fvSt1 fvSt2 H R_pin cs}
    (hle : SfFVarStore.Le fvSt1 fvSt2)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt1 H R_pin cs) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt2 H R_pin cs := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7⟩
  exact ⟨w1, z1, fun e he hst => let ⟨kE, vE, hk, hv, hp⟩ := s1 e he hst
      ⟨kE, vE, hk, hv, fun Δ hc => hp Δ (sfCtxCompatCastB_of_storeLe hle hc)⟩,
    w2, z2, fun e he hst => let ⟨kE, vE, hk, hv, hsort, hor⟩ := s2 e he hst
      ⟨kE, vE, hk, hv, hsort,
        hor.imp (fun hp Δ hc => hp Δ (sfCtxCompatCastB_of_storeLe hle hc)) id⟩,
    w3, z3, fun e he hst => let ⟨kE, vE, hk, hv, hlc, hp⟩ := s3 e he hst
      ⟨kE, vE, hk, hv, hlc, fun Δ e' A hc => hp Δ e' A (sfCtxCompatCastB_of_storeLe hle hc)⟩,
    w4, z4, fun e he hst => let ⟨kE, vE, hk, hv, hlc, hp⟩ := s4 e he hst
      ⟨kE, vE, hk, hv, hlc, fun Δ e' A hc => hp Δ e' A (sfCtxCompatCastB_of_storeLe hle hc)⟩,
    w5, z5, fun e he hst => let ⟨kE, vE, hk, hv, hlc, hp⟩ := s5 e he hst
      ⟨kE, vE, hk, hv, hlc, fun Δ e' A hc => hp Δ e' A (sfCtxCompatCastB_of_storeLe hle hc)⟩,
    w6, z6, fun e he hst => let ⟨aE, bE, ha, hb, hp⟩ := s6 e he hst
      ⟨aE, bE, ha, hb, fun Δ a' b' A hc => hp Δ a' b' A (sfCtxCompatCastB_of_storeLe hle hc)⟩,
    r6, w7, z7, s7, r7⟩

theorem sfUnifiedCachesWf_rekey_lps {InBound bud env oc lkenv lps1 lps2 vVal fvSt1 fvSt2 H R_pin cs}
    (hEmp : cs.semEmpty)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps1 vVal fvSt1 H R_pin cs) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps2 vVal fvSt2 H R_pin cs := by
  rcases hcs with ⟨w1, z1, _, w2, z2, _, w3, z3, _, w4, z4, _, w5, z5, _,
    w6, z6, _, r6, w7, z7, s7, r7⟩
  rcases hEmp with ⟨e1, e2, e3, e4, e5, e6⟩
  exact ⟨w1, z1, fun e he hst => absurd (e1 e he) hst,
    w2, z2, fun e he hst => absurd (e2 e he) hst,
    w3, z3, fun e he hst => absurd (e3 e he) hst,
    w4, z4, fun e he hst => absurd (e4 e he) hst,
    w5, z5, fun e he hst => absurd (e5 e he) hst,
    w6, z6, fun e he hst => absurd (e6 e he) hst, r6, w7, z7, s7, r7⟩

/-- Memory-level emptiness predicate for the `6` `lps`-dependent TypeChecker caches at `st`:
each cache's `len` header word (`+16` within the `24`-byte header at offsets `40, 64, 88, 112,
136, 160`) is `0#64` (satisfied both on fresh empty caches and after `lk_tc_clear_caches`). -/
@[expose] def SfUnifiedCachesEmptyAt (st : BitVec 64) (m : Mem 64) : Prop :=
  (∃ R, (cell64 (st + 56#64) 0#64 ⋆ R) m) ∧
  (∃ R, (cell64 (st + 80#64) 0#64 ⋆ R) m) ∧
  (∃ R, (cell64 (st + 104#64) 0#64 ⋆ R) m) ∧
  (∃ R, (cell64 (st + 128#64) 0#64 ⋆ R) m) ∧
  (∃ R, (cell64 (st + 152#64) 0#64 ⋆ R) m) ∧
  (∃ R, (cell64 (st + 176#64) 0#64 ⋆ R) m)

theorem sfUnifiedCachesEmptyAt_to_semEmpty {InBound bud env oc lkenv lps vVal fvSt H R_pin st m}
    {cs : SfTcCaches} {Rest : Mem 64 → Prop}
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hmem : (cs.mem st ⋆ Rest) m)
    (hEmp : SfUnifiedCachesEmptyAt st m) : cs.semEmpty := by
  have mapCnt0 : ∀ es, SfMapState01 es → lkExprMapCountUsed es = 0 →
      ∀ e ∈ es, e.state = 0#32 := by
    intro es; induction es with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro h01 hcnt e he
      simp only [lkExprMapCountUsed] at hcnt
      rcases List.mem_cons.mp he with rfl | hxs
      · rcases h01 e List.mem_cons_self with h0 | h1
        · exact h0
        · rw [h1] at hcnt; simp at hcnt
      · exact ih (fun y hy => h01 y (List.mem_cons_of_mem _ hy)) (by omega) e hxs
  have psetCnt0 : ∀ es, SfPsetState01 es → lkExprPsetCountUsed es = 0 →
      ∀ e ∈ es, e.state = 0#64 := by
    intro es; induction es with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro h01 hcnt e he
      simp only [lkExprPsetCountUsed] at hcnt
      rcases List.mem_cons.mp he with rfl | hxs
      · rcases h01 e List.mem_cons_self with h0 | h1
        · exact h0
        · rw [h1] at hcnt; simp at hcnt
      · exact ih (fun y hy => h01 y (List.mem_cons_of_mem _ hy)) (by omega) e hxs
  have mapEmpty : ∀ (ms : SfMapState) (p : BitVec 64) (Rm : Mem 64 → Prop),
      ms.Wf → SfMapState01 ms.es → (ms.mem p ⋆ Rm) m →
      (∃ R0, (cell64 (p + 16#64) 0#64 ⋆ R0) m) → ∀ e ∈ ms.es, e.state = 0#32 := by
    intro ms p Rm hw h01 hm ⟨R0, h0⟩
    unfold SfMapState.mem lkExprMapHdrMem at hm
    have hlen : ms.len = 0#64 :=
      Option.some.inj ((loadVal_cell64 (by fperm hm : (cell64 (p + 16#64) ms.len ⋆ _) m)).symm.trans
        (loadVal_cell64 h0))
    by_cases he0 : ms.entries = 0#64
    · rw [hw.2.2.1 he0]; intro _ h; cases h
    · have hc := (hw.2.2.2 he0).2.2.1; rw [hlen] at hc
      exact mapCnt0 ms.es h01 (Nat.eq_zero_of_le_zero hc)
  have psetEmpty : ∀ (ps : SfPsetState) (p : BitVec 64) (Rm : Mem 64 → Prop),
      ps.Wf → SfPsetState01 ps.es → (ps.mem p ⋆ Rm) m →
      (∃ R0, (cell64 (p + 16#64) 0#64 ⋆ R0) m) → ∀ e ∈ ps.es, e.state = 0#64 := by
    intro ps p Rm hw h01 hm ⟨R0, h0⟩
    unfold SfPsetState.mem lkExprPsetHdrMem at hm
    have hlen : ps.len = 0#64 :=
      Option.some.inj ((loadVal_cell64 (by fperm hm : (cell64 (p + 16#64) ps.len ⋆ _) m)).symm.trans
        (loadVal_cell64 h0))
    by_cases he0 : ps.entries = 0#64
    · rw [hw.2.2.1 he0]; intro _ h; cases h
    · have hc := (hw.2.2.2 he0).2.2.1; rw [hlen] at hc
      exact psetCnt0 ps.es h01 (Nat.eq_zero_of_le_zero hc)
  rcases hcs with ⟨w1, z1, _, w2, z2, _, w3, z3, _, w4, z4, _, w5, z5, _,
    w6, z6, _, _, _, _, _, _⟩
  rcases hEmp with ⟨e1, e2, e3, e4, e5, e6⟩
  unfold SfTcCaches.mem at hmem
  have a1 : st + 40#64 + 16#64 = st + 56#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : st + 64#64 + 16#64 = st + 80#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : st + 88#64 + 16#64 = st + 104#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : st + 112#64 + 16#64 = st + 128#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : st + 136#64 + 16#64 = st + 152#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : st + 160#64 + 16#64 = st + 176#64 := by rw [BitVec.add_assoc]; rfl
  exact ⟨mapEmpty _ _ _ w1 z1 (by fperm hmem) (a1 ▸ e1),
    mapEmpty _ _ _ w2 z2 (by fperm hmem) (a2 ▸ e2),
    mapEmpty _ _ _ w3 z3 (by fperm hmem) (a3 ▸ e3),
    mapEmpty _ _ _ w4 z4 (by fperm hmem) (a4 ▸ e4),
    mapEmpty _ _ _ w5 z5 (by fperm hmem) (a5 ▸ e5),
    psetEmpty _ _ _ w6 z6 (by fperm hmem) (a6 ▸ e6)⟩

/-! ## 4. Unified Config, `lkEnvLiveMemVerCov`, `SF-4a` Mode-V Accel, & `SfUnifiedTcInvAt` -/

/-- Polymorphic caller RC + scratch-allocation + separation frame (`SF-2b2` + `SF-C2` unified!). -/
abbrev SfUnifiedFrame : Type := (BitVec 64 → Nat) × AllocMap × (Mem 64 → Prop)

/-- Unified immutable TypeChecker configuration combining `SF-2a1`, `SF-2a2`, `SF-2b2`, and `SF-C2`.
-/
structure SfUnifiedTcCfg (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) where
  base : SfTcConfig
  R_env : BitVec 64 → Nat
  envPNe : base.envP ≠ 0#64

/-- Combined reachability from `cfg.R_env` and caller RC multiset `R`. -/
@[expose] def sfRcReach {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (H : LkHeapMap) (R : BitVec 64 → Nat) :
    BitVec 64 → Prop :=
  HeapReach H (rcSupp (rcFull cfg.R_env R))

/-- `lkEnvLiveMemCov` (`SF-2b2`) paired with pinned version word `envVer` and power-of-two capacity
(`SF-2a2`'s `lkEnvLiveMemVer`)! -/
@[expose] def lkEnvLiveMemVerCov (H : LkHeapMap) (R_env : BitVec 64 → Nat)
    (envP envVer : BitVec 64) (lkenv : LkEnv) (m : Mem 64) : Prop :=
  lkEnvLiveMemCov H R_env envP lkenv m ∧ UpCell64 m (envP + 40#64) envVer ∧
  ∀ cap Rc, (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
    (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59

theorem lkEnvLiveMemVerCov_to_ver {H R_env envP envVer lkenv m}
    (h : lkEnvLiveMemVerCov H R_env envP envVer lkenv m) :
    lkEnvLiveMemVer H envP envVer lkenv m :=
  ⟨lkEnvLiveMemCov_to_liveMem h.1, h.2.1, h.2.2⟩

theorem lkEnvLiveMemVerCov_mono_on {H H' R_env envP envVer lkenv m}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R_env p → LkLiveObjAtH H p)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H')
    (h : lkEnvLiveMemVerCov H R_env envP envVer lkenv m) :
    lkEnvLiveMemVerCov H' R_env envP envVer lkenv m :=
  ⟨lkEnvLiveMemCov_mono_on hnd hR hle h.1, h.2.1, h.2.2⟩

/-- Unified `LkTwoZoneExtInv` + `LkRcAcc` core invariant exposed to Mode-V AccelHook callbacks
(`raw` buffer of size `capRaw` tracked inside `AllocMap` alongside `cs.bufLive` and `A`). -/
@[expose] def SfUnifiedCoreInv {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (raw : BitVec 64) (capRaw : Nat)
    (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat),
    let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
    let ext : AllocMap := allocMapUnion cs.bufLive A
    ext raw = none ∧
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
    LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (ext.insert raw capRaw) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F) m

/-- Unified Live Mode-V (`hooks ≠ 0`) 19-rule `IsDefEqCastB` + `LkRcAcc` soundness contract for
`lk_cpp0_try_reduce_accel_gated`, returning `rcAdd1 R r` on hit (`werr = 0 ∧ r ≠ 0`) and preserving
`LkHeapLeOn (sfRcReach cfg H R) H H'` unconditionally! -/
@[expose] def SfUnifiedModeVAccelSound {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (raw e : BitVec 64) (e' Aty : VExpr) (cb cbCtx : BitVec 64)
    (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
    (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
    okV lps →
    LkExtFramed A Fcall →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
    raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
    SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw
      (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
         fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
       region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
      (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
      (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
      LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
      (werr ≠ 0#32 → r = 0#64) →
      (werr = 0#32 → r ≠ 0#64 →
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      SfUnifiedCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A Δ lps k
        raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
           cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
      Q (r, ()) m3) →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
      (fun _ _ _ _ => False)

/-- Unified hooks footprint supporting BOTH Plain (`hooks = 0#64`) AND Live Mode-V (`hooks ≠ 0`). -/
@[expose] def SfUnifiedHooksMem {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (m : Mem 64) : Prop :=
  (cfg.base.hooks = 0#64 ∧ emp m) ∨
  (cfg.base.hooks ≠ 0#64 ∧ ∃ cb cbCtx inHook wpMode hits misses rej,
    lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej m ∧
    SfUnifiedModeVAccelSound cfg Ψ)

/-- **Unified Wave-D TypeChecker Invariant (`SfUnifiedTcInvAt`)**:
combines `SF-2a1` (`LkTwoZoneInv` / `LkHeapTcWf`), `SF-2a2` (`LkTwoZoneExtInv` / `SfTcCaches` /
`(lps, fvSt)`-scoped caches / `lkEnvLiveMemVer` / `SfModeVAccelSound`), `SF-2b2` (exact `LkRcAcc`
over `R_loc + R_env + R_caller` + `A_scratch` `AllocMap` frame), `SF-4a` (`NativeBinCb` Mode-V),
and `SF-C2` (19-rule `IsDefEqCastB` + polymorphic `Frame`)! -/
@[expose] def SfUnifiedTcInvAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (Fr : SfUnifiedFrame) (Δ : VLCtx)
    (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  let R := Fr.1
  let A := Fr.2.1
  let F := Fr.2.2
  LkExtFramed A F ∧
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat),
    let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
    LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Existentialized `fvSt` wrapper matching `TcLowerCicInvH`'s exact signature
`LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop`. -/
@[expose] def SfUnifiedTcInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfUnifiedFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m

theorem SfUnifiedTcInvAt.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, hcs0, _, _, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcs0

theorem SfUnifiedTcInvAt.to_heapWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    LkHeapWf H := by
  rcases h with ⟨_, _, _, _, _, hwf, _⟩; exact hwf

theorem SfUnifiedTcInvAt.to_noDangling {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    LkHeapNoDanglingH H := by
  rcases h with ⟨_, _, _, _, _, _, hnd, _⟩; exact hnd

theorem SfUnifiedTcInvAt.to_rcInv {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    LkRcInv H (rcFull cfg.R_env Fr.1) := by
  rcases h with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, hrc, _⟩
  exact lkRcInv_weaken_R (fun p => Nat.le_add_left _ _) hrc

theorem SfUnifiedTcInvAt.objs_exprMemDet {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hNoSyn : LkHeapNoNonMissingSyntaxMData H) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mObjs : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      lkHeapObjsMem H addrs mObjs ∧
      (MultiHeapInv cfg.base.rt regs live ⋆ Eq mObjs ⋆ F0) m ∧
      UnivTcWhnfDeepWpDecOom.LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs ∧
      LkExprMemDet (LiveNatIn H) (fun _ _ => False) mObjs := by
  rcases h with ⟨_, dyn, cs, R_pin, _, hwfH, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  obtain ⟨mTZ, mOth, hu1, hd1, ⟨_, hzp⟩, _⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.2.1) ⋆ _) m)
  obtain ⟨mz, mp, huz, hdz, hzone, _⟩ := sep_iff.mp hzp
  rcases hzone with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    hnd, _, _, hdomH, _, _, _, _, _, _, _, _, _, _, hmZone⟩
  have hsplit : (lkHeapObjsMem H addrs ⋆
      (MultiHeapInv cfg.base.rt regs live ⋆
       (lkRtMetaMem cfg.base.rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp ⋆ Eq mOth))) m := by
    have ha : ((MultiHeapInv cfg.base.rt regs live ⋆ lkRtMetaMem cfg.base.rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) mTZ :=
      sep_iff.mpr ⟨mz, mp, huz, hdz, hmZone, rfl⟩
    have hb := sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, ha, rfl⟩; fperm hb
  obtain ⟨mObjs, mRest, huO, hdO, hmObjs, hRest⟩ := sep_iff.mp hsplit
  have hnsObjs : UnivTcWhnfDeepWpDecOom.LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs :=
    hNoSyn H addrs mObjs hnd hdomH (fun _ o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl⟩) hmObjs
  have hdetObjs : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mObjs :=
    UnivTcWhnfDeepWpDecOom.lkExprMemDet_of_no_nonmissing_syntax
      (fun _ _ _ h1 h2 => liveNatIn_func hwfH h1 h2) hnsObjs
  have hpack : (MultiHeapInv cfg.base.rt regs live ⋆ Eq mObjs ⋆
      (lkRtMetaMem cfg.base.rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp ⋆ Eq mOth)) m := by
    have h0 := sep_iff.mpr ⟨mObjs, mRest, huO, hdO, rfl, hRest⟩; fperm h0
  exact ⟨regs, live, addrs, mObjs, _, hnd, hdomH, hmObjs, hpack, hnsObjs, hdetObjs⟩

/-! ## 5. Direct `SF-4a` Wiring (`lk_sf_native_bin_cb_sound_bounded8` → `SfUnifiedModeVAccelSound`)
& Concrete Mode-V Miss Witness -/

/-- Direct `SF-4a` Mode-V callback bridge (`Sort 0..8`, `0` extra hypotheses beyond `std3`!):
whenever a live Mode-V callback `Ψ` executes `lk_sf_native_bin_cb` matching `bin ∈ bins` after
passing `lkQbe3ProofGateB8` and returning either `0#64` (miss) or freshly allocated `C.lkUInt64 rc`
with `LkRcAcc` (`rcAdd1 R r`), `lk_sf_native_bin_cb_sound_bounded8` + `isDefEqB_to_castB`
discharges **100% of `SfUnifiedModeVAccelSound` under 19-rule `IsDefEqCastB (fun k => k ≤ 8)`**! -/
theorem sfUnifiedModeVAccelSound_of_nativeBinCb8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfUnifiedCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A Δ lps k
          raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfUnifiedModeVAccelSound cfg Ψ := by
  intro fvSt H R A Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses rej fuel0 capRaw Fcall
    m2 Q hv hFr ⟨eE, he, hlcE, hcohE, htrE⟩ heT hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A Δ lps k raw e eE cb cbCtx inHook wpMode hits misses rej fuel0 capRaw
    Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨bin, hbin, b0, b1, workCap, h, rc, rfl, hgate, hrcExec, hhWf, hrLive, hlcR, hcohR,
    htrR, htrApp⟩ := hhit hw0 hr0
  obtain ⟨_, h', _, htrH, hdefB, _, _⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith hbin hgate hrcExec hhWf
  have hcast0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v []
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqB_to_castB (hdefB lps.length v)
  have hcastΔ : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqCastB_lift_closed0 hmE.metaCast.closed hmE.curIdx_lt hcast0 C.vUInt64Type_wf.2
  have htrApp' := htrApp h' htrH
  have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      e' (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htrE htrApp'
      (hcohE.top _ _ htrE htrApp') heT
  have hcastAty := hmE.metaCast.defeq_cast hcastΔ (IsDefEqCastB.refl_r heEq)
  exact ⟨C.vUInt64 rc, ⟨C.lkUInt64 rc, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

/-- Concrete positive Mode-V non-vacuity witness for `SfUnifiedModeVAccelSound` using real
zero-side-effect miss callback `sfMissCodeSpecEnv` (`hooks ≠ 0`, `cb ≠ 0`, `wpMode ≠ 0`,
`inHook = 0`)! -/
theorem sfUnifiedModeVAccelSound_miss_witness {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (hHooksNe : cfg.base.hooks ≠ 0#64) :
    SfUnifiedModeVAccelSound cfg sfMissCodeSpecEnv := by
  intro fvSt H R A Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses rej fuel0 capRaw Fcall
    m2 Q _ _ ⟨eE, he, _, _, _⟩ _ hcb0 hwp0 hin0 hraw0 _ hfl0 hCore hQ
  rcases hCore with ⟨dyn, cs, R_pin, hrawNone, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hm2⟩
  have hinv : LkLiveHeapInv cfg.base.rt H m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hcs0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  let Frest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0
      0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    region (raw + 96#64) (capRaw - 96) ⋆ Fcall
  have hmH :
      (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Frest) m2 := by
    dsimp only [Frest]; fperm hm2
  have hRet0 : ∀ (ih' : BitVec 32) (hi' mi' rj' : BitVec 64) (m3 : Mem 64),
      (lkAccelHooksMem cfg.base.hooks cb cbCtx ih' wpMode hi' mi' rj' ⋆ Frest) m3 →
      Q (0#64, ()) m3 := fun ih' hi' mi' rj' m3 hm3 =>
    hQ 0#64 H cb cbCtx ih' wpMode hi' mi' rj' 0#32 0#32 1#32 1#32 cfg.base.envP 0#64 0#64 0#64 0#64
      0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m3 (LkHeapLeOn.refl _ H) hfl0 (fun _ => rfl)
      (fun _ h => absurd rfl h) (by
        rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
        exact ⟨dyn, cs, R_pin, hrawNone, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
          hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm3; fperm hm3⟩)
  have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
  have heP := hExprProps he
  have hnotDis : ¬ (cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32) := by
    rintro (h | h | h); exact hcb0 h; exact hwp0 h; exact h hin0
  have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
    rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Frest, hmH, ?_⟩
  rw [ite_eq_right hnotDis, ite_eq_right hnotBadE]
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 inHook hits misses (rej + 1#64)
  · rw [ite_eq_right htag5]
    refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact hRet0 inHook hits misses (rej + 1#64)
    · rw [ite_eq_right hgrE]
      have htag5Eq : eHdr.tag = 5#8 := Decidable.of_not_not htag5
      have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
          (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
        have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
            t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
          intro t objs sc ht hc
          obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
          have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1
          have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2
          have hwEq : hdr'.toWord = eHdr.toWord :=
            Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
              (loadVal_cell64 (by fperm h2)))
          have hEq : hdr' = eHdr := by
            rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
          rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
        cases eE with
        | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | const _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
      obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
      obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
      refine ⟨ap, Ra, hmAp, ?_⟩
      have haP := hExprProps ha
      have hnotBadA : ¬ (ap = 0#64 ∨ isTaggedScalar ap = true) := by
        rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h
      rw [ite_eq_right hnotBadA]
      obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
      refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
      by_cases hgrA : lkDataIsGround a.data = false
      · rw [ite_eq_left hgrA]; exact hRet0 inHook hits misses (rej + 1#64)
      · rw [ite_eq_right hgrA]; intro m1 hm1
        dsimp only [sfMissCodeSpecEnv]; rw [dite_eq_left rfl]
        refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, Frest, hm1, ?_⟩
        rw [ite_eq_left rfl, ite_eq_right hraw0]
        refine ⟨0#32, _, by
          dsimp only [Frest, TypeChecker.LiveAccelWp.lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
        rw [ite_eq_left rfl]
        exact fun m3 hm3 => hRet0 0#32 hits (misses + 1#64) rej m3 hm3

/-! ## 6. All `13` Structural `inv_*` Fields Discharged on `SfUnifiedTcInvAt` -/

theorem sfu_inv_mono {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k1 k2 m}
    (hle : k1 ≤ k2)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k1 m) :
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k2 m := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  exact ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Nat.le_trans hfl hle,
    h11, h12, h13, h14, h15, hmem⟩

theorem sfu_inv_wf {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) : LkHeapWf H :=
  hm.to_heapWf

theorem sfu_inv_noDangling {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) : LkHeapNoDanglingH H :=
  hm.to_noDangling

theorem sfu_inv_mdata_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m p eE}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H p eE) : lkMDataDepth eE ≤ cfg.base.M := by
  rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩
  exact (htc.2.2 p eE he).1

theorem sfu_inv_ptrs {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    (∃ R1, (cell64 cfg.base.tc cfg.base.st ⋆ R1) m) ∧
    (∃ R2, (cell64 cfg.base.st cfg.base.rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64) := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
    ⟨cfg.base.envP, _, by fperm hmem, cfg.envPNe⟩⟩

theorem sfu_inv_err {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ err R, (cell (t := i32) (cfg.base.tc + 72#64) err ⋆ R) m := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmem
  exact ⟨dyn.err, _, by fperm hmem⟩

theorem sfu_inv_hooks {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ hooks R, (cell64 (cfg.base.tc + 104#64) hooks ⋆ R) m := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨cfg.base.hooks, _, by fperm hmem⟩

theorem sfu_inv_eager {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ er R, (cell (t := i32) (cfg.base.tc + 36#64) er ⋆ R) m ∧
      ∀ v' m', (cell (t := i32) (cfg.base.tc + 36#64) v' ⋆ R) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.er, _, by fperm hmem, fun v' m' hm' =>
    ⟨hFr, { dyn with er := v' }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl,
      h11, h12, h13, h14, h15, by unfold lkTypeCheckerMem; fperm hm'⟩⟩

theorem sfu_inv_lparams {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lpsOld lpsNew lp k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lpsOld k m)
    (hlp : LiveLpsIn H lp lpsNew)
    (hlpCov : lp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) lp)
    (hSw : lpsNew = lpsOld ∨ (Δ = .empty ∧ SfUnifiedCachesEmptyAt cfg.base.st m)) :
    ∃ prevLp R, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R) m ∧ LkLiveObjAtH H prevLp ∧
      (∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ R) m1 →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lpsNew k m1) ∧
      (∀ H2 fvSt2 Fr2 k' m2,
        LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H2 →
        (prevLp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) prevLp) →
        (lpsNew = lpsOld ∨ SfUnifiedCachesEmptyAt cfg.base.st m2) →
        SfUnifiedTcInvAt cfg Ψ fvSt2 H2 Fr2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.base.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R2) m3 →
            SfUnifiedTcInvAt cfg Ψ fvSt2 H2 Fr2 Δ lpsOld k' m3) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlpOld, hrlpOld, hmem⟩
  unfold lkTypeCheckerMem at hmem
  have hlpLive : LkLiveObjAtH H dyn.lpP := liveLpsIn_liveObjAt hlpOld
  have hlpReachFull :
      lp = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) lp :=
    hlpCov.imp id (heapReach_mono_root (fun q hq => by unfold rcSupp at *; dsimp only; omega) lp)
  have hNewOk :
      SfUnifiedCachesWf InBound bud env oc lkenv lpsNew v fvSt H R_pin cs ∧
      SfCtxCompatCastB InBound bud env oc lkenv lpsNew v fvSt Δ ∧
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lpsNew v H dyn.head Δ.entries := by
    rcases hSw with rfl | ⟨rfl, hEmp⟩
    · exact ⟨hcs, hcompat, hch⟩
    · have hse := sfUnifiedCachesEmptyAt_to_semEmpty hcs (by fperm hmem) hEmp
      exact ⟨sfUnifiedCachesWf_rekey_lps hse hcs, sfCtxCompatCastB_empty, hch⟩
  refine ⟨dyn.lpP, _, by fperm hmem, hlpLive, fun m1 hm1 =>
    ⟨hFr, { dyn with lpP := lp }, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc,
      hRlive, hNewOk.1, hfl, hNewOk.2.1, hndV, hNewOk.2.2, hlp, hlpReachFull,
      by unfold lkTypeCheckerMem; fperm hm1⟩,
    fun H2 fvSt2 Fr2 k' m2 hleEnv hPrevCov hSw2 hm2 => ?_⟩
  rcases hm2 with ⟨hFr2, dyn2, cs2, R_pin2, hdisjA2, hwfH2, hndH2, htc2, hmpz2, hmpzB2, hcs02,
    hrc2, hRlive2, hcs2, hfl2, hcompat2, hndV2, hch2, _, _, hmem2⟩
  unfold lkTypeCheckerMem at hmem2
  have hOldOk :
      SfUnifiedCachesWf InBound bud env oc lkenv lpsOld v fvSt2 H2 R_pin2 cs2 ∧
      SfCtxCompatCastB InBound bud env oc lkenv lpsOld v fvSt2 Δ ∧
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lpsOld v H2 dyn2.head Δ.entries := by
    rcases hSw2 with rfl | hEmp2
    · exact ⟨hcs2, hcompat2, hch2⟩
    · rcases hSw with rfl | ⟨rfl, _⟩
      · exact ⟨hcs2, hcompat2, hch2⟩
      · have hse2 := sfUnifiedCachesEmptyAt_to_semEmpty hcs2 (by fperm hmem2) hEmp2
        exact ⟨sfUnifiedCachesWf_rekey_lps hse2 hcs2, sfCtxCompatCastB_empty, hch2⟩
  have hfpEnv : LiveFootprint H (HeapReach H (rcSupp cfg.R_env)) :=
    liveFootprint_reach hndH fun q hq => hRlive q (by unfold rcSupp rcFull at *; dsimp only; omega)
  have hPrevLive2 : LiveLpsIn H2 dyn.lpP lpsOld := by
    rcases hPrevCov with h1 | hhr
    · cases lpsOld with
      | nil => exact hlpOld
      | cons _ _ =>
        rcases hlpOld with ⟨_, _, hc, _, _⟩
        rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hleEnv (heapClosed_reach H _) hhr hlpOld
  have hPrevReach2 :
      dyn.lpP = 1#64 ∨ HeapReach H2 (rcSupp (fun q => R_pin2 q + cfg.R_env q)) dyn.lpP :=
    hPrevCov.imp id fun hhr =>
      heapReach_mono_root (fun q hq => by unfold rcSupp at *; dsimp only; omega) dyn.lpP
        (heapReach_of_heapLeOn hfpEnv hleEnv (fun _ h => TwoZoneReach.root h) dyn.lpP hhr)
  exact ⟨dyn2.lpP, _, by fperm hmem2, fun m3 hm3 =>
    ⟨hFr2, { dyn2 with lpP := dyn.lpP }, cs2, R_pin2, hdisjA2, hwfH2, hndH2, htc2, hmpz2, hmpzB2,
      hcs02, hrc2, hRlive2, hOldOk.1, hfl2, hOldOk.2.1, hndV2, hOldOk.2.2,
      hPrevLive2, hPrevReach2, by unfold lkTypeCheckerMem; fperm hm3⟩⟩

theorem sfu_inv_fuel {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ fl R, (cell64 (cfg.base.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.base.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps (fl.toNat - 1) m') := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hne m' hm' => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨hFr, { dyn with fl := dyn.fl - 1#64 }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, by dsimp only; omega, h11, h12, h13, h14, h15, by unfold lkTypeCheckerMem; fperm hm'⟩

theorem sfu_inv_rec {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ rd maxRd fl R,
      (cell64 (cfg.base.tc + 48#64) rd ⋆ cell64 (cfg.base.tc + 56#64) maxRd ⋆
       cell64 (cfg.base.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.base.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.base.tc + 56#64) maxRd ⋆
               cell64 (cfg.base.tc + 64#64) (fl - 1#64) ⋆ R) m1 →
          SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps (fl.toNat - 1) m1) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hne m1 hm1 => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨hFr, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs, R_pin,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by dsimp only; omega, h11, h12, h13, h14, h15,
    by unfold lkTypeCheckerMem; fperm hm1⟩

theorem sfu_inv_rec_exit {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ rd R, (cell64 (cfg.base.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.base.tc + 48#64) (rd - 1#64) ⋆ R) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
    ⟨hFr, { dyn with recD := dyn.recD - 1#64 }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, hfl, h11, h12, h13, h14, h15, by unfold lkTypeCheckerMem; fperm hm'⟩⟩

/-- **Exact `LkRcAcc` Scope Save/Restore (`sfu_inv_lctx_save`, ZERO Double-Free, ZERO `Δ'`
Contradiction!):**
After `lk_inc(sh)` produces `(rcAdd1 R sh, A, F)` and an inner body finishes at `(H', Δ', fvSt')`
with `SfFVarStore.Le fvSt fvSt'` and `LkHeapLeOn (sfRcReach cfg H (rcAdd1 R sh)) H H'`, swapping
`(tc+8, tc+16) := (sh, sn)` cleanly transfers `1` ref of `sh` back into `tc.lctx.head` and hands
`1` ref of `cur` out to `(rcAdd1 R cur, A, F)` ready for unconditional OOM-safe `lk_dec(cur)`! -/
theorem sfu_inv_lctx_save {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m) :
    ∃ sh sn Rl, (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ Rl) m ∧
      LkLiveObjAtH H sh ∧
      ∀ H' fvSt' R' A' F' Δ' k' m',
        SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt' Δ →
        LkHeapLeOn (HeapReach H (rcSupp (rcUnit sh))) H H' →
        SfUnifiedTcInvAt cfg Ψ fvSt' H' (rcAdd1 R' sh, A', F') Δ' lps k' m' →
        ∃ cur oldN Rl',
          (cell64 (cfg.base.tc + 8#64) cur ⋆ cell64 (cfg.base.tc + 16#64) oldN ⋆ Rl') m' ∧
          LkLiveObjAtH H' cur ∧
          ∀ m'', (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ Rl') m'' →
            SfUnifiedTcInvAt cfg Ψ fvSt' H' (rcAdd1 R' cur, A', F') Δ lps k' m'' := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, hndH, _, _, _, _, _, hRlive, _, _, _, hndV,
    hch, _, _, hmem⟩
  have ha16 : cfg.base.tc + 8#64 + 8#64 = cfg.base.tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem; rw [ha16] at hmem
  have hshLive : LkLiveObjAtH H dyn.head :=
    liveVLCtxChainIn_liveObjAt (liveVLCtxChainWf_to_chainIn (liveVLCtxChainWfCastB_to_chainWf hch))
  refine ⟨dyn.head, dyn.numIdx, _, by fperm hmem, hshLive,
    fun H' fvSt' R' A' F' Δ' k' m' hcompat' hle hm' => ?_⟩
  rcases hm' with ⟨hFr', dyn', cs', R_pin', hdisjA', hwfH', hndH', htc', hmpz', hmpzB', hcs0',
    hrc', hRlive', hcs', hfl', _, _, hch', hlp', hrlp', hmem'⟩
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem'; rw [ha16] at hmem'
  have hcurLive : LkLiveObjAtH H' dyn'.head :=
    liveVLCtxChainIn_liveObjAt
      (liveVLCtxChainWf_to_chainIn (liveVLCtxChainWfCastB_to_chainWf hch'))
  have hsumEq :
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs' p + R_pin' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn'.head) p) =
      (fun p => (rcUnit dyn'.head p + sfTcCachesMapRc cs' p + R_pin' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn.head) p) := by
    funext p; simp only [rcUnit, rcFull, rcAdd1]; omega
  have hshReach : HeapReach H (rcSupp (rcUnit dyn.head)) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcUnit; rw [ite_eq_left rfl]; decide)
  have hchMono := liveVLCtxChainWfCastB_mono_on hle (heapClosed_reach H _) hshReach hch
  refine ⟨dyn'.head, dyn'.numIdx, _, by fperm hmem', hcurLive, fun m'' hm'' =>
    ⟨hFr', { dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs', R_pin',
      hdisjA', hwfH', hndH', htc', hmpz', hmpzB', hcs0',
      hsumEq ▸ hrc', hsumEq ▸ hRlive', hcs', hfl',
      hcompat', hndV, hchMono, hlp', hrlp', ?_⟩⟩
  unfold lkTypeCheckerMem lkLocalCtxMem; rw [ha16]; fperm hm''

end

/-! ## 7. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExpr_eqv_trans
#assert_std3 lkExpr_structLooseBVarRange_of_eqv
#assert_std3 lkExprLC_of_eqv
#assert_std3 lkStripMData_of_eqv
#assert_std3 lkStripMData_sort_of_eqv
#assert_std3 lkExprLevelsBound_of_eqv
#assert_std3 trExprSCohB_of_eqv
#assert_std3 trExprCohSub_of_eqv
#assert_std3 tcInferPreCastB_of_eqv
#assert_std3 SfTcInferPostCastB
#assert_std3 TcInferPostCastB.toSf
#assert_std3 sfTcInferPostCastB_of_eqv
#assert_std3 SfTcInferPostCastB.mono_on
#assert_std3 sfTcInferPostCastB_mvar_rejected
#assert_std3 sfTcInferPostCastB_stripMData_sort
#assert_std3 SfUnifiedCicMeta
#assert_std3 isDefEqCastB_mono_u
#assert_std3 hasTypeCastB_lift_closed0
#assert_std3 isDefEqCastB_lift_closed0
#assert_std3 lkUnfoldConst_isDefEqCastB
#assert_std3 lkUnfoldAppSpine_isDefEqCastB
#assert_std3 SfCtxCompatCastB
#assert_std3 sfCtxCompatCastB_of_storeLe
#assert_std3 sfCtxCompatCastB_empty
#assert_std3 LiveVLCtxChainWfCastB
#assert_std3 liveVLCtxChainWfCastB_to_chainWf
#assert_std3 liveVLCtxChainWfCastB_mono_on
#assert_std3 rcUnit
#assert_std3 sfMapSlotRc
#assert_std3 sfTcCachesMapRc
#assert_std3 sfMapSlotRc_empty_list
#assert_std3 sfMapSlotRc_pos_of_mem
#assert_std3 sfMapSlotRc_set_empty
#assert_std3 sfMapSlotRc_set_overwrite
#assert_std3 sfTcCaches_mapRc_set
#assert_std3 sfPsetSlotRc
#assert_std3 sfPsetSlotRc_empty_list
#assert_std3 sfPsetSlotRc_pos_of_mem
#assert_std3 sfPsetSlotRc_set_empty
#assert_std3 SfMapSlabWf
#assert_std3 SfPsetSlabWf
#assert_std3 SfCachesSlabRcWf
#assert_std3 sfCachesSlabRcWf_pin_mono
#assert_std3 sfCachesSlabRcWf_empty
#assert_std3 sfCachesSlabRcWf_of_bufLive_empty
#assert_std3 sfTcCaches_mapRc_update_empty
#assert_std3 sfTcCaches_mapRc_update_overwrite
#assert_std3 lkFreshRcOk_to_lkRcAcc
#assert_std3 lkRcAcc_alloc_steal1
#assert_std3 lkRcAcc_alloc_steal2
#assert_std3 SfUnifiedInferEntryOk
#assert_std3 SfUnifiedInferOnlyEntryOk
#assert_std3 SfUnifiedWhnfEntryOk
#assert_std3 SfUnifiedDefEqEntryOk
#assert_std3 SfCacheSlot.unifiedEntryOk
#assert_std3 SfPsetSlot.unifiedEntryOk
#assert_std3 SfMapState01
#assert_std3 SfPsetState01
#assert_std3 SfUnifiedCachesWf
#assert_std3 sfUnifiedCachesWf_extFramed
#assert_std3 sfUnifiedCachesWf_mono_on
#assert_std3 sfUnifiedCachesWf_mono_Rpin
#assert_std3 sfUnifiedCachesWf_storeLe
#assert_std3 sfUnifiedCachesWf_rekey_lps
#assert_std3 SfUnifiedCachesEmptyAt
#assert_std3 sfUnifiedCachesEmptyAt_to_semEmpty
#assert_std3 SfUnifiedFrame
#assert_std3 SfUnifiedTcCfg
#assert_std3 sfRcReach
#assert_std3 lkEnvLiveMemVerCov
#assert_std3 lkEnvLiveMemVerCov_to_ver
#assert_std3 lkEnvLiveMemVerCov_mono_on
#assert_std3 SfUnifiedCoreInv
#assert_std3 SfUnifiedModeVAccelSound
#assert_std3 SfUnifiedHooksMem
#assert_std3 SfUnifiedTcInvAt
#assert_std3 SfUnifiedTcInvH
#assert_std3 SfUnifiedTcInvAt.to_liveHeapInv
#assert_std3 SfUnifiedTcInvAt.to_heapWf
#assert_std3 SfUnifiedTcInvAt.to_noDangling
#assert_std3 SfUnifiedTcInvAt.to_rcInv
#assert_std3 SfUnifiedTcInvAt.objs_exprMemDet
#assert_std3 sfUnifiedModeVAccelSound_of_nativeBinCb8
#assert_std3 sfUnifiedModeVAccelSound_miss_witness
#assert_std3 sfu_inv_mono
#assert_std3 sfu_inv_wf
#assert_std3 sfu_inv_noDangling
#assert_std3 sfu_inv_mdata_le
#assert_std3 sfu_inv_ptrs
#assert_std3 sfu_inv_err
#assert_std3 sfu_inv_hooks
#assert_std3 sfu_inv_eager
#assert_std3 sfu_inv_lparams
#assert_std3 sfu_inv_fuel
#assert_std3 sfu_inv_rec
#assert_std3 sfu_inv_rec_exit
#assert_std3 sfu_inv_lctx_save

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
