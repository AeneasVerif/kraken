/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Heap+Frame & 19-Rule `IsDefEqCastB` Foundation (`SingleFile/UnivTcFullCicBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundational definitions and lemmas for
the Wave-C heap-indexed, frame-polymorphic, 19-rule `IsDefEqCastB` cyclic TypeChecker soundness
engine (`SingleFile/UnivTcFullCic{CastEnv,Cic,Cic2,Cic3,Sound}.lean`):

1. **Universe Bound, Frame, & Locally-Closed AST Predicates**:
   - `InBoundWf` (satisfied by `fun k => k ≤ 8`, `fun _ => True`, and any `SemHierarchy`),
   - polymorphic `(Frame : Type)` threading (no hardcoded `Mem 64 → Prop`),
   - `lkExprNumObjFields`, `lkExprLC` (`e.structLooseBVarRange = 0`) + closure lemmas and runtime
     `Expr.Data` discharge via `lkCheckNoLooseBVars_data_sound (liveExprIn_bvarBounded ...)`,
   - `LkExprLevelsBound` (syntactic universe ceiling for checked inputs: `Sort 0..6` inside
     `Sort 0..8`, vacuous when `InBound := fun _ => True`),
   - `TrExprCohSub` (recursive `TrExprS` coherence across subexpressions, unconditionally
     discharged on all `.proj`-free expressions by `trExprCohSub_of_noProj`).
2. **Heap-Indexed Denotations & Handle-Safety Combinators**:
   - `denVOfHC` (with `lkExprLC` + `TrExprCohSub`), `denUOfH`,
   - `borrowStepH_trans`, `borrowStepH_anti`, `freshOwnedH_comp_borrow`,
     `freshOwnedH_borrow_pre`, `freshOwnedH_anti`, `freshOwnedH_drop_to_borrow`,
     `freshOwnedH_drop_keep_other`, `ConsumingStep2H` (generalizing `SF-2d`'s `[a1, b1]` handle
     safety to arbitrary caller tails `hs` so `is_def_eq_core` proves `BorrowStepH`!).
3. **19-Rule `IsDefEqCastB` Declarative Soundness Helpers**:
   - `IsDefEqCastB.refl_l`, `IsDefEqCastB.refl_r`, `HasTypeCastB.sort`, `HasTypeCastB.sort_equiv`,
   - `IsUnitLikeCastB` + `IsUnitLikeCastB.isDefEq` + `tcCast_defeq_{proof_irrel,offset_succ,
     unit_like}_sound`,
   - `TcCheckRuleCastB` + `TcCheckRuleCastB.sound` + `tcCheckRuleCastB_mvar_rejected`,
   - `TcInferPreCastB`, `TcInferPostCastB`, and `TcCastMeta` (`TcEnvMetaCastB` + `curIdx_lt` +
     `sort_inv`).
4. **Caller-Discharged Wave-B Guards**:
   - `LkNatBinOpMatch`, `LkNatPredMatch`, `IsKTargetInEnv`, and `IsEtaStructInEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicBase leaked arch imports: {arch.toList}"

private theorem inst_bvar0_liftN1_cast (e : VExpr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    by_cases h1 : i < k
    · have h2 : ¬ (k + 1 ≤ i) := by omega
      simp [VExpr.liftN, VExpr.inst, h1, h2]
    · by_cases h2 : i = k
      · subst h2
        have h3 : ¬ (i + 1 ≤ i) := by omega
        simp [VExpr.liftN, VExpr.inst, h3]
      · have h3 : k + 1 ≤ i := by omega
        have h4 : ¬ (i + 1 < k) := by omega
        have h5 : i + 1 ≠ k := by omega
        simp [VExpr.liftN, VExpr.inst, h3, h4, h5]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.inst, ihf, iha]
  | lam ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]
  | forallE ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]

private theorem heapReach_mono_roots {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) : ∀ {q}, HeapReach H R1 q → HeapReach H R2 q := by
  intro q hq
  induction hq with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | step _ hedge ih => exact TwoZoneReach.step ih hedge

private theorem heapReach_idem_sub {H : LkHeapMap} {S R : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hsub : ∀ p, R p → S p) :
    ∀ {q}, HeapReach H R q → S q := by
  intro q hq
  induction hq with
  | root hr => exact hsub _ hr
  | step _ hedge ih => exact hcl _ _ ih hedge

private theorem lkDecStep_anti_base {S S' : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkDecStep S o H H') : LkDecStep S' o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

public section

/-! ## 1. Universe Bounds, Separation Frames, `lkExprLC`, & `TrExprCohSub` -/

/-- Minimal downward-closed universe-bound predicate satisfied by `fun k => k ≤ 8` (`Sort 0..8`),
`fun _ => True` (unbounded), and every `SemHierarchy InBound`. -/
@[expose] def InBoundWf (InBound : Nat → Prop) : Prop :=
  InBound 0 ∧ InBound 1 ∧ ∀ {a b : Nat}, a ≤ b → InBound b → InBound a

theorem inBoundWf_le8 : InBoundWf (fun k => k ≤ 8) :=
  ⟨Nat.zero_le 8, by decide, fun h1 h2 => Nat.le_trans h1 h2⟩

theorem inBoundWf_top : InBoundWf (fun _ => True) :=
  ⟨trivial, trivial, fun _ _ => trivial⟩

theorem inBoundWf_of_semHierarchy {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    InBoundWf InBound :=
  ⟨H.inBound_zero, H.inBound_one, fun h1 h2 => H.inBound_down h1 h2⟩

/-- Number of object-pointer fields of a constructor-backed `LkExpr` node (matching
`Core/Spec.lean` `LkExpr.Realizes` layout, used to guard `lk_ctor_get` bounds). -/
@[expose] def lkExprNumObjFields : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => 1
  | .const _ _ | .app _ _ | .mdata _ _ => 2
  | .lam _ _ _ _ | .forallE _ _ _ _ | .proj _ _ _ => 3
  | .letE _ _ _ _ _ => 4

/-- Locally-closed kernel expression (`structLooseBVarRange = 0`): closes the Wave-B loose-bvar
obstruction on `denVOfH` and matches Lean 4's `type_checker.cpp` `has_loose_bvars()` invariant. -/
@[expose] def lkExprLC (e : LkExpr) : Prop :=
  e.structLooseBVarRange = 0

theorem lkExprLC_of_checkNoLooseBVarsPure {e : LkExpr}
    (h : Env.AddDeclProofs.lkCheckNoLooseBVarsPure e = true) : lkExprLC e :=
  beq_iff_eq.mp h

theorem lkExprLC_fvar (id : LkName) : lkExprLC (.fvar id) := rfl
theorem lkExprLC_sort (u : LkLevel) : lkExprLC (.sort u) := rfl
theorem lkExprLC_const (nm : LkName) (us : List LkLevel) : lkExprLC (.const nm us) := rfl
theorem lkExprLC_lit (l : LkLiteral) : lkExprLC (.lit l) := rfl

theorem lkExprLC_mdata_iff (md : LkMData) (ch : LkExpr) :
    lkExprLC (.mdata md ch) ↔ lkExprLC ch := Iff.rfl

theorem lkExprLC_app_iff (f a : LkExpr) :
    lkExprLC (.app f a) ↔ lkExprLC f ∧ lkExprLC a := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange]
  constructor
  · intro h
    exact ⟨Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _),
           Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_right _ _)⟩
  · rintro ⟨hf, ha⟩; simp [hf, ha]

theorem lkExprLC_proj_iff (sn : LkName) (idx : Nat) (pe : LkExpr) :
    lkExprLC (.proj sn idx pe) ↔ lkExprLC pe := Iff.rfl

theorem lkExprLC_lam_dom {nm : LkName} {dom b : LkExpr} {bi : LkBinderInfo}
    (h : lkExprLC (.lam nm dom b bi)) : lkExprLC dom := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange] at h ⊢
  exact Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _)

theorem lkExprLC_forallE_dom {nm : LkName} {dom b : LkExpr} {bi : LkBinderInfo}
    (h : lkExprLC (.forallE nm dom b bi)) : lkExprLC dom := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange] at h ⊢
  exact Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _)

theorem lkExprLC_letE_ty_val {nm : LkName} {ty val b : LkExpr} {nd : Bool}
    (h : lkExprLC (.letE nm ty val b nd)) : lkExprLC ty ∧ lkExprLC val := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange] at h ⊢
  have h0 : max ty.structLooseBVarRange val.structLooseBVarRange = 0 :=
    Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _)
  exact ⟨Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_max_left _ _),
         Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_max_right _ _)⟩

/-- Runtime `lk_expr_has_loose_bvars` discharge: any live `e` with `lkDataLooseBVarRange e.data = 0`
satisfies `lkExprLC e` unconditionally via `liveExprIn_bvarBounded`! -/
theorem lkExprLC_of_live_data_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (hd : LiveExprIn H p e) (h0 : lkDataLooseBVarRange e.data = 0) : lkExprLC e :=
  lkCheckNoLooseBVars_data_sound (liveExprIn_bvarBounded hd) h0

/-- Recursive structural `TrExprS` coherence predicate over all subexpressions extracted by
TypeChecker dispatch (`.app`, `.mdata`, `.proj`, `.forallE` domain, `.lam` domain, `.letE`
ty/val). Automatically satisfied by every `.proj`-free expression (`trExprCohSub_of_noProj`) and
by every `.proj` expression obeying `TrProjCohB`! -/
@[expose] def TrExprCohSub (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx) : LkExpr → Prop
  | .app f a =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.app f a) e1 → TrExprS env lkenv lps Δ (.app f a) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.app f a) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ f ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ a
  | .mdata md ch =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.mdata md ch) e1 →
        TrExprS env lkenv lps Δ (.mdata md ch) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.mdata md ch) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ ch
  | .proj sn i pe =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.proj sn i pe) e1 →
        TrExprS env lkenv lps Δ (.proj sn i pe) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.proj sn i pe) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ pe
  | .forallE nm dom b bi =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.forallE nm dom b bi) e1 →
        TrExprS env lkenv lps Δ (.forallE nm dom b bi) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.forallE nm dom b bi) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ dom
  | .lam nm dom b bi =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.lam nm dom b bi) e1 →
        TrExprS env lkenv lps Δ (.lam nm dom b bi) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.lam nm dom b bi) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ dom
  | .letE nm ty val b nd =>
      (∀ e1 e2, TrExprS env lkenv lps Δ (.letE nm ty val b nd) e1 →
        TrExprS env lkenv lps Δ (.letE nm ty val b nd) e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.letE nm ty val b nd) e1 e2) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ ty ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ val
  | e =>
      (∀ e1 e2, TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e e1 e2) ∧ True

/-- Extract top-level `TrExprSCohB` from `TrExprCohSub` for any `LkExpr`. -/
theorem TrExprCohSub.top {InBound bud env oc lkenv lps v Δ} :
    ∀ {e : LkExpr}, TrExprCohSub InBound bud env oc lkenv lps v Δ e →
      ∀ e1 e2, TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e e1 e2
  | .bvar _, h => h.1
  | .fvar _, h => h.1
  | .mvar _, h => h.1
  | .sort _, h => h.1
  | .const _ _, h => h.1
  | .lit _, h => h.1
  | .app _ _, h => h.1
  | .lam _ _ _ _, h => h.1
  | .forallE _ _ _ _, h => h.1
  | .letE _ _ _ _ _, h => h.1
  | .mdata _ _, h => h.1
  | .proj _ _ _, h => h.1

/-- Every `.proj`-free `LkExpr` satisfies `TrExprCohSub` unconditionally (`0` extra assumptions)! -/
theorem trExprCohSub_of_noProj {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} :
    ∀ {e : LkExpr}, lkExprNoProj e → TrExprCohSub InBound bud env oc lkenv lps v Δ e
  | .bvar _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .fvar _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .mvar _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .sort _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .const _ _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .lit _, _ => ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj trivial h1 h2, trivial⟩
  | .app _ _, hnp =>
      ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj hnp h1 h2,
       trExprCohSub_of_noProj hnp.1, trExprCohSub_of_noProj hnp.2⟩
  | .lam _ _ _ _, hnp =>
      ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj hnp h1 h2, trExprCohSub_of_noProj hnp.1⟩
  | .forallE _ _ _ _, hnp =>
      ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj hnp h1 h2, trExprCohSub_of_noProj hnp.1⟩
  | .letE _ _ _ _ _, hnp =>
      ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj hnp h1 h2,
       trExprCohSub_of_noProj hnp.1, trExprCohSub_of_noProj hnp.2.1⟩
  | .mdata _ _, hnp =>
      ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj hnp h1 h2, trExprCohSub_of_noProj hnp⟩
  | .proj _ _ _, hnp => False.elim hnp

/-! ## 2. Wave-C Heap-Indexed Denotations & Handle-Safety Combinators -/

/-- Wave-C heap-indexed `VExpr` denotation pairing `LiveExprIn H p eE`, local-closedness
`lkExprLC eE`, recursive `TrExprS` coherence `TrExprCohSub`, and `TrExprS`. -/
@[expose] def denVOfHC (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) (Δ : VLCtx)
    (p : BitVec 64) (e' : VExpr) : Prop :=
  ∃ eE, LiveExprIn H p eE ∧ lkExprLC eE ∧
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE ∧
    TrExprS env lkenv lps Δ eE e'

theorem denVOfHC_to_denVOfH {InBound bud env oc lkenv lps v H Δ p e'}
    (h : denVOfHC InBound bud env oc lkenv lps v H Δ p e') :
    denVOfH env lkenv lps H Δ p e' :=
  let ⟨eE, hd, _, _, htr⟩ := h; ⟨eE, hd, htr⟩

theorem denVOfHC_liveObjAtH {InBound bud env oc lkenv lps v H Δ p e'}
    (h : denVOfHC InBound bud env oc lkenv lps v H Δ p e') : LkLiveObjAtH H p :=
  let ⟨_, hd, _, _, _⟩ := h; liveExprIn_liveObjAtH hd

theorem denVOfHC_mono_on {InBound bud env oc lkenv lps v S H H' Δ p e'}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S p)
    (h : denVOfHC InBound bud env oc lkenv lps v H Δ p e') :
    denVOfHC InBound bud env oc lkenv lps v H' Δ p e' :=
  let ⟨eE, hd, hlc, hcoh, htr⟩ := h
  ⟨eE, liveExprIn_mono_on hm hcl hS hd, hlc, hcoh, htr⟩

theorem denVOfHC_mono {InBound bud env oc lkenv lps v H H' Δ p e'}
    (hm : H ⊆_heap H') (h : denVOfHC InBound bud env oc lkenv lps v H Δ p e') :
    denVOfHC InBound bud env oc lkenv lps v H' Δ p e' :=
  denVOfHC_mono_on hm (heapClosed_true H) trivial h

/-- Heap-indexed `VLevel` denotation in tracked live heap `H`. -/
@[expose] def denUOfH (lps : List LkName) (H : LkHeapMap) (p : BitVec 64) (u' : VLevel) : Prop :=
  ∃ uE, LiveLevelIn H p uE ∧ lkLevelToVLevel lps uE = some u'

theorem denUOfH_mono_on {lps S H H' p u'}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S p)
    (h : denUOfH lps H p u') : denUOfH lps H' p u' :=
  let ⟨uE, hd, hu⟩ := h; ⟨uE, liveLevelIn_mono_on hm hcl hS hd, hu⟩

theorem denUOfH_mono {lps H H' p u'} (hm : H ⊆_heap H') (h : denUOfH lps H p u') :
    denUOfH lps H' p u' :=
  denUOfH_mono_on hm (heapClosed_true H) trivial h

theorem borrowStepH_anti {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : BorrowStepH S H H') : BorrowStepH S' H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, fun S0 hs hfp0 hS0 hhs =>
    h.2 S0 hs hfp0 (fun p hp => hsub p (hS0 p hp)) (fun x hx => hsub x (hhs x hx))⟩

theorem borrowStepH_trans {S : BitVec 64 → Prop} {H1 H2 H3 : LkHeapMap}
    (h12 : BorrowStepH S H1 H2) (h23 : BorrowStepH S H2 H3) : BorrowStepH S H1 H3 :=
  ⟨LkHeapLeOn.trans h12.1 h23.1, fun S0 hs hfp0 hS0 hhs hSafe =>
    h23.2 S0 hs (liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 h12.1)) hS0 hhs
      (h12.2 S0 hs hfp0 hS0 hhs hSafe)⟩

theorem lkHandlesSafe_singleton_of_fresh {H H' : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hfp : LiveFootprint H S) (hfr : FreshOwnedH H H' S r) :
    LkHandlesSafe H' S [r] :=
  hfr.2.2 S [] [] hfp (fun _ h => h) (fun _ h => nomatch h) trivial

theorem lkHandlesSafe_cons_of_fresh {H H' : LkHeapMap} {S S0 : BitVec 64 → Prop}
    {r : BitVec 64} {hs : List (BitVec 64)}
    (hfp0 : LiveFootprint H S0) (hsub : ∀ p, S0 p → S p) (hhs : ∀ x ∈ hs, S x)
    (hSafe : LkHandlesSafe H S0 hs) (hfr : FreshOwnedH H H' S r) :
    LkHandlesSafe H' S0 (r :: hs) :=
  hfr.2.2 S0 [] hs hfp0 hsub hhs hSafe

/-- Shrink the surviving footprint `S` of a `FreshOwnedH` witness (`S' ⊆ S`). -/
theorem freshOwnedH_anti {H0 H1 : LkHeapMap} {S S' : BitVec 64 → Prop} {r : BitVec 64}
    (hsub : ∀ p, S' p → S p) (hfr : FreshOwnedH H0 H1 S r) :
    FreshOwnedH H0 H1 S' r :=
  ⟨borrowStepH_anti hsub hfr.1, lkDecDropSafe_anti hsub hfr.2.1,
   fun S0 hs1 hs2 hfp0 hS0 hhs hSafe =>
     hfr.2.2 S0 hs1 hs2 hfp0 (fun p hp => hsub p (hS0 p hp))
       (fun x hx => hsub x (hhs x hx)) hSafe⟩

/-- Pre-compose a `BorrowStepH S H0 H1` with `FreshOwnedH H1 H2 S r` -> `FreshOwnedH H0 H2 S r`. -/
theorem freshOwnedH_borrow_pre {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hbr : BorrowStepH S H0 H1) (hfr : FreshOwnedH H1 H2 S r) :
    FreshOwnedH H0 H2 S r :=
  ⟨borrowStepH_trans hbr hfr.1, hfr.2.1, fun S0 hs1 hs2 hfp0 hS0 hhs hSafe =>
    hfr.2.2 S0 hs1 hs2 (liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbr.1)) hS0 hhs
      (hbr.2 S0 (hs1 ++ hs2) hfp0 hS0 hhs hSafe)⟩

/-- Post-compose a `FreshOwnedH H0 H1 S r` with a borrowing call `H1 → H2` protecting `S ∪ {r}`
-> `FreshOwnedH H0 H2 S r`! -/
theorem freshOwnedH_comp_borrow {H0 H1 H2 : LkHeapMap} {S S1 : BitVec 64 → Prop} {r : BitVec 64}
    (hfp0 : LiveFootprint H0 S) (hSsub : ∀ p, S p → S1 p) (hr1 : S1 r)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfr : FreshOwnedH H0 H1 S r) (hbr : BorrowStepH S1 H1 H2) :
    FreshOwnedH H0 H2 S r := by
  have hbrS : BorrowStepH S H1 H2 := borrowStepH_anti hSsub hbr
  refine ⟨borrowStepH_trans hfr.1 hbrS, ?_, ?_⟩
  · have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp0 hfr.1.1
    have hhs1 : LkHandlesSafe H1 S [r] := lkHandlesSafe_singleton_of_fresh hfp0 hfr
    have hhs2 : LkHandlesSafe H2 S [r] :=
      hbr.2 S [r] hfp1 hSsub (fun x hx => by simp at hx; subst hx; exact hr1) hhs1
    have hd2 := (hhs2 H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd2
  · intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hhs1 : LkHandlesSafe H1 S0 (hs1 ++ r :: hs2) :=
      hfr.2.2 S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hfpS1 : LiveFootprint H1 S0 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr.1.1)
    exact hbr.2 S0 (hs1 ++ r :: hs2) hfpS1 (fun p hp => hSsub p (hS0 p hp))
      (fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with h1 | rfl | h2
        · exact hSsub x (hhs x (List.mem_append_left _ h1))
        · exact hr1
        · exact hSsub x (hhs x (List.mem_append_right _ h2))) hhs1

/-- Dropping a `FreshOwnedH H0 H1 S r` handle via `LkDecStep S r H1 H2` yields `BorrowStepH S H0 H2`
(exact RC-balanced bracket for temporary owned handles inside borrowing TypeChecker functions)! -/
theorem freshOwnedH_drop_to_borrow {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfr : FreshOwnedH H0 H1 S r) (hst : LkDecStep S r H1 H2) :
    BorrowStepH S H0 H2 := by
  have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp0 hfr.1.1
  refine ⟨LkHeapLeOn.trans hfr.1.1 hst.1, fun S0 hs hfpS0 hS0 hhs hSafe => ?_⟩
  have hSafe1 : LkHandlesSafe H1 S0 (r :: hs) := hfr.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
  have h0 := hSafe1 H1 hwf1 hnd1 (LkHeapExt.refl H1)
  have hsubR : ∀ q, HeapReach H1 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q → S q :=
    fun _ hq => heapReach_idem_sub hfp1.1 (fun p hp =>
      hp.elim (hS0 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hhs x hx) hq
  exact h0.2 H2 hwf2 hnd2 (lkDecStep_anti_base hsubR hst)

/-- Allocate/obtain `r1`, use it to obtain `r2` (protecting `S ∪ {r1}`), then drop `r1`
(protecting `S ∪ {r2}`) -> yields `FreshOwnedH H0 H3 S r2`! -/
theorem freshOwnedH_drop_keep_other {H0 H1 H2 H3 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hst3 : LkDecStep (HeapReach H2 (fun p => S p ∨ p = r2)) r1 H2 H3) :
    FreshOwnedH H0 H3 S r2 := by
  let S1 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = r1)
  let S2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = r2)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsub2 : ∀ p, S p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hle12S : LkHeapLeOn S H1 H2 := LkHeapLeOn.anti hSsub1 hfr2.1.1
  have hle23S : LkHeapLeOn S H2 H3 := LkHeapLeOn.anti hSsub2 hst3.1
  have hcl2 : HeapClosed H2 S2 := heapClosed_reach H2 _
  have hins : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      LiveFootprint H0 S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) → LkHandlesSafe H3 S0 (hs1 ++ r2 :: hs2) := by
    intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hSafe1 : LkHandlesSafe H1 S0 ((r1 :: hs1) ++ hs2) :=
      hfr1.2.2 S0 [] (hs1 ++ hs2) hfpS0 hS0 hhs hSafe
    have hfpS1 : LiveFootprint H1 S0 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hSafe2 : LkHandlesSafe H2 S0 (r1 :: (hs1 ++ r2 :: hs2)) := by
      simpa only [List.cons_append] using hfr2.2.2 S0 (r1 :: hs1) hs2 hfpS1
        (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have h0 := hSafe2 H2 hwf2 hnd2 (LkHeapExt.refl H2)
    have hsubR : ∀ q, HeapReach H2 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r2 :: hs2, p = x) q → S2 q :=
      fun _ hq => heapReach_idem_sub hcl2 (fun p hp => by
        rcases hp with h0p | ⟨x, hx, rfl⟩
        · exact hSsub2 p (hS0 p h0p)
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact hSsub2 p (hhs p (List.mem_append_left _ h1))
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub2 p (hhs p (List.mem_append_right _ h2))) hq
    exact h0.2 H3 hwf3 hnd3 (lkDecStep_anti_base hsubR hst3)
  refine ⟨⟨LkHeapLeOn.trans hfr1.1.1 (LkHeapLeOn.trans hle12S hle23S), ?_⟩, ?_, hins⟩
  · intro S0 hs hfpS0 hS0 hhs hSafe
    have hSafe1 : LkHandlesSafe H1 S0 (r1 :: hs) := hfr1.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
    have hfpS1 : LiveFootprint H1 S0 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hSafe2 : LkHandlesSafe H2 S0 (r1 :: hs) :=
      hfr2.1.2 S0 (r1 :: hs) hfpS1 (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have h0 := hSafe2 H2 hwf2 hnd2 (LkHeapExt.refl H2)
    have hsubR : ∀ q, HeapReach H2 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q → S2 q :=
      fun _ hq => heapReach_idem_sub hcl2 (fun p hp =>
        hp.elim (fun h => hSsub2 p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hSsub2 x (hhs x hx)) hq
    exact h0.2 H3 hwf3 hnd3 (lkDecStep_anti_base hsubR hst3)
  · have hSafe3 : LkHandlesSafe H3 S [r2] :=
      hins S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
    have hd3 := (hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)).1
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd3

/-- Consuming 2-handle transition contract for `lean__tc_lazy_delta_reduction_step` and
`lean__tc_lazy_delta_reduction`: consumes caller-owned handles `(a, b)` and produces replacement
handles `(a1, b1)` while preserving `LkHeapLeOn S H H'` and EVERY outer caller handle list `hs`
living inside `S` (generalizing `SF-2d`'s `hs = []` handle safety to arbitrary outer tails!). -/
@[expose] def ConsumingStep2H (S : BitVec 64 → Prop) (H H' : LkHeapMap)
    (a b a1 b1 : BitVec 64) (err : BitVec 32) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ (S0 : BitVec 64 → Prop) (hs : List (BitVec 64)),
    LiveFootprint H S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs, S x) →
    LkHandlesSafe H S0 (a :: b :: hs) →
    LkHandlesSafe H S0 (b :: a :: hs) →
    LkHandlesSafe H' S0 (a1 :: b1 :: hs) ∧
    (err = 0#32 → LkHandlesSafe H' S0 (b1 :: a1 :: hs))

theorem consumingStep2H_refl (S : BitVec 64 → Prop) (H : LkHeapMap) (a b : BitVec 64)
    (err : BitVec 32) : ConsumingStep2H S H H a b a b err :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ hab hba => ⟨hab, fun _ => hba⟩⟩

theorem consumingStep2H_anti {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (hsub : ∀ p, S' p → S p) (h : ConsumingStep2H S H H' a b a1 b1 err) :
    ConsumingStep2H S' H H' a b a1 b1 err :=
  ⟨LkHeapLeOn.anti hsub h.1, fun S0 hs hfp0 hS0 hhs =>
    h.2 S0 hs hfp0 (fun p hp => hsub p (hS0 p hp)) (fun x hx => hsub x (hhs x hx))⟩

theorem consumingStep2H_of_borrow {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    {a b : BitVec 64} {err : BitVec 32}
    (hsub : ∀ p, S p → S' p) (ha : S' a) (hb : S' b) (hbr : BorrowStepH S' H H') :
    ConsumingStep2H S H H' a b a b err :=
  ⟨LkHeapLeOn.anti hsub hbr.1, fun S0 hs hfp0 hS0 hhs hab hba =>
    ⟨hbr.2 S0 (a :: b :: hs) hfp0 (fun p hp => hsub p (hS0 p hp))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact ha
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hb
          · exact hsub x (hhs x hx2)) hab,
     fun _ => hbr.2 S0 (b :: a :: hs) hfp0 (fun p hp => hsub p (hS0 p hp))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hb
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact ha
          · exact hsub x (hhs x hx2)) hba⟩⟩

theorem consumingStep2H_trans {S : BitVec 64 → Prop} {H1 H2 H3 : LkHeapMap}
    {a b a1 b1 a2 b2 : BitVec 64} {err2 : BitVec 32}
    (h12 : ConsumingStep2H S H1 H2 a b a1 b1 0#32)
    (h23 : ConsumingStep2H S H2 H3 a1 b1 a2 b2 err2) :
    ConsumingStep2H S H1 H3 a b a2 b2 err2 :=
  ⟨LkHeapLeOn.trans h12.1 h23.1, fun S0 hs hfp0 hS0 hhs hab hba =>
    let ⟨hab2, hba2⟩ := h12.2 S0 hs hfp0 hS0 hhs hab hba
    h23.2 S0 hs (liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 h12.1)) hS0 hhs hab2 (hba2 rfl)⟩

/-- Specialize `ConsumingStep2H` at `hs = []` to recover `SF-2d`'s exact `LkHandlesSafe H' S [a1,
b1]` / `[b1, a1]` postcondition! -/
theorem consumingStep2H_to_sf2d {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (hfp : LiveFootprint H S) (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (h : ConsumingStep2H S H H' a b a1 b1 err) :
    LkHeapLeOn S H H' ∧ LkHandlesSafe H' S [a1, b1] ∧ (err = 0#32 → LkHandlesSafe H' S [b1, a1]) :=
  ⟨h.1, h.2 S [] hfp (fun _ hp => hp) (fun _ hm => nomatch hm) hab hba⟩

/-- Dropping both replacement handles `(a1, b1)` after `ConsumingStep2H` (following two
`FreshOwnedH` creations `(a, b)`) collapses cleanly back to `BorrowStepH S H0 H5`! -/
theorem consumingStep2H_drop2_to_borrow {H0 H1 H2 H3 H4 H5 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (hfp0 : LiveFootprint H0 S)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hwf4 : LkHeapWf H4) (hnd4 : LkHeapNoDanglingH H4)
    (hwf5 : LkHeapWf H5) (hnd5 : LkHeapNoDanglingH H5)
    (hfrA : FreshOwnedH H0 H1 S a)
    (hfrB : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = a)) b)
    (hc : ConsumingStep2H S H2 H3 a b a1 b1 err)
    (hd1 : LkDecStep (HeapReach H3 (fun p => S p ∨ p = b1)) a1 H3 H4)
    (hd2 : LkDecStep S b1 H4 H5) :
    BorrowStepH S H0 H5 := by
  let Sa : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a)
  let Sb1 : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = b1)
  have hSsubA : ∀ p, S p → Sa p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsubB1 : ∀ p, S p → Sb1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hle12S : LkHeapLeOn S H1 H2 := LkHeapLeOn.anti hSsubA hfrB.1.1
  have hle34S : LkHeapLeOn S H3 H4 := LkHeapLeOn.anti hSsubB1 hd1.1
  have hfp4 : LiveFootprint H4 S :=
    liveFootprint_mono_on hfp0
      (LkHeapLeOn.trans hfrA.1.1 (LkHeapLeOn.trans hle12S (LkHeapLeOn.trans hc.1 hle34S)))
  refine ⟨LkHeapLeOn.trans hfrA.1.1 (LkHeapLeOn.trans hle12S
    (LkHeapLeOn.trans hc.1 (LkHeapLeOn.trans hle34S hd2.1))), fun S0 hs hfpS0 hS0 hhs hSafe => ?_⟩
  have hSafe1 : LkHandlesSafe H1 S0 (a :: hs) := hfrA.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
  have hfpS1 : LiveFootprint H1 S0 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfrA.1.1)
  have haS1 : Sa a := TwoZoneReach.root (Or.inr rfl)
  have hSafe2ab : LkHandlesSafe H2 S0 (a :: b :: hs) := by
    simpa only [List.singleton_append] using hfrB.2.2 S0 [a] hs hfpS1
      (fun p hp => hSsubA p (hS0 p hp))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact haS1
        · exact hSsubA x (hhs x hx')) hSafe1
  have hSafe2ba : LkHandlesSafe H2 S0 (b :: a :: hs) := by
    simpa only [List.nil_append] using hfrB.2.2 S0 [] (a :: hs) hfpS1
      (fun p hp => hSsubA p (hS0 p hp))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact haS1
        · exact hSsubA x (hhs x hx')) hSafe1
  have hfpS2 : LiveFootprint H2 S0 := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS0 hle12S)
  have hSafe3 := (hc.2 S0 hs hfpS2 hS0 hhs hSafe2ab hSafe2ba).1
  have h0 := hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)
  have hsubR3 : ∀ q, HeapReach H3 (fun p => S0 p ∨ ∃ x ∈ b1 :: hs, p = x) q → Sb1 q :=
    fun _ hq => heapReach_idem_sub (heapClosed_reach H3 _) (fun p hp => by
      rcases hp with h0p | ⟨x, hx, rfl⟩
      · exact hSsubB1 p (hS0 p h0p)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hSsubB1 p (hhs p hx')) hq
  have hSafe4 := h0.2 H4 hwf4 hnd4 (lkDecStep_anti_base hsubR3 hd1)
  have h1 := hSafe4 H4 hwf4 hnd4 (LkHeapExt.refl H4)
  have hsubR4 : ∀ q, HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q → S q :=
    fun _ hq => heapReach_idem_sub hfp4.1 (fun p hp =>
      hp.elim (hS0 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hhs x hx) hq
  exact h1.2 H5 hwf5 hnd5 (lkDecStep_anti_base hsubR4 hd2)

/-- Single-handle consuming transition (`lk_level_mk_succ` / `lk_expr_mk_sort` stealing one owned
handle `o` and returning either `0#64` on OOM after dropping `o`, or a freshly owned `r ≠ 0#64`),
preserving any caller-owned footprint `S` and arbitrary outer handle list `(hs1, hs2)`! -/
@[expose] def ConsumingStep1H (S : BitVec 64 → Prop) (H H' : LkHeapMap)
    (o r : BitVec 64) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ S0 hs1 hs2, LiveFootprint H S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafe H S0 (hs1 ++ o :: hs2) →
    (r = 0#64 → LkHandlesSafe H' S0 (hs1 ++ hs2)) ∧
    (r ≠ 0#64 → LkHandlesSafe H' S0 (hs1 ++ r :: hs2)) ∧
    LkHandlesSafe H' S0 (hs1 ++ hs2)

/-- Compose a `FreshOwnedH` handle creation (`H0 → H1`) with a `ConsumingStep1H` (`H1 → H2`):
- on OOM (`r = 0#64`), collapses cleanly back to `BorrowStepH S H0 H2`;
- on success (`r ≠ 0#64`), yields `FreshOwnedH H0 H2 S r` (which includes `BorrowStepH S H0 H2`)!
-/
theorem consumingStep1H_comp_fresh {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {o r : BitVec 64}
    (hfp0 : LiveFootprint H0 S) (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfr : FreshOwnedH H0 H1 S o) (hc : ConsumingStep1H S H1 H2 o r) :
    BorrowStepH S H0 H2 ∧
    (r ≠ 0#64 → FreshOwnedH H0 H2 S r) := by
  have hle02 : LkHeapLeOn S H0 H2 := LkHeapLeOn.trans hfr.1.1 hc.1
  have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp0 hfr.1.1
  have hBor : BorrowStepH S H0 H2 :=
    ⟨hle02, fun S0 hs hfpS0 hS0 hhs hSafe =>
      let hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr.1.1)
      (hc.2 S0 [] hs hfpS1 hS0 hhs (hfr.2.2 S0 [] hs hfpS0 hS0 hhs hSafe)).2.2⟩
  refine ⟨hBor, fun hrNe => ?_⟩
  have hSafeR : LkHandlesSafe H2 S [r] :=
    (hc.2 S [] [] hfp1 (fun _ hp => hp) (fun _ h => nomatch h)
      (lkHandlesSafe_singleton_of_fresh hfp0 hfr)).2.1 hrNe
  exact ⟨hBor, lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hSafeR H2 hwf2 hnd2 (LkHeapExt.refl H2)).1,
    fun S0 hs1 hs2 hfpS0 hS0 hhs hSafe =>
      let hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr.1.1)
      (hc.2 S0 hs1 hs2 hfpS1 hS0 hhs (hfr.2.2 S0 hs1 hs2 hfpS0 hS0 hhs hSafe)).2.1 hrNe⟩

/-! ## 3. 19-Rule `IsDefEqCastB` Helpers, `IsUnitLikeCastB`, & `TcCheckRuleCastB` -/

theorem IsDefEqCastB.refl_l {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    HasTypeCastB InBound bud env oc U v Γ e1 A :=
  .trans h (.symm h)

theorem IsDefEqCastB.refl_r {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    HasTypeCastB InBound bud env oc U v Γ e2 A :=
  .trans (.symm h) h

theorem HasTypeCastB.sort {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {l : VLevel} (hw : l.WF U) (hB : InBound (l.eval v + 1)) :
    HasTypeCastB InBound bud env oc U v Γ (.sort l) (.sort (.succ l)) :=
  .sortDF hw hw (VLevel.equiv_refl l) hB

theorem HasTypeCastB.sort_equiv {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e : VExpr} {l1 l2 : VLevel}
    (he : HasTypeCastB InBound bud env oc U v Γ e (.sort l1))
    (h1 : l1.WF U) (h2 : l2.WF U) (heq : l1.Equiv l2) (hB : InBound (l1.eval v + 1)) :
    HasTypeCastB InBound bud env oc U v Γ e (.sort l2) :=
  .defeq (u := .succ l1) hB (.sortDF h1 h2 heq hB) he

theorem tcCast_defeq_proof_irrel_sound {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {p1 p2 h1 h2 : VExpr} {u1 u2 : VLevel}
    (hBwf : InBoundWf InBound)
    (hp1 : HasTypeCastB InBound bud env oc U v Γ p1 (.sort u1))
    (hu1wf : u1.WF U) (hu1z : u1.IsZero)
    (h1T : HasTypeCastB InBound bud env oc U v Γ h1 p1)
    (h2T : HasTypeCastB InBound bud env oc U v Γ h2 p2)
    (hBu2 : InBound (u2.eval v))
    (hpEq : IsDefEqCastB InBound bud env oc U v Γ p1 p2 (.sort u2)) :
    IsDefEqCastB InBound bud env oc U v Γ h1 h2 p1 := by
  have hB1 : InBound (u1.eval v + 1) := by rw [hu1z v]; exact hBwf.2.1
  have hp1Prop : HasTypeCastB InBound bud env oc U v Γ p1 (.sort .zero) :=
    HasTypeCastB.sort_equiv hp1 hu1wf trivial hu1z hB1
  have h2InP1 : HasTypeCastB InBound bud env oc U v Γ h2 p1 :=
    .defeq hBu2 (.symm hpEq) h2T
  exact .proofIrrel hp1Prop h1T h2InP1

theorem tcCast_defeq_offset_succ_sound {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {a b : VExpr}
    (hsucc : HasTypeCastB InBound bud env oc U v Γ vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])))
    (hab : IsDefEqCastB InBound bud env oc U v Γ a b (.const vNameNat [])) :
    IsDefEqCastB InBound bud env oc U v Γ (.app vNatSucc a) (.app vNatSucc b) (.const vNameNat [])
    := by
  simpa [VExpr.inst] using IsDefEqCastB.appDF hsucc hab

/-- 19-rule bounded unit-like type characterization (`IsUnitLikeCastB`, matching
`Spec.VEnv.IsUnitLike`
under `IsDefEqCastB` with `InBound` universe witnesses). -/
inductive IsUnitLikeCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → VExpr → Prop where
  | prop {Γ : List VExpr} {T : VExpr} :
      HasTypeCastB InBound bud env oc U v Γ T (.sort .zero) →
      IsUnitLikeCastB InBound bud env oc U v Γ T
  | forallE {Γ : List VExpr} {A B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
      IsUnitLikeCastB InBound bud env oc U v (A :: Γ) B →
      IsUnitLikeCastB InBound bud env oc U v Γ (.forallE A B)
  | etaZero {Γ : List VExpr} {T c : VExpr} :
      (∀ a, HasTypeCastB InBound bud env oc U v Γ a T →
        IsDefEqCastB InBound bud env oc U v Γ a c T) →
      IsUnitLikeCastB InBound bud env oc U v Γ T
  | conv {Γ : List VExpr} {T1 T2 : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ T1 T2 (.sort u) →
      IsUnitLikeCastB InBound bud env oc U v Γ T1 →
      IsUnitLikeCastB InBound bud env oc U v Γ T2

theorem IsUnitLikeCastB.isDefEq {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {T a b : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hu : IsUnitLikeCastB InBound bud env oc U v Γ T)
    (ha : HasTypeCastB InBound bud env oc U v Γ a T)
    (hb : HasTypeCastB InBound bud env oc U v Γ b T) :
    IsDefEqCastB InBound bud env oc U v Γ a b T := by
  induction hu generalizing a b with
  | prop hT => exact .proofIrrel hT ha hb
  | @forallE Γ0 A B u hBu hA _ ih =>
    have ha' : HasTypeCastB InBound bud env oc U v (A :: Γ0) (.app (a.liftN 1 0) (.bvar 0)) B := by
      have haw := ha.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)
      have happ := IsDefEqCastB.appDF haw (.bvar .zero)
      simp only [List.length_singleton, List.singleton_append] at happ
      rwa [inst_bvar0_liftN1_cast] at happ
    have hb' : HasTypeCastB InBound bud env oc U v (A :: Γ0) (.app (b.liftN 1 0) (.bvar 0)) B := by
      have hbw := hb.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)
      have happ := IsDefEqCastB.appDF hbw (.bvar .zero)
      simp only [List.length_singleton, List.singleton_append] at happ
      rwa [inst_bvar0_liftN1_cast] at happ
    have hbody := ih ha' hb'
    have hlam : IsDefEqCastB InBound bud env oc U v Γ0
        (.lam A (.app (a.liftN 1 0) (.bvar 0)))
        (.lam A (.app (b.liftN 1 0) (.bvar 0))) (.forallE A B) :=
      .lamDF hBu hA hbody
    exact .trans (.symm (.eta hBu ha hA)) (.trans hlam (.eta hBu hb hA))
  | etaZero heta => exact .trans (heta a ha) (.symm (heta b hb))
  | conv hBu hT _ ih =>
    exact .defeq hBu hT (ih (.defeq hBu (.symm hT) ha) (.defeq hBu (.symm hT) hb))

theorem tcCast_defeq_unit_like_sound {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {T1 T2 a b : VExpr} {u : VLevel}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hu : IsUnitLikeCastB InBound bud env oc U v Γ T1)
    (ha : HasTypeCastB InBound bud env oc U v Γ a T1)
    (hb : HasTypeCastB InBound bud env oc U v Γ b T2)
    (hBu : InBound (u.eval v))
    (hT : IsDefEqCastB InBound bud env oc U v Γ T1 T2 (.sort u)) :
    IsDefEqCastB InBound bud env oc U v Γ a b T1 :=
  hu.isDefEq hcl hcur ha (.defeq hBu (.symm hT) hb)

/-- 19-rule bounded declarative typing rules (`TcCheckRuleCastB`) covering all 11 valid `LkExpr`
constructors (strictly rejecting `.mvar`!). -/
inductive TcCheckRuleCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) : VLCtx → LkExpr → LkExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupBVar i = some e' →
      TrExprS env lkenv lps Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.bvar i) ty
  | fvar {Δ : VLCtx} {id : LkName} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupFVar id = some e' →
      TrExprS env lkenv lps Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.fvar id) ty
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      InBound (u'.eval v + 1) →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.sort u) (.sort (.succ u))
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel}
      {ci : LkConstInfo} {vc : VConstant} {ty : LkExpr} :
      lkenv.find? nm = some ci →
      env.constants (lkNameToVName nm) = some vc →
      lkLevelsToVLevels lps us = some us' →
      us'.length = vc.uvars →
      bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
      TrExprS env lkenv lps Δ ty (vc.type.instL us') →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.const nm us) ty
  | app {Δ : VLCtx} {f a retTy : LkExpr} {f' a' A' A2' B' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ f f' →
      TrExprS env lkenv lps Δ a a' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
      TrExprS env lkenv lps Δ retTy (B'.inst a' 0) →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.app f a) retTy
  | lam {Δ : VLCtx} {nm : LkName} {A b B : LkExpr} {bi : LkBinderInfo}
      {A' b' B' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ A A' →
      TrExprS env lkenv lps (Δ.pushLam none A') b b' →
      TrExprS env lkenv lps (Δ.pushLam none A') B B' →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort u) →
      HasTypeCastB InBound bud env oc lps.length v (A' :: Δ.toVCtx) b' B' →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.lam nm A b bi) (.forallE nm A B bi)
  | forallE {Δ : VLCtx} {nm : LkName} {A B : LkExpr} {bi : LkBinderInfo}
      {A' B' : VExpr} {u w : LkLevel} {u' w' : VLevel} :
      TrExprS env lkenv lps Δ A A' →
      TrExprS env lkenv lps (Δ.pushLam none A') B B' →
      lkLevelToVLevel lps u = some u' →
      lkLevelToVLevel lps w = some w' →
      InBound (u'.eval v) →
      InBound (w'.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort u') →
      HasTypeCastB InBound bud env oc lps.length v (A' :: Δ.toVCtx) B' (.sort w') →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.forallE nm A B bi) (.sort (.imax u w))
  | letE {Δ : VLCtx} {nm : LkName} {ty val body bodyTy : LkExpr} {nd : Bool}
      {ty' val' body' bodyTy' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ ty ty' →
      TrExprS env lkenv lps Δ val val' →
      env.HasType lps.length Δ.toVCtx ty' (.sort u) →
      env.HasType lps.length Δ.toVCtx val' ty' →
      TrExprS env lkenv lps (Δ.pushLet none ty' val') body body' →
      TrExprS env lkenv lps Δ bodyTy bodyTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx body' bodyTy' →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.letE nm ty val body nd) bodyTy
  | lit {Δ : VLCtx} {l : LkLiteral} {ty : LkExpr} {ty' : VExpr} :
      TrExprS env lkenv lps Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (trLit l) ty' →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.lit l) ty
  | mdata {Δ : VLCtx} {md : LkMData} {e ty : LkExpr} :
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e ty →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.mdata md e) ty
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e ty : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprS env lkenv lps Δ e e' →
      env.HasType lps.length Δ.toVCtx e' eTy →
      TrProj env lkenv lps.length Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprS env lkenv lps Δ ty projTy →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx projE projTy →
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.proj sname idx e) ty

/-- Soundness of `TcCheckRuleCastB`: every checked term translates to a `HasTypeCastB` judgment! -/
theorem TcCheckRuleCastB.sound {InBound bud env oc lkenv lps v Δ e ty}
    (h : TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e ty) :
    ∃ e' ty',
      TrExprS env lkenv lps Δ e e' ∧
      TrExprS env lkenv lps Δ ty ty' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' := by
  induction h with
  | bvar hlu hty hT => exact ⟨_, _, .bvar hlu, hty, hT⟩
  | fvar hlu hty hT => exact ⟨_, _, .fvar hlu, hty, hT⟩
  | sort hu hB =>
    refine ⟨.sort _, .sort (.succ _), .sort hu, .sort (by simp [lkLevelToVLevel, hu]),
      HasTypeCastB.sort (lkLevelToVLevel_wf hu) hB⟩
  | const _ hvc hus hlen hok hty =>
    have ⟨_, hwf⟩ := lkLevelsToVLevels_wf hus
    exact ⟨_, _, .const hus, hty,
      .constDF hvc hlen hlen hwf hwf (VLevel.listEquiv_refl _) hok⟩
  | app hf ha hfT haT hBu hconv hret =>
    exact ⟨_, _, .app hf ha, hret, .appDF hfT (.defeq hBu hconv haT)⟩
  | lam hA hb hB hBu hAT hbT =>
    exact ⟨_, _, .lam hA hb, .forallE hA hB, .lamDF hBu hAT hbT⟩
  | forallE hA hB hu hw hBu hBw hAT hBT =>
    exact ⟨_, _, .forallE hA hB, .sort (by simp [lkLevelToVLevel, hu, hw]),
      .forallEDF hBu hBw hAT hBT⟩
  | letE hty hval htyT hvalT hbody hbodyTy hbT =>
    exact ⟨_, _, .letE hty hval htyT hvalT hbody, hbodyTy, hbT⟩
  | lit hty hT => exact ⟨_, _, .lit, hty, hT⟩
  | mdata _ ih => obtain ⟨e', ty', htr, hty, hT⟩ := ih; exact ⟨e', ty', .mdata htr, hty, hT⟩
  | proj he heT hpr hty hT => exact ⟨_, _, .proj he heT hpr, hty, hT⟩

theorem tcCheckRuleCastB_mvar_rejected {InBound bud env oc lkenv lps v Δ id ty} :
    ¬ TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.mvar id) ty := by
  intro h; cases h

/-- Well-typed expression OR top-boundary `Sort u` (collapses via `tcTypedOrSortCastB_top_iff` to
plain `∃ T, HasTypeCastB` at `InBound := fun _ => True`, while allowing `Sort 7`/`Sort 8` inside
`is_def_eq_proof_irrel` / `is_prop` under `Sort 0..8`). -/
@[expose] def TcTypedOrSortCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx) (eE : LkExpr) (e' : VExpr) : Prop :=
  (∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' T) ∨
  (∃ uE u', eE = .sort uE ∧ e' = .sort u' ∧ lkLevelToVLevel lps uE = some u')

theorem tcTypedOrSortCastB_top_iff {bud env oc lps v Δ eE e'} :
    TcTypedOrSortCastB (fun _ => True) bud env oc lps v Δ eE e' ↔
    ∃ T, HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' T := by
  constructor
  · rintro (h | ⟨_, u', _, rfl, huL⟩)
    · exact h
    · exact ⟨.sort (.succ u'), HasTypeCastB.sort (lkLevelToVLevel_wf huL) trivial⟩
  · exact Or.inl

/-- Symmetric typing precondition for `is_def_eq`: at least one side has `HasTypeCastB ... A`
and the other side satisfies `TcTypedOrSortCastB` (either typed or a bare `.sort uE` that may
exceed `InBound`, e.g. `infer(Sort 7) = Sort 8` swapped across `try_eta_{expansion,struct}`). -/
@[expose] def TcDefEqPairCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx)
    (tE sE : LkExpr) (t' s' A : VExpr) : Prop :=
  (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' A ∧
    TcTypedOrSortCastB InBound bud env oc lps v Δ sE s') ∨
  (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' A ∧
    TcTypedOrSortCastB InBound bud env oc lps v Δ tE t')

theorem tcDefEqPairCastB_symm {InBound bud env oc lps v Δ tE sE t' s' A}
    (h : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    TcDefEqPairCastB InBound bud env oc lps v Δ sE tE s' t' A :=
  h.symm

theorem tcDefEqPairCastB_of_typed {InBound bud env oc lps v Δ tE sE t' s' A Ts}
    (ht : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' A)
    (hs : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts) :
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A :=
  Or.inl ⟨ht, Or.inl ⟨Ts, hs⟩⟩

theorem tcDefEqPairCastB_top_iff {bud env oc lps v Δ tE sE t' s' A} :
    TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ tE sE t' s' A ↔
    (HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx t' A ∧
      ∃ Ts, HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx s' Ts) ∨
    (HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx s' A ∧
      ∃ Tt, HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx t' Tt) := by
  simp only [TcDefEqPairCastB, tcTypedOrSortCastB_top_iff]

/-- Strip leading `.mdata` wrappers from an `LkExpr` (used for `TcInferPreCastB`'s `.sort` bound
so `.mdata md (.sort u)` inherits the same `InBound (u' + 2)` condition as `.sort u`). -/
@[expose] def lkStripMData : LkExpr → LkExpr
  | .mdata _ ch => lkStripMData ch
  | e => e

/-- Syntactic universe-level bound for checked expressions under `(InBound, bud, env)`:
- Every `.sort uE` occurring in `eE` whose universe translates under `lps` satisfies
  `InBound (u'.eval v + 2)` (`Sort 0..6` inside `Sort 0..8`).
- Every `.const nm us` occurring in `eE` whose universe list translates under `lps` and which is
  declared in `env` satisfies `bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v))`.
Vacuously `True` when `InBound := fun _ => True` and `bud := VBudget.top` (`lkExprLevelsBound_top`).
This faithfully separates syntactic universe ceiling & budget checking from real C0
`lk_tc_check_level` (which checks DAG + no-mvar + params ∈ `lparams`, NOT numeric ceilings). -/
@[expose] def LkExprLevelsBound (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (lps : List LkName) (v : Nat → Nat) : LkExpr → Prop
  | .sort uE => ∀ u', lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 2)
  | .const nm us => ∀ us', lkLevelsToVLevels lps us = some us' →
      env.constants (lkNameToVName nm) ≠ none →
      bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v))
  | .app f a => LkExprLevelsBound InBound bud env lps v f ∧
      LkExprLevelsBound InBound bud env lps v a
  | .lam _ d b _ => LkExprLevelsBound InBound bud env lps v d ∧
      LkExprLevelsBound InBound bud env lps v b
  | .forallE _ d b _ => LkExprLevelsBound InBound bud env lps v d ∧
      LkExprLevelsBound InBound bud env lps v b
  | .letE _ t val b _ =>
    LkExprLevelsBound InBound bud env lps v t ∧ LkExprLevelsBound InBound bud env lps v val ∧
      LkExprLevelsBound InBound bud env lps v b
  | .mdata _ ch => LkExprLevelsBound InBound bud env lps v ch
  | .proj _ _ e => LkExprLevelsBound InBound bud env lps v e
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => True

theorem lkExprLevelsBound_top {env : SpecVEnv} {lps : List LkName} {v : Nat → Nat} :
    ∀ eE : LkExpr, LkExprLevelsBound (fun _ => True) VBudget.top env lps v eE
  | .sort _ => fun _ _ => trivial
  | .const _ _ => fun _ _ _ => trivial
  | .app f a => ⟨lkExprLevelsBound_top f, lkExprLevelsBound_top a⟩
  | .lam _ d b _ | .forallE _ d b _ => ⟨lkExprLevelsBound_top d, lkExprLevelsBound_top b⟩
  | .letE _ t val b _ =>
    ⟨lkExprLevelsBound_top t, lkExprLevelsBound_top val, lkExprLevelsBound_top b⟩
  | .mdata _ ch | .proj _ _ ch => lkExprLevelsBound_top ch
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => trivial

theorem lkExprLevelsBound_stripMData {InBound bud env lps v} {eE : LkExpr} {uE u'}
    (hB : LkExprLevelsBound InBound bud env lps v eE)
    (hst : lkStripMData eE = .sort uE) (huL : lkLevelToVLevel lps uE = some u') :
    InBound (u'.eval v + 2) := by
  induction eE with
  | mdata _ ch ih => exact ih hB hst
  | sort _ => cases hst; exact hB _ huL
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | proj _ _ _ => cases hst

/-- Honest bidirectional typing precondition for `lean__tc_infer_type_core(e, io)` under 19-rule
`IsDefEqCastB`:
- When `io = false` (`lk_tc_check`): **ZERO** typing assumption on untrusted `eE`, gated ONLY by
  the syntactic universe ceiling & const-budget `LkExprLevelsBound InBound bud env lps v eE`
  (`Sort 0..6` inside `Sort 0..8` and `bud.okConst`, vacuous at `InBound := fun _ => True`,
  `bud := VBudget.top`).
- When `io = true` (`lk_tc_infer`): assumes `eE` is already well-typed (`HasTypeCastB`), and if
  `lkStripMData eE = .sort uE` that `Sort (u'+1) : Sort (u'+2)` lies in `InBound` (`Sort 0..6`
  inside `Sort 0..8`, vacuous for non-`.sort` expressions and for `InBound := fun _ => True`). -/
@[expose] def TcInferPreCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx) (io : Bool) (eE : LkExpr) : Prop :=
  (io = false → LkExprLevelsBound InBound bud env lps v eE) ∧
  (io = true →
    (∃ e' T, TrExprS env lkenv lps Δ eE e' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' T) ∧
    (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)))

/-- Unified 19-rule bounded CIC typing postcondition for `infer_type_core` / `infer` / `check` in
tracked live heap `H`, carrying `lkExprLC rE`, `TrExprCohSub`, `TcCheckRuleCastB`,
`HasTypeCastB e' r'`, and `HasTypeCastB r' (.sort u)` with `InBound (u.eval v)`! -/
@[expose] def TcInferPostCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) (Δ : VLCtx)
    (eE : LkExpr) (r : BitVec 64) : Prop :=
  ∃ rE e' r' u,
    LiveExprIn H r rE ∧
    lkExprLC rE ∧
    TrExprCohSub InBound bud env oc lkenv lps v Δ rE ∧
    TcCheckRuleCastB InBound bud env oc lkenv lps v Δ eE rE ∧
    TrExprS env lkenv lps Δ eE e' ∧
    TrExprS env lkenv lps Δ rE r' ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' r' ∧
    InBound (u.eval v) ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r' (.sort u)

theorem TcInferPostCastB.mono_on {InBound bud env oc lkenv lps v S H H' Δ eE r}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S r)
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r :=
  let ⟨rE, e', r', u, hdr, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩ := h
  ⟨rE, e', r', u, liveExprIn_mono_on hm hcl hS hdr, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩

theorem TcInferPostCastB.mono {InBound bud env oc lkenv lps v H H' Δ eE r}
    (hm : H ⊆_heap H') (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r :=
  h.mono_on hm (heapClosed_true H) trivial

/-- Wave-C declarative metatheory bundle wrapping `SF-0a`'s `TcEnvMetaCastB` together with
`InBoundWf`, `curIdx_lt`, and bounded `sort_inv` (`HasTypeCastB ... (.sort u) T →
InBound (u.eval v + 1)`), unconditionally discharged from ANY `WFStd3B` or `WFStd3CastB`! -/
structure TcCastMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  inBound_wf : InBoundWf InBound
  metaCast   : TcEnvMetaCastB InBound bud env oc lkenv (fun _ _ => True)
  curIdx_lt  : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf
  sort_inv   : ∀ {U v Γ u T},
    HasTypeCastB InBound bud env oc U v Γ (.sort u) T → InBound (u.eval v + 1)

theorem tcDefEqPairCastB_cases {InBound bud env oc lkenv lps v Δ tE sE t' s' A}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    (∃ Tt, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' Tt ∧
      TcTypedOrSortCastB InBound bud env oc lps v Δ sE s' ∧
      (IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' Tt →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) ∨
    (∃ uE u', tE = .sort uE ∧ t' = .sort u' ∧ lkLevelToVLevel lps uE = some u' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' A) := by
  rcases h with ⟨htA, hsT⟩ | ⟨hsA, htT⟩
  · exact Or.inl ⟨A, htA, hsT, id⟩
  · rcases htT with ⟨Tt, htTt⟩ | ⟨uE, u', rfl, rfl, huL⟩
    · exact Or.inl ⟨Tt, htTt, Or.inl ⟨A, hsA⟩, fun hdeq =>
        .symm (hmE.metaCast.defeq_cast (.symm hdeq) hsA)⟩
    · exact Or.inr ⟨uE, u', rfl, rfl, huL, hsA⟩

/-! ## 4. Caller-Discharged Wave-B Guards (`Nat` Ops/Preds & `K`/Struct-`η` Targets) -/

/-- Exact caller-discharged correspondence between `lk_name_is_nat_op` opcode `op` and the
`Nat.*` binary arithmetic/bitwise constant name `fnm` (dispatched by `lean__tc_reduce_nat`
before calling `lean__tc_reduce_bin_nat_op`). -/
@[expose] def LkNatBinOpMatch (op : BitVec 32) (fnm : LkName) : Prop :=
  (op = 2#32 ∧ fnm = lkStrName2 "Nat" "add") ∨
  (op = 3#32 ∧ fnm = lkStrName2 "Nat" "sub") ∨
  (op = 4#32 ∧ fnm = lkStrName2 "Nat" "mul") ∨
  (op = 5#32 ∧ fnm = lkStrName2 "Nat" "div") ∨
  (op = 6#32 ∧ fnm = lkStrName2 "Nat" "mod") ∨
  (op = 7#32 ∧ fnm = lkStrName2 "Nat" "gcd") ∨
  (op = 11#32 ∧ fnm = lkStrName2 "Nat" "land") ∨
  (op = 12#32 ∧ fnm = lkStrName2 "Nat" "lor") ∨
  (op = 13#32 ∧ fnm = lkStrName2 "Nat" "xor") ∨
  (op = 15#32 ∧ fnm = lkStrName2 "Nat" "shiftRight")

/-- Exact caller-discharged correspondence between `lk_name_is_nat_op` opcode `op` and the
`Nat.{beq,ble}` predicate name `fnm` (dispatched by `lean__tc_reduce_nat` before calling
`lean__tc_reduce_bin_nat_pred`). -/
@[expose] def LkNatPredMatch (op : BitVec 32) (fnm : LkName) : Prop :=
  (op = 9#32 ∧ fnm = lkStrName2 "Nat" "beq") ∨
  (op = 10#32 ∧ fnm = lkStrName2 "Nat" "ble")

/-- Exact caller-discharged K-reduction target guard on `(iv, np)` established by
`lean__tc_inductive_reduce_rec` before invoking `lean__tc_to_cnstr_when_K` /
`lean__tc_mk_nullary_cnstr`: `iv` realizes a live `LkInductiveVal` in `lkenv` with `np.toNat =
ivVal.numParams` whose corresponding `VInductDecl` has a K-reduction rule `decl.kDefEq?` in `env`!
-/
@[expose] def IsKTargetInEnv (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (iv np : BitVec 64) : Prop :=
  ∃ (ivVal : LkInductiveVal) (decl : VInductDecl) (df : VDefEq),
    ivVal.Realizes H LkPersistMap.empty iv ∧
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) ∧
    np.toNat = ivVal.numParams ∧
    decl.numParams = ivVal.numParams ∧
    (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
    decl.kDefEq? = some df

private theorem inductiveVal_realizes_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p)
    {iv : LkInductiveVal} (h : iv.Realizes H LkPersistMap.empty p) :
    iv.Realizes H' LkPersistMap.empty p := by
  have hch : ∀ {q tag objs sc c}, S q → LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
      c ∈ objs → S c := fun hSq hc hmem => hcl _ _ hSq (Or.inl ⟨_, _, _, hc, hmem⟩)
  have hcval : ∀ {q} {cv : LkConstantVal}, S q → cv.Realizes H LkPersistMap.empty q →
      cv.Realizes H' LkPersistMap.empty q := by
    intro q cv hSq hcv
    rcases cv with ⟨_, _, _⟩; rcases hcv with ⟨np, lp, tp, hc, r1, r2, r3⟩
    exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSq hc,
      liveNameIn_mono_on hm hcl (hch hSq hc (by simp)) r1,
      liveLpsIn_mono_on hm hcl (hch hSq hc (by simp)) r2,
      liveExprIn_mono_on hm hcl (hch hSq hc (by simp)) r3⟩
  rcases iv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases h with ⟨rfl, cp, npp, nip, ap, ctp, nnp, hvc, r1, r2, r3, r4, r5, r6⟩
  exact ⟨rfl, cp, npp, nip, ap, ctp, nnp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hvc,
    hcval (hch hS hvc (by simp)) r1, liveNatIn_mono_on hm (hch hS hvc (by simp)) r2,
    liveNatIn_mono_on hm (hch hS hvc (by simp)) r3,
    liveLpsIn_mono_on hm hcl (hch hS hvc (by simp)) r4,
    liveLpsIn_mono_on hm hcl (hch hS hvc (by simp)) r5,
    liveNatIn_mono_on hm (hch hS hvc (by simp)) r6⟩

theorem isKTargetInEnv_mono_on {env lkenv S H H' iv np}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S iv)
    (h : IsKTargetInEnv env lkenv H iv np) : IsKTargetInEnv env lkenv H' iv np := by
  obtain ⟨ivVal, decl, df, hr, hf, hnp, hdp, hdefs, hk⟩ := h
  exact ⟨ivVal, decl, df, inductiveVal_realizes_mono_on hm hcl hS hr, hf, hnp, hdp, hdefs, hk⟩

/-- Exact caller-discharged structure-`η` target guard on `iv` established by
`lean__tc_inductive_reduce_rec` / `lean__tc_to_cnstr_when_structure` before invoking
`lean__tc_expand_eta_struct`: `iv` realizes a live `LkInductiveVal` in `lkenv` whose corresponding
non-recursive 1-ctor `VInductDecl` has `decl.structEtaDefEq?` in `env`! -/
@[expose] def IsEtaStructInEnv (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (iv : BitVec 64) : Prop :=
  ∃ (ivVal : LkInductiveVal) (decl : VInductDecl) (df : VDefEq),
    ivVal.Realizes H LkPersistMap.empty iv ∧
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) ∧
    (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
    decl.structEtaDefEq? = some df

theorem isEtaStructInEnv_mono_on {env lkenv S H H' iv}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S iv)
    (h : IsEtaStructInEnv env lkenv H iv) : IsEtaStructInEnv env lkenv H' iv := by
  obtain ⟨ivVal, decl, df, hr, hf, hdefs, heta⟩ := h
  exact ⟨ivVal, decl, df, inductiveVal_realizes_mono_on hm hcl hS hr, hf, hdefs, heta⟩

/-- `iv` realizes a live `LkInductiveVal` registered in `lkenv` (matching `SF-2b2`
`to_cnstr_when_structure_realizes` — validates `iv` as a live inductive value without
assuming `IsEtaStructInEnv` / `hasEta`). -/
@[expose] def IsIndValInEnv (lkenv : LkEnv) (H : LkHeapMap) (iv : BitVec 64) : Prop :=
  ∃ ivVal : LkInductiveVal,
    ivVal.Realizes H LkPersistMap.empty iv ∧
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal)

theorem isIndValInEnv_mono_on {lkenv S H H' iv}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S iv)
    (h : IsIndValInEnv lkenv H iv) : IsIndValInEnv lkenv H' iv := by
  obtain ⟨ivVal, hr, hf⟩ := h
  exact ⟨ivVal, inductiveVal_realizes_mono_on hm hcl hS hr, hf⟩

/-- `cur` is a valid saved-scope extension of `sh` over footprint `S'` in `H'`:
either `cur = sh` (unchanged scope on same-`Δ` borrow calls) or `cur` is a fresh cons-chain
extension (`¬ S' cur`, e.g. `rc = 1` cons nodes pushed onto `sh` inside `is_unit_like_loop`) whose
drop transfers handle-drop safety from `sh :: hs` to `cur :: hs` for any `S0 ⊆ S'` and `hs ⊆ S'`. -/
@[expose] def LkLctxScopeExtH (H' : LkHeapMap) (S' : BitVec 64 → Prop)
    (sh cur : BitVec 64) : Prop :=
  (cur = sh ∨ ¬ S' cur) ∧
  ∀ S0 hs, (∀ p, S0 p → S' p) → (∀ x ∈ hs, S' x) →
    LkHandlesSafe H' S0 (sh :: hs) → LkHandlesSafe H' S0 (cur :: hs)

theorem lkLctxScopeExtH_refl (H' : LkHeapMap) (S' : BitVec 64 → Prop) (sh : BitVec 64) :
    LkLctxScopeExtH H' S' sh sh :=
  ⟨Or.inl rfl, fun _ _ _ _ h => h⟩

/-- `e` is a live expression in `H` whose application head is constant `nm`. -/
@[expose] def HeadIsConstH (H : LkHeapMap) (e : BitVec 64) (nm : LkName) : Prop :=
  ∃ (us : List LkLevel) (args : List LkExpr), LiveExprIn H e (args.foldl .app (.const nm us))

/-- `ty` is a live expression in `H` whose application head is the inductive name of `iv`
(caller-discharged guard for `lean__tc_mk_nullary_cnstr` and `lean__tc_expand_eta_struct`!). -/
@[expose] def HeadIsIndValH (H : LkHeapMap) (ty iv : BitVec 64) : Prop :=
  ∃ ivVal : LkInductiveVal, ivVal.Realizes H LkPersistMap.empty iv ∧
    HeadIsConstH H ty ivVal.toConstantVal.name

theorem headIsIndValH_mono_on {S H H' ty iv}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSty : S ty) (hSiv : S iv)
    (h : HeadIsIndValH H ty iv) : HeadIsIndValH H' ty iv := by
  obtain ⟨ivVal, hiv, us, args, hde⟩ := h
  exact ⟨ivVal, inductiveVal_realizes_mono_on hm hcl hSiv hiv,
    us, args, liveExprIn_mono_on hm hcl hSty hde⟩

/-! ## 5. 19-Rule `AddDeclCastB`, `WFStd3CastB`, Cast-Closed Models, & Consistency -/

private theorem params_map_eval_getD_b {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]

private theorem hasAllStdHooks_addConstRaw_b {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : Spec.VEnv} {M : ConstInterp H} {nm : VName} {ci : VConstant} {f : List Nat → H.Val}
    (hh : HasAllStdHooks H env M)
    (h1 : nm ≠ vNameEq) (h2 : nm ≠ vNameIff) (h3 : nm ≠ vNameNonempty)
    (h4 : nm ≠ vNameQuot) (h5 : nm ≠ vNameQuotMk) (h6 : nm ≠ stdFalseName) :
    HasAllStdHooks H (env.addConstRaw nm ci) (M.update nm f) := by
  have hu : ∀ c us, c ≠ nm → (M.update nm f).val c us = M.val c us := fun _ _ hne => by
    simp [ConstInterp.update, hne]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · simp only [Spec.VEnv.addConstRaw, Ne.symm h1, ↓reduceIte] at hc
    obtain ⟨heq, heq0⟩ := hh.1 hc
    exact ⟨fun u hU S a b hS ha hb => by rw [hu _ _ (Ne.symm h1)]; exact heq u hU S a b hS ha hb,
      by rw [hu _ _ (Ne.symm h1)]; exact heq0⟩
  · simp only [Spec.VEnv.addConstRaw, Ne.symm h2, ↓reduceIte] at hc
    intro a b ha hb; rw [hu _ _ (Ne.symm h2)]; exact hh.2.1 hc a b ha hb
  · simp only [Spec.VEnv.addConstRaw, Ne.symm h3, ↓reduceIte] at hc
    intro u hU S hS; rw [hu _ _ (Ne.symm h3)]; exact hh.2.2.1 hc u hU S hS
  · simp only [Spec.VEnv.addConstRaw, Ne.symm h4, ↓reduceIte] at hc
    obtain ⟨hq1, hq2⟩ := hh.2.2.2.1 hc
    exact ⟨fun u hU S r hS hr => by rw [hu _ _ (Ne.symm h4)]; exact hq1 u hU S r hS hr,
           fun u hU S r a hS hr ha => by rw [hu _ _ (Ne.symm h5)]; exact hq2 u hU S r a hS hr ha⟩
  · simp only [Spec.VEnv.addConstRaw, Ne.symm h6, ↓reduceIte] at hc
    dsimp only [HasCanonicalFalse]; rw [hu _ _ (Ne.symm h6)]; exact hh.2.2.2.2 hc

private theorem defEqSubtermOk_addConstRaw_b {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {nm : VName} {ci : VConstant} {f : List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants nm = none)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hsub : DefEqSubtermOk H bud env M) :
    DefEqSubtermOk H bud' (env.addConstRaw nm ci) (M.update nm f) := by
  have hleC : ∀ c, (env.constants c).isSome = true →
      (env.addConstRaw nm ci).constants c = env.constants c := fun c hc => by
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [Spec.VEnv.addConstRaw, hne, h0]
  have hAg : ∀ c vs, (env.constants c).isSome = true → (M.update nm f).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [ConstInterp.update, hne]
  have hAgN : ∀ c vs, (env.constants c).isNone = false → (M.update nm f).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some _ => exact hAg c vs (by simp [h0])
  intro df us hdf hlen hok
  obtain ⟨hL, hR⟩ := hsub df us hdf hlen (hbudD df us hok)
  have hu := huses.2 df hdf
  dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
  exact ⟨semTyped_congr_env_const hleC hAg huses hu.1 hL,
         semTyped_congr_env_const hleC hAg huses hu.2.1 hR⟩

private theorem defEqSubtermOk_addDefn_b {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M) (hfresh : env.constants nm = none)
    (htwf : ty.WF uvars 0) (hvalU : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    DefEqSubtermOk H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
    ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, h0]
  have hAg : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  have hAgN : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some _ => exact hAg c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | rfl
  · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun hEq => by
      subst hEq; have hno := (huses.2 _ hdfOld).1; simp [VExpr.hasConst, hfresh] at hno
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne hok)
    have hu := huses.2 df hdfOld
    dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
    exact ⟨semTyped_congr_env_const hleC hAg huses hu.1 hL,
           semTyped_congr_env_const hleC hAg huses hu.2.1 hR⟩
  · refine ⟨by simp [SemTyped, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
      VExpr.instL_id htwf.1], ?_⟩
    have hst := (hvalTy us hlen hok).semTyped hcl hM hsub .nil
    have htyU := (isDefEq_usesOnlyDeclared huses
      (fun _ h => False.elim (List.not_mem_nil h)) (hvalTy us hlen hok).toIsDefEq).2.2
    dsimp only; rw [evalExpr_hasConst_false H _ htyU hAgN []]
    exact semTyped_congr_env_const hleC hAg huses hvalU hst.1

private theorem defEqSubtermOk_addQuot_b {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hsub : DefEqSubtermOk H bud env M) (hp : QuotPrecond env)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us) :
    DefEqSubtermOk H bud' env.addQuot (interpQuot H M) := by
  have hle := Spec.VEnv.le_addQuot hp
  have hleC : ∀ c, (env.constants c).isSome = true → env.addQuot.constants c = env.constants c := by
    intro c hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some ci => exact hle.1 c ci h0
  have hAg : ∀ c vs, (env.constants c).isSome = true →
      (interpQuot H M).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at h0; cases h0
      have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at h0; cases h0
      have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at h0; cases h0
      have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at h0; cases h0
      simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
  have hAgN : ∀ c vs, (env.constants c).isNone = false →
      (interpQuot H M).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some _ => exact hAg c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | hmem
  · have hne1 : df ≠ vQuotLiftDefEq := fun h => by
      subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h0
    have hne2 : df ≠ vQuotIndDefEq := fun h => by
      subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h0
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne1 hne2 hok)
    have hu := huses.2 df hdfOld
    dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
    exact ⟨semTyped_congr_env_const hleC hAg huses hu.1 hL,
           semTyped_congr_env_const hleC hAg huses hu.2.1 hR⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨trivial, trivial⟩

private theorem oneCtorProjSem_addConstRaw_b {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {nm : VName} {ci : VConstant} {f : List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants nm = none)
    (h1c : OneCtorProjSem H bud env M oc)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us) :
    OneCtorProjSem H bud' (env.addConstRaw nm ci) (M.update nm f) oc :=
  oneCtorProjSem_mono huses h1c hdom
    (fun c hc => by
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at hc; cases hc
      simp [Spec.VEnv.addConstRaw, hne])
    (fun c _ hc => by
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at hc; cases hc
      simp [ConstInterp.update, hne])
    (fun c us hc hok => hbudC c us (fun h => by rw [h, hfresh] at hc; cases hc) hok)

private theorem dom_addConstRaw_b {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {nm : VName} {ci : VConstant} (hfresh : env.constants nm = none)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true)
    {I : VName} {np ni nf nrecs curIdx : Nat}
    (h : oc I np ni nf nrecs curIdx ∨ False) :
    ((env.addConstRaw nm ci).constants I).isSome = true ∧
    ((env.addConstRaw nm ci).constants I.mkRec).isSome = true := by
  have hle := Spec.VEnv.le_addConstRaw (ci := ci) hfresh
  rcases h with h | h
  · obtain ⟨hI, hR⟩ := hdom h
    exact ⟨by cases h0 : env.constants I with
        | none => simp [h0] at hI | some _ => rw [hle.1 _ _ h0]; rfl,
      by cases h0 : env.constants I.mkRec with
        | none => simp [h0] at hR | some _ => rw [hle.1 _ _ h0]; rfl⟩
  · exact False.elim h

/-- Single-declaration `<= std3` environment extension accepting 19-rule `HasTypeCastB` for
definitions and theorems while maintaining a synchronized 13-rule `DefEqSubtermOk` sub-budget
`budSub` (`budSub.okConst = bud.okConst`, `budSub.okDefEq ≤ bud.okDefEq`) for inductive checks. -/
inductive AddDeclCastB (InBound : Nat → Prop) :
    VBudget → VBudget → Spec.VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → VDecl →
    VBudget → VBudget → Spec.VEnv → Prop where
  | axPropext {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNamePropext = none → env.constants vNameEq ≠ none →
      env.constants vNameIff ≠ none → budSub'.okConst = bud'.okConst →
      (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      AddDeclCastB InBound budSub bud env oc (.ax vNamePropext 0 vPropextType)
        budSub' bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
  | axQuotSound {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNameQuotSound = none → env.constants vNameEq ≠ none →
      env.constants vNameQuot ≠ none → env.constants vNameQuotMk ≠ none →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameQuotSound [u] → InBound u) →
      AddDeclCastB InBound budSub bud env oc (.ax vNameQuotSound 1 vQuotSoundType)
        budSub' bud' (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩)
  | axClassicalChoice {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNameClassicalChoice = none → env.constants vNameNonempty ≠ none →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameClassicalChoice → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameClassicalChoice [u] → InBound u) →
      AddDeclCastB InBound budSub bud env oc (.ax vNameClassicalChoice 1 vClassicalChoiceType)
        budSub' bud' (env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩)
  | defn {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {name : VName} {uvars : Nat}
      {ty val : VExpr} :
      env.constants name = none → RespectsStdHooks (.defn name uvars ty val) →
      ty.WF uvars 0 → val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
        bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
        budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ us, us.length = uvars →
        (bud'.okConst name us ∨
          bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
        HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) →
      (∀ us, us.length = uvars →
        budSub'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us →
        HasTypeB InBound budSub env uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclCastB InBound budSub bud env oc (.defn name uvars ty val) budSub' bud'
        ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩)
  | thm {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {name : VName} {uvars : Nat}
      {ty val : VExpr} :
      env.constants name = none → RespectsStdHooks (.thm name uvars ty val) →
      ty.WF uvars 0 → val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ us, us.length = uvars → bud'.okConst name us →
        HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclCastB InBound budSub bud env oc (.thm name uvars ty val)
        budSub' bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | quot {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      QuotPrecond env → budSub'.okConst = bud'.okConst →
      (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
        bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
        bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
        budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
            bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → InBound u) →
      (∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
            InBound u ∧ InBound w) →
      AddDeclCastB InBound budSub bud env oc .quot budSub' bud' env.addQuot
  | induct {budSub bud : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {decl : VInductDecl} {okInd : List Nat → Prop} :
      InductWFB InBound budSub env decl okInd → RespectsStdHooks (.induct decl) →
      AddDeclCastB InBound budSub bud env oc (.induct decl)
        (addInductBudget (InBound := InBound) budSub decl okInd)
        (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)

/-- Universe-bounded 19-rule `<= std3` environment formation tracking every `DeclOneCtorField`
declared in `env` and synchronized `(budSub, bud)`. -/
inductive WFStd3CastB (InBound : Nat → Prop) :
    VBudget → VBudget → Spec.VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → Prop where
  | empty {budSub bud : VBudget} :
      budSub.okConst = bud.okConst → (∀ df us, budSub.okDefEq df us → bud.okDefEq df us) →
      WFStd3CastB InBound budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
  | decl {budSub bud budSub' bud' : VBudget} {env env' : Spec.VEnv} {d : VDecl}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      WFStd3CastB InBound budSub bud env oc →
      AddDeclCastB InBound budSub bud env oc d budSub' bud' env' →
      WFStd3CastB InBound budSub' bud' env' (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx)

theorem AddDeclCastB.le {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {d : VDecl}
    (h : AddDeclCastB InBound budSub bud env oc d budSub' bud' env') : env.LE env' := by
  cases h with
  | axPropext hf _ _ _ _ _ _ _ | axQuotSound hf _ _ _ _ _ _ _ _ _
  | axClassicalChoice hf _ _ _ _ _ _ _ | thm hf _ _ _ _ _ _ _ _ _ _ _ =>
    exact Spec.VEnv.le_addConstRaw hf
  | defn hf _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨(Spec.VEnv.le_addConstRaw hf).1, fun _ hd => Or.inl hd⟩
  | quot hp _ _ _ _ _ _ _ => exact Spec.VEnv.le_addQuot hp
  | induct hwfb _ => exact VInductDecl.le_addInduct hwfb.wf

theorem WFStd3CastB.sub_le {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB InBound budSub bud env oc) :
    budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us := by
  induction h with
  | empty hC hD => exact ⟨hC, hD⟩
  | decl _ hadd ih =>
    cases hadd with
    | axPropext _ _ _ hC hD _ _ _ | axQuotSound _ _ _ _ hC hD _ _ _ _
    | axClassicalChoice _ _ hC hD _ _ _ _ | defn _ _ _ _ _ _ hC hD _ _ _ _ _
    | thm _ _ _ _ _ _ hC hD _ _ _ _ | quot _ hC hD _ _ _ _ _ => exact ⟨hC, hD⟩
    | induct _ _ =>
      refine ⟨by funext c us; simp only [addInductBudget, ih.1], fun df us hok => ?_⟩
      simp only [addInductBudget] at hok ⊢
      split at hok
      · next h1 => simp only [h1]; exact hok
      · next h1 =>
        simp only [h1]; split at hok
        · next h2 => simp only [h2]; exact hok
        · next h2 => simp only [h2]; exact ih.2 df us hok

theorem WFStd3CastB.closed {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB InBound budSub bud env oc) : env.Closed := by
  induction h with
  | empty => exact Spec.VEnv.closed_empty
  | decl _ hadd ih =>
    cases hadd with
    | axPropext => exact Spec.VEnv.closed_addConstRaw ih vPropextType_wf
    | axQuotSound => exact Spec.VEnv.closed_addConstRaw ih vQuotSoundType_wf
    | axClassicalChoice => exact Spec.VEnv.closed_addConstRaw ih vClassicalChoiceType_wf
    | defn _ _ htwf hvwf _ _ _ _ _ _ _ _ _ =>
      exact Spec.VEnv.closed_addDefEq (Spec.VEnv.closed_addConstRaw ih htwf)
        ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
    | thm _ _ htwf _ _ _ _ _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih htwf
    | quot => exact Spec.VEnv.closed_addQuot ih
    | induct hwfb _ => exact VInductDecl.closed_addInduct ih hwfb.wf

theorem WFStd3CastB.curIdx_lt {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB InBound budSub bud env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction h with
  | empty => intro _ _ _ _ _ _ h; exact False.elim h
  | decl _ _ ih =>
    intro I np ni nf nrecs curIdx hm
    rcases hm with h1 | h2
    · exact ih h1
    · cases ‹VDecl› with
      | induct decl => obtain ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩ := h2; exact hlt
      | ax _ _ _ | defn _ _ _ _ | thm _ _ _ _ | opaq _ _ _ _ | quot => exact False.elim h2

/-- Embed any 13-rule `WFStd3BOneCtor` directly into `WFStd3CastB` with `budSub = bud`. -/
theorem wfStd3BOneCtor_to_wfStd3CastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3BOneCtor InBound bud env oc) : WFStd3CastB InBound bud bud env oc := by
  induction h with
  | empty => exact .empty rfl (fun _ _ x => x)
  | decl _ hadd ih =>
    cases hadd with
    | axPropext h1 h2 h3 h4 h5 =>
      exact .decl ih (.axPropext h1 h2 h3 rfl (fun _ _ x => x) h4 h5 h5)
    | axQuotSound h1 h2 h3 h4 h5 h6 h7 =>
      exact .decl ih (.axQuotSound h1 h2 h3 h4 rfl (fun _ _ x => x) h5 h6 h6 h7)
    | axClassicalChoice h1 h2 h3 h4 h5 =>
      exact .decl ih (.axClassicalChoice h1 h2 rfl (fun _ _ x => x) h3 h4 h4 h5)
    | defn h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .decl ih (.defn h1 h2 h3 h4 h5 h6 rfl (fun _ _ x => x) h7 h8 h8
        (fun us hl hok => isDefEqB_to_castB (h9 us hl hok))
        (fun us hl hok => h9 us hl (Or.inr hok)))
    | thm h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .decl ih (.thm h1 h2 h3 h4 h5 h6 rfl (fun _ _ x => x) h7 h8 h8
        (fun us hl hok => isDefEqB_to_castB (h9 us hl hok)))
    | quot h1 h2 h3 h4 h5 =>
      exact .decl ih (.quot h1 rfl (fun _ _ x => x) h2 h3 h3 h4 h5)
    | induct h1 h2 => exact .decl ih (.induct h1 h2)

/-- Embed any 13-rule `WFStd3B` directly into `WFStd3CastB` with `budSub = bud`. -/
theorem wfStd3B_to_wfStd3CastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (h : WFStd3B InBound bud env) : ∃ oc, WFStd3CastB InBound bud bud env oc :=
  let ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor h
  ⟨oc, wfStd3BOneCtor_to_wfStd3CastB hoc⟩

theorem envModel_addDefn_castB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uvars : Nat}
    {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hDef : DefEqSemHasType H bud env M)
    (h1c : OneCtorProjSem H bud env M oc)
    (hfresh : env.constants nm = none)
    (htyU : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      (bud'.okConst nm us ∨
        bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us) →
      HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) :
    EnvModel H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let dfNew : VDefEq := ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hAgN : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  refine ⟨fun c ci us hc hlen hok => ?_, fun df us hdf hlen hok => ?_⟩
  · by_cases hEq : c = nm
    · subst hEq; simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ↓reduceIte,
        Option.some.injEq] at hc
      subst hc
      have hT := (hvalTy us hlen (Or.inl hok)).sound hcl huses hM hDef h1c
        (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
      dsimp only; rw [evalExpr_hasConst_false H _ htyU hAgN []]
      exact ⟨hT.2.1, by simp [ConstInterp.update]; exact hT.2.1.sEq_mem_left hT.2.2.1⟩
    · simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
      dsimp only; rw [evalExpr_hasConst_false H _ (huses.1 c ci hc) hAgN []]
      simp only [ConstInterp.update, hEq, ↓reduceIte]
      exact hM.consts_ok c ci us hc hlen (hbudC c us hEq hok)
  · rcases hdf with hdfOld | rfl
    · have hne : df ≠ dfNew := fun hEq => by
        subst hEq; have hno := (huses.2 _ hdfOld).1; simp [dfNew, VExpr.hasConst, hfresh] at hno
      have hu := huses.2 df hdfOld
      dsimp only
      rw [evalExpr_hasConst_false H _ hu.1 hAgN [], evalExpr_hasConst_false H _ hu.2.1 hAgN [],
          evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact hM.defeqs_ok df us hdfOld hlen (hbudD df us hne hok)
    · have hT := (hvalTy us hlen (Or.inr hok)).sound hcl huses hM hDef h1c
        (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
      have hLhs : evalExpr H M' (fun i => us.getD i 0) [] (.const nm (VLevel.params uvars)) =
          evalExpr H M (fun i => us.getD i 0) [] val := by
        simp only [evalExpr, params_map_eval_getD_b hlen, M', ConstInterp.update, ↓reduceIte]
      dsimp only [dfNew]
      rw [evalExpr_hasConst_false H _ htyU hAgN [], evalExpr_hasConst_false H _ hvalU hAgN [], hLhs]
      exact ⟨hT.2.1, hT.2.2.1⟩

theorem defEqSemHasType_addDefn_castB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uvars : Nat}
    {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hDef : DefEqSemHasType H bud env M)
    (h1c : OneCtorProjSem H bud env M oc)
    (hfresh : env.constants nm = none) (htwf : ty.WF uvars 0)
    (htyU : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us →
      HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) :
    DefEqSemHasType H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
    ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, h0]
  have hAg : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  have hAgN : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some _ => exact hAg c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | rfl
  · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun hEq => by
      subst hEq; have hno := (huses.2 _ hdfOld).1; simp [VExpr.hasConst, hfresh] at hno
    obtain ⟨hsL, hsR⟩ := hDef df us hdfOld hlen (hbudD df us hne hok)
    have hu := huses.2 df hdfOld
    dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
    exact ⟨semHasType_congr_env hleC hAg huses hu.1 hsL,
           semHasType_congr_env hleC hAg huses hu.2.1 hsR⟩
  · refine ⟨by
      simp [SemHasType, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, VExpr.instL_id htwf.1]
      exact .refl,
      ?_⟩
    have hshVal := ((hvalTy us hlen hok).sound hcl huses hM hDef h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil).2.2.2.1
    dsimp only; rw [evalExpr_hasConst_false H _ htyU hAgN []]
    exact semHasType_congr_env hleC hAg huses hvalU hshVal

theorem envModel_addThm_castB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uvars : Nat}
    {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hDef : DefEqSemHasType H bud env M)
    (h1c : OneCtorProjSem H bud env M oc)
    (hfresh : env.constants nm = none)
    (htyU : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars → bud'.okConst nm us →
      HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) :
    EnvModel H bud' (env.addConstRaw nm ⟨uvars, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hAgN : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  refine ⟨fun c ci us hc hlen hok => ?_, fun df us hdf hlen hok => ?_⟩
  · by_cases hEq : c = nm
    · subst hEq; simp only [Spec.VEnv.addConstRaw, ↓reduceIte, Option.some.injEq] at hc; subst hc
      have hT := (hvalTy us hlen hok).sound hcl huses hM hDef h1c
        (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
      dsimp only; rw [evalExpr_hasConst_false H _ htyU hAgN []]
      exact ⟨hT.2.1, by simp [ConstInterp.update]; exact hT.2.1.sEq_mem_left hT.2.2.1⟩
    · simp only [Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
      dsimp only; rw [evalExpr_hasConst_false H _ (huses.1 c ci hc) hAgN []]
      simp only [ConstInterp.update, hEq, ↓reduceIte]
      exact hM.consts_ok c ci us hc hlen (hbudC c us hEq hok)
  · have hu := huses.2 df hdf
    dsimp only
    rw [evalExpr_hasConst_false H _ hu.1 hAgN [], evalExpr_hasConst_false H _ hu.2.1 hAgN [],
        evalExpr_hasConst_false H _ hu.2.2 hAgN []]
    exact hM.defeqs_ok df us hdf hlen (hbudD df us hok)

private theorem addInductBudget_defeq_mem_b {InBound : Nat → Prop} {budSub bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hmem : df ∈ decl.allDefEqs)
    (hok : (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us) :
    (addInductBudget (InBound := InBound) budSub decl okInd).okDefEq df us := by
  simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
  simp only [addInductBudget] at hok ⊢
  rcases hmem with ((h1 | h2) | h3) | h4
  · simpa [h1] using hok
  · by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
    · simpa [h1] using hok
    · simpa [h1, h2] using hok
  · by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
    · simpa [h1] using hok
    · simpa [h1, h3] using hok
  · by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
    · simpa [h1] using hok
    · simpa [h1, h4] using hok

theorem envModel_addInduct_liftBud {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {budSub bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hsub : DefEqSubtermOk H budSub env M)
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hwfb : InductWFB InBound budSub env decl okInd) :
    EnvModel H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
  have hMsub : EnvModel H budSub env M :=
    ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hSubC ▸ hok),
     fun df us hd hl hok => hM.defeqs_ok df us hd hl (hSubD df us hok)⟩
  have hMindSub := envModel_addInduct hcl huses hMsub hsub hwfb
  have hAgN : ∀ c vs, (env.constants c).isNone = false →
      (addInductInterp H M decl).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      exact addInductInterp_old fun hm => by rw [hwfb.wf.names_fresh c hm] at h0; cases h0
  refine ⟨fun c ci us hc hlen hok => ?_, fun df us hdf hlen hok => ?_⟩
  · have hEq : (addInductBudget (InBound := InBound) budSub decl okInd).okConst =
        (addInductBudget (InBound := InBound) bud decl okInd).okConst := by
      funext c' us'; simp only [addInductBudget, hSubC]
    exact hMindSub.consts_ok c ci us hc hlen (hEq ▸ hok)
  · rcases hdf with hdfOld | hmem
    · rw [addInduct_prefix_defeqs] at hdfOld
      have hnf := (allDefEqs_lam_headed_and_fresh huses hwfb.wf).2 df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hnf
      have hn1 : ¬ (df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df) :=
        fun h => hnf (Or.inl (Or.inl (Or.inl h)))
      have hn2 : ¬ (decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
          decl.unitEqDefEq? = some df) := fun h => by
        rcases h with h | h | h
        · exact hnf (Or.inl (Or.inl (Or.inr h)))
        · exact hnf (Or.inl (Or.inr h))
        · exact hnf (Or.inr h)
      have hu := huses.2 df hdfOld
      dsimp only
      rw [evalExpr_hasConst_false H _ hu.1 hAgN [], evalExpr_hasConst_false H _ hu.2.1 hAgN [],
          evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact hM.defeqs_ok df us hdfOld hlen (by simpa [addInductBudget, hn1, hn2] using hok)
    · exact hMindSub.defeqs_ok df us (Or.inr hmem) hlen (addInductBudget_defeq_mem_b hmem hok)

theorem defEqSemHasType_addInduct_liftBud {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {budSub bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hsub : DefEqSubtermOk H budSub env M)
    (hDef : DefEqSemHasType H bud env M)
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hwfb : InductWFB InBound budSub env decl okInd) :
    DefEqSemHasType H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
  have hMsub : EnvModel H budSub env M :=
    ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hSubC ▸ hok),
     fun df us hd hl hok => hM.defeqs_ok df us hd hl (hSubD df us hok)⟩
  have hDefIndSub := defEqSemHasType_addInduct hcl huses hMsub hsub
    (fun df us hd hl hok => hDef df us hd hl (hSubD df us hok)) hwfb
  have hle := VInductDecl.le_addInduct hwfb.wf
  have hleC : ∀ c, (env.constants c).isSome = true →
      (decl.addInduct env).constants c = env.constants c := fun c hc => by
    cases h0 : env.constants c with | none => simp [h0] at hc | some ci => exact hle.1 c ci h0
  have hAg : ∀ c vs, (env.constants c).isSome = true →
      (addInductInterp H M decl).val c vs = M.val c vs := fun c vs hc => by
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      exact addInductInterp_old fun hm => by rw [hwfb.wf.names_fresh c hm] at h0; cases h0
  have hAgN : ∀ c vs, (env.constants c).isNone = false →
      (addInductInterp H M decl).val c vs = M.val c vs := fun c vs hc => by
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAg c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | hmem
  · rw [addInduct_prefix_defeqs] at hdfOld
    have hnf := (allDefEqs_lam_headed_and_fresh huses hwfb.wf).2 df hdfOld
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hnf
    have hn1 : ¬ (df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df) :=
      fun h => hnf (Or.inl (Or.inl (Or.inl h)))
    have hn2 : ¬ (decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
        decl.unitEqDefEq? = some df) := fun h => by
      rcases h with h | h | h
      · exact hnf (Or.inl (Or.inl (Or.inr h)))
      · exact hnf (Or.inl (Or.inr h))
      · exact hnf (Or.inr h)
    obtain ⟨hsL, hsR⟩ := hDef df us hdfOld hlen (by simpa [addInductBudget, hn1, hn2] using hok)
    have hu := huses.2 df hdfOld
    dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
    exact ⟨semHasType_congr_env hleC hAg huses hu.1 hsL,
           semHasType_congr_env hleC hAg huses hu.2.1 hsR⟩
  · exact hDefIndSub df us (Or.inr hmem) hlen (addInductBudget_defeq_mem_b hmem hok)

/-- **Master Cast- & Projection-Closed Model Existence for 19-Rule `WFStd3CastB`**:
for ANY `SemHierarchy InBound` and ANY `WFStd3CastB InBound budSub bud env oc`, there exists
`M : ConstInterp H` satisfying `EnvModel`, `DefEqSubtermOk`, `HasAllStdHooks`,
`DefEqSemHasType`, AND `OneCtorProjSem`! -/
theorem wfStd3CastB_model_exists_cast {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    env.Closed ∧ EnvUsesOnlyDeclared env ∧
    (∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true) ∧
    ∃ M : ConstInterp H,
      EnvModel H bud env M ∧
      DefEqSubtermOk H budSub env M ∧
      HasAllStdHooks H env M ∧
      DefEqSemHasType H bud env M ∧
      OneCtorProjSem H bud env M oc := by
  induction hwf with
  | empty _ _ =>
    refine ⟨Spec.VEnv.closed_empty, envUsesOnlyDeclared_empty, (fun h => False.elim h),
      ⟨fun _ _ => H.empty⟩,
      ⟨fun _ _ _ hc => (by cases hc), fun _ _ hd => False.elim hd⟩,
      fun _ _ hd => False.elim hd,
      ⟨fun h => by simp [Spec.VEnv.empty] at h, fun h => by simp [Spec.VEnv.empty] at h,
       fun h => by simp [Spec.VEnv.empty] at h, fun h => by simp [Spec.VEnv.empty] at h,
       fun h => by simp [Spec.VEnv.empty] at h⟩,
      fun _ _ hd => False.elim hd, fun h => False.elim h⟩
  | @decl budSub bud budSub' bud' env env' d oc hwf0 hadd ih =>
    obtain ⟨hcl, huses, hdom, M, hM, hsub, hhooks, hDef, h1c⟩ := ih
    have hsubLE := hwf0.sub_le
    cases hadd with
    | axPropext hfresh hEq hIff _ _ hbudC hbudD hbudDSub =>
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with | none => exact False.elim (hEq h0) | some _ => rfl
      have hIffS : (env.constants vNameIff).isSome = true := by
        cases h0 : env.constants vNameIff with | none => exact False.elim (hIff h0) | some _ => rfl
      have htyU : vPropextType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameIff with
        | none => exact False.elim (hIff h1)
        | some _ => cases h2 : env.constants vNameEq with
          | none => exact False.elim (hEq h2) | some _ => rfl
      have hM' : EnvModel H bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
          (M.update vNamePropext fun _ => H.empty) :=
        envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyU fun us hlen _ => by
          have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
          have heq := evalExpr_vPropextType_eq_propTrue (hhooks.1 hEqS).1 (hhooks.2.1 hIffS)
          have hfn : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
          dsimp only; rw [hfn, heq]
          exact ⟨H.isSetoid_propTrue, by
            rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]⟩
      refine ⟨Spec.VEnv.closed_addConstRaw hcl vPropextType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        fun h => dom_addConstRaw_b (oc := oc) hfresh hdom h, _, hM',
        defEqSubtermOk_addConstRaw_b huses hfresh hbudDSub hsub,
        hasAllStdHooks_addConstRaw_b hhooks
          (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
          (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
          (VName.mkStr1_ne_mkStr2 _ _ _) (VName.mkStr1_ne_of_ne (by decide)),
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => h.elim (fun ho => oneCtorProjSem_addConstRaw_b huses hfresh h1c hdom hbudC ho)
          False.elim⟩
    | axQuotSound hfresh hEq hQ hQMk _ _ hbudC hbudD hbudDSub hInB =>
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with | none => exact False.elim (hEq h0) | some _ => rfl
      have hQS : (env.constants vNameQuot).isSome = true := by
        cases h0 : env.constants vNameQuot with | none => exact False.elim (hQ h0) | some _ => rfl
      have htyU : vQuotSoundType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameEq with
        | none => exact False.elim (hEq h1)
        | some _ => cases h2 : env.constants vNameQuot with
          | none => exact False.elim (hQ h2)
          | some _ => cases h3 : env.constants vNameQuotMk with
            | none => exact False.elim (hQMk h3) | some _ => rfl
      refine ⟨Spec.VEnv.closed_addConstRaw hcl vQuotSoundType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        fun h => dom_addConstRaw_b (oc := oc) hfresh hdom h, _,
        envModel_addQuotSound huses hM hfresh hEq hQ hQMk (hhooks.1 hEqS).1 (hhooks.2.2.2.1 hQS)
          hbudC hbudD hInB,
        defEqSubtermOk_addConstRaw_b huses hfresh hbudDSub hsub,
        hasAllStdHooks_addConstRaw_b hhooks
          (VName.mkStr2_ne_mkStr1 _ _ _) (VName.mkStr2_ne_mkStr1 _ _ _)
          (VName.mkStr2_ne_mkStr1 _ _ _) (VName.mkStr2_ne_mkStr1 _ _ _)
          (VName.mkStr2_ne_of_snd_ne (by decide)) (VName.mkStr2_ne_mkStr1 _ _ _),
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => h.elim (fun ho => oneCtorProjSem_addConstRaw_b huses hfresh h1c hdom hbudC ho)
          False.elim⟩
    | axClassicalChoice hfresh hNE _ _ hbudC hbudD hbudDSub hInB =>
      have hNES : (env.constants vNameNonempty).isSome = true := by
        cases h0 : env.constants vNameNonempty with
        | none => exact False.elim (hNE h0) | some _ => rfl
      have htyU : vClassicalChoiceType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameNonempty with
        | none => exact False.elim (hNE h1) | some _ => rfl
      refine ⟨Spec.VEnv.closed_addConstRaw hcl vClassicalChoiceType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        fun h => dom_addConstRaw_b (oc := oc) hfresh hdom h, _,
        envModel_addClassicalChoice huses hM hfresh hNE (hhooks.2.2.1 hNES) hbudC hbudD hInB,
        defEqSubtermOk_addConstRaw_b huses hfresh hbudDSub hsub,
        hasAllStdHooks_addConstRaw_b hhooks
          (VName.mkStr2_ne_mkStr1 _ _ _) (VName.mkStr2_ne_mkStr1 _ _ _)
          (VName.mkStr2_ne_mkStr1 _ _ _) (VName.mkStr2_ne_mkStr1 _ _ _)
          (VName.mkStr2_ne_of_fst_ne (by decide)) (VName.mkStr2_ne_mkStr1 _ _ _),
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => h.elim (fun ho => oneCtorProjSem_addConstRaw_b huses hfresh h1c hdom hbudC ho)
          False.elim⟩
    | defn hfresh hstd htwf hvwf htyU hvalU _hSubC1 _hSubD1 hbudC hbudD hbudDSub hvalTy hvalTySub =>
      rename_i name uvars ty val
      have hle := Spec.VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses1 := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle htyU)
      have huses' := envUsesOnlyDeclared_addDefEq
        (df := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) huses1
        (by simp [VExpr.hasConst, Spec.VEnv.addConstRaw]) (hasConst_le_env hle hvalU)
        (hasConst_le_env hle htyU)
      have hMsub : EnvModel H budSub env M :=
        ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hsubLE.1 ▸ hok),
         fun df us hd hl hok => hM.defeqs_ok df us hd hl (hsubLE.2 df us hok)⟩
      refine ⟨Spec.VEnv.closed_addDefEq (Spec.VEnv.closed_addConstRaw hcl htwf)
          ⟨VLevel.params_wf _, trivial⟩ hvwf htwf, huses',
        fun h => dom_addConstRaw_b (oc := oc) hfresh hdom h, _,
        envModel_addDefn_castB hcl huses hM hDef h1c hfresh htyU hvalU hbudC hbudD hvalTy,
        defEqSubtermOk_addDefn_b hcl huses hMsub hsub hfresh htwf hvalU hbudDSub hvalTySub,
        hasAllStdHooks_addConstRaw_b hhooks
          (fun h => by have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0),
        defEqSemHasType_addDefn_castB hcl huses hM hDef h1c hfresh htwf htyU hvalU hbudD
          (fun us hl hok => hvalTy us hl (Or.inr hok)),
        fun h => h.elim (fun ho => oneCtorProjSem_addConstRaw_b huses hfresh h1c hdom hbudC ho)
          False.elim⟩
    | thm hfresh hstd htwf _hvwf htyU _hvalU _hSubC1 _hSubD1 hbudC hbudD hbudDSub hvalTy =>
      rename_i name uvars ty val
      refine ⟨Spec.VEnv.closed_addConstRaw hcl htwf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        fun h => dom_addConstRaw_b (oc := oc) hfresh hdom h, _,
        envModel_addThm_castB hcl huses hM hDef h1c hfresh htyU hbudC hbudD hvalTy,
        defEqSubtermOk_addConstRaw_b huses hfresh hbudDSub hsub,
        hasAllStdHooks_addConstRaw_b hhooks
          (fun h => by have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0)
          (fun h => by have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0),
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => h.elim (fun ho => oneCtorProjSem_addConstRaw_b huses hfresh h1c hdom hbudC ho)
          False.elim⟩
    | quot hp _ _ hbudC hbudD hbudDSub hbudQ hbudL =>
      have hEqS : (env.constants vNameEq).isSome = true := by rw [hp.1]; rfl
      have hqOld : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift →
          c ≠ vNameQuotInd → (interpQuot H M).val c us = M.val c us := fun _ _ h1 h2 h3 h4 => by
        simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
      have hqConstOld : ∀ c, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift →
          c ≠ vNameQuotInd → env.addQuot.constants c = env.constants c := fun _ h1 h2 h3 h4 => by
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h1, h2, h3, h4]
      have hqFresh : ∀ c, (env.constants c).isSome = true →
          c ≠ vNameQuot ∧ c ≠ vNameQuotMk ∧ c ≠ vNameQuotLift ∧ c ≠ vNameQuotInd := fun _ hc =>
        ⟨fun h => (by rw [h, hp.2.2.1] at hc; cases hc),
         fun h => (by rw [h, hp.2.2.2.1] at hc; cases hc),
         fun h => (by rw [h, hp.2.2.2.2.1] at hc; cases hc),
         fun h => (by rw [h, hp.2.2.2.2.2] at hc; cases hc)⟩
      have hdom' : ∀ {I np ni nf nrecs curIdx}, (oc I np ni nf nrecs curIdx ∨ False) →
          (env.addQuot.constants I).isSome = true ∧
          (env.addQuot.constants I.mkRec).isSome = true := fun h =>
        h.elim (fun ho => by
          obtain ⟨hI, hR⟩ := hdom ho
          obtain ⟨i1, i2, i3, i4⟩ := hqFresh _ hI; obtain ⟨r1, r2, r3, r4⟩ := hqFresh _ hR
          rw [hqConstOld _ i1 i2 i3 i4, hqConstOld _ r1 r2 r3 r4]; exact ⟨hI, hR⟩) False.elim
      have hHooksQ : HasAllStdHooks H env.addQuot (interpQuot H M) := by
        refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun _ =>
          interpQuot_hasCanonicalQuot M, fun hc => ?_⟩
        · rw [hqConstOld vNameEq (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")] at hc
          obtain ⟨heq, heq0⟩ := hhooks.1 hc
          have hv : ∀ us, (interpQuot H M).val vNameEq us = M.val vNameEq us := fun _ =>
            hqOld vNameEq _ (VName.mkStr1_ne_of_ne (by decide))
              (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift")
              (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")
          exact ⟨fun u hU S a b hS ha hb => by rw [hv]; exact heq u hU S a b hS ha hb,
                 by rw [hv]; exact heq0⟩
        · rw [hqConstOld vNameIff (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "mk") (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "ind")] at hc
          intro a b ha hb
          rw [hqOld vNameIff _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "mk") (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "ind")]
          exact hhooks.2.1 hc a b ha hb
        · rw [hqConstOld vNameNonempty (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "ind")] at hc
          intro u hU S hS
          rw [hqOld vNameNonempty _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "ind")]
          exact hhooks.2.2.1 hc u hU S hS
        · rw [hqConstOld stdFalseName (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "ind")] at hc
          dsimp only [HasCanonicalFalse]
          rw [hqOld stdFalseName _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "ind")]
          exact hhooks.2.2.2.2 hc
      refine ⟨Spec.VEnv.closed_addQuot hcl, envUsesOnlyDeclared_addQuot hp huses, hdom', _,
        envModel_addQuot huses hM hp (hhooks.1 hEqS).1 hbudC hbudD hbudQ hbudL,
        defEqSubtermOk_addQuot_b huses hsub hp hbudDSub, hHooksQ,
        defEqSemHasType_addQuot huses hM hDef hp (hhooks.1 hEqS).1 hbudD
          (fun u hu => hbudQ u (Or.inr (Or.inr (Or.inr hu))))
          (fun u w hw => hbudL u w (Or.inr hw)),
        fun h => h.elim (fun ho =>
          oneCtorProjSem_mono huses h1c hdom
            (fun c hc => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hqConstOld c h1 h2 h3 h4)
            (fun c us hc => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hqOld c us h1 h2 h3 h4)
            (fun c us hc hok => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hbudC c us h1 h2 h3 h4 hok)
            ho) False.elim⟩
    | induct hwfb hstd =>
      rename_i decl okInd
      have hle := VInductDecl.le_addInduct hwfb.wf
      have hMsub : EnvModel H budSub env M :=
        ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hsubLE.1 ▸ hok),
         fun df us hd hl hok => hM.defeqs_ok df us hd hl (hsubLE.2 df us hok)⟩
      have h1cSub : OneCtorProjSem H budSub env M oc :=
        oneCtorProjSem_mono huses h1c hdom (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ h => hsubLE.1 ▸ h)
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) →
          ((decl.addInduct env).constants I).isSome = true ∧
          ((decl.addInduct env).constants I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with hOld | ⟨it, c, hts, _, rfl, _, _, _, _, _, _, _⟩
        · obtain ⟨hI, hR⟩ := hdom hOld
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some _ => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some _ => rw [hle.1 _ _ h0]; rfl⟩
        · have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
          have hit0 : decl.types[0]'hd0 = it := by simp [hts]
          have h1 := (addInduct_const_lookup hwfb.wf).1 0 hd0
          have h2 := (addInduct_const_lookup hwfb.wf).2.2 0 hd0
          rw [hit0] at h1 h2; rw [h1, h2]; exact ⟨rfl, rfl⟩
      have hHooksI : HasAllStdHooks H (decl.addInduct env) (addInductInterp H M decl) := by
        refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
        · by_cases hmem : vNameEq ∈ decl.allDeclaredNames
          · have heq := hstd.1 hmem; cases heq; exact addInductInterp_hasCanonicalEq M
          · rw [addInduct_lookup_old hmem] at hc; obtain ⟨heq, heq0⟩ := hhooks.1 hc
            exact ⟨fun u hU S a b hS ha hb => by
                rw [addInductInterp_old hmem]; exact heq u hU S a b hS ha hb,
              by rw [addInductInterp_old hmem]; exact heq0⟩
        · by_cases hmem : vNameIff ∈ decl.allDeclaredNames
          · have heq := hstd.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalIff M
          · rw [addInduct_lookup_old hmem] at hc
            intro a b ha hb; rw [addInductInterp_old hmem]; exact hhooks.2.1 hc a b ha hb
        · by_cases hmem : vNameNonempty ∈ decl.allDeclaredNames
          · have heq := hstd.2.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalNonempty M
          · rw [addInduct_lookup_old hmem] at hc
            intro u hU S hS; rw [addInductInterp_old hmem]; exact hhooks.2.2.1 hc u hU S hS
        · have hnotQ : vNameQuot ∉ decl.allDeclaredNames := fun h => by
            have h0 := hstd.2.2.2.1 h; cases h0
          have hnotQMk : vNameQuotMk ∉ decl.allDeclaredNames := fun h => by
            have h0 := hstd.2.2.2.2.1 h; cases h0
          rw [addInduct_lookup_old hnotQ] at hc; obtain ⟨hq1, hq2⟩ := hhooks.2.2.2.1 hc
          exact ⟨fun u hU S r hS hr => by rw [addInductInterp_old hnotQ]; exact hq1 u hU S r hS hr,
            fun u hU S r a hS hr ha => by
              rw [addInductInterp_old hnotQMk]; exact hq2 u hU S r a hS hr ha⟩
        · by_cases hmem : stdFalseName ∈ decl.allDeclaredNames
          · have heq := hstd.2.2.2.2.2 hmem; cases heq; exact addInductInterp_hasCanonicalFalse M
          · rw [addInduct_lookup_old hmem] at hc
            dsimp only [HasCanonicalFalse]; rw [addInductInterp_old hmem]; exact hhooks.2.2.2.2 hc
      have h1cNew : OneCtorProjSem H (addInductBudget (InBound := InBound) budSub decl okInd)
          (decl.addInduct env) (addInductInterp H M decl)
          (fun I np ni nf nrecs curIdx =>
            oc I np ni nf nrecs curIdx ∨
              DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) :=
        oneCtorProjSem_addInduct hcl huses hMsub hsub hwfb h1cSub hdom
      have hEqC : (addInductBudget (InBound := InBound) budSub decl okInd).okConst =
          (addInductBudget (InBound := InBound) bud decl okInd).okConst := by
        funext c us; simp only [addInductBudget, hsubLE.1]
      refine ⟨VInductDecl.closed_addInduct hcl hwfb.wf,
        envUsesOnlyDeclared_addInduct huses hwfb.wf, hdom', _,
        envModel_addInduct_liftBud hcl huses hM hsub hsubLE.1 hsubLE.2 hwfb,
        defEqSubtermOk_addInduct huses hwfb.wf hsub, hHooksI,
        defEqSemHasType_addInduct_liftBud hcl huses hM hsub hDef hsubLE.1 hsubLE.2 hwfb,
        oneCtorProjSem_mono (envUsesOnlyDeclared_addInduct huses hwfb.wf) h1cNew hdom'
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ h => hEqC ▸ h)⟩

/-- Logical consistency of 19-rule `WFStd3CastB` in any `SemHierarchy InBound`. -/
theorem wfStd3CastB_consistent {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budSub bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨hcl, huses, _, M, hM, _, hhooks, hDef, h1c⟩ := wfStd3CastB_model_exists_cast H hwf
  have hCanF : HasCanonicalFalse H M stdFalseName := hhooks.2.2.2.2 (by rw [hFalse]; rfl)
  rintro ⟨t, ht⟩
  have hS := ht.sound hcl huses hM hDef h1c (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hMem : H.mem (evalExpr H M (fun _ => 0) [] t) (H.car (M.val stdFalseName [])) :=
    hS.2.1.sEq_mem_left hS.2.2.1
  rw [hCanF, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
  exact H.not_mem_empty _ hMem

/-- **Unconditional `Sort 0..8` Consistency of 19-Rule `WFStd3CastB`** (`0` `OmegaInaccessible`,
`0` Church-Rosser, `<= std3`!). -/
theorem wfStd3CastB_consistent_bounded {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t
      (.const stdFalseName []) :=
  wfStd3CastB_consistent boundedHierarchy8 hwf hFalse

/-! ## 6. Direct `#assert_std3` Guards (100% Public Coverage) -/

#assert_std3 InBoundWf
#assert_std3 inBoundWf_le8
#assert_std3 inBoundWf_top
#assert_std3 inBoundWf_of_semHierarchy
#assert_std3 lkExprNumObjFields
#assert_std3 lkExprLC
#assert_std3 lkExprLC_of_checkNoLooseBVarsPure
#assert_std3 lkExprLC_fvar
#assert_std3 lkExprLC_sort
#assert_std3 lkExprLC_const
#assert_std3 lkExprLC_lit
#assert_std3 lkExprLC_mdata_iff
#assert_std3 lkExprLC_app_iff
#assert_std3 lkExprLC_proj_iff
#assert_std3 lkExprLC_lam_dom
#assert_std3 lkExprLC_forallE_dom
#assert_std3 lkExprLC_letE_ty_val
#assert_std3 lkExprLC_of_live_data_zero
#assert_std3 TrExprCohSub
#assert_std3 TrExprCohSub.top
#assert_std3 trExprCohSub_of_noProj
#assert_std3 denVOfHC
#assert_std3 denVOfHC_to_denVOfH
#assert_std3 denVOfHC_liveObjAtH
#assert_std3 denVOfHC_mono_on
#assert_std3 denVOfHC_mono
#assert_std3 denUOfH
#assert_std3 denUOfH_mono_on
#assert_std3 denUOfH_mono
#assert_std3 borrowStepH_anti
#assert_std3 borrowStepH_trans
#assert_std3 lkHandlesSafe_singleton_of_fresh
#assert_std3 lkHandlesSafe_cons_of_fresh
#assert_std3 freshOwnedH_anti
#assert_std3 freshOwnedH_borrow_pre
#assert_std3 freshOwnedH_comp_borrow
#assert_std3 freshOwnedH_drop_to_borrow
#assert_std3 freshOwnedH_drop_keep_other
#assert_std3 ConsumingStep2H
#assert_std3 consumingStep2H_refl
#assert_std3 consumingStep2H_anti
#assert_std3 consumingStep2H_of_borrow
#assert_std3 consumingStep2H_trans
#assert_std3 consumingStep2H_to_sf2d
#assert_std3 consumingStep2H_drop2_to_borrow
#assert_std3 ConsumingStep1H
#assert_std3 consumingStep1H_comp_fresh
#assert_std3 IsDefEqCastB.refl_l
#assert_std3 IsDefEqCastB.refl_r
#assert_std3 HasTypeCastB.sort
#assert_std3 HasTypeCastB.sort_equiv
#assert_std3 tcCast_defeq_proof_irrel_sound
#assert_std3 tcCast_defeq_offset_succ_sound
#assert_std3 IsUnitLikeCastB
#assert_std3 IsUnitLikeCastB.isDefEq
#assert_std3 tcCast_defeq_unit_like_sound
#assert_std3 TcCheckRuleCastB
#assert_std3 TcCheckRuleCastB.sound
#assert_std3 tcCheckRuleCastB_mvar_rejected
#assert_std3 TcTypedOrSortCastB
#assert_std3 tcTypedOrSortCastB_top_iff
#assert_std3 TcDefEqPairCastB
#assert_std3 tcDefEqPairCastB_symm
#assert_std3 tcDefEqPairCastB_of_typed
#assert_std3 tcDefEqPairCastB_top_iff
#assert_std3 tcDefEqPairCastB_cases
#assert_std3 lkStripMData
#assert_std3 LkExprLevelsBound
#assert_std3 lkExprLevelsBound_top
#assert_std3 lkExprLevelsBound_stripMData
#assert_std3 TcInferPreCastB
#assert_std3 TcInferPostCastB
#assert_std3 TcInferPostCastB.mono_on
#assert_std3 TcInferPostCastB.mono
#assert_std3 TcCastMeta
#assert_std3 LkNatBinOpMatch
#assert_std3 LkNatPredMatch
#assert_std3 IsKTargetInEnv
#assert_std3 isKTargetInEnv_mono_on
#assert_std3 IsEtaStructInEnv
#assert_std3 isEtaStructInEnv_mono_on
#assert_std3 IsIndValInEnv
#assert_std3 isIndValInEnv_mono_on
#assert_std3 LkLctxScopeExtH
#assert_std3 lkLctxScopeExtH_refl
#assert_std3 HeadIsConstH
#assert_std3 HeadIsIndValH
#assert_std3 headIsIndValH_mono_on
#assert_std3 AddDeclCastB
#assert_std3 WFStd3CastB
#assert_std3 AddDeclCastB.le
#assert_std3 WFStd3CastB.sub_le
#assert_std3 WFStd3CastB.closed
#assert_std3 WFStd3CastB.curIdx_lt
#assert_std3 wfStd3BOneCtor_to_wfStd3CastB
#assert_std3 wfStd3B_to_wfStd3CastB
#assert_std3 envModel_addDefn_castB
#assert_std3 defEqSemHasType_addDefn_castB
#assert_std3 envModel_addThm_castB
#assert_std3 envModel_addInduct_liftBud
#assert_std3 defEqSemHasType_addInduct_liftBud
#assert_std3 wfStd3CastB_model_exists_cast
#assert_std3 wfStd3CastB_consistent
#assert_std3 wfStd3CastB_consistent_bounded

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
