/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` `Whnf`/`Nat`/`Recursor` Deep-WP Foundation (`UnivTcWhnfCastBWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-D foundation lifting `SF-2b2`'s
`13/13` non-`Infer` `TcLowerDeepInv` proofs directly to `SF-C2`'s 19-rule `IsDefEqCastB`,
polymorphic `(Frame : Type)`, `TcCastMeta` (`Sort 0..8`, `0` `OmegaInaccessible`), `denVOfHC`
(`lkExprLC` + `TrExprCohSub`), and `BorrowStepH` / `FreshOwnedH` / `LkDecStep` handle safety:

1. **19-Rule `IsDefEqCastB` Pure Spine, Congruence, Multi-λ β, `Nat`, & `TrExprCohSub` Lemmas**:
   - `lkExprLC_mkAppSpine{_inv,}`, `lkExprLC_instantiateLParamsPure`,
     `lkExprNoProj_instantiateLParamsPure`,
   - `trExprCohSub_app`, `trExprCohSub_mkAppSpine{_inv,}`, `trExprCohSub_proj_of_coh`,
   - `hasTypeCastB_apps_{head,arg}`, `isDefEqCastB_apps_head`, `isDefEqCastB_binNat_congr`
     (via `TcCastMeta.metaCast.{app_inv, defeq_cast}` — ZERO `type_uniq`, ZERO `CtxWF`!),
   - `BetaOneSoundCastB`, `beta_one_of_lam_pi_inv`, `isDefEqCastB_beta_many{_extra,}`,
   - `isDefEqCastB_lift_closed0`, env-scoped `NatOpsDefEqSoundCastB`,
     `natOpsDefEqSoundCastB_{of_13,empty}`, `isDefEqCastB_of_proofIrrel_nullary`,
   - `liveInductValIn_name_eq`, `WhnfRecCicRulesCastB`, `whnfRecCicRulesCastB_empty`.
2. **Handle-Safety Combinators (`Consuming2To1H` & LIFO Multi-Drop Helpers)**:
   - `Consuming2To1H`, `consuming2To1H_comp_fresh2`, `lkDecDropSafe_of_fresh2`,
     `freshOwnedH_drop2_to_borrow`.
3. **Polymorphic-`Frame` Lower-Layer Extern Bundle (`WhnfCastBLowerCoreH`, `WhnfCastBLowerExtH`)**:
   - Polymorphic `(Frame : Type)` with abstract scratch-buffer relation `VecBuf` (`vecBuf_nil`,
     `vecBuf_rd64`, `vecBuf_swap`), `BorrowStepH` / `FreshOwnedH` / `LkDecStep` /
     `ConsumingStep1H` / `Consuming2To1H`, and `SF-C2` `LkNat{BinOp,Pred}Match op fnm`.
4. **Reusable Heap+Frame CPS Helpers & `Sort`-Safe Callee Aliases** (`wc*H`,
   `TcCalleeLk{Infer,Whnf,WhnfCore}SortH`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfCastBWpBase leaked arch imports: {arch.toList}"

private theorem vLevel_inst_nil_of_wf0 :
    ∀ {l : VLevel}, l.WF 0 → l.inst [] = l
  | .zero, _ => rfl
  | .succ u, h => congrArg VLevel.succ (vLevel_inst_nil_of_wf0 h)
  | .max a b, ⟨ha, hb⟩ => by
    simp [VLevel.inst, vLevel_inst_nil_of_wf0 ha, vLevel_inst_nil_of_wf0 hb]
  | .imax a b, ⟨ha, hb⟩ => by
    simp [VLevel.inst, vLevel_inst_nil_of_wf0 ha, vLevel_inst_nil_of_wf0 hb]
  | .param _, h => absurd h (Nat.not_lt_zero _)

private theorem vExpr_instL_nil_of_levelWF0 :
    ∀ {e : VExpr}, e.LevelWF 0 → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort l, h => congrArg VExpr.sort (vLevel_inst_nil_of_wf0 h)
  | .const c ls, h => by
    simp only [VExpr.instL]
    congr 1
    induction ls with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, vLevel_inst_nil_of_wf0 (h u List.mem_cons_self),
        ih fun l hl => h l (List.mem_cons_of_mem _ hl)]
  | .app f a, ⟨hf, ha⟩ => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0 hf, vExpr_instL_nil_of_levelWF0 ha]
  | .lam A b, ⟨hA, hb⟩ => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0 hA, vExpr_instL_nil_of_levelWF0 hb]
  | .forallE A B, ⟨hA, hB⟩ => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0 hA, vExpr_instL_nil_of_levelWF0 hB]

private theorem vExpr_inst_lams_cb (e0 : VExpr) :
    ∀ (ds : List VExpr) (body : VExpr) (k : Nat),
      (VExpr.lams ds body).inst e0 k =
        VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + i)) (body.inst e0 (k + ds.length))
  | [], _, _ => by simp [VExpr.lams]
  | d :: ds, body, k => by
    rw [List.mapIdx_cons]
    change VExpr.lam (d.inst e0 k) ((VExpr.lams ds body).inst e0 (k + 1)) =
      VExpr.lam (d.inst e0 (k + 0))
        (VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + (i + 1)))
          (body.inst e0 (k + (ds.length + 1))))
    rw [Nat.add_zero, vExpr_inst_lams_cb e0 ds body (k + 1)]
    congr 1; congr 1
    · rw [List.mapIdx_eq_mapIdx_iff]; intro i _; congr 1; omega
    · congr 1; omega

private theorem ctor_of_twoZone_b {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ o, H p = some o ∧ o.pay = .ctor objs sc := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩
  · exact ⟨o, ho, hp⟩
  · cases hpe

private theorem lkExpr_structLooseBVarRange_instL (ps : List LkName) (vs : List LkLevel) :
    ∀ e : LkExpr, (e.instantiateLParamsPure ps vs).structLooseBVarRange = e.structLooseBVarRange
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => by
    unfold LkExpr.instantiateLParamsPure; split <;> rfl
  | .app f a => by
    unfold LkExpr.instantiateLParamsPure
    by_cases h : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp [LkExpr.structLooseBVarRange, lkExpr_structLooseBVarRange_instL ps vs f,
        lkExpr_structLooseBVarRange_instL ps vs a]
  | .lam _ t b _ | .forallE _ t b _ => by
    unfold LkExpr.instantiateLParamsPure
    by_cases h : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp [LkExpr.structLooseBVarRange, lkExpr_structLooseBVarRange_instL ps vs t,
        lkExpr_structLooseBVarRange_instL ps vs b]
  | .letE _ t v b _ => by
    unfold LkExpr.instantiateLParamsPure
    by_cases h : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp [LkExpr.structLooseBVarRange, lkExpr_structLooseBVarRange_instL ps vs t,
        lkExpr_structLooseBVarRange_instL ps vs v, lkExpr_structLooseBVarRange_instL ps vs b]
  | .mdata _ c | .proj _ _ c => by
    unfold LkExpr.instantiateLParamsPure
    by_cases h : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact lkExpr_structLooseBVarRange_instL ps vs c

public section

/-! ## 1. `lkExprLC`, `TrExprCohSub`, & 19-Rule `IsDefEqCastB` Spine/Beta/Nat Lemmas -/

theorem lkExprLC_mkAppSpine_inv :
    ∀ {hdE : LkExpr} {argEs : List LkExpr},
      lkExprLC (lkMkAppSpine hdE argEs) →
      lkExprLC hdE ∧ ∀ (i : Nat) (hi : i < argEs.length), lkExprLC argEs[i]
  | _, [], h => ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | hdE, a :: rest, h => by
    obtain ⟨h1, hrest⟩ := lkExprLC_mkAppSpine_inv (hdE := .app hdE a) (argEs := rest) h
    obtain ⟨hHd, hA⟩ := (lkExprLC_app_iff hdE a).mp h1
    refine ⟨hHd, fun i hi => ?_⟩
    cases i with
    | zero => exact hA
    | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

theorem lkExprLC_mkAppSpine :
    ∀ {hdE : LkExpr} {argEs : List LkExpr},
      lkExprLC hdE → (∀ (i : Nat) (hi : i < argEs.length), lkExprLC argEs[i]) →
      lkExprLC (lkMkAppSpine hdE argEs)
  | _, [], hHd, _ => hHd
  | hdE, a :: rest, hHd, hargs =>
    lkExprLC_mkAppSpine (hdE := .app hdE a) (argEs := rest)
      ((lkExprLC_app_iff hdE a).mpr ⟨hHd, hargs 0 (Nat.zero_lt_succ _)⟩)
      fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi)

theorem lkExprLC_instantiateLParamsPure (ps : List LkName) (vs : List LkLevel) {e : LkExpr}
    (h : lkExprLC e) : lkExprLC (e.instantiateLParamsPure ps vs) := by
  unfold lkExprLC at h ⊢
  rw [lkExpr_structLooseBVarRange_instL ps vs e, h]

theorem lkExprNoProj_instantiateLParamsPure (ps : List LkName) (vs : List LkLevel) :
    ∀ {e : LkExpr}, lkExprNoProj e → lkExprNoProj (e.instantiateLParamsPure ps vs) := by
  intro e
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _; unfold LkExpr.instantiateLParamsPure; split <;> trivial
  | app f a ihf iha =>
    intro h; unfold LkExpr.instantiateLParamsPure
    split
    · exact h
    · exact ⟨ihf h.1, iha h.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro h; unfold LkExpr.instantiateLParamsPure
    split
    · exact h
    · exact ⟨iht h.1, ihb h.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro h; unfold LkExpr.instantiateLParamsPure
    split
    · exact h
    · exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | mdata _ c ih =>
    intro h; unfold LkExpr.instantiateLParamsPure
    split
    · exact h
    · exact ih h
  | proj _ _ _ => intro h; exact False.elim h

/-- Automatic `.app` closure of `TrExprCohSub` via `TrExprSCohB.app` (zero extra hypotheses!). -/
theorem trExprCohSub_app {InBound bud env oc lkenv lps v Δ} {f a : LkExpr}
    (hf : TrExprCohSub InBound bud env oc lkenv lps v Δ f)
    (ha : TrExprCohSub InBound bud env oc lkenv lps v Δ a) :
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app f a) :=
  ⟨fun _ _ h1 h2 => by
    cases h1 with | app hf1 ha1 =>
    cases h2 with | app hf2 ha2 =>
      exact .app (hf.top _ _ hf1 hf2) (ha.top _ _ ha1 ha2), hf, ha⟩

theorem trExprCohSub_mkAppSpine_inv {InBound bud env oc lkenv lps v Δ} :
    ∀ {hdE : LkExpr} {argEs : List LkExpr},
      TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine hdE argEs) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ hdE ∧
      ∀ (i : Nat) (hi : i < argEs.length),
        TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i]
  | _, [], h => ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | hdE, a :: rest, h => by
    obtain ⟨h1, hrest⟩ := trExprCohSub_mkAppSpine_inv (hdE := .app hdE a) (argEs := rest) h
    refine ⟨h1.2.1, fun i hi => ?_⟩
    cases i with
    | zero => exact h1.2.2
    | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

theorem trExprCohSub_mkAppSpine {InBound bud env oc lkenv lps v Δ} :
    ∀ {hdE : LkExpr} {argEs : List LkExpr},
      TrExprCohSub InBound bud env oc lkenv lps v Δ hdE →
      (∀ (i : Nat) (hi : i < argEs.length),
        TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i]) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine hdE argEs)
  | _, [], hHd, _ => hHd
  | hdE, a :: rest, hHd, hargs =>
    trExprCohSub_mkAppSpine (hdE := .app hdE a) (argEs := rest)
      (trExprCohSub_app hHd (hargs 0 (Nat.zero_lt_succ _)))
      fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi)

/-- Lift a single-field `TrProjCohB` witness to `TrExprCohSub` on `.proj sn idx pe`. -/
theorem trExprCohSub_proj_of_coh {InBound bud env oc lkenv lps v Δ} {sn : LkName} {idx : Nat}
    {pe : LkExpr} (hpe : TrExprCohSub InBound bud env oc lkenv lps v Δ pe)
    (hpc : ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
      TrExprS env lkenv lps Δ pe e1' → TrExprS env lkenv lps Δ pe e2' →
      TrProj env lkenv lps.length Δ.toVCtx sn idx e1' eTy1 p1 pTy1 →
      TrProj env lkenv lps.length Δ.toVCtx sn idx e2' eTy2 p2 pTy2 →
      TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
        sn idx e1' e2' eTy1 p1 p2 pTy1 pTy2) :
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.proj sn idx pe) :=
  ⟨fun _ _ h1 h2 => by
    cases h1 with | proj _ _ _ =>
    cases h2 with | proj _ _ _ =>
      exact .proj (fun _ _ _ _ _ _ ht1 ht2 _ _ => hpe.top _ _ ht1 ht2)
        (fun _ _ _ _ _ _ ht1 ht2 hp1 hp2 => hpc _ _ _ _ _ _ _ _ ht1 ht2 hp1 hp2), hpe⟩

/-- Extract top-level `TrExprSCohB` on the body of a `.lam` from top-level `TrExprSCohB` on the
lambda itself (the exact maximal body coherence derivable from `UnivTcFullCicBase.TrExprCohSub`
on `.lam`, since `TrExprCohSub` does not recurse into `.lam`/`.forallE`/`.letE` bodies). -/
theorem trExprSCohB_lam_body {InBound bud env oc lkenv lps v Δ nm dom body bi dom'}
    (hdom : TrExprS env lkenv lps Δ dom dom')
    (hlam : ∀ e1 e2, TrExprS env lkenv lps Δ (.lam nm dom body bi) e1 →
      TrExprS env lkenv lps Δ (.lam nm dom body bi) e2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ Δ (.lam nm dom body bi) e1 e2) :
    ∀ b1 b2, TrExprS env lkenv lps (Δ.pushLam none dom') body b1 →
      TrExprS env lkenv lps (Δ.pushLam none dom') body b2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (Δ.pushLam none dom') (Δ.pushLam none dom') body b1 b2 := by
  intro b1 b2 hb1 hb2
  have h := hlam (.lam dom' b1) (.lam dom' b2) (.lam hdom hb1) (.lam hdom hb2)
  cases h with
  | same => exact .same
  | lamDom _ _ _ => exact .same
  | lamFull _ _ _ _ hcb => exact hcb

theorem hasTypeCastB_apps_head {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} :
    ∀ {f : VExpr} {args : List VExpr} {A : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps f args) A →
      ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f T
  | _, [], A, h => ⟨A, h⟩
  | f, a :: rest, _, h => by
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE (f := .app f a) (args := rest) h
    obtain ⟨B, C, hf, _⟩ := hmE.metaCast.app_inv hT1
    exact ⟨.forallE B C, hf⟩

theorem hasTypeCastB_apps_arg {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} :
    ∀ {f : VExpr} {args : List VExpr} {A : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps f args) A →
      ∀ (i : Nat) (hi : i < args.length),
        ∃ Ti, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx args[i] Ti
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | f, a :: rest, _, h, i, hi => by
    cases i with
    | zero =>
      obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE (f := .app f a) (args := rest) h
      obtain ⟨B, _, _, ha⟩ := hmE.metaCast.app_inv hT1
      exact ⟨B, ha⟩
    | succ j =>
      exact hasTypeCastB_apps_arg hmE (f := .app f a) (args := rest) h j (Nat.lt_of_succ_lt_succ hi)

theorem isDefEqCastB_apps_head {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} :
    ∀ {f1 f2 : VExpr} {args : List VExpr} {Tf A : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps f1 args) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx f1 f2 Tf →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps f1 args) (VExpr.apps f2 args) A
  | _, _, [], _, _, hT, h12 => hmE.metaCast.defeq_cast h12 hT
  | f1, f2, a :: rest, _, _, hT, h12 => by
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE (f := .app f1 a) (args := rest) hT
    obtain ⟨B, C, hf1, ha⟩ := hmE.metaCast.app_inv hT1
    have h12Pi := hmE.metaCast.defeq_cast h12 hf1
    have happ : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (.app f1 a) (.app f2 a) (C.inst a 0) := .appDF h12Pi ha
    exact isDefEqCastB_apps_head hmE (f1 := .app f1 a) (f2 := .app f2 a) (args := rest) hT happ

/-- 19-rule binary application congruence (`0` `type_uniq`, `0` `CtxWF` — uses `defeq_cast`!). -/
theorem isDefEqCastB_binNat_congr {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {f a1 a2 b1 b2 T1 T2 A : VExpr}
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.app f a1) a2) A)
    (h1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a1 b1 T1)
    (h2 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a2 b2 T2) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app f a1) a2) (.app (.app f b1) b2) A := by
  obtain ⟨B2, C2, hf1, ha2⟩ := hmE.metaCast.app_inv heT
  obtain ⟨B1, _, hf, ha1⟩ := hmE.metaCast.app_inv hf1
  have hfa1 := hmE.metaCast.defeq_cast (.appDF hf (hmE.metaCast.defeq_cast h1 ha1)) hf1
  exact hmE.metaCast.defeq_cast (.appDF hfa1 (hmE.metaCast.defeq_cast h2 ha2)) heT

/-- Single-step β-reduction property over 19-rule `IsDefEqCastB`. -/
@[expose] def BetaOneSoundCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {D body a A : VExpr},
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.lam D body) a) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.lam D body) a) (body.inst a 0) A

/-- Derive `BetaOneSoundCastB` from textbook `lam_inv` + `pi_dom_inj` on 19-rule `IsDefEqCastB`. -/
theorem beta_one_of_lam_pi_inv {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hlam : ∀ {lps : List LkName} {Δ : VLCtx} {D body T : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.lam D body) T →
      ∃ u BodyT, InBound (u.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx D (.sort u) ∧
        HasTypeCastB InBound bud env oc lps.length v (D :: Δ.toVCtx) body BodyT ∧
        ∃ w, InBound (w.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE D BodyT) T (.sort w))
    (hpiInj : ∀ {lps : List LkName} {Δ : VLCtx} {A1 B1 A2 B2 : VExpr} {w : VLevel},
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (.forallE A1 B1) (.forallE A2 B2) (.sort w) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u)) :
    BetaOneSoundCastB InBound bud env oc v := by
  intro lps Δ D body a A hT
  obtain ⟨B, C, hlamT, haB⟩ := hmE.metaCast.app_inv hT
  obtain ⟨u, BodyT, hBu, hD, hbody, w, _, hPiEq⟩ := hlam hlamT
  obtain ⟨uDB, hBuDB, hDB⟩ := hpiInj hPiEq
  have haD : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a D :=
    .defeq hBuDB (.symm hDB) haB
  exact hmE.metaCast.defeq_cast (.beta hBu hD hbody haD) hT

theorem isDefEqCastB_beta_many {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastB InBound bud env oc v) {lps : List LkName} {Δ : VLCtx} :
    ∀ {doms : List VExpr} {body : VExpr} {args : List VExpr} {A : VExpr},
      doms.length = args.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) (body.instList args) A
  | [], _, [], _, _, hT => hT
  | [], _, _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, _, [], _, hlen, _ => by cases hlen
  | d :: ds, body, a :: rest, A, hlen, hT => by
    have hlen' : ds.length = rest.length := Nat.succ.inj hlen
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE
      (f := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT
    have hstep1 := hbeta hT1
    have hhead := isDefEqCastB_apps_head hmE
      (f1 := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT hstep1
    rw [vExpr_inst_lams_cb a ds body 0, Nat.zero_add, hlen'] at hhead
    have hlenMap : (ds.mapIdx fun i di => di.inst a (0 + i)).length = rest.length := by
      simp [hlen']
    exact .trans hhead (isDefEqCastB_beta_many hmE hbeta hlenMap (IsDefEqCastB.refl_r hhead))

theorem isDefEqCastB_beta_many_extra {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastB InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {doms : List VExpr} {body : VExpr}
    {args1 args2 : List VExpr} {A : VExpr}
    (hlen : doms.length = args1.length)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.lams doms body) (args1 ++ args2)) A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.lams doms body) (args1 ++ args2))
      (VExpr.apps (body.instList args1) args2) A := by
  rw [VExpr.apps_append] at hT ⊢
  obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE hT
  exact isDefEqCastB_apps_head hmE hT (isDefEqCastB_beta_many hmE hbeta hlen hT1)

/-- Lift any closed, level-0 19-rule `IsDefEqCastB` judgment to arbitrary `(U, v, Γ)`. -/
theorem isDefEqCastB_lift_closed0 {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc 0 (fun _ => 0) [] e1 e2 A)
    (hA0 : A.LevelWF 0) (hAcl : A.ClosedN 0) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A := by
  have hlw : e1.LevelWF 0 ∧ e2.LevelWF 0 := by
    have go : ∀ {U0 v0 Γ0 x1 x2 T0}, IsDefEqCastB InBound bud env oc U0 v0 Γ0 x1 x2 T0 →
        x1.LevelWF U0 ∧ x2.LevelWF U0 := by
      intro U0 v0 Γ0 x1 x2 T0 hd; induction hd with
      | bvar _ => exact ⟨trivial, trivial⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
      | sortDF h1 h2 _ _ => exact ⟨h1, h2⟩
      | constDF _ _ _ h1 h2 _ _ => exact ⟨h1, h2⟩
      | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
      | lamDF _ _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
      | forallEDF _ _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
      | defeq _ _ _ _ ihe => exact ihe
      | beta _ _ _ _ ihA ihb iha =>
        exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.levelWF_inst ihb.1 iha.1⟩
      | eta _ _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨VExpr.levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
      | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | extra _ _ hwf _ =>
        exact ⟨VExpr.levelWF_instL _ (fun l hl => hwf l hl),
          VExpr.levelWF_instL _ (fun l hl => hwf l hl)⟩
      | defeq_cast _ _ ih1 _ => exact ih1
      | ctx_conv _ _ _ _ ihe => exact ihe
      | lam_congr_dom _ _ _ ihA ihL => exact ⟨ihL.1, ⟨ihA.2, ihL.1.2⟩⟩
      | proj_coherence_prop _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
    exact go h
  have hcl := IsDefEqCastB.closedN hmE.metaCast.closed h
  rw [List.length_nil] at hcl
  have hinst : IsDefEqCastB InBound bud env oc U v [] (e1.instL []) (e2.instL []) (A.instL []) :=
    isDefEqCastB_instL (U := 0) (U' := U) (v := v) (ls := []) (fun _ hm => nomatch hm) h
  rw [vExpr_instL_nil_of_levelWF0 hlw.1, vExpr_instL_nil_of_levelWF0 hlw.2,
    vExpr_instL_nil_of_levelWF0 hA0] at hinst
  have hw := hinst.liftN hmE.metaCast.closed hmE.curIdx_lt (CtxLift.zero (Δ := Γ) rfl)
  rw [List.append_nil, VExpr.liftN_closed hcl.1, VExpr.liftN_closed hcl.2,
    VExpr.liftN_closed hAcl] at hw
  exact hw

/-- Env-scoped 19-rule `Nat.*` reduction soundness (`0` hypotheses on prelude-free / empty `env`,
because every rule is guarded by `HasTypeCastB`!). -/
structure NatOpsDefEqSoundCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop where
  nat_succ : ∀ {lps : List LkName} {Δ : VLCtx} {n : Nat} {A : VExpr},
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.const vNameNatSucc []) (trNatLit n)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.const vNameNatSucc []) (trNatLit n)) (trNatLit (n + 1)) A
  nat_binop : ∀ {lps : List LkName} {Δ : VLCtx} {op : BitVec 32} {fnm : LkName}
      {a b : Nat} {A : VExpr},
    (LkNatBinOpMatch op fnm ∨
      (op = 8#32 ∧ fnm = lkStrName2 "Nat" "pow") ∨
      (op = 14#32 ∧ fnm = lkStrName2 "Nat" "shiftLeft")) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (trNatLit (UnivTcWhnfDeepWpBase.lkNatBinOpEval op a b)) A
  nat_pred : ∀ {lps : List LkName} {Δ : VLCtx} {op : BitVec 32} {fnm : LkName}
      {a b : Nat} {A : VExpr},
    LkNatPredMatch op fnm →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (vBoolCtor (UnivTcWhnfDeepWpBase.lkNatPredEval op a b)) A

/-- Embed 13-rule `NatOpsDefEqSound env` directly into unbounded `NatOpsDefEqSoundCastB`. -/
theorem natOpsDefEqSoundCastB_of_13 {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hmE : TcCastMeta (fun _ => True) VBudget.top env oc lkenv)
    (hnat : NatOpsDefEqSound env) :
    NatOpsDefEqSoundCastB (fun _ => True) VBudget.top env oc v where
  nat_succ := fun {lps Δ n A} hT =>
    hmE.metaCast.defeq_cast
      (hmE.metaCast.embed_isDefEqB
        (isDefEq_to_isDefEqB_unbounded
          (tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx)
            hmE.metaCast.closed (hnat.nat_succ n) trivial))) hT
  nat_binop := fun {lps Δ op fnm a b A} hop hT => by
    have h13 : env.IsDefEq lps.length Δ.toVCtx
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
        (trNatLit (UnivTcWhnfDeepWpBase.lkNatBinOpEval op a b)) (.const vNameNat []) := by
      rcases hop with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_add a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_sub a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_mul a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_div a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_mod a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_gcd a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_land a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_lor a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_xor a b) trivial
        · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_shiftRight a b) trivial
      · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_pow a b) trivial
      · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_shiftLeft a b) trivial
    exact hmE.metaCast.defeq_cast
      (hmE.metaCast.embed_isDefEqB (isDefEq_to_isDefEqB_unbounded h13)) hT
  nat_pred := fun {lps Δ op fnm a b A} hop hT => by
    have h13 : env.IsDefEq lps.length Δ.toVCtx
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
        (vBoolCtor (UnivTcWhnfDeepWpBase.lkNatPredEval op a b)) (.const vNameBool []) := by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_beq a b) trivial
      · exact tc_reduce_nat_sound hmE.metaCast.closed (hnat.nat_ble a b) trivial
    exact hmE.metaCast.defeq_cast
      (hmE.metaCast.embed_isDefEqB (isDefEq_to_isDefEqB_unbounded h13)) hT

/-- Unconditional discharge of `NatOpsDefEqSoundCastB` on `Spec.VEnv.empty` (`0` hypotheses!). -/
theorem natOpsDefEqSoundCastB_empty {InBound : Nat → Prop} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud Spec.VEnv.empty oc {}) :
    NatOpsDefEqSoundCastB InBound bud Spec.VEnv.empty oc v := by
  have hnoConst : ∀ {U Γ c ls T},
      HasTypeCastB InBound bud Spec.VEnv.empty oc U v Γ (.const c ls) T → False := fun h => by
    have hci := (isDefEqCastB_const_inv_both (fun _ _ hd => False.elim hd) h).1 _ _ rfl
    obtain ⟨_, hc, _⟩ := hci; cases hc
  refine ⟨fun hT => ?_, fun _ hT => ?_, fun _ hT => ?_⟩
  · obtain ⟨_, _, hf, _⟩ := hmE.metaCast.app_inv hT; exact False.elim (hnoConst hf)
  · obtain ⟨_, _, hf1, _⟩ := hmE.metaCast.app_inv hT
    obtain ⟨_, _, hf, _⟩ := hmE.metaCast.app_inv hf1; exact False.elim (hnoConst hf)
  · obtain ⟨_, _, hf1, _⟩ := hmE.metaCast.app_inv hT
    obtain ⟨_, _, hf, _⟩ := hmE.metaCast.app_inv hf1; exact False.elim (hnoConst hf)

theorem isDefEqCastB_of_proofIrrel_nullary {InBound bud env oc U v Γ} {ty' nc' T : VExpr}
    (htyProp : HasTypeCastB InBound bud env oc U v Γ ty' (.sort .zero))
    (hncT : HasTypeCastB InBound bud env oc U v Γ nc' T) :
    ∀ e' w', HasTypeCastB InBound bud env oc U v Γ e' ty' →
      InBound (w'.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ ty' T (.sort w') →
      IsDefEqCastB InBound bud env oc U v Γ e' nc' ty' :=
  fun _ _ he' hBw' hTyT => .proofIrrel htyProp he' (.defeq hBw' (.symm hTyT) hncT)

/-- Functionality of `LkInductiveVal.Realizes` on the inductive's `toConstantVal.name`. -/
theorem liveInductValIn_name_eq {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {iv1 iv2 : LkInductiveVal}
    (h1 : UnivTcWhnfDeepWpBase.LiveInductValIn H p iv1)
    (h2 : UnivTcWhnfDeepWpBase.LiveInductValIn H p iv2) :
    iv1.toConstantVal.name = iv2.toConstantVal.name := by
  rcases iv1 with ⟨c1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases iv2 with ⟨c2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases h1 with ⟨_, cp1, _, _, _, _, _, hc1, hcv1, _⟩
  rcases h2 with ⟨_, cp2, _, _, _, _, _, hc2, hcv2, _⟩
  have ⟨_, ho, _⟩ := lkTwoZoneCtor_det (lkHeapWf_twoZoneWf hwf).1 hc1 hc2
  injection ho with hcp _
  subst hcp
  exact congrArg LkConstantVal.name
    (lkConstantVal_realizes_det (lkHeapWf_twoZoneWf hwf) hcv1 hcv2)

/-- Clean 19-rule `IsDefEqCastB` declarative CIC reduction rules for `(InBound, bud, env, oc,
lkenv, v)` (`0` C0/heap assumptions, `0` unsatisfiable `BetaOneSoundCastB`!), matching `SF-C2`'s
`IsKTargetInEnv` / `IsEtaStructInEnv` / `TrProjCohB` and `SF-2b2`'s `lkRecMajorInductName`! -/
structure WhnfRecCicRulesCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  natOps : NatOpsDefEqSoundCastB InBound bud env oc v
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_us_len_eq :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_lc :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLC rule.rhs
  rec_rule_rhs_noProj :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProj rule.rhs
  rec_major_sort_bound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel},
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj →
      TrExprS env lkenv lps Δ majE maj' →
      lkStripMData majE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  proj_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
      {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
      {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal},
      TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
      lkLevelsToVLevels lps mkUs = some mkUs' →
      cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs →
      lkenv.find? mkNm = some (.ctorInfo cv) →
      cv.induct = snN →
      (hidx : cv.numParams + idxN < argVs.length) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        proj' (argVs[cv.numParams + idxN]'hidx) A
  quot_lift_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β f h maj αM rM a Tmaj A : VExpr},
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A
  quot_ind_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β h maj αM rM a Tmaj A : VExpr},
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A
  rec_k_target :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rv.k = true →
      rv.numParams = iv.numParams ∧
      ∃ (decl : VInductDecl) (df : VDefEq),
        decl.numParams = iv.numParams ∧
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.kDefEq? = some df
  k_target_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {w : VLevel},
          lkLevelsToVLevels lps us = some us' →
          InBound (w.eval v) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
          ivVal.numParams ≤ argVs.length ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
          ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      ∃ (decl : VInductDecl) (df : VDefEq),
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.structEtaDefEq? = some df
  eta_struct_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.structEtaDefEq? = some df →
      ∃ (ctorNm : LkName) (cv : LkConstructorVal),
        ivVal.ctors = [ctorNm] ∧
        lkenv.find? ctorNm = some (.ctorInfo cv) ∧
        cv.induct = ivVal.toConstantVal.name ∧
        cv.numParams = ivVal.numParams ∧
        cv.numFields < 2 ^ 63 ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
          lkLevelsToVLevels lps us = some us' →
          TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
          cv.numParams ≤ argVs.length ∧
          ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
            (∀ (i : Nat) (hi : i < cv.numFields),
              TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
                (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
              ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
                TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
                TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                  ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
              (VExpr.apps (.const (lkNameToVName ctorNm) us')
                (argVs.take cv.numParams ++ fieldVs))
              (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs)
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A

/-- Discharge ALL fields of `WhnfRecCicRulesCastB` on `(Spec.VEnv.empty, {})` unconditionally
(**0** extra hypotheses, **0** `BetaOneSoundCastB`, works directly at `Sort 0..8`)! -/
theorem whnfRecCicRulesCastB_empty {InBound : Nat → Prop} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud Spec.VEnv.empty oc {}) :
    WhnfRecCicRulesCastB InBound bud Spec.VEnv.empty oc {} v where
  natOps := natOpsDefEqSoundCastB_empty hmE
  rec_idx_lt := fun h => by cases h
  rec_lparams_len_lt := fun h => by cases h
  rec_us_len_eq := fun h => by cases h
  rec_rule_rhs_reduced := fun h => by cases h
  rec_rule_rhs_lc := fun h => by cases h
  rec_rule_rhs_noProj := fun h => by cases h
  rec_major_sort_bound := fun h => by cases h
  proj_red_sound := fun _ _ _ _ _ h => by cases h
  quot_lift_red_sound := fun h => by cases h
  quot_ind_red_sound := fun h => by cases h
  rec_k_target := fun h => by cases h
  k_target_rule := fun h => by cases h
  ind_has_eta := fun h => by cases h
  eta_struct_rule := fun h => by cases h
  induct_iota_sound := fun h => by cases h

/-! ## 2. Handle-Safety Algebra Extensions (`Consuming2To1H` & LIFO Multi-Drop Helpers) -/

theorem borrowStepH_refl_b (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

theorem liveFootprint_extend_b {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S) (hr : LkLiveObjAtH H r) :
    LiveFootprint H (HeapReach H (fun p => S p ∨ p = r)) :=
  liveFootprint_reach hnd fun _ hp => hp.elim (hfp.2 _) (· ▸ hr)

theorem liveFootprint_extend2_b {H : LkHeapMap} {S : BitVec 64 → Prop} {r1 r2 : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S)
    (hr1 : LkLiveObjAtH H r1) (hr2 : LkLiveObjAtH H r2) :
    LiveFootprint H (HeapReach H (fun p => S p ∨ p = r1 ∨ p = r2)) :=
  liveFootprint_reach hnd fun _ hp => hp.elim (hfp.2 _) fun h => h.elim (· ▸ hr1) (· ▸ hr2)

/-- Two-handle consuming constructor transition (`lk_expr_mk_{const,app,proj}`): steals caller-owned
handles `(a, b)` and returns either `0#64` on OOM after dropping both, or a freshly owned
`r ≠ 0#64`, preserving caller footprint `S` and arbitrary outer handle list `(hs1, hs2)`! -/
@[expose] def Consuming2To1H (S : BitVec 64 → Prop) (H H' : LkHeapMap)
    (a b r : BitVec 64) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ S0 hs1 hs2, LiveFootprint H S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafe H S0 (hs1 ++ a :: b :: hs2) →
    (r = 0#64 → LkHandlesSafe H' S0 (hs1 ++ hs2)) ∧
    (r ≠ 0#64 → LkHandlesSafe H' S0 (hs1 ++ r :: hs2)) ∧
    LkHandlesSafe H' S0 (hs1 ++ hs2)

/-- Compose two `FreshOwnedH` creations (`H0 → H1` for `a`, `H1 → H2` for `b` protecting `S ∪ {a}`)
with `Consuming2To1H S H2 H3 a b r`:
- always yields `BorrowStepH S H0 H3`,
- on `r ≠ 0#64`, yields `FreshOwnedH H0 H3 S r`! -/
theorem consuming2To1H_comp_fresh2 {H0 H1 H2 H3 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b r : BitVec 64}
    (hfp0 : LiveFootprint H0 S) (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hfrA : FreshOwnedH H0 H1 S a)
    (hfrB : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = a)) b)
    (hc : Consuming2To1H S H2 H3 a b r) :
    BorrowStepH S H0 H3 ∧ (r ≠ 0#64 → FreshOwnedH H0 H3 S r) := by
  let Sa := HeapReach H1 (fun p => S p ∨ p = a)
  have hSsubA : ∀ p, S p → Sa p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have haSa : Sa a := TwoZoneReach.root (Or.inr rfl)
  have hle02 : LkHeapLeOn S H0 H2 :=
    LkHeapLeOn.trans hfrA.1.1 (LkHeapLeOn.anti hSsubA hfrB.1.1)
  have hle03 : LkHeapLeOn S H0 H3 := LkHeapLeOn.trans hle02 hc.1
  have hSafeAB : ∀ S0 hs1 hs2, LiveFootprint H0 S0 → (∀ p, S0 p → S p) →
      (∀ x ∈ hs1 ++ hs2, S x) → LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe H2 S0 (hs1 ++ a :: b :: hs2) := by
    intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hSafe1 : LkHandlesSafe H1 S0 ((hs1 ++ [a]) ++ hs2) := by
      simpa only [List.append_assoc, List.singleton_append] using
        hfrA.2.2 S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfrA.1.1)
    simpa only [List.append_assoc, List.singleton_append] using
      hfrB.2.2 S0 (hs1 ++ [a]) hs2 hfpS1 (fun p hp => hSsubA p (hS0 p hp))
        (fun x hx => by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | rfl) | h2
          · exact hSsubA x (hhs x (List.mem_append_left _ h1))
          · exact haSa
          · exact hSsubA x (hhs x (List.mem_append_right _ h2))) hSafe1
  have hBor : BorrowStepH S H0 H3 :=
    ⟨hle03, fun S0 hs hfpS0 hS0 hhs hSafe =>
      let hfpS2 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hle02)
      (hc.2 S0 [] hs hfpS2 hS0 hhs (hSafeAB S0 [] hs hfpS0 hS0 hhs hSafe)).2.2⟩
  refine ⟨hBor, fun hrNe => ?_⟩
  have hfp2 := liveFootprint_mono_on hfp0 hle02
  have hSafeR : LkHandlesSafe H3 S [r] :=
    (hc.2 S [] [] hfp2 (fun _ hp => hp) (fun _ h => nomatch h)
      (hSafeAB S [] [] hfp0 (fun _ hp => hp) (fun _ h => nomatch h) trivial)).2.1 hrNe
  exact ⟨hBor, lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hSafeR H3 hwf3 hnd3 (LkHeapExt.refl H3)).1,
    fun S0 hs1 hs2 hfpS0 hS0 hhs hSafe =>
      let hfpS2 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hle02)
      (hc.2 S0 hs1 hs2 hfpS2 hS0 hhs (hSafeAB S0 hs1 hs2 hfpS0 hS0 hhs hSafe)).2.1 hrNe⟩

/-- Extract `LkDecDropSafe` for the outer handle `r1` protecting `S ∪ {r2}` from a 2-step
`FreshOwnedH` chain `(r1, r2)`. -/
theorem lkDecDropSafe_of_fresh2 {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {r1 r2 : BitVec 64}
    (hfp0 : LiveFootprint H0 S) (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2) :
    LkDecDropSafe H2 (HeapReach H2 (fun p => S p ∨ p = r2)) r1 := by
  have hfp1 := liveFootprint_mono_on hfp0 hfr1.1.1
  have hSafe : LkHandlesSafe H2 S [r1, r2] :=
    hfr2.2.2 S [r1] [] hfp1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun _ hx => by simp at hx; subst hx; exact TwoZoneReach.root (Or.inr rfl))
      (lkHandlesSafe_singleton_of_fresh hfp0 hfr1)
  have h0 := (hSafe H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
  have hEq : (fun p => S p ∨ ∃ x ∈ [r2], p = x) = (fun p => S p ∨ p = r2) := by funext p; simp
  rwa [hEq] at h0

/-- Drop `r2` then `r1` from a 2-step `FreshOwnedH` chain -> `BorrowStepH S H0 H4`. -/
theorem freshOwnedH_drop2_to_borrow {H0 H1 H2 H3 H4 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = r1)))
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hwf4 : LkHeapWf H4) (hnd4 : LkHeapNoDanglingH H4)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hd2 : LkDecStep (HeapReach H1 (fun p => S p ∨ p = r1)) r2 H2 H3)
    (hd1 : LkDecStep S r1 H3 H4) :
    BorrowStepH S H0 H4 :=
  have hbr13 := freshOwnedH_drop_to_borrow hfpS1 hwf2 hnd2 hwf3 hnd3 hfr2 hd2
  have hfr1' := freshOwnedH_comp_borrow hfp0 (fun _ hp => TwoZoneReach.root (Or.inl hp))
    (TwoZoneReach.root (Or.inr rfl)) hwf3 hnd3 hfr1 hbr13
  freshOwnedH_drop_to_borrow hfp0 hwf3 hnd3 hwf4 hnd4 hfr1' hd1

/-! ## 3. Polymorphic-`Frame` Lower-Layer Extern Bundle (`WhnfCastBLowerExtH`) -/

/-- Core polymorphic-`Frame` state, RC, tag/ctor, spine, and scratch-vector lower-layer externs
for 19-rule `IsDefEqCastB` (`Part 1`). -/
structure WhnfCastBLowerCoreH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Type where
  /-- Abstract scratch `u64` vector frame extension (`Fr -> Fr1` owning buffer `(data, ptrs)`). -/
  VecBuf : Frame → BitVec 64 → List (BitVec 64) → Frame → Prop
  vecBuf_nil : ∀ Fr, VecBuf Fr 0#64 [] Fr
  vecBuf_rd64 : ∀ {H Fr Fr1 Δ lps k data ptrs m},
    VecBuf Fr data ptrs Fr1 → invH H Fr1 Δ lps k m → data ≠ 0#64 →
    ∀ {i : Nat} (hi : i < ptrs.length),
      ∃ R, (cell64 (data + BitVec.ofNat 64 (i * 8)) ptrs[i] ⋆ R) m
  vecBuf_swap : ∀ {Fr Fr1 Fr2 d1 p1 d2 p2},
    VecBuf Fr d1 p1 Fr1 → VecBuf Fr1 d2 p2 Fr2 → d1 ≠ 0#64 →
    ∀ H Δ lps k m, invH H Fr2 Δ lps k m →
      ∃ Fr1' Fr2', VecBuf Fr d2 p2 Fr1' ∧ VecBuf Fr1' d1 p1 Fr2' ∧
        invH H Fr2' Δ lps k m ∧ ∀ H' m', invH H' Fr2' Δ lps k m' → invH H' Fr2 Δ lps k m'
  -- Structural heap & TC-field invariants
  inv_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_ptrs : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ envP R1 R2 R3 R4,
      (cell64 tc st ⋆ R1) m ∧ (cell64 st rt ⋆ R2) m ∧
      (cell64 (st + 8#64) pool ⋆ R3) m ∧ (cell64 (st + 16#64) envP ⋆ R4) m
  inv_err : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ err Re, (cell (t := i32) (tc + 72#64) err ⋆ Re) m
  inv_rec_exit : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ rd Re, (cell64 (tc + 48#64) rd ⋆ Re) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ Re) m' → invH H Fr Δ lps k m'
  inv_nat_depth : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ (nd : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tc + 76#64) nd ⋆ Re) m ∧
      ∀ w m', (cell (t := i32) (tc + 76#64) w ⋆ Re) m' → invH H Fr Δ lps k m'
  inv_nat_max : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ maxSz Re, (cell64 (tc + 112#64) maxSz ⋆ Re) m
  -- Guarded RC & runtime/state externs
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  dec_one_ok : ∀ H Fr Δ lps k m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H S Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  mapInsert_ok : ∀ H S Fr Δ lps k kE kEE val valE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H kE kEE → LiveExprIn H val valE →
    (okV lps ∧ ∃ e' r' A,
      denVOfHC InBound bud env oc lkenv lps v H Δ kE e' ∧
      denVOfHC InBound bud env oc lkenv lps v H Δ val r' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, st + 88#64, kE, val, ()) m Q
      (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a aE b bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ H Fr Δ lps k n nVal m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H n nVal → (∀ r, Q (r, ()) m) →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ H Fr Δ lps k nb m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  getCountArg_ok : ∀ H Fr Δ lps k exp nExp m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H exp nExp → (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_tc_get_count_arg" t2 t1 (tc, exp, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ H Fr Δ lps k e obj m (Q : Post [i32]), invH H Fr Δ lps k m → H e = some obj →
    Q (obj.hdr.tag.setWidth 32, ()) m →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H Fr Δ lps k o obj objs sc idx m (Q : Post t1), invH H Fr Δ lps k m →
    H o = some obj → obj.pay = .ctor objs sc → (hi : idx.toNat < objs.length) →
    Q (objs[idx.toNat]'hi, ()) m →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  -- Application-spine & polymorphic-`Frame` `VecBuf` externs
  getAppFn_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ hd, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ LiveExprIn H hd hdE ∧
      HeapReach H (fun p => p = e) hd ∧ (∀ f a, hdE ≠ .app f a)) → Q (hd, ()) m) →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ args.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a)) → Q (n, ()) m) →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_ok : ∀ H Fr Δ lps k n m (Q : Post t1), invH H Fr Δ lps k m →
    (∀ raw m',
      (raw = 0#64 → invH H Fr Δ lps k m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧
        ∃ (old : List (BitVec 64)) (Fr1 : Frame),
          old.length = n.toNat ∧ VecBuf Fr raw old Fr1 ∧ invH H Fr1 Δ lps k m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ H Fr Fr1 Δ lps k e eE data n old m (Q : Post t1),
    VecBuf Fr data old Fr1 → invH H Fr1 Δ lps k m → LiveExprIn H e eE →
    data ≠ 0#64 → old.length = n.toNat → n.toNat < 2 ^ 61 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a)) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (argPtrs : List (BitVec 64)) (Fr2 : Frame)
        (hlenE : argEs.length = n.toNat) (hlenP : argPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ (∀ f a, hdE ≠ .app f a) ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) ∧
        VecBuf Fr data argPtrs Fr2 ∧ invH H Fr2 Δ lps k m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillRev_ok : ∀ H Fr Fr1 Δ lps k e eE data n old m (Q : Post t1),
    VecBuf Fr data old Fr1 → invH H Fr1 Δ lps k m → LiveExprIn H e eE →
    data ≠ 0#64 → old.length = n.toNat → n.toNat < 2 ^ 61 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (revPtrs : List (BitVec 64)) (Fr2 : Frame)
        (hlenE : argEs.length = n.toNat) (hlenP : revPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (revPtrs[n.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (revPtrs[n.toNat - 1 - i]'(by omega))) ∧
        VecBuf Fr data revPtrs Fr2 ∧ invH H Fr2 Δ lps k m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_rev" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H Fr Fr1 Δ lps k data ptrs m (Q : Post []),
    VecBuf Fr data ptrs Fr1 → invH H Fr1 Δ lps k m →
    (∀ m', invH H Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)

/-- Full polymorphic-`Frame` 19-rule lower-layer extern bundle extending `WhnfCastBLowerCoreH`
with environment, declaration-accessor, list/nat, and expression-builder externs (`Part 2`). -/
structure WhnfCastBLowerExtH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Type extends
    WhnfCastBLowerCoreH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  envFindRt_ok : ∀ H S Fr Δ lps k envP nm nmN m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m) → envP ≠ 0#64 →
    LiveNameIn H nm nmN →
    (∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        lkenv.find? nmN = some ciV) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H Fr Δ lps k a b aN bN m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveNameIn H a aN → LiveNameIn H b bN →
    (∀ r, (r ≠ 0#32 → aN = bN) → Q (r, ()) m) →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV → (∀ r, (r ≠ 0#32 → ∃ cv, ciV = .ctorInfo cv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV → (∀ r, (r ≠ 0#32 → ∃ iv, ciV = .inductInfo iv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV → (∀ r, (r ≠ 0#32 → ∃ rv, ciV = .recInfo rv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV →
    (∀ val, HeapReach H (fun p => p = ci) val →
      (∀ cv, ciV = .ctorInfo cv → UnivTcWhnfDeepWpBase.LiveCtorValIn H val cv) →
      (∀ iv, ciV = .inductInfo iv → UnivTcWhnfDeepWpBase.LiveInductValIn H val iv) →
      (∀ rv, ciV = .recInfo rv → UnivTcWhnfDeepWpBase.LiveRecValIn H val rv) → Q (val, ()) m) →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV →
    (∀ lp, LiveLpsIn H lp ciV.toConstantVal.levelParams →
      HeapReach H (fun p => p = ci) lp → Q (lp, ()) m) →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cvalName_ok : ∀ H Fr Δ lps k cvP cv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveCValIn H cvP cv →
    (∀ nmP, LiveNameIn H nmP cv.name → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) →
    Γext "lk_cval_name" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValInduct_ok : ∀ H Fr Δ lps k cvP cv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveCtorValIn H cvP cv →
    (∀ nmP, LiveNameIn H nmP cv.induct → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) →
    Γext "lk_ctor_val_induct" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNparams_ok : ∀ H Fr Δ lps k cvP cv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveCtorValIn H cvP cv →
    (∀ npP, LiveNatIn H npP cv.numParams → Q (npP, ()) m) →
    Γext "lk_ctor_val_nparams" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNfields_ok : ∀ H Fr Δ lps k cvP cv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveCtorValIn H cvP cv →
    (∀ nfP, LiveNatIn H nfP cv.numFields → Q (nfP, ()) m) →
    Γext "lk_ctor_val_nfields" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  inductValCtors_ok : ∀ H Fr Δ lps k ivP iv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveInductValIn H ivP iv →
    (∀ cs, LiveLpsIn H cs iv.ctors → HeapReach H (fun p => p = ivP) cs →
      (cs ≠ 0#64 → (cs &&& 1#64) = 0#64 → ∃ c0 rest, iv.ctors = c0 :: rest) → Q (cs, ()) m) →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasEta_ok : ∀ H Fr Δ lps k ivP iv m (Q : Post [i32]), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveInductValIn H ivP iv →
    (∀ r, (r ≠ 0#32 → iv.hasEta = true) → Q (r, ()) m) →
    Γext "lk_induct_val_has_eta" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasLargeElim_ok : ∀ H Fr Δ lps k ivP iv m (Q : Post [i32]), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveInductValIn H ivP iv → (∀ r, Q (r, ()) m) →
    Γext "lk_induct_val_has_large_elim" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  recValRules_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → (∀ rs, Q (rs, ()) m) →
    Γext "lk_rec_val_rules" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorInduct_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 →
    (∀ nmP, LiveNameIn H nmP (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) →
      (isTaggedScalar nmP = true ∨ HeapReach H (fun p => p = rvP) nmP) → Q (nmP, ()) m) →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorIdx_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 →
    (∀ idx, idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices →
      Q (idx, ()) m) →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValK_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post [i32]), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → (∀ r, (r ≠ 0#32 → rv.k = true) → Q (r, ()) m) →
    Γext "lk_rec_val_k" t1 [i32] (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNparams_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv →
    (∀ npP, LiveNatIn H npP rv.numParams → Q (npP, ()) m) →
    Γext "lk_rec_val_nparams" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNmotives_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv →
    (∀ nmP, LiveNatIn H nmP rv.numMotives → Q (nmP, ()) m) →
    Γext "lk_rec_val_nmotives" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNminors_ok : ∀ H Fr Δ lps k rvP rv m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv →
    (∀ nmiP, LiveNatIn H nmiP rv.numMinors → Q (nmiP, ()) m) →
    Γext "lk_rec_val_nminors" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recRuleNfields_ok : ∀ H Fr Δ lps k rP rV m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecRuleIn H rP rV →
    (∀ nfP, LiveNatIn H nfP rV.nfields → Q (nfP, ()) m) →
    Γext "lk_rec_rule_nfields" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  recRuleRhs_ok : ∀ H Fr Δ lps k rP rV m (Q : Post t1), invH H Fr Δ lps k m →
    UnivTcWhnfDeepWpBase.LiveRecRuleIn H rP rV →
    (∀ rhsP, LiveExprIn H rhsP rV.rhs → HeapReach H (fun p => p = rP) rhsP → Q (rhsP, ()) m) →
    Γext "lk_rec_rule_rhs" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ H S Fr Δ lps k rvP rv maj majE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) → Q (rP, ()) m') →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (tc, rvP, maj, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_tc_is_constructor_app" t2 [i32] (tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H Fr Δ lps k nm nmN m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveNameIn H nm nmN →
    (∀ r,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  -- `List`, `Nat`, `String`, & `Expr` builder externs
  listHead_ok : ∀ H Fr Δ lps k xs c0 rest m (Q : Post t1), invH H Fr Δ lps k m →
    LiveLpsIn H xs (c0 :: rest) →
    (∀ h, LiveNameIn H h c0 → HeapReach H (fun p => p = xs) h → Q (h, ()) m) →
    Γext "lk_list_head" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  listLength_ok : ∀ H Fr Δ lps k xs m (Q : Post t1), invH H Fr Δ lps k m →
    ((∃ lps0, LiveLpsIn H xs lps0 ∧ lps0.length < 2 ^ 64) ∨
     (∃ us0, LiveLevelsIn H xs us0 ∧ us0.length < 2 ^ 64)) →
    (∀ n,
      (∀ lps0, LiveLpsIn H xs lps0 → lps0.length < 2 ^ 64 → n.toNat = lps0.length) →
      (∀ us0, LiveLevelsIn H xs us0 → us0.length < 2 ^ 64 → n.toNat = us0.length) → Q (n, ()) m) →
    Γext "lk_list_length" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H Fr Δ lps k np n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H np n →
    (∀ r, (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = n) ∧ (n < 2 ^ 64 - 1 → r.toNat = n) →
      Q (r, ()) m) →
    Γext "lk_nat_to_u64_sat" t1 t1 (np, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H Fr Δ lps k i m (Q : Post t1), invH H Fr Δ lps k m → i.toNat < 2 ^ 63 →
    (∀ b, LiveNatIn H b i.toNat → isTaggedScalar b = true → Q (b, ()) m) →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ val,
      (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
        (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
        ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H Fr Δ lps k fnm nm m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveNameIn H fnm nm →
    (∀ op,
      (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    Γext "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ H S Fr Δ lps k op v1 v2 n1 n2 m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (rt, pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H S Fr Δ lps k v0 n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H v0 n →
    (∀ v1 H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    Γext "lk_nat_succ" t3 t1 (rt, pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H S Fr Δ lps k val n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H val n → LkDecDropSafe H S val →
    (∀ lit H' m', ConsumingStep1H S H H' val lit → invH H' Fr Δ lps k m' →
      (lit ≠ 0#64 → LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (rt, val, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLitIn H lit l → LkDecDropSafe H S lit →
    (∀ e H' m', ConsumingStep1H S H H' lit e → invH H' Fr Δ lps k m' →
      (e ≠ 0#64 → LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (rt, lit, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (rt, pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H S Fr Δ lps k nm nmN lvls us m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H nm nmN → LiveLevelsIn H lvls us →
    (∀ u ∈ us, u.DepthBounded) → LkHandlesSafe H S [nm, lvls] →
    (∀ r H' m', Consuming2To1H S H H' nm lvls r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H f fE → LiveExprIn H a aE →
    LkHandlesSafe H S [f, a] →
    (∀ r H' m', Consuming2To1H S H H' f a r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H S Fr Δ lps k nm nmN idxP idx e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE → LkHandlesSafe H S [nm, e] →
    (∀ r H' m', Consuming2To1H S H H' nm e r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt m (Q : Post t1),
    VecBuf FrBase data ptrs Fr1 → invH H Fr1 Δ lps k m → LiveFootprint H S →
    (data = 0#64 → argEs = []) → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → invH H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) m (Q : Post t1),
    VecBuf FrBase data revPtrs Fr1 → invH H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → invH H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  -- Note: `bodyE.structLooseBVarRange ≤ mCnt.toNat` + top-level `TrExprSCohB` on `bodyE` are the
  -- exact maximal invariants derivable from `TcLowerDeepInvH`'s `denVOfHC` (`UnivTcFullCicBase.
  -- TrExprCohSub` does not recurse under `.lam` bodies); `lk_level_mk_*` dynamically return `0#64`
  -- on depth `> lkLevelMaxDepth` (matching `Core/ProofsCoreAlgInstantiate3` 1-to-1).
  exprInstantiate_ok : ∀ H S FrBase Fr1 Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) m (Q : Post t1),
    VecBuf FrBase data revPtrs Fr1 → invH H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H body bodyE → bodyE.structLooseBVarRange ≤ mCnt.toNat →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      lkExprLC argEs[i] ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i] ∧
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    (∀ b1 b2,
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 →
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (doms.foldl (fun acc d => acc.pushLam none d) Δ)
        (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 b2) →
    TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r (body'.instList (argVs.take mCnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1
      (rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H S Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lps0.length < 2 ^ 64 → us.length < 2 ^ 64 →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) →
    (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

/-! ## 4. Reusable Heap+Frame CPS Helpers & `Sort`-Safe Callee Aliases -/

theorem wcTagExprH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e eE m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hc : ∀ t,
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 9#32 → ∃ l, eE = .lit l) → cont t m) :
    cTag Γc e cont m := by
  obtain ⟨o, ho⟩ := liveExprIn_heap_some he
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext (hl.tag_ok H Fr Δ lps k e o m _ hm ho ?_)
    (by decide)
  have htg : ∀ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      o.hdr.tag.toNat = tag := fun tag objs sc hcz => by
    rcases hcz with ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · rw [ho] at ho'; cases ho'; exact ht
    · cases hp
  have hEq : ∀ n, o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n → n < 256 → o.hdr.tag.toNat = n := by
    intro n heq hn
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := o.hdr.tag.isLt; omega)] at h1
    exact h1
  refine hc (o.hdr.tag.setWidth 32) (fun h4 => ?_) (fun h6 => ?_) (fun h9 => ?_)
  · have ht4 := hEq 4 h4 (by decide)
    cases eE with
    | const nm us => exact ⟨nm, us, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | app _ _ | mdata _ _ => rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
  · have ht6 := hEq 6 h6 (by decide)
    cases eE with
    | lam nm d b bi => exact ⟨nm, d, b, bi, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
  · have ht9 := hEq 9 h9 (by decide)
    cases eE with
    | lit l => exact ⟨l, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega

theorem wcTagLitH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k lit l m cont} (hm : invH H Fr Δ lps k m) (hlit : LiveLitIn H lit l)
    (hc : ∀ t, (t = 0#32 → ∃ n, l = .natVal n) → (t = 1#32 → ∃ bs, l = .strVal bs) → cont t m) :
    cTag Γc lit cont m := by
  obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveLitIn_heap_some hlit
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext (hl.tag_ok H Fr Δ lps k lit o m _ hm ho ?_)
    (by decide)
  have hEq : ∀ n, o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n → n < 256 → o.hdr.tag.toNat = n := by
    intro n heq hn
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := o.hdr.tag.isLt; omega)] at h1; exact h1
  refine hc (o.hdr.tag.setWidth 32) (fun h0 => ?_) (fun h1 => ?_)
  · cases l with
    | natVal n => exact ⟨n, rfl⟩
    | strVal _ =>
      rcases hlit with ⟨_, ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ho] at ho'; cases ho'; have := hEq 0 h0 (by decide); omega
      · cases hp
  · cases l with
    | strVal bs => exact ⟨bs, rfl⟩
    | natVal _ =>
      rcases hlit with ⟨_, ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ho] at ho'; cases ho'; have := hEq 1 h1 (by decide); omega
      · cases hp

theorem wcGetLitH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e l m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.lit l))
    (hc : ∀ val, LiveLitIn H val l → HeapReach H (fun p => p = e) val → cont val m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨lp, hcz, hlp⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [lp] _ 0#32 m _ hm ho hpay (by simp)
      (hc lp hlp (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))))
    (by decide)

theorem wcGetLitNatH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k lit n m cont} (hm : invH H Fr Δ lps k m) (hlit : LiveLitIn H lit (.natVal n))
    (hc : ∀ val, LiveNatIn H val n → cont val m) :
    cGet Γc lit 0#32 cont m := by
  rcases hlit with ⟨np, hcz, hnp⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k lit o [np] _ 0#32 m _ hm ho hpay (by simp) (hc np hnp)) (by decide)

theorem wcGetAppFnH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e f a m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.app f a))
    (hc : ∀ fp, LiveExprIn H fp f → HeapReach H (fun p => p = e) fp →
      (∀ {S}, HeapClosed H S → S e → S fp) → cont fp m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨fp, ap, hcz, hfp, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  have hedge : TwoZoneEdge H LkPersistMap.empty e fp := Or.inl ⟨_, _, _, hcz, by simp⟩
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [fp, ap] _ 0#32 m _ hm ho hpay (by simp)
      (hc fp hfp (TwoZoneReach.step (TwoZoneReach.root rfl) hedge)
        fun hcl hSe => hcl _ _ hSe hedge))
    (by decide)

theorem wcGetAppArgH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e f a m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.app f a))
    (hc : ∀ ap, LiveExprIn H ap a → HeapReach H (fun p => p = e) ap →
      (∀ {S}, HeapClosed H S → S e → S ap) → cont ap m) :
    cGet Γc e 1#32 cont m := by
  rcases he with ⟨fp, ap, hcz, _, hap⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  have hedge : TwoZoneEdge H LkPersistMap.empty e ap := Or.inl ⟨_, _, _, hcz, by simp⟩
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [fp, ap] _ 1#32 m _ hm ho hpay (by simp)
      (hc ap hap (TwoZoneReach.step (TwoZoneReach.root rfl) hedge)
        fun hcl hSe => hcl _ _ hSe hedge))
    (by decide)

theorem wcGetConstNmH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e nm us m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.const nm us))
    (hc : ∀ nmP, LiveNameIn H nmP nm → HeapReach H (fun p => p = e) nmP → cont nmP m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨nmP, lvlsP, hcz, hnm, _, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [nmP, lvlsP] _ 0#32 m _ hm ho hpay (by simp)
      (hc nmP hnm (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))))
    (by decide)

theorem wcGetConstLvlsH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e nm us m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.const nm us))
    (hc : ∀ lvlsP, LiveLevelsIn H lvlsP us → (∀ u ∈ us, u.DepthBounded) →
      HeapReach H (fun p => p = e) lvlsP → ((lvlsP &&& 1#64) ≠ 0#64 → us = []) → cont lvlsP m) :
    cGet Γc e 1#32 cont m := by
  rcases he with ⟨nmP, lvlsP, hcz, _, hus, hdb⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [nmP, lvlsP] _ 1#32 m _ hm ho hpay (by simp)
      (hc lvlsP hus hdb
        (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))
        fun hodd => ?_)) (by decide)
  cases us with
  | nil => rfl
  | cons _ _ =>
    rcases hus with ⟨_, _, ⟨_, hns, _⟩, _, _⟩
    unfold isTaggedScalar at hns; exact absurd (by simpa using hns) hodd

theorem wcGetLamBodyH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e nm dom b bi m cont} (hm : invH H Fr Δ lps k m)
    (he : LiveExprIn H e (.lam nm dom b bi))
    (hc : ∀ bP, LiveExprIn H bP b → HeapReach H (fun p => p = e) bP → cont bP m) :
    cGet Γc e 2#32 cont m := by
  rcases he with ⟨nmP, domP, bP, hcz, _, _, hb⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k e o [nmP, domP, bP] _ 2#32 m _ hm ho hpay (by simp)
      (hc bP hb (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))))
    (by decide)

theorem wcGetInductCValH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k ivP iv m cont} (hm : invH H Fr Δ lps k m)
    (hiv : UnivTcWhnfDeepWpBase.LiveInductValIn H ivP iv)
    (hc : ∀ cvP, UnivTcWhnfDeepWpBase.LiveCValIn H cvP iv.toConstantVal →
      HeapReach H (fun p => p = ivP) cvP → cont cvP m) :
    cGet Γc ivP 0#32 cont m := by
  rcases iv with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hiv with ⟨_, cvP, npp, nip, ap, cp, nnp, hcz, hcv, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone_b hcz
  exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.ctorGet_ok H Fr Δ lps k ivP o [cvP, npp, nip, ap, cp, nnp] _ 0#32 m _ hm ho hpay (by simp)
      (hc cvP hcv (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))))
    (by decide)

theorem wcFailH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k c e1 e2 nm m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hc : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.setErr_ok H S Fr Δ lps k c e1 e2 nm m _ hm hfp he1 he2 hnm fun H1 m1 hbr1 hm1 => ?_)
    (by decide)
  obtain ⟨err, Re, hme⟩ := hl.inv_err H1 Fr Δ lps k m1 hm1
  exact ⟨err, Re, hme, hc _ H1 m1 hbr1 hm1⟩

theorem wcErrCodeH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k fb m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hc : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, Re, hme⟩ := hl.inv_err H Fr Δ lps k m hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err H m (borrowStepH_refl_b S H) hm
  · rw [ite_eq_right he]
    exact wcFailH hext hl hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hc

theorem wcAdoptExprH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k raw m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]
    exact wcFailH hext hl hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right hr]; exact hok hr

theorem wcAdoptTcResH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H0 H1 S Fr Δ lps k raw m onErr onOk}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps k m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err H1 Fr Δ lps k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  have hfp1 := liveFootprint_mono_on hfp0 hbr.1
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
        (hl.dec_drop_ok H1 S Fr Δ lps k raw m _ hm hfp1 (hfr hr).2.1 fun _ H2 m2 hst2 hm2 => ?_)
        (by decide)
      obtain ⟨e2, R2, hme2⟩ := hl.inv_err H2 Fr Δ lps k m2 hm2
      exact ⟨e2, R2, hme2, herr e2 H2 m2
        (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm) (hl.inv_noDangling hm)
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact wcFailH hext hl hm hfp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H' m' hbr' hm' => herr ec H' m' (borrowStepH_trans hbr hbr') hm'
    · rw [ite_eq_right hr0]; exact hok hr0

theorem wcAdoptTcOptResH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H0 H1 S Fr Δ lps k raw m onErr onNone onSome}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps k m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err H1 Fr Δ lps k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hfp1 := liveFootprint_mono_on hfp0 hbr.1
      refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
        (hl.dec_drop_ok H1 S Fr Δ lps k raw m _ hm hfp1 (hfr hr).2.1 fun _ H2 m2 hst2 hm2 => ?_)
        (by decide)
      obtain ⟨e2, R2, hme2⟩ := hl.inv_err H2 Fr Δ lps k m2 hm2
      exact ⟨e2, R2, hme2, herr e2 H2 m2
        (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm) (hl.inv_noDangling hm)
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem wcRecDepthExitH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k m cont} (hm : invH H Fr Δ lps k m)
    (hc : ∀ m', invH H Fr Δ lps k m' → cont m') :
    scopedRecDepthExit tc cont m :=
  let ⟨rd, Re, hmr, hupd⟩ := hl.inv_rec_exit H Fr Δ lps k m hm
  ⟨rd, Re, hmr, fun m' hm' => hc m' (hupd m' hm')⟩

theorem wcNatDepthExitH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k m cont} (hm : invH H Fr Δ lps k m)
    (hc : ∀ m', invH H Fr Δ lps k m' → cont m') :
    scopedNatDepthExit tc cont m :=
  let ⟨nd, Re, hmn, hupd⟩ := hl.inv_nat_depth H Fr Δ lps k m hm
  ⟨nd, Re, hmn, fun m' hm' => hc m' (hupd (nd - 1#32) m' hm')⟩

theorem wcNatDepthEnterH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k m onFail onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hfail : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onFail m')
    (hok : ∀ m', invH H Fr Δ lps k m' → onOk m') :
    scopedNatDepthEnter Γc tc onFail onOk m := by
  obtain ⟨err, Re, hme⟩ := hl.inv_err H Fr Δ lps k m hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr]; exact hfail H m (borrowStepH_refl_b S H) hm
  · rw [ite_eq_right herr]
    obtain ⟨nd, Rn, hmn, hupd⟩ := hl.inv_nat_depth H Fr Δ lps k m hm
    refine ⟨nd, Rn, hmn, ?_⟩
    by_cases hlim : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false
    · rw [ite_eq_left hlim]
      exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
        (hl.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m _ hm hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfail) (by decide)
    · rw [ite_eq_right hlim]; exact fun m1 hm1 => hok m1 (hupd (nd + 1#32) m1 hm1)

theorem wcCollectArgsH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e eE m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hOom : ∀ m1, invH H Fr Δ lps k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) (Fr1 : Frame) m1,
      hd ≠ 0#64 → (data = 0#64 → sz = 0#64) → sz.toNat < 2 ^ 61 →
      hl.VecBuf Fr data argPtrs Fr1 →
      eE = lkMkAppSpine hdE argEs → (∀ f a, hdE ≠ .app f a) →
      (hlenE : argEs.length = sz.toNat) → (hlenP : argPtrs.length = sz.toNat) →
      LiveExprIn H hd hdE → HeapReach H (fun p => p = e) hd →
      (∀ (i : Nat) (hi : i < sz.toNat),
        LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
        HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) →
      invH H Fr1 Δ lps k m1 → cont data sz hd m1) :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.getAppNumArgs_ok H Fr Δ lps k e eE m _ hm he fun n hn => ?_) (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hn0]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0; subst heq0
    exact hOk 0#64 0#64 e eE [] [] Fr m (UnivTcWhnfDeepWpBase.liveExprIn_ne_zero he)
      (fun _ => rfl) (by decide) (hl.vecBuf_nil Fr) rfl hna0 rfl rfl he (TwoZoneReach.root rfl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) hm
  · rw [ite_eq_right hn0]
    refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
      (hl.u64VecAlloc_ok H Fr Δ lps k n m _ hm fun raw m2 hraw0 hrawOk => ?_) (by decide)
    dsimp only
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
    · rw [ite_eq_right hr0]
      obtain ⟨hnle, old, Fr1, holdLen, hbuf1, hm2⟩ := hrawOk hr0
      have hnlt : n.toNat < 2 ^ 61 := by have : 0x01000000 < 2 ^ 61 := (by decide); omega
      refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
        (hl.u64VecFillFwd_ok H Fr Fr1 Δ lps k e eE raw n old m2 _ hbuf1 hm2 he hr0 holdLen hnlt
          ⟨hdE0, argEs0, heq0, hlen0, hna0⟩ fun hd m3 hfill => ?_) (by decide)
      rcases hfill with ⟨hdE, argEs, argPtrs, Fr2, hlenE, hlenP, heq, hna, hdHd, hrHd, hdenArgs,
        hbuf2, hm3⟩
      exact hOk raw n hd hdE argEs argPtrs Fr2 m3 (UnivTcWhnfDeepWpBase.liveExprIn_ne_zero hdHd)
        (fun h => absurd h hr0) hnlt hbuf2 heq hna hlenE hlenP hdHd hrHd hdenArgs hm3

theorem wcCollectRevArgsH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k e fE aE m cont} (hm : invH H Fr Δ lps k m) (he : LiveExprIn H e (.app fE aE))
    (hOom : ∀ m1, invH H Fr Δ lps k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE (argEs : List LkExpr) (revPtrs : List (BitVec 64)) (Fr1 : Frame) m1,
      data ≠ 0#64 → hd ≠ 0#64 → 0 < sz.toNat → sz.toNat < 2 ^ 61 →
      hl.VecBuf Fr data revPtrs Fr1 →
      LkExpr.app fE aE = lkMkAppSpine hdE argEs →
      (hlenE : argEs.length = sz.toNat) → (hlenP : revPtrs.length = sz.toNat) →
      LiveExprIn H hd hdE → HeapReach H (fun p => p = e) hd →
      (∀ (i : Nat) (hi : i < sz.toNat),
        LiveExprIn H (revPtrs[sz.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
        HeapReach H (fun p => p = e) (revPtrs[sz.toNat - 1 - i]'(by omega))) →
      invH H Fr1 Δ lps k m1 → cont data sz hd m1) :
    whnfCollectAppRevArgs Γc rt e cont m := by
  dsimp only [whnfCollectAppRevArgs]
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.getAppNumArgs_ok H Fr Δ lps k e (.app fE aE) m _ hm he fun n hn => ?_) (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  have hn0 : n ≠ 0#64 := by
    intro hz
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hz]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0; exact hna0 fE aE heq0.symm
  have hnpos : 0 < n.toNat := by
    have : n.toNat ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq hz); omega
  rw [ite_eq_right hn0]
  refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.u64VecAlloc_ok H Fr Δ lps k n m _ hm fun raw m2 hraw0 hrawOk => ?_) (by decide)
  dsimp only
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
  · rw [ite_eq_right hr0]
    obtain ⟨hnle, old, Fr1, holdLen, hbuf1, hm2⟩ := hrawOk hr0
    have hnlt : n.toNat < 2 ^ 61 := by have : 0x01000000 < 2 ^ 61 := (by decide); omega
    refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
      (hl.u64VecFillRev_ok H Fr Fr1 Δ lps k e (.app fE aE) raw n old m2 _ hbuf1 hm2 he hr0
        holdLen hnlt ⟨hdE0, argEs0, heq0, hlen0⟩ fun hd m3 hfill => ?_) (by decide)
    rcases hfill with ⟨hdE, argEs, revPtrs, Fr2, hlenE, hlenP, heq, hdHd, hrHd, hdenArgs,
      hbuf2, hm3⟩
    exact hOk raw n hd hdE argEs revPtrs Fr2 m3 hr0 (UnivTcWhnfDeepWpBase.liveExprIn_ne_zero hdHd)
      hnpos hnlt hbuf2 heq hlenE hlenP hdHd hrHd hdenArgs hm3

theorem wcVecFreeH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Fr1 Δ lps k data ptrs m cont}
    (hbuf : hl.VecBuf Fr data ptrs Fr1) (hm : invH H Fr1 Δ lps k m)
    (hc : ∀ m', invH H Fr Δ lps k m' → cont m') :
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) cont m :=
  UnivTcWhnfDeepWpBase.cCall_of_extSub hext
    (hl.u64VecFree_ok H Fr Fr1 Δ lps k data ptrs m _ hbuf hm hc) (by decide)

theorem wcTcFindCinfoH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k nm nmN m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hnm : LiveNameIn H nm nmN)
    (hc : ∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        lkenv.find? nmN = some ciV) → cont ci m') :
    whnfTcFindCinfo Γc tc nm cont m := by
  obtain ⟨envP, R1, R2, R3, R4, h1, h2, h3, h4⟩ := hl.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
    exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
      (hl.envFindRt_ok H S Fr Δ lps k envP nm nmN m _ hm hfp ⟨R4, h4⟩ henv hnm hc) (by decide)
  · rw [ite_eq_right henv]
    exact hc 0#64 H m (borrowStepH_refl_b S H) hm fun h => (h rfl).elim

theorem wcRecTcFindCinfoH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k nm nmN m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hnm : LiveNameIn H nm nmN)
    (hc : ∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        lkenv.find? nmN = some ciV) → cont ci m') :
    recTcFindCinfo Γc tc nm cont m :=
  wcTcFindCinfoH hext hl hm hfp hnm hc

theorem wcTcGetCinfoH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k nm nmN m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSnm : S nm) (hnm : LiveNameIn H nm nmN)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ ci ciV H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      LiveCInfoIn H' ci ciV → lkenv.find? nmN = some ciV → onOk ci m') :
    whnfTcGetCinfo Γc tc nm onErr onOk m := by
  refine wcTcFindCinfoH hext hl hm hfp hnm fun ci H1 m1 hbr1 hm1 hci => ?_
  by_cases hc0 : ci = 0#64
  · rw [ite_eq_left hc0]
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    exact wcFailH hext hl hm1 hfp1 (Or.inl rfl) (Or.inl rfl) (hfp1.2 nm hSnm)
      fun ec H2 m2 hbr2 hm2 => herr ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
  · rw [ite_eq_right hc0]
    obtain ⟨ciV, haci, _, hfind⟩ := hci hc0
    exact hok ci ciV H1 m1 hbr1 hm1 haci hfind

theorem wcNameEqH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k a b aN bN m cont} (hm : invH H Fr Δ lps k m)
    (ha : LiveNameIn H a aN) (hb : LiveNameIn H b bN)
    (hc : ∀ eq, (eq = true → aN = bN) → cont eq m) :
    whnfNameEq Γc pool a b cont m := by
  dsimp only [whnfNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hc true fun _ => liveNameIn_func (hl.inv_wf hm) ha hb
  · rw [ite_eq_right hab]
    exact UnivTcWhnfDeepWpBase.cCall_of_extSub hext
      (hl.nameEq_ok H Fr Δ lps k a b aN bN m _ hm ha hb fun r hr =>
        hc (decide (r ≠ 0#32)) fun h => hr (of_decide_eq_true h)) (by decide)

theorem wcRecNameEqH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k a b aN bN m cont} (hm : invH H Fr Δ lps k m)
    (ha : LiveNameIn H a aN) (hb : LiveNameIn H b bN)
    (hc : ∀ eq, (eq = true → aN = bN) → cont eq m) :
    recNameEq Γc pool a b cont m :=
  wcNameEqH hext hl hm ha hb hc

theorem wcRecIsInductConstH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H Fr Δ lps k iv ivV fn fnE m onNo onYes} (hm : invH H Fr Δ lps k m)
    (hiv : UnivTcWhnfDeepWpBase.LiveInductValIn H iv ivV) (hfn : LiveExprIn H fn fnE)
    (hno : onNo m) (hyes : ∀ us, fnE = .const ivV.toConstantVal.name us → onYes m) :
    recIsInductConst Γc tc iv fn onNo onYes m := by
  dsimp only [recIsInductConst]
  refine wcTagExprH hext hl hm hfn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]; exact hno
  · rw [ite_eq_right hft]
    obtain ⟨fnNmN, us, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wcGetConstNmH hext hl hm hfn fun fnNm hfnNm _ => ?_
    obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H Fr Δ lps k m hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    refine wcGetInductCValH hext hl hm hiv fun cval hcval _ => ?_
    refine UnivTcWhnfDeepWpBase.cCall_of_extSub hext
      (hl.cvalName_ok H Fr Δ lps k cval ivV.toConstantVal m _ hm hcval fun indNm hindNm _ => ?_)
      (by decide)
    refine wcRecNameEqH hext hl hm hfnNm hindNm fun eq heq => ?_
    cases eq
    · simp only [↓reduceIte]; exact hno
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact hyes us (by rw [heq rfl])

theorem wcRecIsDefEqExtH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k t s t' s' T m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hDefEq : ∀ {Q'}, invH H Fr Δ lps k m →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (res ≠ 2#32 → res ≠ 0#32 →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' T) →
        Q' (res, ()) m') →
      Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ b H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (b = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' T) → onOk b m') :
    recIsDefEqExt Γc tc t s onErr onOk m := by
  dsimp only [recIsDefEqExt]
  refine cCall_intro (hDefEq hm fun r H1 m1 hbr1 hm1 hr => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact wcErrCodeH hext hl hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H2 m2 hbr2 hm2 =>
      herr ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
  · rw [ite_eq_right hr2]
    exact hok (decide (r ≠ 0#32)) H1 m1 hbr1 hm1 fun hne => hr hr2 (of_decide_eq_true hne)

theorem wcRecIsPropExtH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k e m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hIsProp : ∀ {Q'}, invH H Fr Δ lps k m →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q' (res, ()) m') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ b H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onOk b m') :
    recIsPropExt Γc tc e onErr onOk m := by
  dsimp only [recIsPropExt]
  refine cCall_intro (hIsProp hm fun r H1 m1 hbr1 hm1 => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact wcErrCodeH hext hl hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H2 m2 hbr2 hm2 =>
      herr ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
  · rw [ite_eq_right hr2]; exact hok (decide (r ≠ 0#32)) H1 m1 hbr1 hm1

theorem wcRecInferExtH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k e eE m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hInf : ∀ {Q'}, invH H Fr Δ lps k m →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) → Q' (r, ()) m') →
      Γc "lk_tc_infer" t2 t1 (tc, e, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ r H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps k m' →
      TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r → onOk r m') :
    recInferExt Γc rt tc e onErr onOk m := by
  dsimp only [recInferExt]
  refine cCall_intro (hInf hm fun raw H1 m1 hbr1 hm1 hr => ?_)
  exact wcAdoptTcResH hext hl hfp hbr1 hm1 (fun hr0 => (hr hr0).1) herr
    fun hr0 => let ⟨hfr, hpost⟩ := hr hr0; hok raw H1 m1 hfr hm1 hpost

theorem wcRecWhnfMajorH {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr Δ lps k e flags e' T m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hWhnf : ∀ {Q'}, invH H Fr Δ lps k m →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' T) → Q' (r, ()) m') →
      Γc "lk_tc_whnf" t2 t1 (tc, e, ()) m Q' (fun _ _ _ _ => False))
    (hWhnfC : ∀ {cr' cp' Q'}, invH H Fr Δ lps k m →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' T) → Q' (r, ()) m') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, e, cr', cp', ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ r r' H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps k m' →
      denVOfHC InBound bud env oc lkenv lps v H' Δ r r' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' T → onOk r m') :
    recWhnfMajor Γc rt tc e flags onErr onOk m := by
  dsimp only [recWhnfMajor]
  by_cases hfl : (flags &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hfl]
    refine cCall_intro (hWhnfC hm fun raw H1 m1 hbr1 hm1 hr => ?_)
    exact wcAdoptTcResH hext hl hfp hbr1 hm1 (fun hr0 => (hr hr0).1) herr
      fun hr0 => let ⟨hfr, r', hden, hdeq⟩ := hr hr0; hok raw r' H1 m1 hfr hm1 hden hdeq
  · rw [ite_eq_right hfl]
    refine cCall_intro (hWhnf hm fun raw H1 m1 hbr1 hm1 hr => ?_)
    exact wcAdoptTcResH hext hl hfp hbr1 hm1 (fun hr0 => (hr hr0).1) herr
      fun hr0 => let ⟨hfr, r', hden, hdeq⟩ := hr hr0; hok raw r' H1 m1 hfr hm1 hden hdeq

/-- Framed `.sort` fast-path callee contract for `lk_tc_infer` (mirrors `rank2_lkInfer_sort_ltH`
in `UnivTcFullCicCore2.lean` so `to_cnstr_when_{K,structure}` handle `Sort 7` under `Sort 0..8`
with ZERO `hSortBound`!). -/
@[expose] def TcCalleeLkInferSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) →
      Q' (r, ()) m'') →
    Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed `.sort` fast-path callee contract for `lk_tc_whnf` (mirrors `whnf_sort_ok`). -/
@[expose] def TcCalleeLkWhnfSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x (.sort uE) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed `.sort` fast-path callee contract for `lk_tc_whnf_core`. -/
@[expose] def TcCalleeLkWhnfCoreSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x uE cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x (.sort uE) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_is_def_eq` matching `EngineWpRecursor.recIsDefEqExt`'s
exact tristate convention (`0#32 = false`, `2#32 = err`, any other code = `true`). -/
@[expose] def TcCalleeLkIsDefEqTriH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q'}, invH H0 Fr0 Δ' lps k m' →
    LiveFootprint H0 S0 → S0 t → S0 s → LiveExprIn H0 t tE → LiveExprIn H0 s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' sE →
    TrExprS env lkenv lps Δ' tE t' → TrExprS env lkenv lps Δ' sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ' tE sE t' s' T →
    (∀ res H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (res ≠ 2#32 → res ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx t' s' T) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Tristate return-domain witness for `lk_tc_is_def_eq` (always satisfied by `cWrapExpB`, which
only ever returns `0#32`, `1#32`, or `2#32`, bridging `TcCalleeLkIsDefEqH` to
`TcCalleeLkIsDefEqTriH` for `EngineWpRecursor.recIsDefEqExt`). -/
@[expose] def LkIsDefEqRet012H (tc : BitVec 64) (Γc : Env) : Prop :=
  ∀ {t s m Q X},
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m
      (fun (r, ()) m' => (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) → Q (r, ()) m') X →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q X

theorem tcCalleeLkIsDefEqTriH_of_ret012
    {Frame InBound bud env oc lkenv tc invH Γc k lps v}
    (hD : TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (h012 : LkIsDefEqRet012H tc Γc) :
    TcCalleeLkIsDefEqTriH Frame InBound bud env oc lkenv tc invH Γc k lps v := by
  intro H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q' hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS
    htrT htrS hpair hQ
  refine h012 (hD hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair
    fun res H1 m'' hbr hm1 hres hdom => hQ res H1 m'' hbr hm1 fun hr2 hr0 => ?_)
  rcases hdom with rfl | rfl | rfl
  · exact absurd rfl hr0
  · exact hres rfl
  · exact absurd rfl hr2

theorem lkStripMData_mkAppSpine_const_ne_sort (nm : LkName) (us : List LkLevel) :
    ∀ (args : List LkExpr) (uE : LkLevel),
      lkStripMData (lkMkAppSpine (.const nm us) args) ≠ .sort uE := by
  have go : ∀ (args : List LkExpr) (f : LkExpr), (∀ u, lkStripMData f ≠ .sort u) →
      ∀ u, lkStripMData (lkMkAppSpine f args) ≠ .sort u := by
    intro args; induction args with
    | nil => intro f hf; exact hf
    | cons a rest ih =>
      intro f _ u; exact ih (.app f a) (fun _ => by simp [lkStripMData]) u
  intro args uE; exact go args (.const nm us) (fun _ => by simp [lkStripMData]) uE

/-- Three-handle FIFO drop preserving the third fresh handle: given `r1` fresh over `S`,
`r2` fresh over `S1 = S ∪ {r1}`, and `r3` fresh over `S2 = S1 ∪ {r2}`, dropping `r1` while
protecting `S ∪ {r2, r3}` (`H3 → H4`) and then `r2` while protecting `S ∪ {r3}` (`H4 → H5`)
yields `FreshOwnedH H0 H5 S r3`! -/
theorem freshOwnedH_drop2_keep_third {H0 H1 H2 H3 H4 H5 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 r3 : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hwf4 : LkHeapWf H4) (hnd4 : LkHeapNoDanglingH H4)
    (hwf5 : LkHeapWf H5) (hnd5 : LkHeapNoDanglingH H5)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfr3 : FreshOwnedH H2 H3
      (HeapReach H2 (fun p => HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) r3)
    (hst4 : LkDecStep (HeapReach H3 (fun p => S p ∨ p = r2 ∨ p = r3)) r1 H3 H4)
    (hst5 : LkDecStep (HeapReach H4 (fun p => S p ∨ p = r3)) r2 H4 H5) :
    FreshOwnedH H0 H5 S r3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = r2)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have h1In1 : S1 r1 := TwoZoneReach.root (Or.inr rfl)
  have h2In2 : S2 r2 := TwoZoneReach.root (Or.inr rfl)
  have hle05 : LkHeapLeOn S H0 H5 :=
    LkHeapLeOn.trans hfr1.1.1 (LkHeapLeOn.trans
      (LkHeapLeOn.anti hSsub1 (LkHeapLeOn.trans hfr2.1.1 (LkHeapLeOn.anti hS1sub2 hfr3.1.1)))
      (LkHeapLeOn.trans (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1)
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst5.1)))
  have hcl3 := heapClosed_reach H3 (fun p => S p ∨ p = r2 ∨ p = r3)
  have hcl4 := heapClosed_reach H4 (fun p => S p ∨ p = r3)
  have hreachSub : ∀ {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}, HeapClosed H R2 →
      (∀ p, R1 p → R2 p) → ∀ q, HeapReach H R1 q → R2 q := fun hcl hsub _ hq => by
    induction hq with
    | root h => exact hsub _ h
    | step _ he ih => exact hcl _ _ ih he
  have hins : ∀ S0 hs1 hs2, LiveFootprint H0 S0 → (∀ p, S0 p → S p) →
      (∀ x ∈ hs1 ++ hs2, S x) → LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe H5 S0 (hs1 ++ r3 :: hs2) := by
    intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have h1 := hfr1.2.2 S0 [] (hs1 ++ hs2) hfpS0 hS0 hhs hSafe
    have hfpS01 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have h2 : LkHandlesSafe H2 S0 (r1 :: r2 :: (hs1 ++ hs2)) := by
      simpa only [List.cons_append, List.nil_append] using
        hfr2.2.2 S0 [r1] (hs1 ++ hs2) hfpS01 (fun _ hp => hSsub1 _ (hS0 _ hp))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact h1In1
            · exact hSsub1 x (hhs x hx')) h1
    have hfpS02 := liveFootprint_mono_on hfpS01
      (LkHeapLeOn.anti (fun _ hp => hSsub1 _ (hS0 _ hp)) hfr2.1.1)
    have h3 : LkHandlesSafe H3 S0 (r1 :: r2 :: (hs1 ++ r3 :: hs2)) := by
      simpa only [List.cons_append] using
        hfr3.2.2 S0 (r1 :: r2 :: hs1) hs2 hfpS02 (fun _ hp => hS1sub2 _ (hSsub1 _ (hS0 _ hp)))
          (fun x hx => by
            simp only [List.cons_append, List.mem_cons] at hx
            rcases hx with rfl | rfl | hx'
            · exact hS1sub2 _ h1In1
            · exact h2In2
            · exact hS1sub2 _ (hSsub1 x (hhs x hx'))) h2
    have h4 := (h3 H3 hwf3 hnd3 (LkHeapExt.refl H3)).2 H4 hwf4 hnd4
      ⟨LkHeapLeOn.anti (fun _ hq => hreachSub hcl3 (fun p hp => by
        rcases hp with h0p | ⟨x, hx, rfl⟩
        · exact TwoZoneReach.root (Or.inl (hS0 p h0p))
        · simp only [List.mem_cons, List.mem_append] at hx
          rcases hx with rfl | h1x | rfl | h2x
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · exact TwoZoneReach.root (Or.inl (hhs _ (List.mem_append_left _ h1x)))
          · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
          · exact TwoZoneReach.root (Or.inl (hhs _ (List.mem_append_right _ h2x)))) _ hq) hst4.1,
        hst4.2⟩
    exact (h4 H4 hwf4 hnd4 (LkHeapExt.refl H4)).2 H5 hwf5 hnd5
      ⟨LkHeapLeOn.anti (fun _ hq => hreachSub hcl4 (fun p hp => by
        rcases hp with h0p | ⟨x, hx, rfl⟩
        · exact TwoZoneReach.root (Or.inl (hS0 p h0p))
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1x | rfl | h2x
          · exact TwoZoneReach.root (Or.inl (hhs _ (List.mem_append_left _ h1x)))
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact TwoZoneReach.root (Or.inl (hhs _ (List.mem_append_right _ h2x)))) _ hq) hst5.1,
        hst5.2⟩
  refine ⟨⟨hle05, fun S0 hs hfpS0 hS0 hhs hSafe => ?_⟩, ?_, hins⟩
  · have h1 := hfr1.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
    have hfpS01 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have h2 : LkHandlesSafe H2 S0 (r1 :: r2 :: hs) := by
      simpa only [List.cons_append, List.nil_append] using
        hfr2.2.2 S0 [r1] hs hfpS01 (fun _ hp => hSsub1 _ (hS0 _ hp))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact h1In1
            · exact hSsub1 x (hhs x hx')) h1
    have hfpS02 := liveFootprint_mono_on hfpS01
      (LkHeapLeOn.anti (fun _ hp => hSsub1 _ (hS0 _ hp)) hfr2.1.1)
    have h3 := hfr3.1.2 S0 (r1 :: r2 :: hs) hfpS02 (fun _ hp => hS1sub2 _ (hSsub1 _ (hS0 _ hp)))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hS1sub2 _ h1In1
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact h2In2
          · exact hS1sub2 _ (hSsub1 x (hhs x hx2))) h2
    have h4 := (h3 H3 hwf3 hnd3 (LkHeapExt.refl H3)).2 H4 hwf4 hnd4
      ⟨LkHeapLeOn.anti (fun _ hq => hreachSub hcl3 (fun p hp => by
        rcases hp with h0p | ⟨x, hx, rfl⟩
        · exact TwoZoneReach.root (Or.inl (hS0 p h0p))
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · exact TwoZoneReach.root (Or.inl (hhs _ hx'))) _ hq) hst4.1, hst4.2⟩
    exact (h4 H4 hwf4 hnd4 (LkHeapExt.refl H4)).2 H5 hwf5 hnd5
      ⟨LkHeapLeOn.anti (fun _ hq => hreachSub hcl4 (fun p hp =>
        hp.elim (fun h => TwoZoneReach.root (Or.inl (hS0 p h)))
          fun ⟨x, hx, hpx⟩ => hpx ▸ TwoZoneReach.root (Or.inl (hhs x hx))) _ hq) hst5.1, hst5.2⟩
  · have hS5 := hins S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hS5 H5 hwf5 hnd5 (LkHeapExt.refl H5)).1

/-- Three-handle FIFO drop safety helper (`LkHandlesSafe H3 S [r1, r2, r3]`). -/
theorem handlesSafe3_of_fresh3 {H0 H1 H2 H3 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 r3 : BitVec 64} (hfp0 : LiveFootprint H0 S)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfr3 : FreshOwnedH H2 H3
      (HeapReach H2 (fun p => HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) r3) :
    LkHandlesSafe H3 S [r1, r2, r3] := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have h1 := lkHandlesSafe_singleton_of_fresh hfp0 hfr1
  have hfp1 := liveFootprint_mono_on hfp0 hfr1.1.1
  have h2 : LkHandlesSafe H2 S [r1, r2] := by
    simpa only [List.singleton_append] using hfr2.2.2 S [r1] [] hfp1 hSsub1
      (fun _ hx => by simp at hx; subst hx; exact TwoZoneReach.root (Or.inr rfl)) h1
  have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsub1 hfr2.1.1)
  simpa only [List.cons_append, List.nil_append] using hfr3.2.2 S [r1, r2] [] hfp2
    (fun _ hp => TwoZoneReach.root (Or.inl (hSsub1 _ hp)))
    (fun x hx => by
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact TwoZoneReach.root (Or.inl (TwoZoneReach.root (Or.inr rfl)))
      · exact TwoZoneReach.root (Or.inr rfl)) h2

/-- Transparent optional-expression defeq postcondition abbreviation (definitionally identical to
`UnivTcFullCicCic2.TcLowerDeepInvH`'s `tExpOE` postconditions). -/
abbrev OptDefEqPostH {Frame : Type} (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (H : LkHeapMap) (S : BitVec 64 → Prop) (Fr : Frame) (k : Nat) (Δ : VLCtx)
    (lps : List LkName) (e' A : VExpr) (Q : Post tExpOE) : Prop :=
  ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
    (ok = true → hv = true → FreshOwnedH H H' S r ∧
      ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
    Q (ok, hv, r, err, ()) m'

/-- Transparent expression defeq postcondition abbreviation (definitionally identical to
`UnivTcFullCicCic2.TcLowerDeepInvH`'s `tExpE` postconditions). -/
abbrev ExpDefEqPostH {Frame : Type} (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (H : LkHeapMap) (S : BitVec 64 → Prop) (Fr : Frame) (k : Nat) (Δ : VLCtx)
    (lps : List LkName) (e' A : VExpr) (Q : Post tExpE) : Prop :=
  ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
    (ok = true → FreshOwnedH H H' S r ∧
      ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
    Q (ok, r, err, ()) m'

/-- Beta-safe `lean__tc_whnf_core` callee contract for `whnf_core_app_castB_betaSafe_wp`:
strengthens the standard `lean__tc_whnf_core` return by requiring that any returned lambda spine
`r' = VExpr.lams doms body'` genuinely β-reduces when applied to well-typed arguments (satisfied
trivially by real `whnf_core` reductions, avoiding the `IsDefEqCastB.proj_coherence_prop`
obstruction `obstruct_betaOneSoundCastB_unsat` at `Sort 0..8`!). -/
abbrev TcCalleeWhnfCoreBetaSafeH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (ok = true → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T ∧
          (∀ doms body' argVs A, r' = VExpr.lams doms body' → doms.length ≤ argVs.length →
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps r' argVs) A →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps r' argVs)
              (VExpr.apps (body'.instList (argVs.take doms.length))
                (argVs.drop doms.length)) A)) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprLC_mkAppSpine_inv
#assert_std3 lkExprLC_mkAppSpine
#assert_std3 lkExprLC_instantiateLParamsPure
#assert_std3 lkExprNoProj_instantiateLParamsPure
#assert_std3 trExprCohSub_app
#assert_std3 trExprCohSub_mkAppSpine_inv
#assert_std3 trExprCohSub_mkAppSpine
#assert_std3 trExprCohSub_proj_of_coh
#assert_std3 trExprSCohB_lam_body
#assert_std3 hasTypeCastB_apps_head
#assert_std3 hasTypeCastB_apps_arg
#assert_std3 isDefEqCastB_apps_head
#assert_std3 isDefEqCastB_binNat_congr
#assert_std3 BetaOneSoundCastB
#assert_std3 beta_one_of_lam_pi_inv
#assert_std3 isDefEqCastB_beta_many
#assert_std3 isDefEqCastB_beta_many_extra
#assert_std3 isDefEqCastB_lift_closed0
#assert_std3 NatOpsDefEqSoundCastB
#assert_std3 natOpsDefEqSoundCastB_of_13
#assert_std3 natOpsDefEqSoundCastB_empty
#assert_std3 isDefEqCastB_of_proofIrrel_nullary
#assert_std3 liveInductValIn_name_eq
#assert_std3 WhnfRecCicRulesCastB
#assert_std3 whnfRecCicRulesCastB_empty
#assert_std3 borrowStepH_refl_b
#assert_std3 liveFootprint_extend_b
#assert_std3 liveFootprint_extend2_b
#assert_std3 Consuming2To1H
#assert_std3 consuming2To1H_comp_fresh2
#assert_std3 lkDecDropSafe_of_fresh2
#assert_std3 freshOwnedH_drop2_to_borrow
#assert_std3 WhnfCastBLowerCoreH
#assert_std3 WhnfCastBLowerExtH
#assert_std3 wcTagExprH
#assert_std3 wcTagLitH
#assert_std3 wcGetLitH
#assert_std3 wcGetLitNatH
#assert_std3 wcGetAppFnH
#assert_std3 wcGetAppArgH
#assert_std3 wcGetConstNmH
#assert_std3 wcGetConstLvlsH
#assert_std3 wcGetLamBodyH
#assert_std3 wcGetInductCValH
#assert_std3 wcFailH
#assert_std3 wcErrCodeH
#assert_std3 wcAdoptExprH
#assert_std3 wcAdoptTcResH
#assert_std3 wcAdoptTcOptResH
#assert_std3 wcRecDepthExitH
#assert_std3 wcNatDepthExitH
#assert_std3 wcNatDepthEnterH
#assert_std3 wcCollectArgsH
#assert_std3 wcCollectRevArgsH
#assert_std3 wcVecFreeH
#assert_std3 wcTcFindCinfoH
#assert_std3 wcRecTcFindCinfoH
#assert_std3 wcTcGetCinfoH
#assert_std3 wcNameEqH
#assert_std3 wcRecNameEqH
#assert_std3 wcRecIsInductConstH
#assert_std3 wcRecIsDefEqExtH
#assert_std3 wcRecIsPropExtH
#assert_std3 wcRecInferExtH
#assert_std3 wcRecWhnfMajorH
#assert_std3 TcCalleeLkInferSortH
#assert_std3 TcCalleeLkWhnfSortH
#assert_std3 TcCalleeLkWhnfCoreSortH
#assert_std3 TcCalleeLkIsDefEqTriH
#assert_std3 LkIsDefEqRet012H
#assert_std3 tcCalleeLkIsDefEqTriH_of_ret012
#assert_std3 lkStripMData_mkAppSpine_const_ne_sort
#assert_std3 freshOwnedH_drop2_keep_third
#assert_std3 handlesSafe3_of_fresh3
#assert_std3 OptDefEqPostH
#assert_std3 ExpDefEqPostH
#assert_std3 TcCalleeWhnfCoreBetaSafeH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
