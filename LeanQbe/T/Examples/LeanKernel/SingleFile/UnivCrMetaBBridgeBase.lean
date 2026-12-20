/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CrMetaBaseWfB` / `TrExprSB` → Compiled `LkExpr` TypeChecker Bridge: Base
(`SingleFile/UnivCrMetaBBridgeBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundational bridge linking
`MR 69`'s zero-residual `Sort 0..8` bounded translation `TrExprSB` and strengthening interface
`StrengthenLcUninhWfB` directly to compiled `LkExpr` TypeChecker verification:

1. **`TrExprSB` Structural Properties & Exact `TrExprCastB` Correspondence (`Sort 0..8`-Safe!):**
   - `TrExprSB.no_mvar`, `trExprSB_eq_of_noProj`, `trExprSB_levelsValid`,
     `trExprSB_bvr_le_entries`, `trExprSB_empty_bvr_zero`, `trExprSB_lkApps_iff`,
     `trExprSB_consistent_bounded`,
   - **`trExprSB_to_trExprCastB_noProj`** (unconditional embedding across all 10 non-`.proj`
     constructors including arbitrary nested `.letE`!),
   - **`trExprCastB_to_trExprSB_noProj_wf`** & **`trExprSB_iff_trExprCastB_noProj_wf`**: exact
     equivalence between `TrExprSB` and `TrExprCastB` on `CtxWfCastB` + `HasTypeCastB` under
     `GEnvModel` + `DefEqsSynInvB` (ZERO `hStr2` residual!).
2. **`TrExprSB` Context/Expression Translation & Substitution Laws (`pushLam`, `pushLet`,
   `instantiate`, `abstract`, `deadLet`, `ctxConv`, `instantiateLParamsRaw`):**
   - `trExprSB_liftN_pushLam_noProj`, `trExprSB_pushLet_unused_noProj`,
     `trExprSB_ctxConv_head_noProj`, `trExprSB_ctxConv_head_castB_wf`,
   - **`trExprSB_instantiate1_lam_noProj`** & **`trExprSB_instantiate1_let_noProj`** (using
     13-rule bounded `HasTypeB` directly on `.letE` bindings — matching `lk_tc_infer_let`!),
   - **`trExprSB_instantiateRev_fvars`**, **`trExprSB_abstract_fvars`**,
     **`trExprSB_lowerLooseBVars_deadLet`** (ALL 11 constructors including `.letE` and `.proj`!),
     and `trExprSB_instantiateLParamsRaw_noProj`.
3. **`LiveVLCtxChainWfCastB` → `CtxWfCastB` + `CtxWfB` + `TrExprSB` & `SfStrictTcInvH` Bridges:**
   - **`liveVLCtxChainWfCastB_to_ctxWfCastB`** (unconditional!) &
     `liveVLCtxChainWfCastB_to_ctxWfB`,
   - `LiveVLCtxChainWfSB` + `liveVLCtxChainWfSB_to_ctxWfB` +
     `liveVLCtxChainWfCastB_to_sb_noLetProj` + `liveVLCtxChainWfCastB_to_sb_withLet`,
   - `sfStrictTcInvHAt_to_ctxWfCastB`, `sfStrictTcInvH_to_ctxWfCastB`,
     `sfStrictTcInvH_to_ctxWfB` (direct projection from `UnivTcStrictBridgeBase.SfStrictTcInvH`!).
4. **Lifting `StrengthenLcUninhWfB` (`MR 69`, ZERO `hStr2` Residual!) to Compiled `infer_lam` /
   `infer_forall` / `infer_let`:**
   - `strengthenLcUninhWfB_drop_lam_body`, `strengthenLcUninhWfB_drop_fvar_lam`,
     `strengthenLcUninhWfB_drop_let_dead`, `strengthenLcUninhWfB_drop_outer_lam_let`,
     and `strengthenLcUninhWfB_trExprCastB`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeBase

open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj trExprS_eq_of_noProj)
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC TrExprCohSub)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds

open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCrMetaBBridgeBase leaked arch imports: {arch.toList}"

/-! ## Private `VLCtx` & `trLit` Helpers -/

private theorem vExpr_liftN_trLitB (U : Nat) (n k : Nat) (l : LkLiteral) :
    (trLit l).liftN n k = trLit l := by
  have hcl : (trLit l).ClosedN 0 := by
    cases l with
    | natVal m =>
      induction m with
      | zero => trivial
      | succ _ ih => exact ⟨trivial, ih⟩
    | strVal bs => exact (trStrLit_wf U 0 bs).2
  exact VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hcl)

private theorem vExpr_inst_trLitB (U : Nat) (a' : VExpr) (k : Nat) (l : LkLiteral) :
    (trLit l).inst a' k = trLit l := by
  have hcl : (trLit l).ClosedN 0 := by
    cases l with
    | natVal m =>
      induction m with
      | zero => trivial
      | succ _ ih => exact ⟨trivial, ih⟩
    | strVal bs => exact (trStrLit_wf U 0 bs).2
  exact VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hcl)

private theorem vExpr_instL_trNatLitB (ls : List VLevel) :
    ∀ m : Nat, (trNatLit m).instL ls = trNatLit m
  | 0 => rfl
  | m + 1 => by simp [trNatLit, vNatSucc, VExpr.instL, vExpr_instL_trNatLitB ls m]

private theorem vExpr_instL_trLitB (ls : List VLevel) (l : LkLiteral) :
    (trLit l).instL ls = trLit l := by
  cases l with
  | natVal m => exact vExpr_instL_trNatLitB ls m
  | strVal bs =>
    have hfold : ∀ (cps : List Nat) (acc : VExpr), acc.instL ls = acc →
        (cps.foldr (fun cp a =>
          VExpr.app (VExpr.app (VExpr.app (.const vNameListCons [.zero]) (.const vNameChar []))
            (VExpr.app (.const vNameCharOfNat []) (trNatLit cp))) a) acc).instL ls =
        cps.foldr (fun cp a =>
          VExpr.app (VExpr.app (VExpr.app (.const vNameListCons [.zero]) (.const vNameChar []))
            (VExpr.app (.const vNameCharOfNat []) (trNatLit cp))) a) acc := by
      intro cps acc hacc; induction cps with
      | nil => exact hacc
      | cons cp rest ih =>
        simp [List.foldr_cons, VExpr.instL, VLevel.inst, vExpr_instL_trNatLitB, ih]
    simp only [trLit, trStrLit, VExpr.instL, List.map_nil]
    exact congrArg (VExpr.app (.const vNameStringOfList [])) (hfold _ _ rfl)

private def vLCtxLiftEntriesB (n : Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.liftN n (vlamCount rest))) :: vLCtxLiftEntriesB n rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.liftN n (vlamCount rest)) (val.liftN n (vlamCount rest))) ::
      vLCtxLiftEntriesB n rest

private theorem vLCtxLiftEntriesB_len (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxLiftEntriesB n es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxLiftEntriesB, ih]

private theorem vLCtxLiftEntriesB_vlam (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxLiftEntriesB n es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxLiftEntriesB, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem vLCtxLiftEntriesB_none (n : Nat) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxLiftEntriesB n es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem ctxLift_vLCtxLiftEntriesB (esPre esMid esTail : List (Option LkName × VLocalDecl)) :
    CtxLift (vlamCount esPre) (vlamCount esMid)
      (vLCtxToVCtx (esPre ++ esTail))
      (vLCtxToVCtx (vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxLiftEntriesB,
      vLCtxToVCtx_append]
    exact CtxLift.zero rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxLiftEntriesB]
      exact CtxLift.succ ih
    | vlet _ _ =>
      simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxLiftEntriesB]; exact ih

private theorem vLCtxLookupBVar_lift_preB (n : Nat)
    (esPre es1 es2 : List (Option LkName × VLocalDecl))
    {i : Nat} (hlt : i < esPre.length) {e' : VExpr}
    (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntriesB n esPre ++ es2) i = some (e'.liftN n (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntriesB, vLCtxLookupBVar, VExpr.liftN, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxLiftEntriesB, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact (VExpr.liftN_liftN_comm r 1 n 0 (vlamCount rest) (Nat.zero_le _)).symm
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntriesB, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxLiftEntriesB, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem vLCtxLookupBVar_lift_insertB
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar (esPre ++ esTail) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid ++ esTail)
      (if esPre.length ≤ i then i + esMid.length else i) =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  by_cases hle : esPre.length ≤ i
  · rw [ite_eq_left hle]
    rw [show i = esPre.length + (i - esPre.length) by omega,
      vLCtxLookupBVar_skip_prefix esPre] at h
    cases hm : vLCtxLookupBVar esTail (i - esPre.length) with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have hidx : i + esMid.length =
          (vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid).length + (i - esPre.length) := by
        simp [vLCtxLiftEntriesB_len]; omega
      rw [hidx, vLCtxLookupBVar_skip_prefix, hm, Option.map_some, Option.some.injEq]
      have hvc : vlamCount (vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid) =
          vlamCount esPre + vlamCount esMid := by
        simp only [vlamCount, vLCtxToVCtx_append, List.length_append]
        have hv := vLCtxLiftEntriesB_vlam (vlamCount esMid) esPre
        simp only [vlamCount] at hv; rw [hv]
      rw [hvc, VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega)]
  · rw [ite_eq_right hle, List.append_assoc]
    exact vLCtxLookupBVar_lift_preB (vlamCount esMid) esPre esTail (esMid ++ esTail) (by omega) h

private theorem vLCtxLookupFVar_skip_disjB (esMid esTail : List (Option LkName × VLocalDecl))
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

private theorem vLCtxLookupFVar_lift_insertB
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (id : LkName) {e' : VExpr}
    (hnone : ∀ y ∈ esPre, y.1 = none) (hfresh : ∀ entry ∈ esMid, entry.1 ≠ some id)
    (h : vLCtxLookupFVar (esPre ++ esTail) id = some e') :
    vLCtxLookupFVar (vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid ++ esTail) id =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  rw [vLCtxLookupFVar_skip_none_prefix esPre esTail hnone] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [List.append_assoc, vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxLiftEntriesB_none _ hnone),
      vLCtxLookupFVar_skip_disjB esMid esTail id hfresh, hm, Option.map_some, Option.map_some,
      Option.some.injEq, vLCtxLiftEntriesB_vlam, VExpr.liftN_liftN_same,
      VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega), Nat.add_comm]

private def vLCtxInstEntriesB (a' : VExpr) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.inst a' (vlamCount rest))) :: vLCtxInstEntriesB a' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.inst a' (vlamCount rest)) (val.inst a' (vlamCount rest))) ::
      vLCtxInstEntriesB a' rest

private theorem vLCtxInstEntriesB_len (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxInstEntriesB a' es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxInstEntriesB, ih]

private theorem vLCtxInstEntriesB_vlam (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxInstEntriesB a' es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxInstEntriesB, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem vLCtxInstEntriesB_none (a' : VExpr) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxInstEntriesB a' es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem ctxSubstB_vLCtxInstEntriesB {InBound bud env U v a' A'}
    (esPre esTail : List (Option LkName × VLocalDecl))
    (ha : HasTypeB InBound bud env U v (vLCtxToVCtx esTail) a' A') :
    CtxSubstB InBound bud env U v a' A' (vlamCount esPre)
      (vLCtxToVCtx (esPre ++ (none, .vlam A') :: esTail))
      (vLCtxToVCtx (vLCtxInstEntriesB a' esPre ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxInstEntriesB]
    exact CtxSubstB.zero ha
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxInstEntriesB]
      exact CtxSubstB.succ ih
    | vlet _ _ =>
      simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxInstEntriesB]; exact ih

private theorem vLCtxLookupBVar_inst_preB (a' : VExpr)
    (esPre es1 es2 : List (Option LkName × VLocalDecl)) {i : Nat} (hlt : i < esPre.length)
    {e' : VExpr} (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxInstEntriesB a' esPre ++ es2) i =
      some (e'.inst a' (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntriesB, vLCtxLookupBVar, VExpr.inst, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxInstEntriesB, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact VExpr.liftN_inst_ge r a' 1 0 (vlamCount rest) (Nat.zero_le _)
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntriesB, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxInstEntriesB, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem lkExprFVarsDisj_nilB (e : LkExpr) : LkExprFVarsDisj [] e := by
  induction e with
  | fvar _ => intro _ hm; cases hm
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private theorem lkExprFVarsDisj_cons_noneB {d : VLocalDecl}
    {es : List (Option LkName × VLocalDecl)} {e : LkExpr} (h : LkExprFVarsDisj es e) :
    LkExprFVarsDisj ((none, d) :: es) e := by
  induction e with
  | fvar _ =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · intro hc; cases hc
    · exact h x hx'
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih h
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private def vLCtxMapInstLB (us' : List VLevel) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest => (fv?, .vlam (ty.instL us')) :: vLCtxMapInstLB us' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.instL us') (val.instL us')) :: vLCtxMapInstLB us' rest

private theorem vLCtxToVCtx_mapInstLB (us' : List VLevel)
    (es : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (vLCtxMapInstLB us' es) = (vLCtxToVCtx es).map (VExpr.instL us') := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxMapInstLB, vLCtxToVCtx, ih]

private theorem vLCtxLookupBVar_mapInstLB_append (us' : List VLevel)
    (es0 esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar es0 i = some e') :
    vLCtxLookupBVar (vLCtxMapInstLB us' es0 ++ esTail) i = some (e'.instL us') := by
  induction es0 generalizing i e' with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstLB, vLCtxLookupBVar, VExpr.instL]
      | succ j =>
        simp only [vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar rest j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp [vLCtxMapInstLB, vLCtxLookupBVar, ih j r hm, VExpr.instL_liftN]
    | vlet _ _ =>
      cases i with
      | zero => simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstLB, vLCtxLookupBVar]
      | succ j => simp only [vLCtxLookupBVar] at h; exact ih j e' h

private theorem vLookup_append_tail {Γ Γtail : List VExpr} {i : Nat} {A : VExpr}
    (hl : VLookup Γ i A) : VLookup (Γ ++ Γtail) i A := by
  induction hl with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

private theorem isDefEqB_append_tail {InBound bud env U v Γ Γtail e1 e2 A}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqB InBound bud env U v (Γ ++ Γtail) e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar (vLookup_append_tail hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF hB ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF hB1 hB2 ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq hB ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta hB ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta hB ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem vLevel_eval_inst_b (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_b v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_b v ls a, vLevel_eval_inst_b v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

public section

/-! ## 1. `TrExprSB` Structural Properties & Exact `TrExprCastB` Correspondence -/

theorem TrExprSB.no_mvar {InBound bud env lkenv lps v Δ id e'} :
    ¬ TrExprSB InBound bud env lkenv lps v Δ (.mvar id) e' := fun h => by cases h

theorem trExprSB_eq_of_noProj {InBound bud env lkenv lps v Δ e e1 e2}
    (hnp : lkExprNoProj e)
    (h1 : TrExprSB InBound bud env lkenv lps v Δ e e1)
    (h2 : TrExprSB InBound bud env lkenv lps v Δ e e2) : e1 = e2 :=
  trExprS_eq_of_noProj hnp h1.to_trExprS h2.to_trExprS

theorem trExprSB_levelsValid {InBound bud env lkenv ps v Δ e e'}
    (h : TrExprSB InBound bud env lkenv ps v Δ e e') : LkExprLevelsValid ps e := by
  induction h with
  | sort hu => exact ⟨_, hu⟩
  | const hus => exact ⟨_, hus⟩
  | app _ _ ihf iha | lam _ _ ihf iha | forallE _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih | proj _ _ _ ih => exact ih
  | bvar _ | fvar _ | lit => trivial

theorem trExprSB_bvr_le_entries {InBound bud env lkenv lps v Δ e e'}
    (h : TrExprSB InBound bud env lkenv lps v Δ e e') :
    e.structLooseBVarRange ≤ Δ.entries.length := by
  induction h with
  | bvar hlu => exact vLCtxLookupBVar_lt hlu
  | fvar _ | sort _ | const _ | lit => exact Nat.zero_le _
  | app _ _ ih1 ih2 => exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLam, List.length_cons] at ih2; exact ⟨ih1, by omega⟩
  | letE _ _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLet, List.length_cons] at ih3; exact ⟨⟨ih1, ih2⟩, by omega⟩
  | mdata _ ih | proj _ _ _ ih => exact ih

theorem trExprSB_empty_bvr_zero {InBound bud env lkenv lps v e e'}
    (h : TrExprSB InBound bud env lkenv lps v .empty e e') :
    e.structLooseBVarRange = 0 :=
  Nat.le_zero.mp (trExprSB_bvr_le_entries h)

theorem trExprSB_lkApps_iff {InBound bud env lkenv lps v Δ}
    {f : LkExpr} {args : List LkExpr} {e' : VExpr} :
    TrExprSB InBound bud env lkenv lps v Δ (lkApps f args) e' ↔
      ∃ f' args', TrExprSB InBound bud env lkenv lps v Δ f f' ∧
        UnivTcInferCoreWpBase.ListRel (TrExprSB InBound bud env lkenv lps v Δ) args args' ∧
        e' = VExpr.apps f' args' := by
  induction args generalizing f with
  | nil =>
    constructor
    · intro h; exact ⟨e', [], h, .nil, rfl⟩
    · rintro ⟨_, _, hf, hfa, rfl⟩; cases hfa; exact hf
  | cons a rest ih =>
    simp only [lkApps, List.foldl_cons]
    constructor
    · intro h
      obtain ⟨fa', rest', hfa, hrel, rfl⟩ := ih.mp h
      cases hfa with
      | app hf ha => exact ⟨_, _ :: rest', hf, .cons ha hrel, rfl⟩
    · rintro ⟨f', args', hf, hrel, rfl⟩
      cases hrel with
      | cons ha hrest => exact ih.mpr ⟨.app f' _, _, .app hf ha, hrest, rfl⟩

/-- Unconditional `Sort 0..8` consistency for `TrExprSB` under headroom-7 `WFStd3CastB7` (`0`
`OmegaInaccessible`, `<= std3`)! -/
theorem trExprSB_consistent_bounded7 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwf : WFStd3CastB7 budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprSB InBound8 bud env lkenv [] (fun _ => 0) .empty e t ∧
      HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩; exact wfStd3CastB7_consistent hwf hFalse ⟨t, ht⟩

/-- **Unconditional Embedding `TrExprSB → TrExprCastB` (ALL 10 Non-`.proj` Constructors Including
Arbitrary Nested `.letE`, ZERO `CtxWf`/`GEnvModel`!)** -/
theorem trExprSB_to_trExprCastB_noProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hnp : lkExprNoProj e) (h : TrExprSB InBound bud env lkenv lps v Δ e e') :
    TrExprCastB InBound bud env oc lkenv lps v Δ e e' := by
  revert hnp
  induction h with
  | bvar hlu => intro _; exact .bvar hlu
  | fvar hlu => intro _; exact .fvar hlu
  | sort hu => intro _; exact .sort hu
  | const hus => intro _; exact .const hus
  | app _ _ ihf iha => intro hnp; exact .app (ihf hnp.1) (iha hnp.2)
  | lam _ _ iht ihb => intro hnp; exact .lam (iht hnp.1) (ihb hnp.2)
  | forallE _ _ iht ihb => intro hnp; exact .forallE (iht hnp.1) (ihb hnp.2)
  | letE _ _ hBu hTy hVal _ iht ihv ihb =>
    intro hnp
    exact .letE (iht hnp.1) (ihv hnp.2.1) hBu (isDefEqB_to_isDefEqCastB hTy)
      (isDefEqB_to_isDefEqCastB hVal) (ihb hnp.2.2)
  | lit => intro _; exact .lit
  | mdata _ ih => intro hnp; exact .mdata (ih hnp)
  | proj _ _ _ => intro hnp; exact False.elim hnp

/-- **Zero-Residual Reverse Bridge `TrExprCastB → TrExprSB` (`Sort 0..8`-Safe, ALL 10 Non-`.proj`
Constructors Including Arbitrary Nested `.letE`!)**:
on any well-formed context `CtxWfCastB` + typed term `HasTypeCastB`, `GEnvModel` + `DefEqsSynInvB`
upgrades every `.letE` binding from 16-rule `HasTypeCastB` into 13-rule bounded `HasTypeB`! -/
theorem trExprCastB_to_trExprSB_noProj_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {lps : List LkName} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel H bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Δ : VLCtx} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hnp : lkExprNoProj e)
    (htr : TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T) :
    TrExprSB InBound bud env lkenv lps v Δ e e' := by
  have hWfB := ctxWfCastB_to_ctxWfB H bud env lps.length v hcl hvPos hM hSyn hWf
  obtain ⟨T1, hTB, _⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env lps.length v hcl hvPos hM hSyn hWf hT).hasTypeB_l
  have hAux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0 x x' →
      lkExprNoProj x →
      CtxWfB InBound bud env lps.length v Δ0.toVCtx →
      ∀ {Tx : VExpr}, HasTypeB InBound bud env lps.length v Δ0.toVCtx x' Tx →
      TrExprSB InBound bud env lkenv lps v Δ0 x x' := by
    intro Δ0 x x' hx; induction hx with
    | bvar hlu => intro _ _ _ _; exact .bvar hlu
    | fvar hlu => intro _ _ _ _; exact .fvar hlu
    | sort hu => intro _ _ _ _; exact .sort hu
    | const hus => intro _ _ _ _; exact .const hus
    | app _ _ ihf iha =>
      intro hnpX hW Tx hTx
      obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW
      obtain ⟨_, _, hf', ha', _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env lps.length v hcl hvPos hM hSyn hTx hS.to_envRel).1
          _ _ rfl
      exact .app (ihf hnpX.1 hW hf') (iha hnpX.2 hW ha')
    | lam _ _ iht ihb =>
      intro hnpX hW Tx hTx
      obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW
      obtain ⟨u, B', _, hBu, hD', hb', _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env lps.length v hcl hvPos hM hSyn hTx hS.to_envRel).2.2.1
          _ _ rfl
      exact .lam (iht hnpX.1 hW hD') (ihb hnpX.2 (.cons hW hBu hD') hb')
    | forallE _ _ iht ihb =>
      intro hnpX hW Tx hTx
      obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW
      obtain ⟨u, w, _, _, hBu, _, hA', hB', _⟩ :=
        (isDefEqB_sem_type_inv H bud env lps.length v hcl hvPos hM hSyn hTx
          hS.to_envRel).1.2.2.2.2.2 _ _ rfl
      exact .forallE (iht hnpX.1 hW hA') (ihb hnpX.2 (.cons hW hBu hA') hB')
    | letE _ _ hBu hTy hVal _ iht ihv ihb =>
      intro hnpX hW Tx hTx
      have hTyTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB H bud env lps.length v hcl hvPos
        hM hSyn hTy hW
      obtain ⟨u1, _, heq1, hTyB⟩ := (hTyTop.to_tyEqGen_sort hcl).hasType_l
      have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
      have hValTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB H bud env lps.length v hcl hvPos
        hM hSyn hVal hW
      have hValB :=
        hValTop.to_isDefEqB_of_hasTypeB H bud env lps.length v hcl hvPos hM hSyn hW hBu1 hTyB
      exact .letE (iht hnpX.1 hW hTyB) (ihv hnpX.2.1 hW hValB) hBu1 hTyB hValB
        (ihb hnpX.2.2 hW hTx)
    | lit => intro _ _ _ _; exact .lit
    | mdata _ ih => intro hnpX hW Tx hTx; exact .mdata (ih hnpX hW hTx)
    | proj _ _ _ => intro hnpX _ _ _; exact False.elim hnpX
  exact hAux htr hnp hWfB hTB

/-- Exact `↔` correspondence between `TrExprSB` and `TrExprCastB` on `CtxWfCastB` + typed terms
across ALL 10 non-`.proj` constructors (including arbitrary nested `.letE`!). -/
theorem trExprSB_iff_trExprCastB_noProj_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {lps : List LkName} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel H bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Δ : VLCtx} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hnp : lkExprNoProj e)
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T) :
    TrExprSB InBound bud env lkenv lps v Δ e e' ↔
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e' :=
  ⟨trExprSB_to_trExprCastB_noProj hnp,
   fun h => trExprCastB_to_trExprSB_noProj_wf H hcl hvPos hM hSyn hWf hnp h hT⟩

/-! ## 2. `TrExprSB` Under `pushLam`, `pushLet`, `ctxConv`, `instantiate`, `abstract` -/

private theorem trExprSB_liftLooseBVars_aux {InBound bud env lkenv lps v}
    (hcl : env.Closed) {esMid : List (Option LkName × VLocalDecl)}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprSB InBound bud env lkenv lps v Δ e e') :
    lkExprNoProj e →
    ∀ (esPre esTail : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ esTail⟩ → LkExprFVarsDisj esMid e →
      TrExprSB InBound bud env lkenv lps v
        ⟨vLCtxLiftEntriesB (vlamCount esMid) esPre ++ esMid ++ esTail⟩
        (e.liftLooseBVarsPure esPre.length esMid.length)
        (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro _ esPre esTail _ hΔ _; subst hΔ; unfold LkExpr.liftLooseBVarsPure
    by_cases h0 : esMid.length = 0
    · rw [ite_eq_left h0]; have hnil := List.eq_nil_of_length_eq_zero h0; subst hnil
      simpa using TrExprSB.bvar (vLCtxLookupBVar_lift_insertB esPre [] esTail i _ hlu)
    · rw [ite_eq_right h0]; dsimp only
      have h1 := vLCtxLookupBVar_lift_insertB esPre esMid esTail i _ hlu
      by_cases hle : esPre.length ≤ i
      · rw [ite_eq_left hle] at h1 ⊢; exact .bvar h1
      · rw [ite_eq_right hle] at h1 ⊢; exact .bvar h1
  | fvar hlu =>
    intro _ esPre esTail hnone hΔ hdisj; subst hΔ
    have hlf := vLCtxLookupFVar_lift_insertB esPre esMid esTail _ hnone hdisj hlu
    unfold LkExpr.liftLooseBVarsPure; split <;> exact .fvar hlf
  | sort hu => intro _ _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .sort hu
  | const hus => intro _ _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .const hus
  | app _ _ ihf iha =>
    intro hnp esPre esTail hnone hΔ hdisj; rw [liftB_app]
    exact .app (ihf hnp.1 esPre esTail hnone hΔ hdisj.1) (iha hnp.2 esPre esTail hnone hΔ hdisj.2)
  | lam _ _ iht ihb =>
    intro hnp esPre esTail hnone hΔ hdisj; rw [liftB_lam]
    exact .lam (iht hnp.1 esPre esTail hnone hΔ hdisj.1)
      (ihb hnp.2 ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | forallE _ _ iht ihb =>
    intro hnp esPre esTail hnone hΔ hdisj; rw [liftB_forallE]
    exact .forallE (iht hnp.1 esPre esTail hnone hΔ hdisj.1)
      (ihb hnp.2 ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro hnp esPre esTail hnone hΔ hdisj; subst hΔ; rw [liftB_letE]
    have hl := ctxLift_vLCtxLiftEntriesB esPre esMid esTail
    exact .letE (iht hnp.1 esPre esTail hnone rfl hdisj.1)
      (ihv hnp.2.1 esPre esTail hnone rfl hdisj.2.1) hBu
      (CallSafeAdequacy.IsDefEqB.liftN hcl hl htyT)
      (CallSafeAdequacy.IsDefEqB.liftN hcl hl hvalT)
      (ihb hnp.2.2 ((none, .vlet _ _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y)) rfl hdisj.2.2)
  | lit =>
    intro _ _ _ _ _ _; rw [vExpr_liftN_trLitB lps.length]
    unfold LkExpr.liftLooseBVarsPure; split <;> exact .lit
  | mdata _ ih =>
    intro hnp esPre esTail hnone hΔ hdisj; rw [liftB_mdata]
    exact .mdata (ih hnp esPre esTail hnone hΔ hdisj)
  | proj _ _ _ => intro hnp _ _ _ _ _; exact False.elim hnp

/-- Pushing a fresh/anonymous `pushLam onm A` binder preserves `TrExprSB` (with `liftN 1 0` on
`VExpr` and `liftLooseBVarsPure 0 1` on `LkExpr`) using `IsDefEqB.liftN` on `.letE`! -/
theorem trExprSB_liftN_pushLam_noProj {InBound bud env lkenv lps v Δ}
    {onm : Option LkName} {A e' : VExpr} {e : LkExpr}
    (hcl : env.Closed) (hnp : lkExprNoProj e)
    (hdisj : LkExprFVarsDisj [(onm, .vlam A)] e)
    (htr : TrExprSB InBound bud env lkenv lps v Δ e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A)
      (e.liftLooseBVarsPure 0 1) (e'.liftN 1 0) := by
  have h1 := trExprSB_liftLooseBVars_aux hcl (esMid := [(onm, .vlam A)]) htr hnp [] Δ.entries
    (fun _ h => nomatch h) (by cases Δ; rfl) hdisj
  simpa [vLCtxLiftEntriesB, vlamCount, vLCtxToVCtx, VLCtx.pushLam] using h1

/-- Pushing a fresh/anonymous `pushLet onm ty' val'` binder preserves `TrExprSB` (`VExpr` unchanged,
`LkExpr` lifted by 1) using `IsDefEqB.liftN`! -/
theorem trExprSB_pushLet_unused_noProj {InBound bud env lkenv lps v Δ}
    {onm : Option LkName} {ty' val' e' : VExpr} {e : LkExpr}
    (hcl : env.Closed) (hnp : lkExprNoProj e)
    (hdisj : LkExprFVarsDisj [(onm, .vlet ty' val')] e)
    (htr : TrExprSB InBound bud env lkenv lps v Δ e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLet onm ty' val')
      (e.liftLooseBVarsPure 0 1) e' := by
  have h1 := trExprSB_liftLooseBVars_aux hcl (esMid := [(onm, .vlet ty' val')]) htr hnp [] Δ.entries
    (fun _ h => nomatch h) (by cases Δ; rfl) hdisj
  simpa [vLCtxLiftEntriesB, vlamCount, vLCtxToVCtx, VLCtx.pushLet, VExpr.liftN_zero] using h1

/-- Zero-`CtxWf` head-binder context conversion for `TrExprSB` from 13-rule `IsDefEqB`: preserves
the EXACT SAME `VExpr` `e'` across all 10 non-`.proj` constructors (including arbitrary nested
`.letE`!) via `isDefEqB_ctxConv_prefix_noWf`! -/
private theorem trExprSB_ctxConv_head_aux {InBound bud env lkenv lps v} {Δ : VLCtx}
    {onm : Option LkName} {A1 A2 e' : VExpr} {e : LkExpr}
    (hConv : ∀ {pre : List VExpr} {x1 x2 T : VExpr},
      IsDefEqB InBound bud env lps.length v (pre ++ A1 :: Δ.toVCtx) x1 x2 T →
      IsDefEqB InBound bud env lps.length v (pre ++ A2 :: Δ.toVCtx) x1 x2 T)
    (hnp : lkExprNoProj e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A1) e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A2) e e' := by
  have hBVarEq : ∀ (pre : List (Option LkName × VLocalDecl)) (i : Nat),
      vLCtxLookupBVar (pre ++ (onm, .vlam A1) :: Δ.entries) i =
        vLCtxLookupBVar (pre ++ (onm, .vlam A2) :: Δ.entries) i := fun pre => by
    induction pre with
    | nil =>
      intro i; cases i <;> simp [vLCtxLookupBVar]
    | cons p rs ih =>
      intro i; rcases p with ⟨_, d⟩; cases d <;> cases i <;> simp [vLCtxLookupBVar, ih]
  have hFVarEq : ∀ (pre : List (Option LkName × VLocalDecl)) (id : LkName),
      vLCtxLookupFVar (pre ++ (onm, .vlam A1) :: Δ.entries) id =
        vLCtxLookupFVar (pre ++ (onm, .vlam A2) :: Δ.entries) id := fun pre id => by
    induction pre with
    | nil =>
      cases onm <;> simp [vLCtxLookupFVar]
    | cons p rs ih =>
      rcases p with ⟨fv?, d⟩; cases fv? <;> cases d <;> simp [vLCtxLookupFVar, ih]
  have hAux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ0 x x' → lkExprNoProj x →
      ∀ (pre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨pre ++ (onm, .vlam A1) :: Δ.entries⟩ →
        TrExprSB InBound bud env lkenv lps v ⟨pre ++ (onm, .vlam A2) :: Δ.entries⟩ x x' := by
    intro Δ0 x x' hx; induction hx with
    | bvar hlu =>
      intro _ pre hEq; subst hEq; rw [VLCtx.lookupBVar, hBVarEq] at hlu; exact .bvar hlu
    | fvar hlu =>
      intro _ pre hEq; subst hEq; rw [VLCtx.lookupFVar, hFVarEq] at hlu; exact .fvar hlu
    | sort hu => intro _ _ _; exact .sort hu
    | const hus => intro _ _ _; exact .const hus
    | app _ _ ihf iha => intro hnpX pre hEq; exact .app (ihf hnpX.1 pre hEq) (iha hnpX.2 pre hEq)
    | lam _ _ iht ihb =>
      intro hnpX pre hEq
      exact .lam (iht hnpX.1 pre hEq) (ihb hnpX.2 ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | forallE _ _ iht ihb =>
      intro hnpX pre hEq
      exact .forallE (iht hnpX.1 pre hEq) (ihb hnpX.2 ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | letE _ _ hBu0 hTy hVal _ iht ihv ihb =>
      intro hnpX pre hEq; subst hEq
      exact .letE (iht hnpX.1 pre rfl) (ihv hnpX.2.1 pre rfl) hBu0
        (by
          simp only [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx] at hTy ⊢
          exact hConv hTy)
        (by
          simp only [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx] at hVal ⊢
          exact hConv hVal)
        (ihb hnpX.2.2 ((none, .vlet _ _) :: pre) rfl)
    | lit => intro _ _ _; exact .lit
    | mdata _ ih => intro hnpX pre hEq; exact .mdata (ih hnpX pre hEq)
    | proj _ _ _ => intro hnpX _ _; exact False.elim hnpX
  exact hAux htr hnp [] (by cases Δ; rfl)

theorem trExprSB_ctxConv_head_noProj {InBound bud env lkenv lps v} {Δ : VLCtx}
    {onm : Option LkName} {A1 A2 e' : VExpr} {u : VLevel} {e : LkExpr}
    (hcl : env.Closed) (hBu : InBound (u.eval v))
    (hAA : IsDefEqB InBound bud env lps.length v Δ.toVCtx A1 A2 (.sort u))
    (hnp : lkExprNoProj e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A1) e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A2) e e' :=
  trExprSB_ctxConv_head_aux (fun h => isDefEqB_ctxConv_prefix_noWf hcl hBu hAA h) hnp htr

/-- `CtxWfCastB`-guarded head-binder context conversion for `TrExprSB` directly from 16-rule
`IsDefEqCastB ... A1 A2 (.sort u)` under `GEnvModel` + `DefEqsSynInvB` (ZERO `hStr2` residual!). -/
theorem trExprSB_ctxConv_head_castB_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {lps : List LkName} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel H bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Δ : VLCtx} {onm : Option LkName} {A1 A2 e' : VExpr} {u : VLevel} {e : LkExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hBu : InBound (u.eval v))
    (hAA : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
      A1 A2 (.sort u))
    (hnp : lkExprNoProj e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A1) e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A2) e e' := by
  have hTop := isDefEqCastB_to_isDefEqTopB H bud env lps.length v hcl hvPos hM hSyn hWf hAA
  exact trExprSB_ctxConv_head_aux (fun h => (hTop.to_tyEqGen_sort hcl).ctxConv_prefix hcl hBu h)
    hnp htr

private theorem trExprSB_inst1_lam_aux {InBound bud env lkenv lps v}
    (hcl : env.Closed)
    {esTail : List (Option LkName × VLocalDecl)} {aE : LkExpr} {A' a' : VExpr}
    (hnpA : lkExprNoProj aE)
    (htrA : TrExprSB InBound bud env lkenv lps v ⟨esTail⟩ aE a')
    (haT : HasTypeB InBound bud env lps.length v (vLCtxToVCtx esTail) a' A')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprSB InBound bud env lkenv lps v Δ e e') :
    lkExprNoProj e →
    ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ (none, .vlam A') :: esTail⟩ →
      LkExprFVarsDisj (vLCtxInstEntriesB a' esPre) aE →
      TrExprSB InBound bud env lkenv lps v ⟨vLCtxInstEntriesB a' esPre ++ esTail⟩
        (e.instantiatePure esPre.length [aE] false) (e'.inst a' (vlamCount esPre)) := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro _ esPre _ hΔ hd; subst hΔ
    by_cases hlt : i < esPre.length
    · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
      exact .bvar (vLCtxLookupBVar_inst_preB a' esPre ((none, .vlam A') :: esTail) esTail hlt hlu)
    · by_cases heq : i = esPre.length
      · subst heq
        have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlam A') :: esTail) 0
        simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some, VExpr.liftN, Nat.zero_le,
          ↓reduceIte] at h0
        rw [VLCtx.lookupBVar, h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
        have hlift := trExprSB_liftLooseBVars_aux hcl (esMid := vLCtxInstEntriesB a' esPre)
          htrA hnpA [] esTail (fun _ hm => nomatch hm) rfl hd
        simp only [vLCtxLiftEntriesB, List.nil_append, List.length_nil, vlamCount, vLCtxToVCtx,
          vLCtxInstEntriesB_len] at hlift
        have hvc := vLCtxInstEntriesB_vlam a' esPre; simp only [vlamCount] at hvc; rw [hvc] at hlift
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
        have hi2 : i - 1 = (vLCtxInstEntriesB a' esPre).length + (i - 1 - esPre.length) := by
          rw [vLCtxInstEntriesB_len]; omega
        rw [VLCtx.lookupBVar, hi1, vLCtxLookupBVar_skip_prefix] at hlu
        simp only [vLCtxLookupBVar] at hlu
        cases hm : vLCtxLookupBVar esTail (i - 1 - esPre.length) with
        | none => rw [hm] at hlu; cases hlu
        | some r =>
          rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
          apply TrExprSB.bvar
          rw [VLCtx.lookupBVar, hi2, vLCtxLookupBVar_skip_prefix, hm, Option.map_some,
            Option.some.injEq, vLCtxInstEntriesB_vlam, VExpr.liftN_liftN_same, Nat.add_comm 1,
            VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre)
              (Nat.zero_le _) (by omega)]
  | @fvar _ id _ hlu =>
    intro _ esPre hn hΔ _; subst hΔ
    rw [VLCtx.lookupFVar, vLCtxLookupFVar_skip_none_prefix esPre _ hn] at hlu
    simp only [vLCtxLookupFVar] at hlu
    cases hm : vLCtxLookupFVar esTail id with
    | none => rw [hm] at hlu; cases hlu
    | some r =>
      rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      apply TrExprSB.fvar
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxInstEntriesB_none a' hn), hm,
        Option.map_some, Option.some.injEq, vLCtxInstEntriesB_vlam, VExpr.liftN_liftN_same,
        Nat.add_comm 1, VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre)
          (Nat.zero_le _) (by omega)]
  | sort hu => intro _ _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro hnp esPre hn hΔ hd; rw [instP_app]
    exact .app (ihf hnp.1 esPre hn hΔ hd) (iha hnp.2 esPre hn hΔ hd)
  | lam _ _ iht ihb =>
    intro hnp esPre hn hΔ hd; rw [instP_lam]
    exact .lam (iht hnp.1 esPre hn hΔ hd)
      (ihb hnp.2 ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneB hd))
  | forallE _ _ iht ihb =>
    intro hnp esPre hn hΔ hd; rw [instP_forallE]
    exact .forallE (iht hnp.1 esPre hn hΔ hd)
      (ihb hnp.2 ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneB hd))
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro hnp esPre hn hΔ hd; subst hΔ; rw [instP_letE]
    have hs := ctxSubstB_vLCtxInstEntriesB esPre esTail haT
    exact .letE (iht hnp.1 esPre hn rfl hd) (ihv hnp.2.1 esPre hn rfl hd) hBu
      (CallSafeAdequacy.IsDefEqB.subst hcl hs htyT)
      (CallSafeAdequacy.IsDefEqB.subst hcl hs hvalT)
      (ihb hnp.2.2 ((none, .vlet _ _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        rfl (lkExprFVarsDisj_cons_noneB hd))
  | lit => intro _ _ _ _ _; rw [vExpr_inst_trLitB lps.length]; exact .lit
  | mdata _ ih => intro hnp esPre hn hΔ hd; rw [instP_mdata]; exact .mdata (ih hnp esPre hn hΔ hd)
  | proj _ _ _ => intro hnp _ _ _ _; exact False.elim hnp

/-- **`TrExprSB` `instantiate1` for `.lam` / `.forallE` Binders (`Sort 0..8`-Safe!)**:
uses 13-rule bounded `HasTypeB` directly on `.letE` bindings via `IsDefEqB.subst`! -/
theorem trExprSB_instantiate1_lam_noProj {InBound bud env lkenv lps v Δ}
    {bodyE aE : LkExpr} {A' B' a' : VExpr}
    (hcl : env.Closed) (hnpB : lkExprNoProj bodyE) (hnpA : lkExprNoProj aE)
    (hbody : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A') bodyE B')
    (htrA : TrExprSB InBound bud env lkenv lps v Δ aE a')
    (haT : HasTypeB InBound bud env lps.length v Δ.toVCtx a' A') :
    TrExprSB InBound bud env lkenv lps v Δ (bodyE.instantiatePure 0 [aE] false) (B'.inst a' 0) :=
  trExprSB_inst1_lam_aux hcl hnpA htrA haT hbody hnpB [] (fun _ h => nomatch h) (by cases Δ; rfl)
    (lkExprFVarsDisj_nilB aE)

private theorem trExprSB_inst1_let_aux {InBound bud env lkenv lps v}
    (hcl : env.Closed)
    {esTail : List (Option LkName × VLocalDecl)} {valE : LkExpr} {ty' val' : VExpr}
    (hnpV : lkExprNoProj valE)
    (htrV : TrExprSB InBound bud env lkenv lps v ⟨esTail⟩ valE val')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprSB InBound bud env lkenv lps v Δ e e') :
    lkExprNoProj e →
    ∀ (esPre : List (Option LkName × VLocalDecl)),
      Δ = ⟨esPre ++ (none, .vlet ty' val') :: esTail⟩ → LkExprFVarsDisj esPre valE →
      TrExprSB InBound bud env lkenv lps v ⟨esPre ++ esTail⟩
        (e.instantiatePure esPre.length [valE] false) e' := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro _ esPre hΔ hd; subst hΔ
    by_cases hlt : i < esPre.length
    · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt esPre ((none, .vlet ty' val') :: esTail)
        esTail hlt] at hlu
      exact .bvar hlu
    · by_cases heq : i = esPre.length
      · subst heq
        have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlet ty' val') :: esTail) 0
        simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some] at h0
        rw [VLCtx.lookupBVar, h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
        have hlift := trExprSB_liftLooseBVars_aux hcl (esMid := esPre)
          htrV hnpV [] esTail (fun _ hm => nomatch hm) rfl hd
        simp only [vLCtxLiftEntriesB, List.nil_append, List.length_nil, vlamCount,
          vLCtxToVCtx] at hlift
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one, List.getD,
          List.getElem?_cons_zero, Option.getD_some]
        by_cases h0p : esPre.length = 0
        · rw [ite_eq_left h0p]; rw [h0p, liftB_zero] at hlift; exact hlift
        · rw [ite_eq_right h0p]; exact hlift
      · have hrel : ¬ (i - esPre.length < 1) := by omega
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
          List.length_singleton, hrel]
        rw [VLCtx.lookupBVar, show i = esPre.length + ((i - 1 - esPre.length) + 1) by omega,
          vLCtxLookupBVar_skip_prefix] at hlu
        simp only [vLCtxLookupBVar] at hlu
        exact .bvar (by
          rw [VLCtx.lookupBVar, show i - 1 = esPre.length + (i - 1 - esPre.length) by omega,
            vLCtxLookupBVar_skip_prefix]; exact hlu)
  | fvar hlu =>
    intro _ esPre hΔ _; subst hΔ
    rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
  | sort hu => intro _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro hnp esPre hΔ hd; rw [instP_app]
    exact .app (ihf hnp.1 esPre hΔ hd) (iha hnp.2 esPre hΔ hd)
  | lam _ _ iht ihb =>
    intro hnp esPre hΔ hd; rw [instP_lam]
    exact .lam (iht hnp.1 esPre hΔ hd)
      (ihb hnp.2 ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneB hd))
  | forallE _ _ iht ihb =>
    intro hnp esPre hΔ hd; rw [instP_forallE]
    exact .forallE (iht hnp.1 esPre hΔ hd)
      (ihb hnp.2 ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneB hd))
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro hnp esPre hΔ hd; subst hΔ; rw [instP_letE]
    simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
    exact .letE (iht hnp.1 esPre rfl hd) (ihv hnp.2.1 esPre rfl hd) hBu htyT hvalT
      (ihb hnp.2.2 ((none, .vlet _ _) :: esPre) rfl (lkExprFVarsDisj_cons_noneB hd))
  | lit => intro _ _ _ _; exact .lit
  | mdata _ ih => intro hnp esPre hΔ hd; rw [instP_mdata]; exact .mdata (ih hnp esPre hΔ hd)
  | proj _ _ _ => intro hnp _ _ _; exact False.elim hnp

/-- **`TrExprSB` `instantiate1` for `.letE` Binders (`Sort 0..8`-Safe!)**:
directly commutes `bodyE.instantiatePure 0 [valE] false` with `Δ.pushLet none ty' val'`! -/
theorem trExprSB_instantiate1_let_noProj {InBound bud env lkenv lps v Δ}
    {bodyE valE : LkExpr} {ty' val' e' : VExpr}
    (hcl : env.Closed) (hnpB : lkExprNoProj bodyE) (hnpV : lkExprNoProj valE)
    (hbody : TrExprSB InBound bud env lkenv lps v (Δ.pushLet none ty' val') bodyE e')
    (htrV : TrExprSB InBound bud env lkenv lps v Δ valE val') :
    TrExprSB InBound bud env lkenv lps v Δ (bodyE.instantiatePure 0 [valE] false) e' :=
  trExprSB_inst1_let_aux hcl hnpV htrV hbody hnpB [] (by cases Δ; rfl) (lkExprFVarsDisj_nilB valE)

/-- Non-dependent `TrExprSB` instantiation: if `bodyE.structLooseBVarRange = 0`, `bodyE` translates
directly in `Δ` to `B'.inst a' 0` (inhabited strengthening on `TrExprSB`)! -/
theorem trExprSB_noLooseBVar0_inst_eq_noProj {InBound bud env lkenv lps v Δ}
    {A' B' a' : VExpr} {bodyE aE : LkExpr}
    (hcl : env.Closed) (hnpB : lkExprNoProj bodyE) (hnpA : lkExprNoProj aE)
    (hb0 : bodyE.structLooseBVarRange = 0)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A') bodyE B')
    (htrA : TrExprSB InBound bud env lkenv lps v Δ aE a')
    (haT : HasTypeB InBound bud env lps.length v Δ.toVCtx a' A') :
    TrExprSB InBound bud env lkenv lps v Δ bodyE (B'.inst a' 0) := by
  have h1 := trExprSB_instantiate1_lam_noProj hcl hnpB hnpA htr htrA haT
  rwa [lkExpr_instantiatePure_of_bvr_le (by omega)] at h1

/-- Multi-binder `instantiate_rev` commutation for `TrExprSB` (ALL 11 constructors including `.letE`
and `.proj` — powering `infer_lambda`, `infer_pi`, `infer_let`!). -/
theorem trExprSB_instantiateRev_fvars {InBound bud env lkenv lps v} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 e)
    (hbvr : e.structLooseBVarRange ≤ bs.length)
    (htr : TrExprSB InBound bud env lkenv lps v ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprSB InBound bud env lkenv lps v ⟨vLCtxOfBinders bs ++ Δ.entries⟩
      (e.instantiatePure 0 (bs.map (fun p => LkExpr.fvar p.1)) true) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hnodupRev : ∀ {α : Type} {xs : List α}, xs.Nodup → xs.reverse.Nodup := by
    intro α xs; induction xs with
    | nil => intro _; exact .nil
    | cons a rest ih =>
      intro h; simp only [List.nodup_cons] at h; rw [List.reverse_cons]
      exact List.nodup_append.mpr ⟨ih h.2, by simp, fun x hx y hy hxy => by
        have hya := List.mem_singleton.mp hy; subst hxy; subst hya
        exact h.1 (List.mem_reverse.mp hx)⟩
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact hnodupRev hnd
  have hfvEqBvar : ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ Δ.entries) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ Δ.entries) rel := by
    intro bsRev; induction bsRev with
    | nil => intro _ _ hrel; exact absurd hrel (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro hn rel hrel; rcases p with ⟨fid, d⟩; simp only [List.map_cons, List.nodup_cons] at hn
      cases rel with
      | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
      | succ j =>
        have hj := Nat.lt_of_succ_lt_succ hrel
        have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
          (fun heq => hn.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
        have hr := ih hn.2 j hj
        cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, hr]
  have hfvOther : ∀ (id : LkName), (∀ p ∈ bs, p.1 ≠ id) →
      vLCtxLookupFVar (vLCtxOfBinders bs ++ Δ.entries) id =
        vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ Δ.entries) id := fun id hnot => by
    unfold vLCtxOfBinders vLCtxAnonOfBinders
    have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
    generalize bs.reverse = bsR at hnotR ⊢
    induction bsR with
    | nil => rfl
    | cons p _ ih =>
      rcases p with ⟨fid, d⟩
      have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
      have hr := ih fun x hx => hnotR x (List.mem_cons_of_mem _ hx)
      cases d <;> simp [vLCtxLookupFVar, hne, hr]
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ →
        (∀ p ∈ bs, lkExprNoFVar p.1 x) → x.structLooseBVarRange ≤ esPre.length + bs.length →
        TrExprSB InBound bud env lkenv lps v ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩
          (x.instantiatePure esPre.length fvs true) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hnone hΔ _ hb; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.instantiatePure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprSB.bvar hlu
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
            split
            · rfl
            · unfold LkExpr.liftLooseBVarsPure; split <;> rfl
          rw [hlfv]; apply TrExprSB.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            vLCtxOfBinders, hfvEqBvar bs.reverse hndR (i - esPre.length) (by simp; omega)]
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
          hfvOther id (fun p hp => Ne.symm (hfr p hp))]
      have hres : TrExprSB InBound bud env lkenv lps v
          ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ (.fvar id) x' :=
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
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl (fun p hp => (hfr p hp).1) hb.1.1)
        (ihv esPre hnone rfl (fun p hp => (hfr p hp).2.1) hb.1.2) hBu htyT hvalT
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

/-- Multi-binder `abstract` commutation for `TrExprSB` (ALL 11 constructors including `.letE` and
`.proj` — powering `lk_lctx_mk_pi` in `infer_lambda`/`infer_let`!). -/
theorem trExprSB_abstract_fvars {InBound bud env lkenv lps v} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprSB InBound bud env lkenv lps v ⟨vLCtxOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprSB InBound bud env lkenv lps v ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩
      (e.abstractPure 0 (bs.map (fun p => LkExpr.fvar p.1))) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hnodupRev : ∀ {α : Type} {xs : List α}, xs.Nodup → xs.reverse.Nodup := by
    intro α xs; induction xs with
    | nil => intro _; exact .nil
    | cons a rest ih =>
      intro h; simp only [List.nodup_cons] at h; rw [List.reverse_cons]
      exact List.nodup_append.mpr ⟨ih h.2, by simp, fun x hx y hy hxy => by
        have hya := List.mem_singleton.mp hy; subst hxy; subst hya
        exact h.1 (List.mem_reverse.mp hx)⟩
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact hnodupRev hnd
  have hfvEqBvar : ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ Δ.entries) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ Δ.entries) rel := by
    intro bsRev; induction bsRev with
    | nil => intro _ _ hrel; exact absurd hrel (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro hn rel hrel; rcases p with ⟨fid, d⟩; simp only [List.map_cons, List.nodup_cons] at hn
      cases rel with
      | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
      | succ j =>
        have hj := Nat.lt_of_succ_lt_succ hrel
        have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
          (fun heq => hn.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
        have hr := ih hn.2 j hj
        cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, hr]
  have hfvOther : ∀ (id : LkName), (∀ p ∈ bs, p.1 ≠ id) →
      vLCtxLookupFVar (vLCtxOfBinders bs ++ Δ.entries) id =
        vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ Δ.entries) id := fun id hnot => by
    unfold vLCtxOfBinders vLCtxAnonOfBinders
    have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
    generalize bs.reverse = bsR at hnotR ⊢
    induction bsR with
    | nil => rfl
    | cons p _ ih =>
      rcases p with ⟨fid, d⟩
      have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
      have hr := ih fun x hx => hnotR x (List.mem_cons_of_mem _ hx)
      cases d <;> simp [vLCtxLookupFVar, hne, hr]
  have hscanSome : ∀ (off n : Nat) (id : LkName) (xs : List (LkName × VLocalDecl)) (i : Nat),
      (xs.map Prod.fst).Nodup → i + xs.length = n →
      ∀ (j : Nat) (hj : j < xs.length), xs[j].1 = id →
        lkAbstractScan off n (.fvar id) (xs.map fun p => LkExpr.fvar p.1) i =
          some (off + n - (i + j) - 1) := by
    intro off n id xs; induction xs with
    | nil => intro _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro i hn hlen j hj hEq; rcases p with ⟨fid, _⟩
      simp only [List.map_cons, List.nodup_cons] at hn
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hEq; subst hEq
        have hnone : lkAbstractScan off n (.fvar fid) (rest.map fun p => LkExpr.fvar p.1) (i + 1) =
            none := by
          have hnot := hn.1; clear ih hlen hj hn; generalize i + 1 = k
          induction rest generalizing k with
          | nil => rfl
          | cons q _ ihq =>
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
        simp [lkAbstractScan, hnone]
      | succ k =>
        simp only [List.getElem_cons_succ] at hEq
        have hrec := ih (i + 1) hn.2 (by simp at hlen; omega) k (Nat.lt_of_succ_lt_succ hj) hEq
        simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]
  have hscanNone : ∀ (off n : Nat) (id : LkName) (xs : List (LkName × VLocalDecl)) (i : Nat),
      (∀ p ∈ xs, p.1 ≠ id) →
      lkAbstractScan off n (.fvar id) (xs.map fun p => LkExpr.fvar p.1) i = none := by
    intro off n id xs; induction xs with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro i hnot; rcases p with ⟨fid, _⟩
      have hbf : (id == fid) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm (hnot (fid, _) List.mem_cons_self))
      simp [lkAbstractScan, ih (i + 1) (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ → x.structLooseBVarRange ≤ esPre.length →
        TrExprSB InBound bud env lkenv lps v ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (x.abstractPure esPre.length fvs) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre _ hΔ hb; subst hΔ
      rw [VLCtx.lookupBVar, List.append_assoc] at hlu
      rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxOfBinders bs ++ Δ.entries)
        (vLCtxAnonOfBinders bs ++ Δ.entries) hb] at hlu
      have hres : TrExprSB InBound bud env lkenv lps v
          ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ (.bvar i) x' :=
        .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
      unfold LkExpr.abstractPure; split <;> exact hres
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ _; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.abstractPure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprSB.fvar hlu
      · unfold LkExpr.abstractPure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hmem : id ∈ bs.map Prod.fst
        · obtain ⟨⟨p1, p2⟩, hp, hpid⟩ := List.mem_map.mp hmem
          dsimp only at hpid; subst hpid
          obtain ⟨j, hjB, hEq⟩ := List.mem_iff_getElem.mp hp
          have hEqB : bs[j].1 = p1 := by rw [hEq]
          rw [hscanSome esPre.length fvs.length p1 bs 0 hnd (by simp [fvs]) j hjB hEqB]; dsimp only
          apply TrExprSB.bvar
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hidxEq : esPre.length + fvs.length - (0 + j) - 1 =
              esPre.length + (bs.length - 1 - j) := by rw [hfl]; omega
          rw [hidxEq, VLCtx.lookupBVar, List.append_assoc, vLCtxLookupBVar_skip_prefix esPre]
          have hrelLt : bs.length - 1 - j < bs.reverse.length := by simp; omega
          have hrevEq : (bs.reverse[bs.length - 1 - j]'hrelLt).1 = p1 := by
            simp only [List.getElem_reverse,
              show bs.length - 1 - (bs.length - 1 - j) = j by omega, hEqB]
          have hfv := hfvEqBvar bs.reverse hndR (bs.length - 1 - j) hrelLt
          rw [hrevEq] at hfv
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          rw [vLCtxAnonOfBinders, ← hfv]; exact hlu
        · have hnot : ∀ p ∈ bs, p.1 ≠ id := fun p hp heq =>
            hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
          rw [hscanNone esPre.length fvs.length id bs 0 hnot]; dsimp only
          apply TrExprSB.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            ← hfvOther id hnot]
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
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl hb.1.1) (ihv esPre hnone rfl hb.1.2) hBu htyT hvalT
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

/-- Dead-let lowering for `TrExprSB` (ALL 11 constructors — powering
`lk_lctx_mk_pi(..., remDead = 1)` in `infer_let`!). -/
theorem trExprSB_lowerLooseBVars_deadLet {InBound bud env lkenv lps v Δ}
    {ty' val' e' : VExpr} {e : LkExpr} (hnb : e.hasLooseBVar 0 = false)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLet none ty' val') e e') :
    TrExprSB InBound bud env lkenv lps v Δ (e.lowerLooseBVarsPure 1 1) e' := by
  have hc : ∀ n : Nat, ¬ ((1 : Nat) = 0 ∨ n + 1 < 1) := fun _ => by omega
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨esPre ++ (none, .vlet ty' val') :: Δ.entries⟩ →
        x.hasLooseBVar esPre.length = false →
        TrExprSB InBound bud env lkenv lps v ⟨esPre ++ Δ.entries⟩
          (x.lowerLooseBVarsPure (esPre.length + 1) 1) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, beq_eq_false_iff_ne] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; dsimp only
      by_cases hle : esPre.length + 1 ≤ i
      · rw [ite_eq_left hle]; apply TrExprSB.bvar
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
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .letE (iht esPre rfl hnb0.1.1) (ihv esPre rfl hnb0.1.2) hBu htyT hvalT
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

/-- Universe-level parameter instantiation & context weakening for `TrExprSB` (all 10 non-`.proj`
constructors including `.letE`, using `isDefEqB_instL` + `isDefEqB_append_tail`)! -/
theorem trExprSB_instantiateLParamsRaw_noProj {InBound bud env lkenv ps lps v}
    {us : List LkLevel} {us' : List VLevel} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hnp : lkExprNoProj e)
    (htr : TrExprSB InBound bud env lkenv ps (fun i => (us'.map (VLevel.eval v)).getD i 0)
      .empty e e') :
    TrExprSB InBound bud env lkenv lps v Δ
      (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have hwf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv ps (fun i => (us'.map (VLevel.eval v)).getD i 0) Δ0 x x' →
      lkExprNoProj x → Δ0.NoFVars →
      TrExprSB InBound bud env lkenv lps v ⟨vLCtxMapInstLB us' Δ0.entries ++ Δ.entries⟩
        (lkExprInstantiateLParamsRaw x ps us) (x'.instL us') := by
    intro Δ0 x x' hx; induction hx with
    | bvar hlu => intro _ _; exact .bvar (vLCtxLookupBVar_mapInstLB_append us' _ Δ.entries _ _ hlu)
    | @fvar _ id _ hlu =>
      intro _ hnf; rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
    | sort hu => intro _ _; exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
    | const hlv => intro _ _; exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
    | app _ _ ihf iha => intro hnpX hnf; exact .app (ihf hnpX.1 hnf) (iha hnpX.2 hnf)
    | lam _ _ iht ihb =>
      intro hnpX hnf
      exact .lam (iht hnpX.1 hnf)
        (ihb hnpX.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | forallE _ _ iht ihb =>
      intro hnpX hnf
      exact .forallE (iht hnpX.1 hnf)
        (ihb hnpX.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | @letE Δc _ _ _ _ _ ty' val' _ u' _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro hnpX hnf
      have hBu' : InBound ((u'.inst us').eval v) := by rwa [vLevel_eval_inst_b]
      have ht1 : HasTypeB InBound bud env lps.length v
          (vLCtxToVCtx (vLCtxMapInstLB us' Δc.entries ++ Δ.entries))
          (ty'.instL us') (.sort (u'.inst us')) := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLB]
        exact isDefEqB_append_tail (isDefEqB_instL hwf htyT)
      have hv1 : HasTypeB InBound bud env lps.length v
          (vLCtxToVCtx (vLCtxMapInstLB us' Δc.entries ++ Δ.entries))
          (val'.instL us') (ty'.instL us') := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLB]
        exact isDefEqB_append_tail (isDefEqB_instL hwf hvalT)
      exact .letE (iht hnpX.1 hnf) (ihv hnpX.2.1 hnf) hBu' ht1 hv1
        (ihb hnpX.2.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | lit => intro _ _; rw [vExpr_instL_trLitB]; exact .lit
    | mdata _ ih => intro hnpX hnf; exact .mdata (ih hnpX hnf)
    | proj _ _ _ => intro hnpX _; exact False.elim hnpX
  simpa [VLCtx.empty, vLCtxMapInstLB] using haux htr hnp (fun _ hm => nomatch hm)

/-! ## 3. `LiveVLCtxChainWfCastB` → `CtxWfCastB` + `CtxWfB` + `TrExprSB` & `SfStrictTcInvH` -/

/-- **Unconditional Live Local-Context → `CtxWfCastB` Soundness**:
every live `LiveVLCtxChainWfCastB` heap chain automatically satisfies `CtxWfCastB` (`0` CR, `0`
`GEnvModel`, works at ALL `InBound`, `bud`, `env`, `oc`)! -/
theorem liveVLCtxChainWfCastB_to_ctxWfCastB {InBound bud env oc lkenv lps v H} :
    ∀ {p es}, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      CtxWfCastB InBound bud env oc lps.length v (vLCtxToVCtx es) := by
  intro p es h
  induction es generalizing p with
  | nil => exact .nil
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩
    cases d with
    | vlam ty' =>
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, hBu, htyS, hr⟩
      exact .cons (ih hr) hBu htyS
    | vlet ty' val' =>
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩
      exact ih hr

/-- Live `LiveVLCtxChainWfCastB` → 13-rule bounded `CtxWfB` under `GEnvModel` + `DefEqsSynInvB`. -/
theorem liveVLCtxChainWfCastB_to_ctxWfB {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {M : VName → List VLevel → Hsem.Val} {H : LkHeapMap} {p : BitVec 64}
    {es : List (Option LkName × VLocalDecl)}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel Hsem bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hch : LiveVLCtxChainWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H p es) :
    CtxWfB InBound bud env lps.length v (vLCtxToVCtx es) :=
  ctxWfCastB_to_ctxWfB Hsem bud env lps.length v hcl hvPos hM hSyn
    (liveVLCtxChainWfCastB_to_ctxWfCastB hch)

/-- `TrExprSB`-based well-formed live local-context chain mirroring `LiveVLCtxChainWfCastB` with
13-rule bounded `HasTypeB` and `TrExprSB` on every `.vlam` and `.vlet` entry! -/
@[expose] def LiveVLCtxChainWfSB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) :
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
      TrExprSB InBound bud env lkenv lps v ⟨rest⟩ tyE ty' ∧
      InBound (u.eval v) ∧
      HasTypeB InBound bud env lps.length v (VLCtx.toVCtx ⟨rest⟩) ty' (.sort u) ∧
      LiveVLCtxChainWfSB InBound bud env lkenv lps v H np rest
  | p, (fv?, .vlet ty' val') :: rest =>
    ∃ (dp np idxp fidp unp typ valp : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE valE : LkExpr) (u : VLevel),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ LiveExprIn H valp valE ∧ fv? = some fid ∧
      lkExprLC tyE ∧ lkExprLC valE ∧
      TrExprSB InBound bud env lkenv lps v ⟨rest⟩ tyE ty' ∧
      TrExprSB InBound bud env lkenv lps v ⟨rest⟩ valE val' ∧
      InBound (u.eval v) ∧
      HasTypeB InBound bud env lps.length v (VLCtx.toVCtx ⟨rest⟩) ty' (.sort u) ∧
      HasTypeB InBound bud env lps.length v (VLCtx.toVCtx ⟨rest⟩) val' ty' ∧
      LiveVLCtxChainWfSB InBound bud env lkenv lps v H np rest

theorem liveVLCtxChainWfSB_to_ctxWfB {InBound bud env lkenv lps v H} :
    ∀ {p es}, LiveVLCtxChainWfSB InBound bud env lkenv lps v H p es →
      CtxWfB InBound bud env lps.length v (vLCtxToVCtx es) := by
  intro p es h
  induction es generalizing p with
  | nil => exact .nil
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩
    cases d with
    | vlam ty' =>
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hBu, htyS, hr⟩
      exact .cons (ih hr) hBu htyS
    | vlet ty' val' =>
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩
      exact ih hr

/-- Unconditional forward lift `LiveVLCtxChainWfSB → LiveVLCtxChainWfCastB` whenever entry
expressions satisfy `TrExprCohSub` (automatically true on `.proj`-free entries!). -/
theorem liveVLCtxChainWfSB_to_castB {InBound bud env oc lkenv lps v H}
    (hCohAll : ∀ Δ e, TrExprCohSub InBound bud env oc lkenv lps v Δ e) :
    ∀ {p es}, LiveVLCtxChainWfSB InBound bud env lkenv lps v H p es →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es
  | _, [], h => h
  | _, (_, .vlam _) :: _, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, htrB, hBu, htyB, hr⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, fun pref _ => hCohAll ⟨pref ++ _⟩ tyE,
      htrB.to_trExprS, hBu, isDefEqB_to_isDefEqCastB htyB,
      liveVLCtxChainWfSB_to_castB hCohAll hr⟩
  | _, (_, .vlet _ _) :: _, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, htrtB, htrvB, hBu, htyB, hvalB, hr⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2,
      fun pref _ => hCohAll ⟨pref ++ _⟩ tyE, fun pref _ => hCohAll ⟨pref ++ _⟩ valE,
      htrtB.to_trExprS, htrvB.to_trExprS, hBu, isDefEqB_to_isDefEqCastB htyB,
      isDefEqB_to_isDefEqCastB hvalB, liveVLCtxChainWfSB_to_castB hCohAll hr⟩

/-- **Reverse Bridge 1 (Non-`.letE` Entries via `trExprS_noLetProj_to_trExprSB`)**:
lifts ANY `LiveVLCtxChainWfCastB` whose heap expressions are `.letE`/`.proj`-free directly into
`LiveVLCtxChainWfSB` (`TrExprSB` + `HasTypeB`) under `GEnvModel` + `DefEqsSynInvB`! -/
theorem liveVLCtxChainWfCastB_to_sb_noLetProj {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {M : VName → List VLevel → Hsem.Val} {H : LkHeapMap}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel Hsem bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hNLP : ∀ p e, LiveExprIn H p e → lkExprNoLetProj e) :
    ∀ {p es}, LiveVLCtxChainWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H p es →
      LiveVLCtxChainWfSB InBound bud env lkenv lps v H p es
  | _, [], h => h
  | _, (_, .vlam _) :: _, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, _, htr, hBu, htyS, hr⟩ => by
    have hrSB := liveVLCtxChainWfCastB_to_sb_noLetProj Hsem hcl hvPos hM hSyn hNLP hr
    have hWfR := liveVLCtxChainWfSB_to_ctxWfB hrSB
    have hTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn htyS hWfR
    obtain ⟨u1, _, heq1, htyB⟩ := (hTop.to_tyEqGen_sort hcl).hasType_l
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u1,
      hc, hdc, hi, hf, hu, ht, hfv, hlc,
      trExprS_noLetProj_to_trExprSB (hNLP typ tyE ht) htr, heq1 v ▸ hBu, htyB, hrSB⟩
  | _, (_, .vlet _ _) :: _, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, _, _, htrt, htrv, hBu, htyS, hvalT, hr⟩ => by
    have hrSB := liveVLCtxChainWfCastB_to_sb_noLetProj Hsem hcl hvPos hM hSyn hNLP hr
    have hWfR := liveVLCtxChainWfSB_to_ctxWfB hrSB
    have hTyTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn htyS hWfR
    obtain ⟨u1, _, heq1, htyB⟩ := (hTyTop.to_tyEqGen_sort hcl).hasType_l
    have hValTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn hvalT hWfR
    have hvalB := hValTop.to_isDefEqB_of_hasTypeB Hsem bud env lps.length v hcl hvPos hM hSyn
      hWfR (heq1 v ▸ hBu) htyB
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u1,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2,
      trExprS_noLetProj_to_trExprSB (hNLP typ tyE ht) htrt,
      trExprS_noLetProj_to_trExprSB (hNLP valp valE hv) htrv,
      heq1 v ▸ hBu, htyB, hvalB, hrSB⟩

/-- **Reverse Bridge 2 (Arbitrary `.letE` Entries via `trExprCastB_to_trExprSB_noProj_wf`)**:
lifts ANY `LiveVLCtxChainWfCastB` whose entry expressions are `.proj`-free (`lkExprNoProj`,
INCLUDING arbitrary nested `.letE`!) and `TrExprCastB`-translated directly into `LiveVLCtxChainWfSB`
(`TrExprSB` + `HasTypeB`)! -/
theorem liveVLCtxChainWfCastB_to_sb_withLet {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {M : VName → List VLevel → Hsem.Val} {H : LkHeapMap}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel Hsem bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hNP : ∀ p e, LiveExprIn H p e → lkExprNoProj e)
    (hCastB : ∀ Δ p e e', LiveExprIn H p e → TrExprS env lkenv lps Δ e e' →
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    ∀ {p es}, LiveVLCtxChainWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H p es →
      LiveVLCtxChainWfSB InBound bud env lkenv lps v H p es
  | _, [], h => h
  | _, (_, .vlam _) :: _, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, _, htr, hBu, htyS, hr⟩ => by
    have hrSB := liveVLCtxChainWfCastB_to_sb_withLet Hsem hcl hvPos hM hSyn hNP hCastB hr
    have hWfR := liveVLCtxChainWfCastB_to_ctxWfCastB hr
    have hWfRB := liveVLCtxChainWfSB_to_ctxWfB hrSB
    have hTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn htyS hWfRB
    obtain ⟨u1, _, heq1, htyB⟩ := (hTop.to_tyEqGen_sort hcl).hasType_l
    have htrSB := trExprCastB_to_trExprSB_noProj_wf Hsem hcl hvPos hM hSyn hWfR (hNP typ tyE ht)
      (hCastB _ typ tyE _ ht htr) htyS
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u1,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, htrSB, heq1 v ▸ hBu, htyB, hrSB⟩
  | _, (_, .vlet _ _) :: _, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, _, _, htrt, htrv, hBu, htyS, hvalT, hr⟩ => by
    have hrSB := liveVLCtxChainWfCastB_to_sb_withLet Hsem hcl hvPos hM hSyn hNP hCastB hr
    have hWfR := liveVLCtxChainWfCastB_to_ctxWfCastB hr
    have hWfRB := liveVLCtxChainWfSB_to_ctxWfB hrSB
    have hTyTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn htyS hWfRB
    obtain ⟨u1, _, heq1, htyB⟩ := (hTyTop.to_tyEqGen_sort hcl).hasType_l
    have hValTop := isDefEqCastB_to_isDefEqTopB_of_ctxWfB Hsem bud env lps.length v hcl hvPos
      hM hSyn hvalT hWfRB
    have hvalB := hValTop.to_isDefEqB_of_hasTypeB Hsem bud env lps.length v hcl hvPos hM hSyn
      hWfRB (heq1 v ▸ hBu) htyB
    have htrtSB := trExprCastB_to_trExprSB_noProj_wf Hsem hcl hvPos hM hSyn hWfR (hNP typ tyE ht)
      (hCastB _ typ tyE _ ht htrt) htyS
    have htrvSB := trExprCastB_to_trExprSB_noProj_wf Hsem hcl hvPos hM hSyn hWfR (hNP valp valE hv)
      (hCastB _ valp valE _ hv htrv) hvalT
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u1,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlc1, hlc2, htrtSB, htrvSB, heq1 v ▸ hBu, htyB, hvalB,
      hrSB⟩

/-- **Direct `SfStrictTcInvHAt` → `CtxWfCastB` Projection**: every live strict exact-RC
TypeChecker state automatically satisfies `CtxWfCastB` on its active local context `Δ.toVCtx`! -/
theorem sfStrictTcInvHAt_to_ctxWfCastB {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hch, _⟩, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

/-- Direct `SfStrictTcInvH` → `CtxWfCastB` projection! -/
theorem sfStrictTcInvH_to_ctxWfCastB {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hat⟩ := h; sfStrictTcInvHAt_to_ctxWfCastB hat

/-- Direct `SfStrictTcInvH` → 13-rule bounded `CtxWfB` projection under `GEnvModel` +
`DefEqsSynInvB`! -/
theorem sfStrictTcInvH_to_ctxWfB {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    {bud env lkenv v okV cfg Ψ H Fr Δ lps k m} {M : VName → List VLevel → Hsem.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel Hsem bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env)
      (oc := fun _ _ _ _ _ _ => False) (lkenv := lkenv) (v := v) (okV := okV)
      cfg Ψ H Fr Δ lps k m) :
    CtxWfB InBound bud env lps.length v Δ.toVCtx :=
  ctxWfCastB_to_ctxWfB Hsem bud env lps.length v hcl hvPos hM hSyn
    (sfStrictTcInvH_to_ctxWfCastB h)

/-! ## 4. Lifting `StrengthenLcUninhWfB` (`MR 69`) to `infer_lam`/`infer_forall`/`infer_let` -/

private theorem trExprSB_drop_fvar_name_noProj {InBound bud env lkenv lps v} {Δ : VLCtx}
    {fid : LkName} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hnp : lkExprNoProj e) (hnoF : lkExprNoFVar fid e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam (some fid) A) e e') :
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) e e' := by
  have hBVar : ∀ (pre : List (Option LkName × VLocalDecl)) (i : Nat),
      vLCtxLookupBVar (pre ++ (some fid, .vlam A) :: Δ.entries) i =
        vLCtxLookupBVar (pre ++ (none, .vlam A) :: Δ.entries) i := fun pre => by
    induction pre with
    | nil => intro i; cases i <;> simp [vLCtxLookupBVar]
    | cons p rs ih =>
      intro i; rcases p with ⟨_, d⟩; cases d <;> cases i <;> simp [vLCtxLookupBVar, ih]
  have hFVar : ∀ (pre : List (Option LkName × VLocalDecl)) (id : LkName), fid ≠ id →
      vLCtxLookupFVar (pre ++ (some fid, .vlam A) :: Δ.entries) id =
        vLCtxLookupFVar (pre ++ (none, .vlam A) :: Δ.entries) id := fun pre id hne => by
    induction pre with
    | nil =>
      have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hne
      simp [vLCtxLookupFVar, hbf]
    | cons p rs ih =>
      rcases p with ⟨fv?, d⟩; cases fv? <;> cases d <;> simp [vLCtxLookupFVar, ih]
  have hVCtx : ∀ (pre : List (Option LkName × VLocalDecl)),
      vLCtxToVCtx (pre ++ (some fid, .vlam A) :: Δ.entries) =
        vLCtxToVCtx (pre ++ (none, .vlam A) :: Δ.entries) := fun pre => by
    simp only [vLCtxToVCtx_append, vLCtxToVCtx]
  have hAux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ0 x x' → lkExprNoProj x → lkExprNoFVar fid x →
      ∀ (pre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨pre ++ (some fid, .vlam A) :: Δ.entries⟩ →
        TrExprSB InBound bud env lkenv lps v ⟨pre ++ (none, .vlam A) :: Δ.entries⟩ x x' := by
    intro Δ0 x x' hx; induction hx with
    | bvar hlu =>
      intro _ _ pre hEq; subst hEq; rw [VLCtx.lookupBVar, hBVar] at hlu; exact .bvar hlu
    | fvar hlu =>
      intro _ hnf pre hEq; subst hEq
      rw [VLCtx.lookupFVar, hFVar pre _ hnf.symm] at hlu; exact .fvar hlu
    | sort hu => intro _ _ _ _; exact .sort hu
    | const hus => intro _ _ _ _; exact .const hus
    | app _ _ ihf iha =>
      intro hnpX hnf pre hEq; exact .app (ihf hnpX.1 hnf.1 pre hEq) (iha hnpX.2 hnf.2 pre hEq)
    | lam _ _ iht ihb =>
      intro hnpX hnf pre hEq
      exact .lam (iht hnpX.1 hnf.1 pre hEq)
        (ihb hnpX.2 hnf.2 ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | forallE _ _ iht ihb =>
      intro hnpX hnf pre hEq
      exact .forallE (iht hnpX.1 hnf.1 pre hEq)
        (ihb hnpX.2 hnf.2 ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | letE _ _ hBu hTy hVal _ iht ihv ihb =>
      intro hnpX hnf pre hEq; subst hEq
      rw [VLCtx.toVCtx, hVCtx] at hTy hVal
      exact .letE (iht hnpX.1 hnf.1 pre rfl) (ihv hnpX.2.1 hnf.2.1 pre rfl) hBu hTy hVal
        (ihb hnpX.2.2 hnf.2.2 ((none, .vlet _ _) :: pre) rfl)
    | lit => intro _ _ _ _; exact .lit
    | mdata _ ih => intro hnpX hnf pre hEq; exact .mdata (ih hnpX hnf pre hEq)
    | proj _ _ _ => intro hnpX _ _ _; exact False.elim hnpX
  exact hAux htr hnp hnoF [] (by cases Δ; rfl)

/-- **Compiled `infer_lam` / `infer_forall` Binder-Drop (`StrengthenLcUninhWfB`)**:
drops an unused (even uninhabited!) `pushLam none A` binder and returns `TrExprSB`, `TrExprS`,
`TrExprCastB`, `HasTypeCastB`, and `IsDefEqCastB` with ZERO `hStr2` residual! -/
theorem strengthenLcUninhWfB_drop_lam_body {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat}
    (hUninh : StrengthenLcUninhWfB InBound bud env lkenv v)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0' T0,
      TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T := by
  obtain ⟨e0', T0, htrB, htrS, hT0, hEq⟩ := hUninh hWf hnp hlc htr hT
  exact ⟨e0', T0, htrB, htrS, trExprSB_to_trExprCastB_noProj hnp htrB, hT0, hEq⟩

/-- **Compiled Fresh-FVar Binder-Drop (`infer_lam` / `infer_forall` / `defeq_lam` Pattern)**:
drops a named local binder `Δ.pushLam (some fid) A` whenever `fid` does not occur in `e`
(`lkExprNoFVar fid e`), directly from `StrengthenLcUninhWfB` with ZERO `hStr2` residual! -/
theorem strengthenLcUninhWfB_drop_fvar_lam {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat}
    (hUninh : StrengthenLcUninhWfB InBound bud env lkenv v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e) (hnoF : lkExprNoFVar fid e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam (some fid) A) e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0' T0,
      TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T :=
  strengthenLcUninhWfB_drop_lam_body hUninh hWf hnp hlc
    (trExprSB_drop_fvar_name_noProj hnp hnoF htr) hT

/-- **Compiled `infer_let` Dead-Let Drop**: drops an unused `pushLet none ty' val'` binder
(`e.hasLooseBVar 0 = false`), returning BOTH `TrExprSB` and `TrExprS` in `Δ` across ALL 11
constructors (including `.letE` and `.proj`)! -/
theorem strengthenLcUninhWfB_drop_let_dead {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {ty' val' e' : VExpr}
    {e : LkExpr} (hnb : e.hasLooseBVar 0 = false)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLet none ty' val') e e') :
    TrExprSB InBound bud env lkenv lps v Δ (e.lowerLooseBVarsPure 1 1) e' ∧
    TrExprS env lkenv lps Δ (e.lowerLooseBVarsPure 1 1) e' := by
  have hB := trExprSB_lowerLooseBVars_deadLet hnb htr
  exact ⟨hB, hB.to_trExprS⟩

/-- **Compiled `infer_let` Outer-Binder Drop (`StrengthenLcUninhWfB`)**:
drops an unused (even uninhabited!) outer `pushLam none A` binder wrapping an entire `.letE nm ty
val body nd` expression, returning `TrExprSB`, `TrExprS`, `TrExprCastB`, `HasTypeCastB`, and
`IsDefEqCastB` at `Sort 0..8` with ZERO `hStr2` residual! -/
theorem strengthenLcUninhWfB_drop_outer_lam_let {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hUninh : StrengthenLcUninhWfB InBound bud env lkenv v)
    {lps : List LkName} {Δ : VLCtx} {A ty' val' body' T : VExpr} {u : VLevel}
    {nm : LkName} {ty val body : LkExpr} {nd : Bool}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnpT : lkExprNoProj ty) (hnpV : lkExprNoProj val) (hnpB : lkExprNoProj body)
    (hlc : lkExprLC (.letE nm ty val body nd))
    (htrT : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) ty ty')
    (htrV : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) val val')
    (hBu : InBound (u.eval v))
    (hTyB : HasTypeB InBound bud env lps.length v (A :: Δ.toVCtx) ty' (.sort u))
    (hValB : HasTypeB InBound bud env lps.length v (A :: Δ.toVCtx) val' ty')
    (htrB : TrExprSB InBound bud env lkenv lps v ((Δ.pushLam none A).pushLet none ty' val')
      body body')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      body' T) :
    ∃ e0' T0,
      TrExprSB InBound bud env lkenv lps v Δ (.letE nm ty val body nd) e0' ∧
      TrExprS env lkenv lps Δ (.letE nm ty val body nd) e0' ∧
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (.letE nm ty val body nd) e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        body' (e0'.liftN 1 0) T :=
  strengthenLcUninhWfB_drop_lam_body hUninh hWf ⟨hnpT, hnpV, hnpB⟩ hlc
    (.letE htrT htrV hBu hTyB hValB htrB) hT

/-- **Direct `TrExprCastB` Lift of `StrengthenLcUninhWfB`**:
bridges `UnivTcInferCastBWp*`'s native 19-rule `TrExprCastB` directly into `MR 69`'s
`StrengthenLcUninhWfB` across ALL 10 non-`.proj` constructors (including arbitrary nested `.letE`!)
with ZERO `hStr2` residual! -/
theorem strengthenLcUninhWfB_trExprCastB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {lps : List LkName} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel H bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hUninh : StrengthenLcUninhWfB InBound bud env lkenv v)
    {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v (Δ.pushLam none A)
      e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0' T0,
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e0' ∧
      TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T := by
  have htrSB := trExprCastB_to_trExprSB_noProj_wf H hcl hvPos hM hSyn
    (by simpa [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx] using hWf) hnp htr hT
  obtain ⟨e0', T0, htrB0, htrS0, htrC0, hT0, hEq⟩ :=
    strengthenLcUninhWfB_drop_lam_body hUninh hWf hnp hlc htrSB hT
  exact ⟨e0', T0, htrC0, htrB0, htrS0, hT0, hEq⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 TrExprSB.no_mvar
#assert_std3 trExprSB_eq_of_noProj
#assert_std3 trExprSB_levelsValid
#assert_std3 trExprSB_bvr_le_entries
#assert_std3 trExprSB_empty_bvr_zero
#assert_std3 trExprSB_lkApps_iff
#assert_std3 trExprSB_consistent_bounded7
#assert_std3 trExprSB_to_trExprCastB_noProj
#assert_std3 trExprCastB_to_trExprSB_noProj_wf
#assert_std3 trExprSB_iff_trExprCastB_noProj_wf
#assert_std3 trExprSB_liftN_pushLam_noProj
#assert_std3 trExprSB_pushLet_unused_noProj
#assert_std3 trExprSB_ctxConv_head_noProj
#assert_std3 trExprSB_ctxConv_head_castB_wf
#assert_std3 trExprSB_instantiate1_lam_noProj
#assert_std3 trExprSB_instantiate1_let_noProj
#assert_std3 trExprSB_noLooseBVar0_inst_eq_noProj
#assert_std3 trExprSB_instantiateRev_fvars
#assert_std3 trExprSB_abstract_fvars
#assert_std3 trExprSB_lowerLooseBVars_deadLet
#assert_std3 trExprSB_instantiateLParamsRaw_noProj
#assert_std3 liveVLCtxChainWfCastB_to_ctxWfCastB
#assert_std3 liveVLCtxChainWfCastB_to_ctxWfB
#assert_std3 LiveVLCtxChainWfSB
#assert_std3 liveVLCtxChainWfSB_to_ctxWfB
#assert_std3 liveVLCtxChainWfSB_to_castB
#assert_std3 liveVLCtxChainWfCastB_to_sb_noLetProj
#assert_std3 liveVLCtxChainWfCastB_to_sb_withLet
#assert_std3 sfStrictTcInvHAt_to_ctxWfCastB
#assert_std3 sfStrictTcInvH_to_ctxWfCastB
#assert_std3 sfStrictTcInvH_to_ctxWfB
#assert_std3 strengthenLcUninhWfB_drop_lam_body
#assert_std3 strengthenLcUninhWfB_drop_fvar_lam
#assert_std3 strengthenLcUninhWfB_drop_let_dead
#assert_std3 strengthenLcUninhWfB_drop_outer_lam_let
#assert_std3 strengthenLcUninhWfB_trExprCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeBase
