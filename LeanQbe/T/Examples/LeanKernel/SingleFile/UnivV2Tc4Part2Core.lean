/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Preds
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DeltaMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 17a: Semantic Cut Invariant & Core Helpers
(`SingleFile/UnivV2Tc4Part2Core`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Universal-`Δ` semantic relations & 3-cut invariant**: `v2SemWhnfRel`, `v2SemInferRel`,
   `v2SemDefEqRel`, `v2DefEqSortOk`, `v2DefEqPre`, `v2SemCallStep`, and the 3-cut
   mutual-induction invariant **`v2SemCutAt`** on `v2TcSemInvB` + `lkTcFullRecEnv Γext`.
2. **Monotonicity, fvar-freshness & cache bridges**: `v2SemCallStep_refl`, `v2SemCallStep_trans`,
   `v2CtxCompatCastB_of_callStep`, `v2SemWhnfRel_refl`, `v2SemWhnfRel_mono_fvSt`,
   `v2SemWhnfRel_trans`, `v2SemInferRel_mono_fvSt`, `v2SemDefEqRel_mono_fvSt`,
   `v2Tc4_noMData_of_noLitProjMData`, `v2Tc4_lookupFVar_in_store`, `v2Tc4_fvarsFresh_of_trExprS`,
   `v2SemWhnfRel_to_mapEntryValid`, and `v2SemWhnfRel_of_mapFind`.
3. **Exact-RC L1 call helper & constant-depth zero-return checks**: `v2_cCall_l1`,
   `v2Sem_nameIsNatOp_zero_ok`, and `v2Sem_cinfoIsRec_zero_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Core

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.ProofsTwoZone
open Env.Spec Env.CertSegs
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2 TypeChecker.EngineWpCore
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpRecursor
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicEnvWpBase (SfFVarStore lkBytesMatchU64Le trExprS_of_eqv)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcCicEnvWpInv (SfTcDyn SfCacheSlot)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LkHeapNoDanglingH)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans RcReachMs)
open UnivAlgNatRecWpBase (lkAlg_liveName_isStr1)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData lkExprFVarsGenFresh
  v2TcLkEnvNonIndBound8 vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf lkExpr_eqv_fvar_props)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Preds
open UnivV2Tc4Part2Lctx2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Core leaked arch imports: {arch.toList}"

private theorem c_ui8_eq_of_setWidth32 (b c : UInt8) (v : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = v) (h2 : c.toBitVec.setWidth 32 = v) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat (h1.trans h2.symm)
    have hbL := b.toBitVec.isLt; have hcL := c.toBitVec.isLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toBitVec.toNat < 2 ^ 32)] using ht
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem c_bytes_eq_nat {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 3 0x000000000074614E#64 0#64) : bs = "Nat".toUTF8.toList := by
  obtain ⟨hlen, hall⟩ := h
  have h1 : bs = [0x4E, 0x61, 0x74] := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi1 _
    have hchk : ∀ j : Nat, (hj : j < 3) →
        (([0x4E, 0x61, 0x74] : List UInt8)[j]'hj).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) 0x000000000074614E#64 0#64 := by decide
    exact c_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))
  rw [h1, byteArray_toList_eq_data_toList]; decide

/-! ## 1. Universal-`Δ` Semantic Relations & 3-Cut Mutual Induction Invariant -/

public section

/-- Universal-`Δ` WHNF semantic relation: `rE` is closed, lit/proj/mdata-free, preserves
fvar-freeness, and is `IsDefEqCastB`-equivalent to `eE` in EVERY `fvSt`-compatible context `Δ`
where `eE` is well-typed! -/
@[expose] def v2SemWhnfRel (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (eE rE : LkExpr) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  tcNoLitProjMData rE = true ∧ lkExprLC rE ∧
  v2FVarSuppRel fvSt eE rE ∧
  (∀ u, eE = .sort u → rE = .sort u) ∧
  ((lkExprNoFVar eE = false → v2FvStSort7 lps v fvSt) → v2Sort7Type lps v eE →
    v2Sort7Type lps v rE) ∧
  ((lkExprNoFVar eE = false → v2FvStSort7 lps v fvSt) → v2Sort6Bound lps v eE →
    v2Sort6Bound lps v rE) ∧
  ∀ (Δ : VLCtx) (e' T : VExpr),
    CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
    (lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ) →
    TrExprS env lkenv lps Δ eE e' →
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE e' →
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' T →
    ∃ r', TrExprS env lkenv lps Δ rE r' ∧
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ rE r' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' T

/-- Universal-`Δ` type-inference semantic relation for `infer_type_core(e, io)` (handling both
untrusted `io = false` and trusted `io = true`, including top-boundary `Sort 8 → Sort 9`!). -/
@[expose] def v2SemInferRel (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (io : Bool)
    (eE tyE : LkExpr) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  tcNoLitProjMData tyE = true ∧ lkExprLC tyE ∧
  (v2Sort7OrBareSort lps v tyE ∧ (v2Sort6Bound lps v eE → v2Sort7Type lps v tyE)) ∧
  v2FVarSuppRel fvSt eE tyE ∧
  (io = true → ∀ uE, eE = .sort uE → tyE = .sort (.succ uE)) ∧
  (io = false →
    v2Sort7Type lps v tyE ∧
    (lkExprNoFVar eE = true →
      ∃ e', TrExprS env lkenv lps .empty eE e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty eE e') ∧
    (∀ (Δ : VLCtx),
      CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
      (lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ) →
      (∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none) →
      ∃ e', TrExprS env lkenv lps Δ eE e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE e') ∧
    ∀ (Δ : VLCtx) (e' : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
      (lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ) →
      TrExprS env lkenv lps Δ eE e' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE e' ∧
      ∃ r' u, TrExprS env lkenv lps Δ tyE r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tyE r' ∧
        u.WF lps.length ∧ u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)) ∧
  (io = true →
    ∀ (Δ : VLCtx) (e' T : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
      (lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ) →
      TrExprS env lkenv lps Δ eE e' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' T →
      ∃ r' r2, TrExprS env lkenv lps Δ tyE r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tyE r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r2 ∧
        ((∀ uE, tyE ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r2 (.sort u)))

/-- Universal-`Δ` definitional-equality semantic relation (matching `v2Sem_psetEntryValid` for
`s0` plus top-boundary `Sort u ≡ Sort w`, supporting heterogeneous well-typed pairs via
`IsDefEqCastB.defeq_cast`!). -/
@[expose] def v2SemDefEqRel (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (tE sE : LkExpr) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  (∀ u1 u2 v1 v2, tE = .sort u1 → sE = .sort u2 →
    lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) ∧
  ∀ (Δ : VLCtx) (t' s' : VExpr),
    CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
    ((lkExprNoFVar tE = false ∨ lkExprNoFVar sE = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tE t' →
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ sE s' →
    ∀ (At As : VExpr),
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' At →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx s' As →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' At ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' As

/-- Sort-bound precondition on `(tE, sE)` for `is_def_eq_core`: either both satisfy
`v2Sort7OrBareSort`, or both are `.lam`s whose domains and bodies satisfy `v2Sort7Type`
(handling eta-expanded lambdas over `Sort 7` domains cleanly via `is_def_eq_binding`). -/
@[expose] def v2DefEqSortOk (lps : List LkName) (v : Nat → Nat) (tE sE : LkExpr) : Prop :=
  (v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE) ∨
  (∃ n1 d1 b1 bi1 n2 d2 b2 bi2,
    tE = .lam n1 d1 b1 bi1 ∧ sE = .lam n2 d2 b2 bi2 ∧
    v2Sort7Type lps v d1 ∧ v2Sort7Type lps v b1 ∧
    v2Sort7Type lps v d2 ∧ v2Sort7Type lps v b2)

/-- 3-case typing precondition for `is_def_eq_core` (closed under every recursive call in
`infer_app`, `infer_let`, `is_def_eq_binding`, `is_def_eq_app`, `try_eta_expansion_core`,
`is_def_eq_proof_irrel`, `lazy_delta_reduction`, and Entry 4!). -/
@[expose] def v2DefEqPre (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx) (tE sE : LkExpr) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  (∃ t' s' At As u1 u2,
    TrExprS env lkenv lps Δ tE t' ∧ TrExprS env lkenv lps Δ sE s' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tE t' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ sE s' ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' At ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx s' As ∧
    u1.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx At (.sort u1) ∧
    u2.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx As (.sort u2)) ∨
  (∃ t' s' u1 u2,
    TrExprS env lkenv lps Δ tE t' ∧ TrExprS env lkenv lps Δ sE s' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tE t' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ sE s' ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' (.sort u1) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx s' (.sort u2)) ∨
  (∃ u1 u2 v1 v2, tE = .sort u1 ∧ sE = .sort u2 ∧
    lkLevelToVLevel lps u1 = some v1 ∧ lkLevelToVLevel lps u2 = some v2)

/-- Shared `fvSt`/`dyn` preservation relation across any TC call at context `Δ`. -/
@[expose] def v2SemCallStep (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg) (Δ : VLCtx)
    (fvSt fvSt' : SfFVarStore) (dyn dyn' : SfTcDyn) (R : BitVec 64 → Nat) (H H' : LkHeapMap) :
    Prop :=
  SfFVarStore.Le fvSt fvSt' ∧
  (∀ id d, fvSt' id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) ∧
  MsStep cfg.R_env R H H' ∧
  dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.lpP = dyn.lpP ∧
  dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD

/-- 3-Cut Semantic Mutual-Induction Invariant (`v2SemCutAt`) at fuel bound `≤ fl` over
`lkTcFullRecEnv Γext (kBudget 0 k 0 0)`:
1. `lean__tc_infer_type_core`
2. `lean__tc_whnf_core_cached`
3. `lean__tc_is_def_eq_core` -/
@[expose] def v2SemCutAt (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : AllocMap) (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (Γext : Env) (fl : Nat) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  (∀ {fvSt dyn H R A F Δ k e io eE m Q}, k ≤ fl →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m →
    v2FvStSort7 lps v fvSt → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ →
    LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
    lkExprLC eE → tcNoLitProjMData eE = true →
    (io = false → v2Sort6Bound lps v eE ∧ dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE ∧
      ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none) →
    (io = true → v2Sort7OrBareSort lps v eE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
          TrExprCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v Δ eE e' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' T) ∨
        ∃ uE u', eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')) →
    (∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ k' < k,
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k' m' ∧
        ∃ tyE, LiveExprIn H' r tyE ∧
          v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {fvSt dyn H R A F Δ k e cr cp cache eE m Q}, k ≤ fl →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m →
    v2FvStSort7 lps v fvSt → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ →
    v2Sort7OrBareSort lps v eE →
    LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
    lkExprLC eE → tcNoLitProjMData eE = true →
    ((∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' A_ty) ∨
      ∃ uE, eE = .sort uE) →
    (∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ k' < k,
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k' m' ∧
        ∃ rE, LiveExprIn H' r rE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (cfg.rt, cfg.tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {fvSt dyn H R A F Δ k t s tE sE m Q}, k ≤ fl →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m →
    v2FvStSort7 lps v fvSt → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ →
    v2DefEqSortOk lps v tE sE →
    LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
    LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
    lkExprLC tE → lkExprLC sE →
    tcNoLitProjMData tE = true → tcNoLitProjMData sE = true →
    v2DefEqPre bud env cfg.lkenv lps v Δ tE sE →
    (∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False))

/-! ## 2. Basic Properties, FVar-Freshness & Cache Bridges -/

theorem v2SemCallStep_refl (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg) (Δ : VLCtx)
    (fvSt : SfFVarStore) (dyn : SfTcDyn) (R : BitVec 64 → Nat) (H : LkHeapMap) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H H :=
  ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_refl _ _ _, rfl, rfl, rfl, rfl, rfl⟩

theorem v2SemCallStep_trans {cfg Δ fvSt1 fvSt2 fvSt3 dyn1 dyn2 dyn3 R H1 H2 H3}
    (hnd : LkHeapNoDanglingH H1) (hL : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H1 q)
    (h12 : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2)
    (h23 : v2SemCallStep cfg Δ fvSt2 fvSt3 dyn2 dyn3 R H2 H3) :
    v2SemCallStep cfg Δ fvSt1 fvSt3 dyn1 dyn3 R H1 H3 :=
  ⟨fun id d h => h23.1 id d (h12.1 id d h),
   fun id d h hlu => h12.2.1 id d (h23.2.1 id d h hlu) hlu,
   msStep_trans hnd hL h12.2.2.1 h23.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1,
   h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1,
   h23.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   h23.2.2.2.2.2.2.2.trans h12.2.2.2.2.2.2.2⟩

theorem v2CtxCompatCastB_of_callStep {cfg bud env lps v fvSt fvSt' dyn dyn' R H H' Δ}
    (hstep : v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H')
    (hcp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ) :
    v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' Δ :=
  ⟨fun id d e' h1 hlu => hcp.1 id d e' (hstep.2.1 id d h1 (by rw [hlu]; simp)) hlu,
   fun id d e' h1 hlu => hcp.2 id d e' (hstep.2.1 id d h1 (by rw [hlu]; simp)) hlu⟩

theorem v2SemWhnfRel_refl {bud env lkenv lps v fvSt eE}
    (hNo : tcNoLitProjMData eE = true) (hlc : lkExprLC eE) :
    v2SemWhnfRel bud env lkenv lps v fvSt eE eE :=
  ⟨hNo, hlc, v2FVarSuppRel_refl, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ e' _ _ _ htr hcb hT => ⟨e', htr, hcb, hT⟩⟩

theorem v2SemWhnfRel_mono_fvSt {bud env lkenv lps v fvSt1 fvSt2 eE rE}
    (hLe : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2SemWhnfRel bud env lkenv lps v fvSt1 eE rE) :
    v2SemWhnfRel bud env lkenv lps v fvSt2 eE rE :=
  ⟨h.1, h.2.1, v2FVarSuppRel_mono_fvSt hLe h.2.2.1, h.2.2.2.1,
   fun hfv2 => h.2.2.2.2.1 (fun hnf => v2FvStSort7_anti hLe (hfv2 hnf)),
   fun hfv2 => h.2.2.2.2.2.1 (fun hnf => v2FvStSort7_anti hLe (hfv2 hnf)),
   fun Δ e' T hwf hcp2 htr hcb hT =>
     h.2.2.2.2.2.2 Δ e' T hwf
       (fun hnf => v2CtxCompatCastB_of_storeLe hLe (hcp2 hnf)) htr hcb hT⟩

theorem v2SemWhnfRel_trans {bud env lkenv lps v fvSt eE mE rE}
    (h1 : v2SemWhnfRel bud env lkenv lps v fvSt eE mE)
    (h2 : v2SemWhnfRel bud env lkenv lps v fvSt mE rE) :
    v2SemWhnfRel bud env lkenv lps v fvSt eE rE :=
  have hnf1 : lkExprNoFVar mE = false → lkExprNoFVar eE = false := fun hnfM => by
    cases hE : lkExprNoFVar eE with
    | false => rfl
    | true => rw [v2FVarSuppRel_noFVar h1.2.2.1 hE] at hnfM; cases hnfM
  ⟨h2.1, h2.2.1, v2FVarSuppRel_trans h1.2.2.1 h2.2.2.1,
   fun u hu => h2.2.2.2.1 u (h1.2.2.2.1 u hu),
   fun hfv h7 => h2.2.2.2.2.1 (fun hm => hfv (hnf1 hm)) (h1.2.2.2.2.1 hfv h7),
   fun hfv h6 => h2.2.2.2.2.2.1 (fun hm => hfv (hnf1 hm)) (h1.2.2.2.2.2.1 hfv h6),
   fun Δ e' T hwf hcp htr hcb hT => by
     obtain ⟨m', hmTr, hmCb, hdeq1⟩ := h1.2.2.2.2.2.2 Δ e' T hwf hcp htr hcb hT
     have hmT := IsDefEqCastB.trans (.symm hdeq1) hdeq1
     obtain ⟨r', hrTr, hrCb, hdeq2⟩ :=
       h2.2.2.2.2.2.2 Δ m' T hwf (fun hm => hcp (hnf1 hm)) hmTr hmCb hmT
     exact ⟨r', hrTr, hrCb, .trans hdeq1 hdeq2⟩⟩

theorem v2SemInferRel_mono_fvSt {bud env lkenv lps v fvSt1 fvSt2 io eE tyE}
    (hLe : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2SemInferRel bud env lkenv lps v fvSt1 io eE tyE) :
    v2SemInferRel bud env lkenv lps v fvSt2 io eE tyE :=
  ⟨h.1, h.2.1, h.2.2.1, v2FVarSuppRel_mono_fvSt hLe h.2.2.2.1, h.2.2.2.2.1,
   fun hio => ⟨(h.2.2.2.2.2.1 hio).1, (h.2.2.2.2.2.1 hio).2.1,
     fun Δ hwf hcp2 hfvIn =>
       (h.2.2.2.2.2.1 hio).2.2.1 Δ hwf
         (fun hnf => v2CtxCompatCastB_of_storeLe hLe (hcp2 hnf)) hfvIn,
     fun Δ e' hwf hcp2 htr =>
       (h.2.2.2.2.2.1 hio).2.2.2 Δ e' hwf
         (fun hnf => v2CtxCompatCastB_of_storeLe hLe (hcp2 hnf)) htr⟩,
   fun hio Δ e' T hwf hcp2 htr hcb hT =>
     h.2.2.2.2.2.2 hio Δ e' T hwf
       (fun hnf => v2CtxCompatCastB_of_storeLe hLe (hcp2 hnf)) htr hcb hT⟩

theorem v2SemDefEqRel_mono_fvSt {bud env lkenv lps v fvSt1 fvSt2 tE sE}
    (hLe : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2SemDefEqRel bud env lkenv lps v fvSt1 tE sE) :
    v2SemDefEqRel bud env lkenv lps v fvSt2 tE sE :=
  ⟨h.1, fun Δ t' s' hwf hcp2 htrT htrS hcbT hcbS =>
    h.2 Δ t' s' hwf (fun hnf => v2CtxCompatCastB_of_storeLe hLe (hcp2 hnf))
      htrT htrS hcbT hcbS⟩

theorem v2Tc4_noMData_of_noLitProjMData : ∀ {e : LkExpr},
    tcNoLitProjMData e = true → lkExprNoMData e = true
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by simp [tcNoLitProjMData] at h
  | .app _ _, h | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
    simp only [tcNoLitProjMData, lkExprNoMData, Bool.and_eq_true] at h ⊢
    exact ⟨v2Tc4_noMData_of_noLitProjMData h.1, v2Tc4_noMData_of_noLitProjMData h.2⟩
  | .letE _ _ _ _ _, h => by
    simp only [tcNoLitProjMData, lkExprNoMData, Bool.and_eq_true] at h ⊢
    exact ⟨⟨v2Tc4_noMData_of_noLitProjMData h.1.1, v2Tc4_noMData_of_noLitProjMData h.1.2⟩,
      v2Tc4_noMData_of_noLitProjMData h.2⟩

/-- Every fvar in `Δ.entries` is recorded in `fvSt` (from `v2TcSemInvB`). -/
theorem v2Tc4_lookupFVar_in_store {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ id, Δ.lookupFVar id ≠ none → fvSt id ≠ none := by
  rcases hm with ⟨H_sub, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub,
    _, _, _, _, hwf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hch, _, _, _, hst⟩
  have hwfM : LkHeapWf (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) :=
    UnivMpzBoundLeReach.lkHeapMaskTwoZone_wf (UnivMpzBoundLeBase.lkHeapStrictSub_wf hSub hwf)
  have haux : ∀ (head : BitVec 64) (es : List (Option LkName × VLocalDecl)),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        cfg.lkenv lps v (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) head es →
      v2LiveVLCtxMatchesStore fvSt (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) head es.length →
      ∀ id, vLCtxLookupFVar es id ≠ none → fvSt id ≠ none := by
    intro head es; induction es generalizing head with
    | nil => intro _ _ id h; simp [vLCtxLookupFVar] at h
    | cons hd tl ih =>
      intro hchS hstS id hlu
      rcases hd with ⟨fv?, decl⟩
      rcases hstS with ⟨dp, np, fidp, fid0, typ, tyE, hc, hfid0, _, hdec0, hstTl⟩
      have hEqHd : ∀ {dp' np' : BitVec 64} {fid' : LkName},
          LkTwoZoneCtor (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) LkPersistMap.empty head 0
            [dp', np'] (scalarToBytes i64 fid'.hash) → dp' = dp ∧ np' = np := by
        intro dp' np' fid' hc'
        rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩
        · rcases hc'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hos _
            injection hos with h1 h2; injection h2 with h2 _; exact ⟨h1.symm, h2.symm⟩
          · cases hp
        · cases hp
      have hEqFid : ∀ {t1 os1 sc1 t2 os2 sc2 fidp1 fidp2 fid1 fid2},
          LkTwoZoneCtor (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) LkPersistMap.empty dp
            t1 os1 sc1 →
          LkTwoZoneCtor (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) LkPersistMap.empty dp
            t2 os2 sc2 →
          os1[1]? = some fidp1 → os2[1]? = some fidp2 →
          LiveNameIn (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) fidp1 fid1 →
          LiveNameIn (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) fidp2 fid2 → fid1 = fid2 := by
        intro t1 os1 sc1 t2 os2 sc2 fidp1 fidp2 fid1 fid2 hc1 hc2 h1 h2 hn1 hn2
        rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩
        · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hos _
            subst hos; rw [h1] at h2; injection h2 with hfp; subst hfp
            exact liveNameIn_func hwfM hn1 hn2
          · cases hp
        · cases hp
      have hFvIn : ∀ {t1 os1 sc1 fidp1 fid1},
          LkTwoZoneCtor (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) LkPersistMap.empty dp
            t1 os1 sc1 → os1[1]? = some fidp1 →
          LiveNameIn (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) fidp1 fid1 →
          fvSt fid1 ≠ none := by
        intro t1 os1 sc1 fidp1 fid1 hdc1 h1 hfn1
        rcases hdec0 with ⟨_, _, _, hdc0, hfvS⟩ | ⟨_, _, _, _, hdc0, _, hfvS⟩
        · have heq := hEqFid hdc1 hdc0 h1 rfl hfn1 hfid0; rw [heq, hfvS]; simp
        · have heq := hEqFid hdc1 hdc0 h1 rfl hfn1 hfid0; rw [heq, hfvS]; simp
      cases decl with
      | vlam _ =>
        rcases hchS with ⟨dp', np', _, fidp', _, _, _, fid', _, _, _, _,
          hc', hdc', _, hfid', _, _, hfvEq, _, _, _, _, _, hchTl⟩
        obtain ⟨rfl, rfl⟩ := hEqHd hc'; subst hfvEq
        by_cases heq : fid' = id
        · subst heq; exact hFvIn hdc' rfl hfid'
        · have hbf : (fid' == id) = false := beq_eq_false_iff_ne.mpr heq
          simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at hlu
          exact ih np' hchTl hstTl id (by
            cases htl : vLCtxLookupFVar tl id with
            | none => simp [htl] at hlu
            | some _ => simp)
      | vlet _ _ =>
        rcases hchS with ⟨dp', np', _, fidp', _, _, _, _, fid', _, _, _, _,
          hc', hdc', _, hfid', _, _, _, hfvEq, _, _, _, _, _, _, _, _, _, hchTl⟩
        obtain ⟨rfl, rfl⟩ := hEqHd hc'; subst hfvEq
        by_cases heq : fid' = id
        · subst heq; exact hFvIn hdc' rfl hfid'
        · have hbf : (fid' == id) = false := beq_eq_false_iff_ne.mpr heq
          simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at hlu
          exact ih np' hchTl hstTl id (by
            cases htl : vLCtxLookupFVar tl id with
            | none => simp [htl] at hlu
            | some _ => simp)
  exact fun id hlu => haux dyn.head Δ.entries hch hst id hlu

/-- Any expression translating in `Δ` automatically has ALL its fvars in `fvSt` →
`lkExprFVarsGenFresh pfx ngIdx eE` AND `lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0
eE`!
-/
theorem v2Tc4_fvarsFresh_of_trExprS {env lkenv lps pfx0 pfx ng0 ngIdx fvSt}
    (hWfFv : v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt) :
    ∀ {Δ : VLCtx} {eE : LkExpr} {e' : VExpr},
      (∀ id, Δ.lookupFVar id ≠ none → fvSt id ≠ none) →
      tcNoLitProjMData eE = true →
      TrExprS env lkenv lps Δ eE e' →
      lkExprFVarsGenFresh pfx ngIdx eE ∧
        (lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE) := by
  intro Δ eE e' hIn hNo htr
  induction htr with
  | bvar _ | sort _ | const _ =>
    exact ⟨trivial, fun h => by simp [lkExprNoFVar] at h⟩
  | fvar hl =>
    have hne : fvSt _ ≠ none := hIn _ (by rw [hl]; simp)
    cases hfv : fvSt _ with
    | none => exact absurd hfv hne
    | some d => exact ⟨(hWfFv _ d hfv).2, fun _ => (hWfFv _ d hfv).1⟩
  | app _ _ ihf iha =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    obtain ⟨h1, h2⟩ := ihf hIn hNo.1; obtain ⟨h3, h4⟩ := iha hIn hNo.2
    refine ⟨⟨h1, h3⟩, fun hnf ⟨h01, h02⟩ => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    exact hnf.elim (fun hf => h2 hf h01) (fun ha => h4 ha h02)
  | @lam Δ0 _ _ _ _ _ d' _ _ iht ihb | @forallE Δ0 _ _ _ _ _ d' _ _ iht ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hIn' : ∀ id, (Δ0.pushLam none d').lookupFVar id ≠ none →
        fvSt id ≠ none := fun id hlu => hIn id (by
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
      cases h0 : vLCtxLookupFVar Δ0.entries id with
      | none => simp [h0] at hlu
      | some _ => simp [VLCtx.lookupFVar, h0])
    obtain ⟨h1, h2⟩ := iht hIn hNo.1; obtain ⟨h3, h4⟩ := ihb hIn' hNo.2
    refine ⟨⟨h1, h3⟩, fun hnf ⟨h01, h02⟩ => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    exact hnf.elim (fun hf => h2 hf h01) (fun ha => h4 ha h02)
  | @letE Δ0 _ _ _ _ _ t' v' _ _ _ _ _ _ _ iht ihv ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hIn' : ∀ id, (Δ0.pushLet none t' v').lookupFVar id ≠ none →
        fvSt id ≠ none := fun id hlu => hIn id (by
      simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
      cases h0 : vLCtxLookupFVar Δ0.entries id with
      | none => simp [h0] at hlu
      | some _ => simp [VLCtx.lookupFVar, h0])
    obtain ⟨h1, h2⟩ := iht hIn hNo.1.1; obtain ⟨h3, h4⟩ := ihv hIn hNo.1.2
    obtain ⟨h5, h6⟩ := ihb hIn' hNo.2
    refine ⟨⟨h1, h3, h5⟩, fun hnf ⟨h01, h02, h03⟩ => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with (ht | hv) | hb
    · exact h2 ht h01
    · exact h4 hv h02
    · exact h6 hb h03
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

/-- Convert `v2SemWhnfRel` directly into `v2Sem_mapEntryValid` for any WHNF cache slot
(`.whnf`, `.whnfCore`, `.unfold`)! -/
theorem v2SemWhnfRel_to_mapEntryValid {bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H}
    {slot : SfCacheSlot} (hSlot : slot = .whnf ∨ slot = .whnfCore ∨ slot = .unfold)
    {eE rE : LkExpr} {rPtr : BitVec 64}
    (hNoE : tcNoLitProjMData eE = true)
    (hFrE : lkExprFVarsGenFresh pfx ngIdx eE) (hFrR : lkExprFVarsGenFresh pfx ngIdx rE)
    (hRel : v2SemWhnfRel bud env lkenv lps v fvSt eE rE) :
    v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H slot eE rE rPtr := by
  have hBody :
      (∀ u, eE = .sort u → rE = .sort u) ∧
      (lkExprNoFVar eE = true →
        tcNoLitProjMData rE = true ∧ lkExprNoFVar rE = true ∧ lkExprLC rE ∧
        (v2Sort7Type lps v eE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v eE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ eE k' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ eE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx k' T →
          ∃ v', TrExprS env lkenv lps Δ rE v' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE v' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v Δ.toVCtx k' v' T) ∧
      (lkExprNoFVar eE = false →
        lkExprFVarsGenFresh pfx0 ng0 eE ∨
        (tcNoLitProjMData rE = true ∧ lkExprLC rE ∧ v2FVarSuppRel fvSt eE rE ∧
          (v2FvStSort7 lps v fvSt → v2Sort7Type lps v eE → v2Sort7Type lps v rE) ∧
          (v2FvStSort7 lps v fvSt → v2Sort6Bound lps v eE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ eE k' →
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ eE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v Δ.toVCtx k' T →
            ∃ v', TrExprS env lkenv lps Δ rE v' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE v' ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
                False) lps.length v Δ.toVCtx k' v' T)) :=
    ⟨hRel.2.2.2.1,
     fun hnf => ⟨hRel.1, v2FVarSuppRel_noFVar hRel.2.2.1 hnf, hRel.2.1,
       hRel.2.2.2.2.1 (fun h => by rw [hnf] at h; cases h),
       hRel.2.2.2.2.2.1 (fun h => by rw [hnf] at h; cases h),
       fun Δ k' T hwf htr hcb hT =>
         hRel.2.2.2.2.2.2 Δ k' T hwf (fun h => by rw [hnf] at h; cases h) htr hcb hT⟩,
     fun _ => Or.inr ⟨hRel.1, hRel.2.1, hRel.2.2.1,
       fun hfv => hRel.2.2.2.2.1 (fun _ => hfv),
       fun hfv => hRel.2.2.2.2.2.1 (fun _ => hfv),
       fun Δ k' T hwf hcp htr hcb hT =>
         hRel.2.2.2.2.2.2 Δ k' T hwf (fun _ => hcp) htr hcb hT⟩⟩
  refine ⟨hFrE, hFrR, v2Tc4_noMData_of_noLitProjMData hNoE, v2Tc4_noMData_of_noLitProjMData hRel.1,
    ?_⟩
  rcases hSlot with rfl | rfl | rfl <;> exact hBody

/-- Convert `v2Sem_mapFind_ok` cache hit on `.whnf`/`.whnfCore`/`.unfold` directly into
`v2SemWhnfRel` on the queried expression `eE`! -/
theorem v2SemWhnfRel_of_mapFind {bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H}
    {slot : SfCacheSlot} (hSlot : slot = .whnf ∨ slot = .whnfCore ∨ slot = .unfold)
    {Hsem : SemHierarchy (fun k => k ≤ 8)} (_G : V2NonIndGEnvState Hsem bud env)
    (_hvPos : ∀ i < lps.length, 1 ≤ v i) (_hcl : env.Closed)
    {eE kE rE : LkExpr} {rPtr : BitVec 64}
    (hNoE : tcNoLitProjMData eE = true) (heqv : kE.eqv eE = true)
    (hNotFr0 : lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE)
    (hValid : v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H slot kE rE rPtr) :
    v2SemWhnfRel bud env lkenv lps v fvSt eE rE := by
  obtain ⟨_, _, hNmK, _, hM⟩ := hValid
  have hBody :
      (∀ u, kE = .sort u → rE = .sort u) ∧
      (lkExprNoFVar kE = true →
        tcNoLitProjMData rE = true ∧ lkExprNoFVar rE = true ∧ lkExprLC rE ∧
        (v2Sort7Type lps v kE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v kE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ kE k' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx k' T →
          ∃ v', TrExprS env lkenv lps Δ rE v' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE v' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v Δ.toVCtx k' v' T) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfx0 ng0 kE ∨
        (tcNoLitProjMData rE = true ∧ lkExprLC rE ∧ v2FVarSuppRel fvSt kE rE ∧
          (v2FvStSort7 lps v fvSt → v2Sort7Type lps v kE → v2Sort7Type lps v rE) ∧
          (v2FvStSort7 lps v fvSt → v2Sort6Bound lps v kE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE k' →
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v Δ.toVCtx k' T →
            ∃ v', TrExprS env lkenv lps Δ rE v' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE v' ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
                False) lps.length v Δ.toVCtx k' v' T)) := by
    rcases hSlot with rfl | rfl | rfl <;> exact hM
  have hNmE := v2Tc4_noMData_of_noLitProjMData hNoE
  have ⟨hNfEq, hFr0Iff⟩ := lkExpr_eqv_fvar_props (pfx := pfx0) (idx := ng0) hNmK hNmE heqv
  have hSortE : ∀ u, eE = .sort u → rE = .sort u := fun u hEq => by
    subst hEq; cases kE with
    | sort u2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heqv
      subst heqv; exact hBody.1 u2 rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heqv
  cases hnfE : lkExprNoFVar eE with
  | true =>
    obtain ⟨hNoR, hnfR, hlcR, hs7, hs6, hAll⟩ := hBody.2.1 (hNfEq.trans hnfE)
    refine ⟨hNoR, hlcR, v2FVarSuppRel_of_noFVar_r hnfR, hSortE,
      fun _ h7 => hs7 ((v2Sort7Type_eqv_iff hNmK hNmE heqv).mpr h7),
      fun _ h6 => hs6 ((v2Sort6Bound_eqv_iff hNmK hNmE heqv).mpr h6),
      fun Δ e' T hwf _ htrE hcbE hT => ?_⟩
    exact hAll Δ e' T hwf (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
      (v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcbE) hT
  | false =>
    obtain ⟨hNoR, hlcR, hsupp, hs7, hs6, hAll⟩ :=
      (hBody.2.2 (hNfEq.trans hnfE)).resolve_left fun h => hNotFr0 hnfE (hFr0Iff.mp h)
    refine ⟨hNoR, hlcR, v2FVarSuppRel_eqv_l hNmK hNmE heqv hsupp, hSortE,
      fun hfv h7 => hs7 (hfv hnfE) ((v2Sort7Type_eqv_iff hNmK hNmE heqv).mpr h7),
      fun hfv h6 => hs6 (hfv hnfE) ((v2Sort6Bound_eqv_iff hNmK hNmE heqv).mpr h6),
      fun Δ e' T hwf hcp htrE hcbE hT => ?_⟩
    exact hAll Δ e' T hwf (hcp hnfE) (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
      (v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcbE) hT

/-! ## 3. Exact-RC `lkTcFullStepPrev` Combinators & Constant-Depth Dead Branches -/

/-- Lift any `sfMpzBoundLeCompiledEnv` call for `f ∈ sfTcReachL1Fns` into `cCall` on
`lkTcFullStepPrev Γext n`! -/
theorem v2_cCall_l1 {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat} {f : Fn} {ex : Extern}
    (hL1 : ∀ {g : Fn}, g ∈ sfTcReachL1Fns → ∀ xs m Q,
      sfMpzBoundLeCompiledEnv Ψ g.name g.as g.rs xs m Q (fun _ _ _ _ => False) →
      Γext g.name g.as g.rs xs m Q (fun _ _ _ _ => False))
    (hf : f ∈ sfTcReachL1Fns) (hex : ex ∈ lkTcFullRecMod.externs)
    (hnm : ex.name = f.name) (has : ex.as = f.as) (hrs : ex.rs = f.rs)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext n) f.name f.as f.rs xs Q m := by
  have hex' : ({ name := f.name, as := f.as, rs := f.rs } : Extern) ∈ lkTcFullRecMod.externs := by
    cases ex; simp only at hnm has hrs; subst hnm has hrs; exact hex
  exact cCall_fullRec_ext hex' (hL1 hf xs m Q h)

/-- Constant-depth `lk_name_is_nat_op` returns `0#32` on any name not under `"Nat"`! -/
theorem v2Sem_nameIsNatOp_zero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm nmN m} {Q : Post [i32]}
    (hNoNat : ∀ op, nmN ≠ .str (.str .anonymous "Nat".toUTF8.toList) op)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hnm : LiveNameIn H nm nmN) (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_name_is_nat_op" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_extraCompiledSpecs Ψ).has_nameIsNatOp
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz) hSub.1
  have hnmSub := UnivMpzBoundLeReach.liveNameIn_mask_iff.mp (hH ▸ hnm)
  dsimp only [lkNameIsNatOpSpec]
  cases nmN with
  | anonymous => rw [hnmSub, ite_eq_left (by decide)]; exact hQ
  | num _ _ =>
    rcases hnmSub with ⟨_, _, hc, _, _⟩
    have hns : (nm &&& 1#64) = 0#64 := by
      have := hc.2.1; unfold isTaggedScalar at this; simpa using this
    rw [ite_eq_right (by rw [hns]; decide)]
    dsimp only [lkCps, lkObjTagSpec]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨hdr, _, htag, _, _, hmN⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvSub hc
    have ht2 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    exact ⟨hdr, _, by fperm hmN, by rw [ite_eq_left (by rw [ht2]; decide)]; exact hQ⟩
  | str pre s =>
    rcases hnmSub with ⟨pp, _, hc, hpre, _⟩
    have hns : (nm &&& 1#64) = 0#64 := by
      have := hc.2.1; unfold isTaggedScalar at this; simpa using this
    rw [ite_eq_right (by rw [hns]; decide)]
    dsimp only [lkCps, lkObjTagSpec]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨hdr, _, htag, _, _, hmN⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvSub hc
    have ht1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    obtain ⟨F1, hC0⟩ := UnivTcCicEnvWpBase.liveCtor_field_cell64 hinvSub hc (i := 0) (by simp)
    dsimp only [List.getElem_cons_zero] at hC0
    have hAddr0 : nm + BitVec.ofNat 64 (8 + 0 * 8) =
        nm + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) := by rw [BitVec.add_assoc]; rfl
    refine ⟨hdr, _, by fperm hmN, ?_⟩
    rw [ite_eq_right (by rw [ht1]; decide)]
    dsimp only [lkCtorGetSpec]
    refine ⟨pp, F1, by rw [← hAddr0]; exact hC0, ?_⟩
    refine lkAlg_liveName_isStr1 hinvSub hpre (by decide) fun isN hN => ?_
    have hIsN0 : isN = 0#32 := by
      by_cases hne : isN = 0#32
      · exact hne
      · obtain ⟨bs, hpreEq, hM⟩ := hN hne
        have hbs : bs = "Nat".toUTF8.toList := c_bytes_eq_nat hM
        exact absurd (by rw [hpreEq, hbs]) (hNoNat s)
    rw [ite_eq_left hIsN0]; exact hQ

/-- Constant-depth `lk_cinfo_is_rec` returns `0#32` on any non-recursor `LkConstInfo`! -/
theorem v2Sem_cinfoIsRec_zero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm ci cinfo m} {Q : Post [i32]}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hFind : cfg.lkenv.find? nm = some cinfo)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci cinfo) (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_is_rec" [i64] [i32] (ci, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_cinfoIsRec
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz) hSub.1
  have hciSub := UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mp (hH ▸ hci)
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  have hNotRec : ∀ rv, cinfo ≠ .recInfo rv := fun rv h =>
    hLkNi nm (.recInfo rv) (by rw [h] at hFind; exact hFind)
  cases cinfo with
  | recInfo rv => exact absurd rfl (hNotRec rv)
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
    rcases hciSub with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvSub hc
    have hns : isTaggedScalar ci = false := hc.2.1
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by fperm hmC, ?_⟩
    have hne7 : (hdr.tag.setWidth 32 == 7#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32), htag] at ht
      revert ht; decide
    simpa [hne7] using hQ

end

#assert_std3 v2SemWhnfRel
#assert_std3 v2SemInferRel
#assert_std3 v2SemDefEqRel
#assert_std3 v2DefEqSortOk
#assert_std3 v2DefEqPre
#assert_std3 v2SemCallStep
#assert_std3 v2SemCutAt
#assert_std3 v2SemCallStep_refl
#assert_std3 v2SemCallStep_trans
#assert_std3 v2CtxCompatCastB_of_callStep
#assert_std3 v2SemWhnfRel_refl
#assert_std3 v2SemWhnfRel_mono_fvSt
#assert_std3 v2SemWhnfRel_trans
#assert_std3 v2SemInferRel_mono_fvSt
#assert_std3 v2SemDefEqRel_mono_fvSt
#assert_std3 v2Tc4_noMData_of_noLitProjMData
#assert_std3 v2Tc4_lookupFVar_in_store
#assert_std3 v2Tc4_fvarsFresh_of_trExprS
#assert_std3 v2SemWhnfRel_to_mapEntryValid
#assert_std3 v2SemWhnfRel_of_mapFind
#assert_std3 v2_cCall_l1
#assert_std3 v2Sem_nameIsNatOp_zero_ok
#assert_std3 v2Sem_cinfoIsRec_zero_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Core
