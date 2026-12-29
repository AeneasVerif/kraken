/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge — Shard 2: Exact-RC Semantic Invariant, 4-Entry Contract, & Live Kissat
(`SingleFile/UnivV2Tc4DischargeInv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **NameGen Freshness, Rotation, & `LkExpr.eqv` Preservation:**
   `lkNameGenFresh_succ`, `lkNameNotUnder_child`, `lkNameGenFresh_rotate`,
   `lkNameGenFresh_emit_lt`, `lkExprFVarsGenFresh_mono`, `lkExprFVarsGenFresh_of_noFVar`, and
   `lkExpr_eqv_fvar_props`.
2. **Upgraded 0-Obstruction 4-Entry TC Contract (`v2ModeVTcInvHLe`, `v2ModeVTc4EntrySoundLe`):**
   replaces MR 205's obstructed `sfTcCompiledExtEnv` with real `semL2 Γ1b` (backed by
   `sfMpzBoundLeCompiledEnv` + `UnivV2Layer1bGlue`), carrying `V2NonIndGEnvState`,
   `SfBudDownClosed`, `v2ExtFramedSplit`, and `lkenv.quotInit = false`.
3. **Single-Witness Exact-RC + Semantic + Live Mode-V Inductive Invariant (`v2TcSemInv`):**
   parameterized by `dyn : SfTcDyn` and sharing a single witness tuple `(mF, mExt, mEnv, H_real,
   cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes)` with `SfTcMemSafeInvAtMemReachEx`,
   adding `CtxWfCastB`, `LiveVLCtxChainWfCastB`, `SfCtxCompatCastB`, `v2TcFVarStoreWf`,
   `v2TcSemCachesValid`, and `m.inter ro.mem = ∅`.
4. **Live Kissat Mode-V Zero-Mutation Miss on `.lit`-Free Terms (`v2Tc4_nb5Recog_miss_of_noLit`,
   `v2Tc4_accelCb_live_miss_ok`):**
   proves that on ANY `tcNoLitProjMData eE = true` expression, real compiled `lk_sf_v2_accel_cb`
   on live `hooks = blk + 400#64 ≠ 0#64` provably misses at `lk_sf_v2_nb5_recognize` (step 28:
   `tag(aSymP) ≠ 9#32`) with **ZERO heap, cache, env, or `mvTc` mutation (`m' = m`)**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeInv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal)
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkCps)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp KissatWitness FullWpCanon FullWpL2Api NativeBinMulti NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov LiveVLCtxChainWfCastB SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcSupp rcFull LkHeapMpzWf LkRcInv)
open UnivTcDefEqDeltaWpBase (LiveFootprint LkHeapNoDanglingH LkLiveObjAtH lkExprTag)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (SfTcMemSafeCfg SfMemSafeCachesWf LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (AllocFramedIn msLocRc)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapStrictSub SfTcMemSafeInvAtMemReachEx RawBaseFramedIn
  SfEnvCovPinned msTcFixedMem)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone)
open UnivTcFullCicBase
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec)
open UnivV2AccelTcSafeNb5Wp (lkSfV2NativeBinCbSpec lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RecognizeSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo (lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
  plug_twoZoneExt_split_goodMpz plug_liveName_to_upNameAt)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivV2SimpleIndSafeState (v2HeapInv v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignDriverCbL1 (sfCanonΓ2Plain_has_kissatCb_all25
  sfV2AccelCbEnv_has_accel_cb_kissat_safe)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓ2Plain sfCanonΓ1bPlain sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4DischargeInv leaked arch imports: {arch.toList}"

/-! ## 1. NameGen Freshness, Rotation, & `LkExpr.eqv` Preservation Lemmas -/

private def lkNameSize : LkName → Nat
  | .anonymous => 0
  | .str p _ => lkNameSize p + 1
  | .num p _ => lkNameSize p + 1

private theorem lkNameNotUnder_of_size_lt :
    ∀ (x y : LkName), lkNameSize x < lkNameSize y → lkNameNotUnder y x
  | .anonymous, _, _ => trivial
  | .str p _, y, h =>
    ⟨fun heq => by subst heq; simp [lkNameSize] at h; omega,
     lkNameNotUnder_of_size_lt p y (by simp [lkNameSize] at h; omega)⟩
  | .num p _, y, h =>
    ⟨fun heq => by subst heq; simp [lkNameSize] at h; omega,
     lkNameNotUnder_of_size_lt p y (by simp [lkNameSize] at h; omega)⟩

public section

/-- `lkNameGenFresh` is preserved across incrementing `idx → idx + 1`. -/
theorem lkNameGenFresh_succ {pfx nm : LkName} {idx : Nat}
    (h : lkNameGenFresh pfx idx nm) : lkNameGenFresh pfx (idx + 1) nm :=
  ⟨fun j hj => Nat.lt_succ_of_lt (h.1 j hj), h.2⟩

/-- `lkNameNotUnder` propagates to any child prefix `.num root k`. -/
theorem lkNameNotUnder_child {root : LkName} (k : Nat) :
    ∀ {nm : LkName}, lkNameNotUnder root nm → lkNameNotUnder (.num root k) nm
  | .anonymous, _ => trivial
  | .str p _, ⟨_, hp⟩ =>
    ⟨fun h => by subst h; exact hp.1 rfl, lkNameNotUnder_child k hp⟩
  | .num p _, ⟨_, hp⟩ =>
    ⟨fun h => by subst h; exact hp.1 rfl, lkNameNotUnder_child k hp⟩

/-- `lkNameGenFresh` is preserved across `0xFFFFFFFF` prefix rotation
`(pfx, idx) ↦ (.num pfx 0xFFFFFFFF, 0)`! -/
theorem lkNameGenFresh_rotate {pfx nm : LkName} {idx : Nat}
    (h : lkNameGenFresh pfx idx nm) :
    lkNameGenFresh (.num pfx 0xFFFFFFFF) 0 nm :=
  ⟨fun j hj => by
     subst hj; exact False.elim (h.2.1 rfl),
   lkNameNotUnder_child 0xFFFFFFFF h.2⟩

/-- Every newly emitted name `.num pfx idx` is strictly NOT `lkNameGenFresh pfx idx` AND becomes
`lkNameGenFresh pfx (idx + 1)`! -/
theorem lkNameGenFresh_emit_lt {pfx : LkName} {idx : Nat} :
    ¬ lkNameGenFresh pfx idx (.num pfx idx) ∧
    lkNameGenFresh pfx (idx + 1) (.num pfx idx) := by
  have hNeSelf : pfx ≠ .num pfx 0xFFFFFFFF := fun heq => by
    have hsz := congrArg lkNameSize heq; simp [lkNameSize] at hsz
  refine ⟨fun h => Nat.lt_irrefl idx (h.1 idx rfl),
    ⟨fun j hj => by injection hj with _ hEq; subst hEq; exact Nat.lt_succ_self idx,
     ⟨hNeSelf, lkNameNotUnder_of_size_lt pfx (.num pfx 0xFFFFFFFF) (by simp [lkNameSize])⟩⟩⟩

/-- `lkExprFVarsGenFresh` is monotone under any `lkNameGenFresh` implication. -/
theorem lkExprFVarsGenFresh_mono {pfx1 pfx2 : LkName} {idx1 idx2 : Nat}
    (himp : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm) :
    ∀ {e : LkExpr}, lkExprFVarsGenFresh pfx1 idx1 e → lkExprFVarsGenFresh pfx2 idx2 e := by
  intro e; induction e with
  | fvar nm => exact himp nm
  | bvar _ | sort _ | const _ _ | mvar _ | lit _ => intro _; trivial
  | app _ _ ih1 ih2 => rintro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => rintro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => rintro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih

/-- Any `fvar`-free expression is vacuously `lkExprFVarsGenFresh` for EVERY `(pfx, idx)`! -/
theorem lkExprFVarsGenFresh_of_noFVar (pfx : LkName) (idx : Nat) :
    ∀ {e : LkExpr}, lkExprNoFVar e = true → lkExprFVarsGenFresh pfx idx e := by
  intro e; induction e with
  | fvar _ => intro h; simp [lkExprNoFVar] at h
  | bvar _ | sort _ | const _ _ | mvar _ | lit _ => intro _; trivial
  | app _ _ ih1 ih2 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih

/-- Two `.mdata`-free `LkExpr`s with `e1.eqv e2 = true` have identical `lkExprNoFVar` and
`lkExprFVarsGenFresh`! -/
theorem lkExpr_eqv_fvar_props {pfx : LkName} {idx : Nat} :
    ∀ {e1 e2 : LkExpr}, lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
      (lkExprNoFVar e1 = lkExprNoFVar e2) ∧
      (lkExprFVarsGenFresh pfx idx e1 ↔ lkExprFVarsGenFresh pfx idx e2) := by
  intro e1; induction e1 with
  | bvar _ =>
    intro e2 _ _ heq; cases e2 with
    | bvar _ => exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | fvar id1 =>
    intro e2 _ _ heq; cases e2 with
    | fvar id2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | mvar _ =>
    intro e2 _ _ heq; cases e2 with
    | mvar _ => exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | sort _ =>
    intro e2 _ _ heq; cases e2 with
    | sort _ => exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | const _ _ =>
    intro e2 _ _ heq; cases e2 with
    | const _ _ => exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lit _ =>
    intro e2 _ _ heq; cases e2 with
    | lit _ => exact ⟨rfl, Iff.rfl⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | app f1 a1 ihf iha =>
    intro e2 hnm1 hnm2 heq; cases e2 with
    | app f2 a2 =>
      simp only [lkExprNoMData, Bool.and_eq_true] at hnm1 hnm2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      have ⟨h1, h2⟩ := ihf hnm1.1 hnm2.1 heq.1
      have ⟨h3, h4⟩ := iha hnm1.2 hnm2.2 heq.2
      exact ⟨by simp [lkExprNoFVar, h1, h3], and_congr h2 h4⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lam _ d1 b1 _ ihd ihb =>
    intro e2 hnm1 hnm2 heq; cases e2 with
    | lam _ d2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at hnm1 hnm2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq
      have ⟨h1, h2⟩ := ihd hnm1.1 hnm2.1 heq.1
      have ⟨h3, h4⟩ := ihb hnm1.2 hnm2.2 heq.2
      exact ⟨by simp [lkExprNoFVar, h1, h3], and_congr h2 h4⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | forallE _ d1 b1 _ ihd ihb =>
    intro e2 hnm1 hnm2 heq; cases e2 with
    | forallE _ d2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at hnm1 hnm2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq
      have ⟨h1, h2⟩ := ihd hnm1.1 hnm2.1 heq.1
      have ⟨h3, h4⟩ := ihb hnm1.2 hnm2.2 heq.2
      exact ⟨by simp [lkExprNoFVar, h1, h3], and_congr h2 h4⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ t1 v1 b1 _ iht ihv ihb =>
    intro e2 hnm1 hnm2 heq; cases e2 with
    | letE _ t2 v2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at hnm1 hnm2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at heq
      have ⟨h1, h2⟩ := iht hnm1.1.1 hnm2.1.1 heq.1.1.2
      have ⟨h3, h4⟩ := ihv hnm1.1.2 hnm2.1.2 heq.1.2
      have ⟨h5, h6⟩ := ihb hnm1.2 hnm2.2 heq.2
      exact ⟨by simp [lkExprNoFVar, h1, h3, h5], and_congr h2 (and_congr h4 h6)⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | mdata _ _ => intro _ hnm1 _ _; simp [lkExprNoMData] at hnm1
  | proj _ _ c1 ihc =>
    intro e2 hnm1 hnm2 heq; cases e2 with
    | proj _ _ c2 =>
      simp only [lkExprNoMData] at hnm1 hnm2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ihc (e2 := c2) hnm1 hnm2 heq.2
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq

/-! ## 2. Upgraded 0-Obstruction 4-Entry Contract (`v2ModeVTcInvHLe`, `v2ModeVTc4EntrySoundLe`) -/

/-- Exact counterpart of `v2ModeVTcInvH` retaining `v2ExtFramedSplit` (which `v2AdAlignRunMem`
already carries at entry and preserves at exit!) so `ext0` partitions cleanly into `rawBase`,
`cs.bufLive`, `A_ext` (Mode-V block), and `A` (`ctxRaw`/`opsRaw`/`F_out0`). -/
@[expose] def v2ModeVTcInvHLe (ro : RoState)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (cleanEntry : Bool)
    (R_keep : Bag) (F_out0 : Mem 64 → Prop)
    (H : LkHeapMap) (r_out : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (fl d1 d2 dn : BitVec 64) (te pad le0 err0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap)
    (td : LkDecodeTcStateData) (ed : LkDecodeEnvData) (hBag0 : Bag) (mH0 : Mem 64),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    fl.toNat ≤ 128 ∧
    (cleanEntry = true → te = 0#32 ∧ fl = 128#64) ∧
    (te = 0#32 → d1 = 0#64 ∧ d2 = 0#64 ∧ dn = 0#64) ∧
    v2AlignTcInv (H, ext0) stRaw envRaw td ∧
    td.envVer = lkTcEnvVerTag envRaw ed.ver ∧
    (∃ pfxNm : LkName, LiveNameIn H td.ngPfx pfxNm ∧
      v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td) ∧
    v2AlignEnvInv (H, ext0) envRaw ed ∧
    LkEnvDataReflectsLkEnv H ed lkenv ∧
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
        mOut0 mTbl0,
      univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H, ext0) hBag0 mH0) ∧
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext0 mH0 ∧
    (∀ q, ed.bag q ≤ R_keep q) ∧
    m.inter ro.mem = ∅ ∧
    v2HeapInv H (bagAdd (v2BagOfTcTmp 1#64 d1 d2 dn) (bagAdd (v2BagOfOptPtr r_out)
      (bagAdd td.bag (bagAdd hBag0 R_keep)))) ∧
    v2ExtFramedSplit ext0 0#64 stRaw envRaw ed td
      (Eq mH0 ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 fl te pad d1 d2 dn
       (blk + 400#64) 134217728#64 ⋆
     td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
     cell (t := i32) (opsRaw + 48#64) err0 ⋆
     (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m

/-- **Upgraded 0-Obstruction 4-Entry Compiled TC Contract (`v2ModeVTc4EntrySoundLe`):**
formulated directly over `Γ2 : Env` (instantiated to `semL2 Γ1b`, backed by
`sfMpzBoundLeCompiledEnv` + `UnivV2Layer1bGlue` so `lk_lctx_mk_pi`/`lk_lctx_mk_lambda` work on
arbitrary `.fvar`-bearing bodies and `LkHeapMpzBoundLe` holds natively!), carrying
`V2NonIndGEnvState boundedHierarchy8 bud env`, `SfBudDownClosed bud`, and
`lkenv.quotInit = false`! -/
@[expose] def v2ModeVTc4EntrySoundLe (ro : RoState) (Γ2 : Env) : Prop :=
  ∀ (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (v : Nat → Nat)
    (R_keep : Bag) (F_out0 : Mem 64 → Prop),
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → tc ≠ 0#64 →
    tc + 8#64 ≠ 0#64 →
    lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
    TcCastMeta (fun k => k ≤ 8) bud env oc lkenv →
    V2NonIndGEnvState boundedHierarchy8 bud env →
    SfBudDownClosed bud →
    SfBudAll3ArityOk bud env →
    SfBudAll3DefEqOk bud env →
    EnvFreshAligned lkenv env →
    EnvUsesOnlyDeclared env →
    v2TcEnvNoKernelHookShadow lkenv env →
    v2TcLkEnvNonIndBound8 lkenv →
    lkenv.quotInit = false →
    (∀ i, v i ≤ 3) →
    -- 1. `lk_tc_check`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m1 : Mem 64},
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) ePtr → LiveExprIn H1 ePtr eE →
      HeapReach H1 (rcSupp R_keep) lpPtr → LiveLpsIn H1 lpPtr lps → lps.Nodup →
      tcBound8Expr eE = true → lkExprLC eE →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
      Γ2 "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → v2ModeVTcInferPost bud env oc lkenv lps v H' eE r))
        (fun _ _ _ _ => False)) ∧
    -- 2. `lk_tc_ensure_sort`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr}
        {x' sortE' : VExpr} {w : VLevel} {m1 : Mem 64},
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) sortEPtr →
      (tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr) →
      LiveExprIn H1 sortEPtr sE → lkExprNoMData sE = true → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty sE sortE' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w) →
      Γ2 "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')))
        (fun _ _ _ _ => False)) ∧
    -- 3. `lk_tc_is_prop`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tyPtr : BitVec 64} {tyE : LkExpr}
        {ty' : VExpr} {u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tyPtr → LiveExprIn H1 tyPtr tyE →
      tcBound8Expr tyE = true → lkExprNoMData tyE = true → lkExprLC tyE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE →
      TrExprS env lkenv lps .empty tyE ty' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u) →
      Γ2 "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)))
        (fun _ _ _ _ => False)) ∧
    -- 4. `lk_tc_is_def_eq`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tPtr sPtr : BitVec 64} {tE sE : LkExpr}
        {t' s' : VExpr} {w u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tPtr → HeapReach H1 (rcSupp R_keep) sPtr →
      LiveExprIn H1 tPtr tE → LiveExprIn H1 sPtr sE →
      lkExprNoMData tE = true → lkExprNoMData sE = true → lkExprLC tE → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u) →
      Γ2 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort w)))
        (fun _ _ _ _ => False))

/-! ## 3. Single-Witness Exact-RC + Semantic + Live Kissat Inductive TC Invariant (`v2TcSemInv`) -/

/-- Exact well-formedness of the monotone `.fvar` store `fvSt` relative to initial NameGen
`(pfxNm0, ngIdx0)` and current NameGen `(pfxNm, ngIdx)`. -/
@[expose] def v2TcFVarStoreWf (pfxNm0 pfxNm : LkName) (ngIdx0 ngIdx : Nat)
    (fvSt : SfFVarStore) : Prop :=
  ∀ id d, fvSt id = some d →
    ¬ lkNameGenFresh pfxNm0 ngIdx0 id ∧ lkNameGenFresh pfxNm ngIdx id

/-- Open-context WHNF map cache validity synced to `(fvSt, pfxNm0, ngIdx0, pfxNm, ngIdx)`! -/
@[expose] def v2TcSemWhnfMapValid (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfxNm0 pfxNm : LkName) (ngIdx0 ngIdx : Nat)
    (fvSt : SfFVarStore) (H : LkHeapMap) (es : List LkExprMapEntryVal) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  ∀ e ∈ es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (lkExprNoFVar kE = true → lkExprLC kE →
        (TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty kE →
          ∀ k' T, TrExprS env lkenv lps .empty kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T →
            ∃ v', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
              TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty vE ∧
              TrExprS env lkenv lps .empty vE v' ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' v' T) ∧
        (∀ k' T, TrExprS env lkenv lps .empty kE k' →
          env.HasType lps.length [] k' T →
          ∃ v', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprS env lkenv lps .empty vE v' ∧ env.IsDefEq lps.length [] k' v' T)) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            SfCtxCompatCastB (fun k => k ≤ 8) bud env oc lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
            ∃ v', TrExprS env lkenv lps Δ vE v' ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' v' T))

/-- Full 7-cache inductive semantic validity synced to `(fvSt, pfxNm0, ngIdx0, pfxNm, ngIdx)`! -/
@[expose] def v2TcSemCachesValid (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfxNm0 pfxNm : LkName) (ngIdx0 ngIdx : Nat)
    (fvSt : SfFVarStore) (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  -- `c0` (`mInfer` = `infer_type_chk`):
  (∀ e ∈ cs.mInfer.es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (lkExprNoFVar kE = true →
        v2ModeVTcInferPost bud env oc lkenv lps v H kE e.val ∧
        (∀ k' T, TrExprS env lkenv lps .empty kE k' →
          env.HasType lps.length [] k' T →
          ∃ r', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprS env lkenv lps .empty vE r' ∧ env.HasType lps.length [] k' r')) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧
          ∀ (Δ : VLCtx) (e' : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            SfCtxCompatCastB (fun k => k ≤ 8) bud env oc lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE e' →
            ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧ u.WF lps.length ∧ u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)))) ∧
  -- `c1` (`mInferOnly` = `infer_type_inf`):
  (∀ e ∈ cs.mInferOnly.es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (∀ uE, kE = .sort uE → vE = .sort (.succ uE)) ∧
      (lkExprNoFVar kE = true →
        (∀ k' T, TrExprS env lkenv lps .empty kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T →
          ∃ r' r2, lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty vE ∧
            TrExprS env lkenv lps .empty vE r' ∧ vExprLevelEquiv r' r2 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' r2) ∧
        ((∃ k' T u, TrExprS env lkenv lps .empty kE k' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T ∧ u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] T (.sort u)) →
          v2ModeVTcInferPost bud env oc lkenv lps v H kE e.val) ∧
        (∀ k' T, TrExprS env lkenv lps .empty kE k' →
          env.HasType lps.length [] k' T →
          ∃ r', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprS env lkenv lps .empty vE r' ∧ env.HasType lps.length [] k' r')) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            SfCtxCompatCastB (fun k => k ≤ 8) bud env oc lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
            (∃ r' r2, TrExprS env lkenv lps Δ vE r' ∧ vExprLevelEquiv r' r2 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r2) ∧
            ((∃ u0, u0.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx T (.sort u0)) →
              ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧ u.WF lps.length ∧ u.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r' ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u))))) ∧
  -- `c2` (`mWhnf`), `c3` (`mWhnfCore`), `c4` (`mUnfold`):
  v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mWhnf.es ∧
  v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mWhnfCore.es ∧
  v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mUnfold.es ∧
  -- `s0` (`pDefEq`):
  (∀ e ∈ cs.pDefEq.es, e.state ≠ 0#64 →
    ∀ aE bE, LiveExprIn H e.a aE → LiveExprIn H e.b bE →
      lkExprFVarsGenFresh pfxNm ngIdx aE ∧ lkExprFVarsGenFresh pfxNm ngIdx bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true ∧
      (lkExprNoFVar aE = true → lkExprNoFVar bE = true → lkExprLC aE → lkExprLC bE →
        (TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty aE →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty bE →
          (∀ a' b' w u, TrExprS env lkenv lps .empty aE a' → TrExprS env lkenv lps .empty bE b' →
            w.eval v ≤ 8 →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' (.sort w) →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] b' (.sort u) →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' b' (.sort w)) ∧
          (∀ a' b' A, TrExprS env lkenv lps .empty aE a' → TrExprS env lkenv lps .empty bE b' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' A →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] b' A →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' b' A)) ∧
        (∀ a' b' T1 T2, TrExprS env lkenv lps .empty aE a' → TrExprS env lkenv lps .empty bE b' →
          env.HasType lps.length [] a' T1 → env.HasType lps.length [] b' T2 →
          env.IsDefEq lps.length [] a' b' T1)) ∧
      ((lkExprNoFVar aE = false ∨ lkExprNoFVar bE = false) →
        (lkExprFVarsGenFresh pfxNm0 ngIdx0 aE ∧ lkExprFVarsGenFresh pfxNm0 ngIdx0 bE) ∨
        (∀ (Δ : VLCtx) (a' b' : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          SfCtxCompatCastB (fun k => k ≤ 8) bud env oc lkenv lps v fvSt Δ →
          TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
          (∀ A, HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' A →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' A →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' A) ∧
          (∀ w u, w.eval v ≤ 8 →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' (.sort w) →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' (.sort u) →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' (.sort w))))) ∧
  -- `s1` (`pFail`):
  (∀ e ∈ cs.pFail.es, e.state ≠ 0#64 →
    ∀ aE bE, LiveExprIn H e.a aE → LiveExprIn H e.b bE →
      lkExprFVarsGenFresh pfxNm ngIdx aE ∧ lkExprFVarsGenFresh pfxNm ngIdx bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true)

/-- **Single-Witness Body Shared With `SfTcMemSafeInvAtMemReachEx` (`v2TcSemBody`):**
exposes ONE shared witness tuple `(mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
ngPfx, ngIdx, pfxNm, lctxNodes)` so exact-RC ops and semantic ops never duplicate state! -/
@[expose] def v2TcSemBody (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfxNm0 : LkName) (ngIdx0 : Nat) (fvSt : SfFVarStore)
    (H_sub : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (k : Nat) (m : Mem 64)
    (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let H := lkHeapMaskTwoZone H_sub
  m.inter ro.mem = ∅ ∧
  F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
  extInv H_real R_ext A_ext mExt ∧
  SfEnvCovPinned cfg H_real mEnv ∧
  RawBaseFramedIn cfg rawBase mEnv ∧
  LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
  (∀ p, rawBase p = none ∨ A_ext p = none) ∧
  (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
  (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
  (∀ p, A_base p = none ∨ A p = none) ∧
  LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
  (∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e) ∧
  LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
  (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
  LkRcInv H_real R_tot ∧
  (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
  SfMemSafeCachesWf H_real R_pin cs ∧
  dyn.fl.toNat ≤ k ∧
  (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
  LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
  lctxNodes.length = Δ.entries.length ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
  (dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
    (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP))) ∧
  LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
  (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
   (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m ∧
  -- Semantic invariants synced to the EXACT SAME `(H, dyn, cs, ngPfx, ngIdx, pfxNm)`:
  (∀ id, lkNameGenFresh pfxNm0 ngIdx0 id → lkNameGenFresh pfxNm ngIdx.toNat id) ∧
  v2TcFVarStoreWf pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt ∧
  UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries ∧
  CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx ∧
  LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v H dyn.head Δ.entries ∧
  SfCtxCompatCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v fvSt Δ ∧
  (dyn.lpP = 0#64 ∨ LiveLpsIn H dyn.lpP lps) ∧
  v2TcSemCachesValid bud env cfg.lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt H cs

/-- **Exact-RC + Semantic + Live Kissat Mode-V Inductive TypeChecker Invariant (`v2TcSemInv`):**
parameterized by `dyn : SfTcDyn` and packing `v2TcSemBody` with `H = lkHeapMaskTwoZone H_sub`! -/
@[expose] def v2TcSemInv (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfxNm0 : LkName) (ngIdx0 : Nat) (fvSt : SfFVarStore) (dyn : SfTcDyn)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (H_sub : LkHeapMap) (mF mExt mEnv : Mem 64) (H_real : LkHeapMap)
    (cs : SfTcCaches) (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    H = lkHeapMaskTwoZone H_sub ∧
    v2TcSemBody ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt H_sub R A F Δ k m
      mF mExt mEnv H_real dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes

/-- Zero-overhead 1-line projection `v2TcSemInv → SfTcMemSafeInvAtMemReachCleanEx`! -/
theorem v2TcSemInv.to_memSafe {ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn
    H R A F Δ k m}
    (h : v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m) :
    SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F Δ.entries.length k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, _⟩
  exact ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm⟩, hH⟩

/-- Fuel monotonicity `k1 ≤ k2` on `v2TcSemInv`. -/
theorem v2TcSemInv_mono {ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ
    k1 k2 m}
    (hle : k1 ≤ k2)
    (h : v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k1 m) :
    v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k2 m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, hsem⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, Nat.le_trans h21 hle, h22, h23, h24, h25, h26, h27,
    h28, h29, h30, hm, hsem⟩

/-! ## 4. Live Kissat Mode-V Zero-Mutation Miss on `.lit`-Free Terms -/

/-- Helper: extract tag & `isTaggedScalar = false` from `LiveExprIn` + `LkLiveHeapInv`. -/
private theorem liveExpr_ro_tag {rt p : BitVec 64} {H : LkHeapMap} {eE : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p eE) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.toNat = lkExprTag eE ∧ (cell64 p hdr.toWord ⋆ R) m := by
  have fromC : ∀ {t : Nat} {os : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t os sc → t = lkExprTag eE →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        hdr.tag.toNat = lkExprTag eE ∧ (cell64 p hdr.toWord ⋆ R) m := by
    intro t os sc hc ht
    obtain ⟨hdr, R, htg, _, _, hmH⟩ := liveCtor_sep hinv hc
    have hmH' : (cell64 p hdr.toWord ⋆ array64 (p + 8#64) os ⋆
        bytes (p + BitVec.ofNat 64 (8 + os.length * 8)) sc ⋆ R) m := hmH
    exact ⟨hc.1, hc.2.1, hdr, array64 (p + 8#64) os ⋆
      bytes (p + BitVec.ofNat 64 (8 + os.length * 8)) sc ⋆ R, ht ▸ htg, by fperm hmH'⟩
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact fromC hc rfl
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact fromC hc rfl
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl

/-- Helper: `lkRoIsPtrSpec` on a live non-scalar heap pointer `p`. -/
private theorem ro_isPtr_live {p : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hQ : Q (1#32, ()) m) :
    lkCps lkRoIsPtrSpec (p, ()) Q m := by
  dsimp only [lkCps, lkRoIsPtrSpec]
  have hev : (p &&& 1#64) = 0#64 := by
    unfold isTaggedScalar at hns; simpa [bne_iff_ne] using hns
  rw [show (p != 0#64 && (p &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hp0, hev],
    ite_eq_left rfl]
  exact hQ

/-- Pure `<= std3` bitfield extraction for `hdrTag` & `hdrNumObjs` on `LeanObjHdr.toWord`
(ZERO `bv_decide`!). -/
private theorem leanObjHdr_toWord_fields (h : LeanObjHdr) :
    hdrTag h.toWord = h.tag.setWidth 32 ∧ hdrNumObjs h.toWord = h.other.setWidth 32 := by
  have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
    (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
  refine ⟨?_, ?_⟩
  · unfold hdrTag LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.ushiftRight_eq']
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (56 : BitVec 64).toNat = 56 from rfl,
      h255 i hi]
    by_cases h8 : i < 8
    · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega,
        show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
        BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
        BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
        BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega), show 56 + i - 56 = i by omega]
    · simp [h8, BitVec.getLsbD_of_ge h.tag i (by omega)]
  · unfold hdrNumObjs LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.ushiftRight_eq']
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (48 : BitVec 64).toNat = 48 from rfl,
      h255 i hi]
    by_cases h8 : i < 8
    · simp [h8, show i < 64 by omega, show 48 + i < 64 by omega, show ¬ (48 + i < 32) by omega,
        show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega,
        BitVec.getLsbD_of_ge h.rc (48 + i) (by omega),
        BitVec.getLsbD_of_ge h.csSz (48 + i - 32) (by omega), show 48 + i - 48 = i by omega]
    · simp [h8, BitVec.getLsbD_of_ge h.other i (by omega)]

/-- Helper: `lkRoObjTagSpec` on a live `LkExpr` node using `LkLiveHeapInv`. -/
private theorem ro_objTag_live {rt p : BitVec 64} {H : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p eE)
    (hQ : Q (BitVec.ofNat 32 (lkExprTag eE), ()) m) :
    lkCps lkRoObjTagSpec (p, ()) Q m := by
  obtain ⟨hp0, hns, hdr, R, htg, hmH⟩ := liveExpr_ro_tag hinv he
  have hev : (p &&& 1#64) = 0#64 := by
    unfold isTaggedScalar at hns; simpa [bne_iff_ne] using hns
  have ⟨hTagW, _⟩ := leanObjHdr_toWord_fields hdr
  dsimp only [lkCps, lkRoObjTagSpec]
  refine Or.inr (Or.inr ⟨hdr.toWord, R, hp0, hev, hmH, ?_⟩)
  have hEq : hdrTag hdr.toWord = BitVec.ofNat 32 (lkExprTag eE) := by
    rw [hTagW]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, htg, BitVec.toNat_ofNat]
  rwa [hEq]

/-- Helper: `lkRoExprIsGroundSpec` on a live `LkExpr` node using `LkLiveHeapInv`. -/
private theorem ro_exprIsGround_live {rt p : BitVec 64} {H : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p eE)
    (hQ : Q (if exprDataIsGround eE.data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) Q m := by
  obtain ⟨hp0, hns, hdr0, R0, htg0, hmH0⟩ := liveExpr_ro_tag hinv he
  have hev : (p &&& 1#64) = 0#64 := by
    unfold isTaggedScalar at hns; simpa [bne_iff_ne] using hns
  obtain ⟨hdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hmED' : (cell64 p hdr.toWord ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< (3 : Nat))) eE.data ⋆ Re) m := hmED
  have hHdrEq : hdr.toWord = hdr0.toWord :=
    Option.some.inj ((loadVal_cell64 (by fperm hmED')).symm.trans (loadVal_cell64 hmH0))
  have ⟨_, hNoW⟩ := leanObjHdr_toWord_fields hdr
  have ⟨hTagW0, _⟩ := leanObjHdr_toWord_fields hdr0
  have hTagVal : hdrTag hdr.toWord = BitVec.ofNat 32 (lkExprTag eE) := by
    rw [hHdrEq, hTagW0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, htg0, BitVec.toNat_ofNat]
  have hUltF : (11#32).ult (hdrTag hdr.toWord) = false := by
    rw [hTagVal]; cases eE <;> dsimp only [lkExprTag] <;> decide
  have hNoEq : (hdrNumObjs hdr.toWord).setWidth 64 = hdr.other.setWidth 64 := by
    rw [hNoW]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  have hShEq : ((hdrNumObjs hdr.toWord).setWidth 64 <<< (3 : BitVec 64)) =
      (hdr.other.setWidth 64 <<< (3 : Nat)) := by
    rw [hNoEq, BitVec.shiftLeft_eq']; rfl
  dsimp only [lkCps, lkRoExprIsGroundSpec]
  refine Or.inr (Or.inr ⟨hdr.toWord, eE.data, Re, hp0, hev, ?_, hUltF, hQ⟩)
  rw [hShEq]; exact hmED'

/-- Helper: `lkRoCtorGetSpec` at field `0` of a 2-field constructor node. -/
private theorem ro_ctorGet0 {rt p fP aP : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} {Q0 : Post [i64]} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [fP, aP] sc)
    (h0 : Q0 (fP, ()) m) : lkCps lkRoCtorGetSpec (p, 0#32, ()) Q0 m := by
  obtain ⟨R0, hm0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  have hA0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + BitVec.ofNat 64 (8 + 0 * 8) := by
    change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
  exact ⟨fP, R0, hA0.symm ▸ hm0, h0⟩

/-- Helper: `lkRoCtorGetSpec` at field `1` of a 2-field constructor node. -/
private theorem ro_ctorGet1 {rt p fP aP : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} {Q1 : Post [i64]} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [fP, aP] sc)
    (h1 : Q1 (aP, ()) m) : lkCps lkRoCtorGetSpec (p, 1#32, ()) Q1 m := by
  obtain ⟨R1, hm1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
  have hA1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + BitVec.ofNat 64 (8 + 1 * 8) := by
    change p + 8#64 + 8#64 = p + 16#64; rw [BitVec.add_assoc]; rfl
  exact ⟨aP, R1, hA1.symm ▸ hm1, h1⟩

/-- **Live Kissat Mode-V Tier-2 Zero-Mutation Miss on `.lit`-Free Terms
(`v2Tc4_nb5Recog_miss_of_noLit`):**
on ANY `tcNoLitProjMData eE = true` expression, real compiled `lk_sf_v2_nb5_recognize` provably
returns `0#32` with **`m' = m`** (literally ZERO bytes modified in `nbTrig`, `H`, `mEnv`, or
`mvTc`, NEVER even reading `ro.mem` or `tableFind`)! -/
theorem v2Tc4_nb5Recog_miss_of_noLit (ro : RoState) {M : Nat}
    {rt e ev tbl nEnt out : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {A_tot : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {evNm : LkName}
    {m : Mem 64} {Q : Post [i32]}
    (hAlg : LkAlgHeapInvLe M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ F) m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hEv : ev ≠ 0#64 → LiveNameIn H ev evNm)
    (hMiss : Q (0#32, ()) m) :
    lkCps (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec)
      (e, ev, tbl, nEnt, out, ()) Q m := by
  have hinv : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hAlg.2.2.2.2.2.1
  dsimp only [lkCps, lkSfV2Nb5RecognizeSpec]
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left hev0]; exact hMiss
  rw [ite_eq_right hev0]
  have hAppUnwrap : ∀ {p : BitVec 64} {ex : LkExpr}
      {K : BitVec 64 → BitVec 64 → Prop},
      LiveExprIn H p ex → tcNoLitProjMData ex = true →
      (∀ fP aP fE aE, LiveExprIn H fP fE → LiveExprIn H aP aE →
        tcNoLitProjMData fE = true → tcNoLitProjMData aE = true → K aP fP) →
      lkCps lkRoIsPtrSpec (p, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1 else
        lkCps lkRoObjTagSpec (p, ()) (fun (tg, ()) m2 =>
          if tg ≠ 5#32 then Q (0#32, ()) m2 else
          lkCps lkRoCtorGetSpec (p, 1#32, ()) (fun (aP, ()) m3 =>
          lkCps lkRoCtorGetSpec (p, 0#32, ()) (fun (fP, ()) _ => K aP fP) m3) m2) m1) m := by
    intro p ex K hex hnl hK
    obtain ⟨hp0, hns, _⟩ := liveExpr_ro_tag hinv hex
    refine ro_isPtr_live hp0 hns ?_; dsimp only
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    refine ro_objTag_live hinv hex ?_; dsimp only
    cases ex with
    | app fE aE =>
      simp only [lkExprTag, ne_eq, not_true_eq_false, ↓reduceIte]
      rcases hex with ⟨fP, aP, hc, hf, ha⟩
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hnl
      exact ro_ctorGet1 hinv hc (ro_ctorGet0 hinv hc (hK fP aP fE aE hf ha hnl.1 hnl.2))
    | _ => rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hMiss
  -- Step 0: `e` must be `.app e1 aHwp` and ground
  obtain ⟨he0, hns0, _⟩ := liveExpr_ro_tag hinv he
  refine ro_isPtr_live he0 hns0 ?_; dsimp only
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  refine ro_objTag_live hinv he ?_; dsimp only
  cases eE with
  | app e1E aHwpE =>
    simp only [lkExprTag, ne_eq, not_true_eq_false, ↓reduceIte]
    refine ro_exprIsGround_live hinv he ?_; dsimp only
    by_cases hg0 : (if exprDataIsGround (LkExpr.app e1E aHwpE).data then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hg0]; exact hMiss
    rw [ite_eq_right hg0]
    rcases he with ⟨e1P, aHwpP, hc0, he1, _⟩
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoLit
    refine ro_ctorGet1 hinv hc0 ?_; dsimp only
    refine ro_ctorGet0 hinv hc0 ?_; dsimp only
    -- Steps 1..4: 4 nested `.app` nodes (`e1P → e2P → e3P → e4P → (hdP, aSymP)`)
    refine hAppUnwrap he1 hNoLit.1 fun e2P _ e2E _ he2 _ hnl2 _ => ?_
    refine hAppUnwrap he2 hnl2 fun e3P _ e3E _ he3 _ hnl3 _ => ?_
    refine hAppUnwrap he3 hnl3 fun e4P _ e4E _ he4 _ hnl4 _ => ?_
    refine hAppUnwrap he4 hnl4 fun hdP aSymP hdE aSymE hhd haSym _ hnlSym => ?_
    -- Step 5: `hdP` must be `.const hnm []`
    obtain ⟨hh0, hnsH, _⟩ := liveExpr_ro_tag hinv hhd
    refine ro_isPtr_live hh0 hnsH ?_; dsimp only
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    refine ro_objTag_live hinv hhd ?_; dsimp only
    cases hdE with
    | const hnm usH =>
      simp only [lkExprTag, not_true_eq_false, ↓reduceIte]
      rcases hhd with ⟨hnmP, usHP, hcH, hhnm, _⟩
      refine ro_ctorGet1 hinv hcH ?_; dsimp only
      by_cases huH : usHP ≠ 1#64
      · rw [ite_eq_left huH]; exact hMiss
      rw [ite_eq_right huH]
      refine ro_ctorGet0 hinv hcH ?_; dsimp only
      -- Step 6: `lk_name_eq(0, hnmP, ev)`
      obtain ⟨_, mOk, mBad, hRo, hBad, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hAlg hm
      refine ⟨hnm, evNm,
        plug_liveName_to_upNameAt hRo hBad hAlg.2.2.2.2.1 (by fperm hmSp) hhnm,
        plug_liveName_to_upNameAt hRo hBad hAlg.2.2.2.2.1 (by fperm hmSp) (hEv hev0), ?_⟩
      dsimp only
      by_cases hneEq : (if hnm = evNm then (1#32 : BitVec 32) else 0#32) = 0#32
      · rw [ite_eq_left hneEq]; exact hMiss
      rw [ite_eq_right hneEq]
      -- Step 7: `aSymP` has `tcNoLitProjMData aSymE = true`, so `tag(aSymP) ≠ 9#32` → MISS!
      obtain ⟨hs0, hnsS, _⟩ := liveExpr_ro_tag hinv haSym
      refine ro_isPtr_live hs0 hnsS ?_; dsimp only
      rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ro_objTag_live hinv haSym ?_; dsimp only
      cases aSymE with
      | lit _ => simp [tcNoLitProjMData] at hnlSym
      | _ => rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hMiss
    | _ => rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hMiss
  | _ => rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hMiss

/-- **Live Kissat Mode-V Full 3-Tier `lk_sf_v2_accel_cb` Zero-Mutation Miss on `.lit`-Free Terms
(`v2Tc4_accelCb_live_miss_ok`):**
runs REAL compiled `sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain ... ro) "lk_sf_v2_accel_cb"` on live
`v2MvBlkMem` (`hooks = blk + 400#64 ≠ 0#64`, `actx = blk + 608#64 ≠ 0#64`) for ANY
`tcNoLitProjMData eE = true` expression:
- Tier 1 (`sbaH = 0#64`): immediate miss (`m' = m`).
- Tier 2 (`lk_sf_v2_nb5_recognize`): immediate miss via `v2Tc4_nb5Recog_miss_of_noLit` (`m' = m`).
- Tier 3 (`pm = 0#64`): immediate miss (`m' = m`).
Returns `0#64` with **ZERO memory, heap, env, or `mvTc` mutation (`m' = m`)**! -/
theorem v2Tc4_accelCb_live_miss_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {M : Nat} {rt blk pCb pExec nbTbl pins np rsl ev csH envP envVer wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 A_tot : AllocMap} {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat}
    {H : LkHeapMap} {eE : LkExpr} {evNm : LkName}
    {mOut mEnv mH m : Mem 64} {F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hDisjRo : m.inter ro.mem = ∅)
    (hAlg : LkAlgHeapInvLe M H R_tot)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hBlk : ∃ hBag, v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      ext0 mOut (H, A_tot) hBag mH)
    (hEv : ev ≠ 0#64 → LiveNameIn H ev evNm)
    (hE : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mH ⋆ F_rest) m)
    (hOut : Q (0#64, ()) m) :
    sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, blk + 608#64, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    sfCanonΓ2Plain_has_kissatCb_all25 api ro h2step
  apply sfV2AccelCbEnv_has_accel_cb_kissat_safe ro Ψ_inner _ hxb hΨM hPresPlain hMonoPlain hPresΨ
    hCkM hDqM hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hInc hDec hNat hNil hApp hMc hMkLit
  obtain ⟨_, hBlkNe, h216, _, h296, h448, h504, h608, h624, _, _, _, hPinsNe, hNp1, _, _, _, _,
    _, hTblNe, _, _, _, _, mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6,
    u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, _, _, hmH⟩ := hBlk
  have hmCells := sep_mono (P := Eq mH) (fun _ hx => hx ▸ hmH) (by fperm hm : (Eq mH ⋆ _) m)
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup0, hmRup0⟩ := hmUp0
  dsimp only [lkSfV2AccelCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact h608 h; exact he0 h)]
  refine ⟨blk + 504#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h504]
  -- Tier 1 (`lk_sf_v2_native_bin_cb`): immediate miss on `sbaH = 0#64`!
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact h504 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64, 0#64, 0#64, 0#64,
    nbMrd, nbFl, nbRsv, _, by fperm hmCells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  -- `werr = 0#32`, proceed to Tier 2 (`lk_sf_v2_native_bin5_cb`)!
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨blk + 296#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h296]
  refine ⟨blk + 216#64, _, by unfold lkSfModeVCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h216]
  refine ⟨blk + 504#64, ev, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem Wp2.lkSfHookCfgMem at hmCells; fperm hmCells,
    ?_⟩
  have hAfterTier2 :
      (∃ werr2 Rw2, (cell (t := i32) (wctx + 64#64) werr2 ⋆ Rw2) m ∧
        if (0#64 : BitVec 64) ≠ 0#64 ∨ werr2 ≠ 0#32 then Q (0#64, ()) m
        else ∃ mctxK RmK, (cell64 (blk + 608#64) mctxK ⋆ RmK) m ∧
          if mctxK = 0#64 then Q (0#64, ()) m
          else Wp2.lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
            (rt, wctx, e, mctxK, ()) m Q (fun _ _ _ _ => False)) := by
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨blk + 296#64, _,
      by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
    rw [ite_eq_right h296]
    dsimp only [Wp2.lkSfModeVCbSpec]
    rw [ite_eq_right (by
      rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact h296 h; exact he0 h)]
    refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
    rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
    refine ⟨blk, blk + 216#64, blk + 248#64, 0#64, 0#64, 0#64, csH, pExec,
      u8, u9, u10, u11, u12, _, by fperm hmCells, ?_⟩
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    exact hOut
  dsimp only [lkCps, lkSfV2NativeBin5CbSpec]
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]; exact hAfterTier2
  rw [ite_eq_right (by
    rintro (h | h | h | h | h)
    · exact hrt0 h
    · exact hwctx0 h
    · exact h504 h
    · exact he0 h
    · exact hev0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64, _,
    by unfold lkSfNativeBinCtxMem at hmCells; fperm hmCells, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hNp1; exact absurd hNp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact hBlkNe h
    · exact hPinsNe h
    · exact hnp0 h
    · exact hTblNe h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h448 h
    · exact h624 h)]
  refine ⟨hDisjRo, v2Tc4_nb5Recog_miss_of_noLit ro (A_tot := A_tot)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mH ⋆ F_rest)
    hAlg (by fperm hm) hE hNoLit hEv fun _ => ?_⟩
  dsimp only; rw [ite_eq_left rfl]; exact hAfterTier2

end

#assert_std3 lkNameGenFresh_succ
#assert_std3 lkNameNotUnder_child
#assert_std3 lkNameGenFresh_rotate
#assert_std3 lkNameGenFresh_emit_lt
#assert_std3 lkExprFVarsGenFresh_mono
#assert_std3 lkExprFVarsGenFresh_of_noFVar
#assert_std3 lkExpr_eqv_fvar_props
#assert_std3 v2ModeVTcInvHLe
#assert_std3 v2ModeVTc4EntrySoundLe
#assert_std3 v2TcFVarStoreWf
#assert_std3 v2TcSemWhnfMapValid
#assert_std3 v2TcSemCachesValid
#assert_std3 v2TcSemBody
#assert_std3 v2TcSemInv
#assert_std3 v2TcSemInv.to_memSafe
#assert_std3 v2TcSemInv_mono
#assert_std3 v2Tc4_nb5Recog_miss_of_noLit
#assert_std3 v2Tc4_accelCb_live_miss_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeInv
