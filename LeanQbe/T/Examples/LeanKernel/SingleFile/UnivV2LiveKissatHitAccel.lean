/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT+MISS `lk_tc_accel_dispatch` Bridge (`SingleFile/UnivV2LiveKissatHitAccel`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Wires real compiled live-hook (`cfg.base.hooks ≠ 0#64`) Kissat HIT+MISS+OOM dispatch
(`lk_tc_accel_dispatch` → `lk_cpp0_try_reduce_accel_gated` → `lk_sf_v2_accel_cb` →
`lk_sf_v2_native_bin5_cb` → `lk_sf_verify_env_pinned` + `bv_solve_bytes_buf`) directly into
`sfMpzBoundLeCompiledEnv Ψ`, `semAt Γ1b k`, `sfFullCompiledTcEnv Ψ`, and
`sfMasterTcCbClosedEnv ro Ψ` with **ZERO `hΓ₀`, ZERO 25-`.Has`, ZERO `hJitExec`, ZERO global
pin assumptions**:
1. **`v2KissatHit_tryReduceAccelGated_live_sound`**: live-hook `lkCpp0TryReduceAccelGatedSpec Ψ`.
2. **`v2KissatHit_accelDispatch_compiled_ok`**: live HIT+MISS+OOM `lk_tc_accel_dispatch` in
   `sfMpzBoundLeCompiledEnv Ψ`, `sfFullCompiledTcEnv Ψ`, and `sfMasterTcCbClosedEnv ro Ψ`.
3. **`v2KissatHit_accelDispatch_semAt_ok`**: Goal 1 capstone lifting directly into
   `semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k`
   (`minFloor + 3 * stepCost ≤ k ≤ maxB`).
4. **`v2KissatHit_accelDispatch_mvKissatCic_semAt_ok`**: 12-pin `mv_kissat_cic` (`workCap = 8192`,
   `stubRet = 20`) specialization deriving `lkSfEnvPassesPins`, `IsDefEqCastB`, and
   `LkDefEqRel lkenv eE (.lit (.natVal 20))` directly from dynamic pin check + `bv_solve_bytes_buf`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitAccel

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LiveAccelWp
open TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns)
open TypeChecker.EngineWpState (lkTcEnvVerTag SpecMono)
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore NativeBinWp
  NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv sfAssemblyCore_lift_full)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv sfMasterBotRemEnv sfFullCompiledTcEnv_sub_master)
open UnivTcFullCicBase (denVOfHC TcCastMeta TrExprCohSub)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelSoundBase (lkV2Nb5OutExpr)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynKissat UnivV2PinFullLink
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb UnivV2KissatSoundCbLive
  UnivV2LiveKissatHitCb
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatHitAccel leaked arch imports: {arch.toList}"

private theorem kha_extInv_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    ∃ (hits misses rej : BitVec 64) (Fh : Mem 64 → Prop),
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ Fh) mExt ∧
      ∀ (inH' : BitVec 32) (hi' mi' rj' : BitVec 64) (mExt' : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ Fh) mExt' →
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inH' H R_ext
          A_ext mExt' := by
  rcases hPlug with ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs,
    R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hmE⟩
  refine ⟨hits, misses, rej,
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer,
    by fperm hmE, fun inH' hi' mi' rj' mExt' hmE' =>
    ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      by fperm hmE'⟩⟩

private theorem kha_liveExpr_ptr_props {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false :=
  ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1,
   (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1⟩

private theorem kha_liveExpr_app_arg {rt : BitVec 64} {H : LkHeapMap} {e : BitVec 64}
    {eE : LkExpr} {eHdr : LeanObjHdr} {Re : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hmED : (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m) (htag5 : eHdr.tag = 5#8) :
    ∃ (ap : BitVec 64) (a : LkExpr) (Ra : Mem 64 → Prop),
      (cell64 (e + 16#64) ap ⋆ Ra) m ∧ LiveExprIn H ap a := by
  have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
    intro t objs sc ht hc
    obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
    have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1
    have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2
    have hwEq : hdr'.toWord = eHdr.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have hEq : hdr' = eHdr := by
      rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
    rw [hEq, htag5] at htg'; exact ht htg'.symm
  cases eE with
  | app f a =>
    rcases he with ⟨fp, ap, hc, _, ha⟩
    obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨ap, a, Ra, hmAp, ha⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | const _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)

private theorem kha_dynHit_to_defEqCastB {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {PinPass : Prop}
    {H' : LkHeapMap} {e r : BitVec 64} {eE : LkExpr} {e' Aty : VExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hcoh : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE)
    (htr : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hDyn : V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
      (lps := lps) (Δ := Δ) PinPass H' eE r) :
    ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty := by
  obtain ⟨_, outE, eV, outV, outTy, hDefCast, hrLive, hlcR, hcohR, htrR, htrApp⟩ := hDyn
  have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' eV Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htr htrApp
      (hcoh.top _ _ htr htrApp) heT
  have hcastAty := hmE.metaCast.defeq_cast hDefCast (.trans (.symm heEq) heEq)
  exact ⟨outV, ⟨outE, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

private theorem kha_cell64_split_eq {p v : BitVec 64} {m0 : Mem 64}
    (h : ∃ R, (cell64 p v ⋆ R) m0) :
    ∃ mR : Mem 64, (∀ m, Eq m0 m ↔ (cell64 p v ⋆ Eq mR) m) := by
  obtain ⟨R, hm⟩ := h
  obtain ⟨mC, mR, hu, hd, hC, _⟩ := sep_iff.mp hm
  refine ⟨mR, fun m => ⟨fun heq => heq ▸ sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun hsep => ?_⟩⟩
  obtain ⟨mC', mR', hu', _, hC', hR'⟩ := sep_iff.mp hsep
  subst hR'; have hEqC : mC' = mC := hC'.symm.trans hC; subst hEqC
  exact (hu'.symm.trans hu).symm

private theorem kha_setErr_mem {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {dyn : UnivTcCicEnvWpInv.SfTcDyn} {c : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m)
    (hQ : ∀ err' m',
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl err' dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m' → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hQ dyn.err m hm
  · rw [ite_eq_right he0]; intro m1 hm1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ c m1 (by unfold lkTypeCheckerMem; fperm hm1)

private theorem kha_allocMapUnion_insert_left {A B : AllocMap} {p : BitVec 64} {n : Nat} :
    (allocMapUnion A B).insert p n = allocMapUnion (A.insert p n) B := by
  funext q; unfold allocMapUnion AllocMap.insert; by_cases hq : q = p <;> simp [hq]

private theorem kha_allocMapUnion_erase_left {A B : AllocMap} {p : BitVec 64}
    (hB : B p = none) : (allocMapUnion A B).erase p = allocMapUnion (A.erase p) B := by
  funext q; unfold allocMapUnion AllocMap.erase; by_cases hq : q = p <;> simp [hq, hB]

private theorem kha_allocMap_erase_insert {A : AllocMap} {p : BitVec 64} {n : Nat}
    (hA : A p = none) : (A.insert p n).erase p = A := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hA]

private theorem kha_allocMapUnion_none_iff {A B : AllocMap} {p : BitVec 64} :
    allocMapUnion A B p = none ↔ A p = none ∧ B p = none := by
  unfold allocMapUnion; cases hA : A p <;> simp

private theorem kha_whnfCtx_mem_base {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64}
    (h : TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr uc pi
      cpi cenv cver m) : raw ∈ m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h
  exact sep_mem_of_left (by fperm h : (cell64 raw envP ⋆ _) m) (fun _ => cell64_mem_base)

public section

/-- **ZERO-`hΓ₀`, ZERO-25-`.Has`, REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`)
`lk_cpp0_try_reduce_accel_gated` Live HIT+MISS+OOM Soundness
(`v2KissatHit_tryReduceAccelGated_live_sound`):**
executes REAL compiled `lk_sf_v2_accel_cb` on `sfCanonΓ2Plain` via `v2KissatHit_accelCb_live_sound`
and proves `V2KissatLiveNb5Hit ∧ V2DynHitSoundB8` + Full-CIC `IsDefEqCastB` on every live hit! -/
theorem v2KissatHit_tryReduceAccelGated_live_sound
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec raw e fuel0 : BitVec 64}
    {R_loc0 R_ext R : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {lps : List LkName} {Δ : VLCtx}
    {mEnv mExt m : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64) (hraw0 : raw ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hPlug : SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32 H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H
      (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q)))
    (hE : LiveExprIn H e eE)
    (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e)
    (hm : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
      Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (werr' = 0#32 → res ≠ 0#64 →
        V2KissatLiveNb5Hit lkenv mvM H' eE res ∧
        V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
          (lps := lps) (Δ := Δ) PinPass H' eE res ∧
        ∀ {e' Aty : VExpr},
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ res r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          fuel0 werr' 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv cfg.base.rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hAlg.2.2.2.2.2.1
  obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := kha_extInv_hooks_lens hPlug
  let Fbody : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    Eq mEnv ⋆ F_rest
  have hmH : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (Fh ⋆ Fbody)) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH)
      (by dsimp only [Fbody]; fperm hm : (Eq mExt ⋆ Fbody) m)
    fperm h1
  have hRej : ∀ m',
      (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
        (Fh ⋆ Fbody)) m' → Q (0#64, ()) m' := fun m' hm' => by
    obtain ⟨mExt', mB', hu', hd', hmE', hmB'⟩ := sep_iff.mp (by fperm hm' :
      ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
        Fh) ⋆ Fbody) m')
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt' m' (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR)
      (hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE') hmEnv hCache (fun _ _ _ hq => hq)
      hDisjBE hDisjEA (fun _ => rfl) (fun _ h => absurd rfl h)
      (by have h2 : (Eq mExt' ⋆ Fbody) m' := sep_iff.mpr ⟨mExt', mB', hu', hd', rfl, hmB'⟩
          dsimp only [Fbody] at h2; fperm h2)
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, Fh ⋆ Fbody, hmH, ?_⟩
  have hnotDis : ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
    rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
  have heP := kha_liveExpr_ptr_props hE
  rw [ite_eq_right hnotDis,
    ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRej
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgrE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgrE]; exact hRej
  rw [ite_eq_right hgrE]
  obtain ⟨ap, a, Ra, hmAp, ha⟩ :=
    kha_liveExpr_app_arg hinv hE (by fperm hmED) (Decidable.of_not_not htag5)
  refine ⟨ap, Ra, hmAp, ?_⟩
  have haP := kha_liveExpr_ptr_props ha
  rw [ite_eq_right (fun h => h.elim haP.1 fun hs => by rw [haP.2] at hs; cases hs)]
  obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRej
  rw [ite_eq_right hgrA]; intro m1 hm1
  obtain ⟨mExt1, mB1, hu1, hd1, hmE1, hmB1⟩ := sep_iff.mp (by fperm hm1 :
    ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ Fh) ⋆ Fbody) m1)
  have hPlug1 := hRepackH 1#32 hits misses rej mExt1 hmE1
  have hm1Live : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    Eq mEnv ⋆ Eq mExt1 ⋆ F_rest) m1 := by
    have h1 : (Eq mExt1 ⋆ Fbody) m1 := sep_iff.mpr ⟨mExt1, mB1, hu1, hd1, rfl, hmB1⟩
    dsimp only [Fbody] at h1; fperm h1
  refine hCbBind _ _ _ _ (v2KissatHit_accelCb_live_sound apiP ro Ψ_in hΨinM hΨNb hCkM hDqM hBP
    hrt0 hraw0 heP.1 hRecAr hPlug1 hmEnv hCache hDisjBE hDisjEA hFrRest hAlg hMpzR hE hRE hm1Live
    fun rawR werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2 hDom02
      hDBE2 hDEA2 hWerr2 hHit2 hm2 => ?_)
  dsimp only
  obtain ⟨hi2, mi2, rj2, Fh2, hmExt2H, hRepack2⟩ := kha_extInv_hooks_lens hPlug2
  let Fbody2 : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 werr2 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv2 ⋆ F_rest
  have hm2H : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 1#32 1#32 hi2 mi2 rj2 ⋆
      (Fh2 ⋆ Fbody2)) m2 := by
    have h1 := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmExt2H)
      (by dsimp only [Fbody2]; fperm hm2 : (Eq mExt2 ⋆ Fbody2) m2)
    fperm h1
  refine ⟨pAccelCb, actx, 1#32, 1#32, hi2, mi2, rj2, Fh2 ⋆ Fbody2, hm2H, ?_⟩
  by_cases hr0 : rawR = 0#64
  · subst hr0; rw [ite_eq_left rfl, ite_eq_right hraw0]
    refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
    by_cases hw0 : werr2 = 0#32
    · subst hw0; rw [ite_eq_left rfl]; intro m3 hm3
      obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp (by fperm hm3 :
        ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hi2 (mi2 + 1#64)
          rj2 ⋆ Fh2) ⋆ Fbody2) m3)
      exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
        (hRepack2 0#32 hi2 (mi2 + 1#64) rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
        (fun _ => rfl) (fun _ h => absurd rfl h)
        (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
            dsimp only [Fbody2] at h3; fperm h3)
    · rw [ite_eq_right hw0]; intro m3 hm3
      obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp (by fperm hm3 :
        ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hi2 mi2 rj2 ⋆ Fh2) ⋆ Fbody2) m3)
      exact hOut 0#64 werr2 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
        (hRepack2 0#32 hi2 mi2 rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
        (fun _ => rfl) (fun h => absurd h hw0)
        (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
            dsimp only [Fbody2] at h3; fperm h3)
  · rw [ite_eq_right hr0]
    have hw2Eq : werr2 = 0#32 := Decidable.of_not_not fun h => hr0 (hWerr2 h); subst hw2Eq
    have hLiveHit := hHit2 hr0
    have ⟨_, _, _, _, _, _, _, hwp, _, _, _, _, _, _, hrLive, _, hGrOut, _, _, _, _⟩ := hLiveHit
    have hrP := kha_liveExpr_ptr_props hrLive
    rw [hrP.2, ite_eq_right (by decide)]
    have hinv2 : LkLiveHeapInv cfg.base.rt H2 m2 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hAlg2.2.2.2.2.2.1
    obtain ⟨rHdr, RrD, hmRD⟩ := lkLiveHeapInv_extract_expr_data hinv2 hrLive
    refine ⟨rHdr, (lkV2Nb5OutExpr
      (evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" _ _ _ hwp)).data, ⟨RrD, hmRD⟩, ?_⟩
    rw [hGrOut, ite_eq_right (by decide)]; intro m3 hm3
    obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp (by fperm hm3 :
      ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 (hi2 + 1#64) mi2
        rj2 ⋆ Fh2) ⋆ Fbody2) m3)
    have hDyn := hHitToDyn H2 rawR hLiveHit
    exact hOut rawR 0#32 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
      (hRepack2 0#32 (hi2 + 1#64) mi2 rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
      (fun h => absurd rfl h)
      (fun _ _ => ⟨hLiveHit, hDyn, fun hcoh htr heT =>
        kha_dynHit_to_defEqCastB (e := e) hmE hcoh htr heT hDyn⟩)
      (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
          dsimp only [Fbody2] at h3; fperm h3)

/-- **ZERO-`hΓ₀`, ZERO-25-`.Has`, REAL LIVE-HOOK Compiled `lk_tc_accel_dispatch` Live HIT+MISS+OOM
Soundness (`v2KissatHit_accelDispatch_compiled_ok`):**
proves `lk_tc_accel_dispatch` simultaneously in `sfMpzBoundLeCompiledEnv Ψ`,
`sfFullCompiledTcEnv Ψ`, AND `725`-fn `sfMasterTcCbClosedEnv ro Ψ`! -/
theorem v2KissatHit_accelDispatch_compiled_ok
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hState : SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R A F_call m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : HeapReach H (rcSupp (rcFull cfg.R_env R)) e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m',
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
        H' (if ar = 0#64 then R else rcAdd1 R ar) A F_call m' →
      (ar ≠ 0#64 →
        (∃ eE, LiveExprIn H e eE ∧
          V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE ar) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hSpec : lkTcAccelDispatchSpec Ψ (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    obtain ⟨eE, hE, _, hcohE, htrE⟩ := hd
    rcases hState with ⟨dyn, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt,
      hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR, hPlug, hmEnv, hCache, hm⟩
    let R_loc0 : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    have hinv : LkLiveHeapInv cfg.base.rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hAlg.2.2.2.2.2.1
    obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := kha_extInv_hooks_lens hPlug
    let FtcRest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      Eq mEnv ⋆ F_call
    have hmHook : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
      have h1 : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆ Fh) ⋆
          (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m :=
        sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH)
          (by dsimp only [FtcRest]; fperm hm)
      fperm h1
    have mkRej : ∀ m',
        (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
         (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m' → Q (0#64, ()) m' :=
      fun m' hm' => by
        obtain ⟨mExt', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
          ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses
            (rej + 1#64) ⋆ Fh) ⋆ _) m')
        exact hQ 0#64 H m' (LkHeapLeOn.refl _ _)
          (by rw [ite_eq_left rfl]
              exact ⟨dyn, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt',
                hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR,
                hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE', hmEnv, hCache,
                by have h1 := sep_iff.mpr ⟨mExt', mR', hu', hd', rfl, hmR'⟩
                   dsimp only [FtcRest] at h1; fperm h1⟩)
          (fun h => absurd rfl h)
    unfold lkTcAccelDispatchSpec
    refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
    rw [ite_eq_right hHooksNe]
    refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmHook, ?_⟩
    have hnotDis : ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
      rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
    have heP := kha_liveExpr_ptr_props hE
    rw [ite_eq_right hnotDis,
      ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
    obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE
    refine ⟨eHdr, _, by fperm hmED, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; exact mkRej
    rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact mkRej
    rw [ite_eq_right hgrE]
    refine ⟨cfg.base.st, cfg.base.rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by dsimp only [FtcRest]; fperm hm :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ (Eq mExt ⋆ FtcRest)) m)
      fun raw m1 hres => ?_
    dsimp only
    rcases hres with ⟨rfl, hm1⟩ |
      ⟨capRaw, hrawNe, _, h96le, _, _, _, _, hrawNone, _, hm1⟩
    · rw [ite_eq_left rfl]
      refine kha_setErr_mem (by dsimp only [FtcRest] at hm1; fperm hm1) fun err' m2 hm2 => ?_
      exact hQ 0#64 H m2 (LkHeapLeOn.refl _ _)
        (by rw [ite_eq_left rfl]
            exact ⟨{ dyn with err := err' }, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt,
              hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR, hPlug, hmEnv, hCache,
              by fperm hm2⟩)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hrawNe]
      have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
      have hspRaw := TypeChecker.EngineWpState.region_split_r (p := raw) (n1 := 96)
        (n2 := capRaw - 96) (n := capRaw) (by omega) (by omega)
        (by fperm hm1 :
          (region raw capRaw ⋆
           (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              ((allocMapUnion cs.bufLive (allocMapUnion A_ext A)).insert raw capRaw) ⋆
            Eq mExt ⋆ FtcRest)) m1)
      have hrawParts := kha_allocMapUnion_none_iff.mp hrawNone
      have hrawParts2 := kha_allocMapUnion_none_iff.mp hrawParts.2
      rw [kha_allocMapUnion_insert_left] at hspRaw
      have henvNe : cfg.base.envP ≠ 0#64 := hmEnv.1.1
      obtain ⟨mEnvR, hmEnvIff⟩ := kha_cell64_split_eq hmEnv.2.1
      have hspRawV : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR ⋆
          region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
          LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
          lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
            cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
            dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          Eq mExt ⋆ F_call) m1 := by
        have h1 := sep_mono (P := Eq mEnv)
          (P' := cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR)
          (fun _ hx => (hmEnvIff _).mp hx)
          (by dsimp only [FtcRest] at hspRaw; fperm hspRaw : (Eq mEnv ⋆ _) m1)
        fperm h1
      let FdispRest : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ F_call
      let R1 : Mem 64 → Prop :=
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
        cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        Eq mEnvR ⋆ region (raw + 96#64) (capRaw - 96) ⋆
        LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        Eq mExt ⋆ F_call
      refine ⟨cfg.base.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
      refine ⟨cfg.base.envVer, by
        dsimp only [R1]; unfold lkTypeCheckerMem at hspRawV; fperm hspRawV, fun m2 hm2 => ?_⟩
      have hm2Env : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv ⋆ Eq mExt ⋆ FdispRest) m2 := by
        have h1 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR) ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
               dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
             Eq mExt ⋆ FdispRest)) m2 := by
          dsimp only [R1] at hm2; dsimp only [FdispRest]; unfold lkTypeCheckerMem; fperm hm2
        have h2 := sep_mono (P' := Eq mEnv) (fun _ hx => (hmEnvIff _).mpr hx) h1; fperm h2
      have hDisjBE' : ∀ p, (cs.bufLive.insert raw capRaw) p = none ∨ A_ext p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.1
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBE p
      have hDisjBA' : ∀ p, (cs.bufLive.insert raw capRaw) p = none ∨ A p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.2
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBA p
      have hFrRest' : LkExtFramed (allocMapUnion (cs.bufLive.insert raw capRaw) A)
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
            dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ FdispRest) := by
        intro q c hqc mF hmF; unfold allocMapUnion at hqc
        cases h1 : (cs.bufLive.insert raw capRaw) q with
        | some v1 =>
          by_cases hqr : q = raw
          · subst hqr
            exact sep_mem_of_left
              (by fperm hmF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem q cfg.base.envP 0#64 0#64
                0#64 0#64 0#64 0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ _)
                mF) (fun _ => kha_whnfCtx_mem_base)
          · rw [AllocMap.insert_ne _ hqr] at h1
            exact sep_mem_of_left
              (by dsimp only [FdispRest] at hmF; fperm hmF : (cs.mem cfg.base.st ⋆ _) mF)
              (hFrCs q v1 h1)
        | none =>
          rw [h1] at hqc
          rcases hFrA q c hqc with hInE | hInF
          · exact sep_mem_of_left (by fperm hmF : (Eq mEnv ⋆ _) mF) (fun _ hx => hx ▸ hInE)
          · exact sep_mem_of_left
              (by dsimp only [FdispRest] at hmF; fperm hmF : (F_call ⋆ _) mF) hInF
      have hRE' : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
        heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_loc0]; omega) e hRE
      refine v2KissatHit_tryReduceAccelGated_live_sound apiP ro Ψ_in Ψ hΨinM hΨNb hCkM hDqM
        cfg hmE hBP hHooksNe hCb0 hCbBind hrt0 hrawNe hRecAr (hHitToDyn eE) hPlug hmEnv hCache
        hDisjBE' hDisjEA hFrRest' hAlg hMpzR hE hRE' hm2Env
        fun ar werr' H' R_ext' A_ext' mEnv' mExt' m3 hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hCache3
          hDom03 hDBE3 hDEA3 hWerr3 hHit3 hm3 => ?_
      have hAextRaw : A_ext' raw = none := by
        rcases hDBE3 raw with h | h
        · rw [AllocMap.insert_self] at h; cases h
        · exact h
      let R3 : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
        cell64 cfg.base.tc cfg.base.st ⋆
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
        cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_call
      refine ⟨dyn.fl, dyn.fl, werr', cfg.base.envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        cfg.base.envP, cfg.base.envVer, 0#32, 1#32, 1#32, R3,
        by dsimp only [FdispRest, R3] at hm3 ⊢; unfold lkTypeCheckerMem at hm3; fperm hm3,
        fun m4 hm4 => ?_⟩
      let FrM4 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        Eq mEnv' ⋆ Eq mExt' ⋆ F_call
      have hm4Mrg : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
        region raw capRaw ⋆ FrM4) m4 := by
        have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
            (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
              (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆ FrM4)) m4 :=
          by dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
        rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
          (by omega) (by omega)] at hsp4
        fperm hsp4
      have hEraseEq : (allocMapUnion (cs.bufLive.insert raw capRaw)
            (allocMapUnion A_ext' A)).erase raw =
          allocMapUnion cs.bufLive (allocMapUnion A_ext' A) := by
        rw [kha_allocMapUnion_erase_left (kha_allocMapUnion_none_iff.mpr ⟨hAextRaw, hrawParts2.2⟩),
          kha_allocMap_erase_insert hrawParts.1]
      have hDisjBE3 : ∀ p, cs.bufLive p = none ∨ A_ext' p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inl hrawParts.1
        · simpa [AllocMap.insert_ne _ hp] using hDBE3 p
      have hFrA' : ∀ q c, A q = some c → q ∈ mEnv' ∨ ∀ mF, F_call mF → q ∈ mF := by
        intro q c hqc; rcases hFrA q c hqc with hInE | hInF
        · left
          have hInU : allocMapUnion (cs.bufLive.insert raw capRaw) A q = some c := by
            unfold allocMapUnion; rcases hDisjBA' q with hNone | hNone
            · rw [hNone]; exact hqc
            · rw [hNone] at hqc; cases hqc
          exact hDom03 q c hInU hInE
        · exact Or.inr hInF
      have hFrM4 : LkExtFramed (allocMapUnion cs.bufLive (allocMapUnion A_ext' A)) FrM4 := by
        intro q c hqc mF hmF; unfold allocMapUnion at hqc
        cases h1 : cs.bufLive q with
        | some v1 =>
          exact sep_mem_of_left
            (by dsimp only [FrM4] at hmF; fperm hmF : (cs.mem cfg.base.st ⋆ _) mF)
            (hFrCs q v1 h1)
        | none =>
          rw [h1] at hqc
          cases h2 : A_ext' q with
          | some v2 =>
            exact sep_mem_of_left
              (by dsimp only [FrM4] at hmF; fperm hmF : (Eq mExt' ⋆ _) mF)
              (UnivV2LoopInvAlignKissatCb.sfV2KissatPlugExtInv_framed
                (sfV2KissatSoundExtInv_to_plug hPlug3) q v2 h2)
          | none =>
            rw [h2] at hqc
            rcases hFrA' q c hqc with hInE | hInF
            · exact sep_mem_of_left
                (by dsimp only [FrM4] at hmF; fperm hmF : (Eq mEnv' ⋆ _) mF)
                (fun _ hx => hx ▸ hInE)
            · exact sep_mem_of_left
                (by dsimp only [FrM4] at hmF; fperm hmF : (F_call ⋆ _) mF) hInF
      have hRawSome : allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A) raw =
          some capRaw := by unfold allocMapUnion; rw [AllocMap.insert_self]
      refine lkTwoZoneExt_free_buf hrawNe (by omega) hRawSome (by rw [hEraseEq]; exact hFrM4)
        hm4Mrg fun m5 hm5 => ?_
      rw [hEraseEq] at hm5
      have hleRc : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') :=
        hle03.anti (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_loc0]; omega))
      dsimp only
      by_cases hw0 : werr' ≠ 0#32
      · have har0 : ar = 0#64 := hWerr3 hw0; subst har0
        rw [ite_eq_left hw0, ite_eq_right (by decide)]
        refine kha_setErr_mem (by dsimp only [FrM4] at hm5; fperm hm5) fun err' m6 hm6 => ?_
        exact hQ 0#64 H' m6 hleRc
          (by rw [ite_eq_left rfl]
              exact ⟨{ dyn with err := err' }, cs, R_pin, R_ext', ngPfx, ngIdx, A_ext', mEnv',
                mExt', hDisjBE3, hDisjBA, hDEA3, hFrCs, hFrA', hAlg3, hMpz3, hPlug3, hmEnv3,
                hCache3, by fperm hm6⟩)
          (fun h => absurd rfl h)
      · rw [ite_eq_right hw0]
        have hwEq : werr' = 0#32 := Decidable.of_not_not hw0
        exact hQ ar H' m5 hleRc
          ⟨dyn, cs, R_pin, R_ext', ngPfx, ngIdx, A_ext', mEnv', mExt',
            hDisjBE3, hDisjBA, hDEA3, hFrCs, hFrA', hAlg3, hMpz3, hPlug3, hmEnv3, hCache3,
            by dsimp only [FrM4] at hm5; fperm hm5⟩
          (fun harNe =>
            let ⟨hL, hD, hCast⟩ := hHit3 hwEq harNe
            ⟨⟨eE, hE, hL, hD⟩, hCast hcohE htrE heT⟩)
  exact ⟨sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec,
    sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec,
    sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ _ _ _ _
      (sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec)⟩

/-- **Goal 1 Capstone — Full Live-Kissat HIT+MISS+OOM `lk_tc_accel_dispatch` in `semAt Γ1b k`
(`v2KissatHit_accelDispatch_semAt_ok`):**
lifts `v2KissatHit_accelDispatch_compiled_ok` directly into
`semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k`
(`minFloor + 3 * stepCost ≤ k ≤ maxB`) with **ZERO `hΓ₀`, ZERO 25-`.Has`, ZERO `hJitExec`, ZERO
global pin assumptions**! -/
theorem v2KissatHit_accelDispatch_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hState : SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R A F_call m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : HeapReach H (rcSupp (rcFull cfg.R_env R)) e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m',
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
        H' (if ar = 0#64 then R else rcAdd1 R ar) A F_call m' →
      (ar ≠ 0#64 →
        (∃ eE, LiveExprIn H e eE ∧
          V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE ar) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hMem : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hk3 hkb
    (Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64]) hMem (by decide) (by decide) _ _ _ _ _
    (v2KissatHit_accelDispatch_compiled_ok apiP ro Ψ_in Ψ hΨinM hΨM hΨNb hCkM hDqM cfg hmE
      hBP hHooksNe hCb0 hCbBind hrt0 hRecAr hHitToDyn hState hd hRE heT hQ).1

/-- **12-Pin `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`) Specialization of
`v2KissatHit_accelDispatch_semAt_ok`:**
automatically derives `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)`,
`V2DynHitSoundB8`, `IsDefEqCastB (fun k => k ≤ 8)`, AND `LkDefEqRel lkenv eE (.lit (.natVal 20))`
directly from dynamic `lk_sf_verify_env_pinned == 1` + `bv_solve_bytes_buf == 20`! -/
theorem v2KissatHit_accelDispatch_mvKissatCic_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hToCic : ∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res)
    (hState : SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R A F_call m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : HeapReach H (rcSupp (rcFull cfg.R_env R)) e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m',
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
        H' (if ar = 0#64 then R else rcAdd1 R ar) A F_call m' →
      (ar ≠ 0#64 →
        (∃ eE, LiveExprIn H e eE ∧
          lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) ∧
          V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
          LkDefEqRel lkenv eE (.lit (.natVal 20))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  refine v2KissatHit_accelDispatch_semAt_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
    hk3 hkb cfg hmE hBP hHooksNe hCb0 hCbBind hrt0 hRecAr
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (fun eE H' res hLiveHit =>
      let hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
        lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
          (hPinsEq ▸ hLiveHit.1)
      (v2MvKissatCicHitB8_to_dynHitSound hTr (hToCic eE H' res hPass hLiveHit)).1)
    hState hd hRE heT fun ar H' m' hle hSt' hHit =>
      hQ ar H' m' hle hSt' fun har => by
        obtain ⟨⟨eE, hE, hLiveHit, _⟩, r', hr', hDef⟩ := hHit har
        have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
          lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
            (hPinsEq ▸ hLiveHit.1)
        have hLkDef :=
          (v2MvKissatCicHitB8_to_dynHitSound hTr (hToCic eE H' ar hPass hLiveHit)).2
        exact ⟨⟨eE, hE, hPass, hLiveHit, hLkDef⟩, r', hr', hDef⟩

end

#assert_std3 v2KissatHit_tryReduceAccelGated_live_sound
#assert_std3 v2KissatHit_accelDispatch_compiled_ok
#assert_std3 v2KissatHit_accelDispatch_semAt_ok
#assert_std3 v2KissatHit_accelDispatch_mvKissatCic_semAt_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitAccel
