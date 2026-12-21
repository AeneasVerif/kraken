/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Rooted Mode-V & NativeBin Callback Total Safety — Top Capstones
(`SingleFile/UnivModeVRootedCbSafeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` new open hypothesis
`structure`s or `abbrev .*Hyp` wrappers!) Wave-E6 rooted callback capstones permanently
eliminating `SfMvProofGateRootingHyp`, `SfNbProofGateRootingHyp`, `lk_expr_equal`, and Kissat
`Qbe3WpSingleton` hypotheses:

1. **Headline Rooted Mode-V Callback (`lkSfModeVCb_total_safe_rooted`):**
   - Total memory-safe termination of real compiled `lk_sf_mode_v_cb` in `sfCanonΓplain` over
     `lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv`, directly discharging
     `lk_ro_recognize_wp_trigger` (rooted via `0 < roots e`), `lk_sf_check_expr_std3`,
     `lk_sf_verify_env_pinned`, **REAL COMPILED `lk_sf_mode_v_check_proof` via MR 83 + MR 116**
     (`sfCanonΓL1_has_expr_equal_totalSafe` plugged in, `0` `lk_expr_equal` hyp, `0` rooting hyp!),
     and `lk_sf_mode_v_run_jit`!
2. **Headline Rooted Kissat NativeBin Callback (`lkSfNativeBinCb_total_safe_rooted`):**
   - Non-vacuous concrete spatial invariant `SfNativeBinRootedCtxInv` (owning `SfNativeBinTableMem`)
     and total memory-safe termination of real compiled `lk_sf_native_bin_cb` on
     `[bvSolveVerifiedBin]` in `sfNativeBinPlainΓ`, directly discharging
     `lk_sf_nb_recognize_trigger` (rooted via `0 < roots e`), `lk_sf_check_expr_std3`,
     `lk_sf_verify_env_pinned`, **REAL COMPILED `lk_sf_nb_check_proof` via MR 83 + MR 116**, and
     `lk_sf_nb_run_bin` with `bvSolve_universal_qbe3WpSingleton` +
     `bvSolve_universal_alignedSlabIndep` ALREADY plugged in (`0` `lk_expr_equal` hyp,
     `0` `Qbe3WpSingleton` hyp, `0` rooting hyp!)!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Env.Std3CleanCacheWp
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpEmbed FullWpBadHdr FullWpPlain FullWpL1Env FullWpL1Env2
open FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWp NativeBinWpCore NativeBinMulti
open UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeMvTcInv sfSafeMvTcInv_init sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase UnivSafeSnapFinalBase
open UnivProofGateCoreSafeWitness
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeLifts
open UnivModeVRootedCbSafeGate2 UnivModeVRootedCbSafeGate4
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-! ## 1. Internal Memory/Preservation Helpers -/

private theorem rt_array64_get {a : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    (hi : i < vs.length) (hlt : vs.length * 8 < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a vs ⋆ R) m) :
    ∃ R', (cell64 (a + BitVec.ofNat 64 i * 8#64) (vs[i]'hi) ⋆ R') m := by
  induction vs generalizing a i R with
  | nil => cases hi
  | cons v rest ih =>
    cases i with
    | zero =>
      unfold array64 at hm; refine ⟨array64 (a + 8#64) rest ⋆ R, ?_⟩
      simpa using (by fperm hm : (cell64 a v ⋆ (array64 (a + 8#64) rest ⋆ R)) m)
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hrl : rest.length * 8 < 2 ^ 64 := by simp at hlt; omega
      unfold array64 at hm
      obtain ⟨R', hm'⟩ := ih (a := a + 8#64) (R := cell64 a v ⋆ R) hj hrl (by fperm hm)
      have haddr : a + 8#64 + BitVec.ofNat 64 j * 8#64 = a + BitVec.ofNat 64 (j + 1) * 8#64 := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + j * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (j + 1) * 8 < 2 ^ 64)]; omega
      rw [haddr] at hm'; exact ⟨R', hm'⟩

private theorem rt_tcData_preserve {d : LkDecodeTcStateData}
    {stA stB : DecodeSt} {stPtr rt pool envPtr : BitVec 64} {m : Mem 64}
    (hraw : ∀ q sz tk, lkDecodeModel.rawLive stA q sz tk → lkDecodeModel.rawLive stB q sz tk)
    (hm : d.mem stA stPtr rt pool envPtr m) :
    d.mem stB stPtr rt pool envPtr m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h0 := d.c0.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm hm : (d.c0.mem stA (stPtr + 40#64) ⋆ _) m)
  have h1 := d.c1.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h0 : (d.c1.mem stA (stPtr + 64#64) ⋆ _) m)
  have h2 := d.c2.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h1 : (d.c2.mem stA (stPtr + 88#64) ⋆ _) m)
  have h3 := d.c3.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h2 : (d.c3.mem stA (stPtr + 112#64) ⋆ _) m)
  have h4 := d.c4.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h3 : (d.c4.mem stA (stPtr + 136#64) ⋆ _) m)
  have h5 := d.s0.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h4 : (d.s0.mem stA (stPtr + 160#64) ⋆ _) m)
  have h6 := d.s1.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h5 : (d.s1.mem stA (stPtr + 184#64) ⋆ _) m)
  framecalc using h6

private theorem rt_envData_preserve_mem {d : LkDecodeEnvData} {stA stB : DecodeSt}
    {envP : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ q sz tk, lkDecodeModel.rawLive stA q sz tk → lkDecodeModel.rawLive stB q sz tk)
    (hm : (d.mem stA envP ⋆ R) m) : (d.mem stB envP ⋆ R) m :=
  sep_mono (P := d.mem stA envP) (fun _ h => by
    unfold LkDecodeEnvData.mem at h ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some allocSz => rw [htk] at h; exact ⟨h.1, hraw _ _ _ h.2.1, h.2.2⟩) hm

private theorem rt_den_app_not_scalar {rt p : BitVec 64} {f a : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hden : lkDecodeModel.den st p (.expr (.app f a))) :
    isTaggedScalar p = false := by
  obtain ⟨_, mObj, hRo, _, _, _, _, _⟩ := lkDecodeInv_split_mObj hm
  rcases lkDecodeObjsRo_roExpr hRo hden.2 with ⟨_, _, ⟨_, _, hEv, _⟩, _⟩
  unfold isTaggedScalar; simp [hEv]

private theorem rt_sfPropOom_wctx {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 werr0 uc pi cpi cenv cver ⋆ R) m)
    (hk : ∀ m', (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 1#32 uc pi cpi cenv cver ⋆ R) m' → k m') :
    sfPropOomToWctx wctx 15#32 m k := by
  dsimp only [sfPropOomToWctx]; rw [ite_eq_left rfl]
  refine ⟨werr0, cell64 wctx envP ⋆ cell64 (wctx + 8#64) wcE ⋆ cell64 (wctx + 16#64) wcC ⋆
    cell64 (wctx + 24#64) wcL ⋆ cell64 (wctx + 32#64) dcE ⋆ cell64 (wctx + 40#64) dcC ⋆
    cell64 (wctx + 48#64) dcL ⋆ cell64 (wctx + 56#64) fuel0 ⋆
    cell (t := i32) (wctx + 68#64) uc ⋆ cell (t := i32) (wctx + 72#64) pi ⋆
    cell (t := i32) (wctx + 76#64) cpi ⋆ cell64 (wctx + 80#64) cenv ⋆
    cell64 (wctx + 88#64) cver ⋆ R,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; framecalc using hm, fun m' hm' =>
    hk m' (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; framecalc using hm')⟩

private theorem rt_subMem_of_sep {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mA, A mA := by
  obtain ⟨mA, _, _, _, hA, _⟩ := sep_iff.mp h; exact ⟨mA, hA⟩

private theorem rt_modeV_repack_body
    {rt blk rsl ev roH pm cw cs pins np pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {kind' t1 : BitVec 32} {pN iN sL fu pf u8'' u9'' u10 u11 u12 : BitVec 64}
    {mvTc' : LkDecodeTcStateData} {mvEnv' : BitVec 64}
    {st' st'' : DecodeSt} {ex' envBag roots : Bag} {R_out : Mem 64 → Prop} {mX : Mem 64}
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpins0 : pins ≠ 0#64)
    (hpesL : pes.length = np.toNat)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM)
    (hMvSafe' : UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc')
    (hp'' : LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd envBag (bagAdd mvTc'.bag roots)))
      (fun _ => True))
    (hmX : (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8'' u9'' u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ R_out) mX) :
    (lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
      pins np pExec pes mvM st'' mvTc'.bag ⋆ R_out) mX := by
  have hTcM'' : (mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆
      (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8'' u9'' u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ R_out)) mX :=
    sep_mono (P := mvTc'.mem st' blk rt 0#64 mvEnv')
      (fun _ h => rt_tcData_preserve (fun q sz tk hl => hp''.2 q sz tk trivial hl) h)
      (by fperm hmX)
  have hMvSafe'' : UnivSafeAddIndGlueBase.sfSafeMvTcInv st'' blk mvEnv' mvTc' :=
    UnivSafeAddIndGlueBase.sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvSafe'
      (hp''.mono (K1 := fun _ => True)
        (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
        fun _ _ => trivial)
  have hDen'' : ModeVBlobDen lkDecodeModel st'' rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen'
      (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hd)
      hMvRoots
  have hMidX : (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
      (mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆ univPinArrayMem pins pes ⋆ R_out)) mX :=
    sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs pExec u8'' u9'' u10 u11 u12)
      (fun _ h => ⟨kind', t1, pN, iN, sL, fu, pf, u8'', u9'', u10, u11, u12, h⟩)
      (by framecalc using hTcM'')
  exact sep_mono (P := mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆
    lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
    univPinArrayMem pins pes)
    (fun _ h => ⟨hnp1, hnpLe, hpins0, hpesL, hDen'', mvTc', mvEnv', rfl, hMvSafe'', h⟩)
    (by framecalc using hMidX)

public section

/-! ## 2. Headline Theorem 1: Rooted Mode-V Callback (`lkSfModeVCb_total_safe_rooted`) -/

/-- **Headline Rooted Mode-V Callback Total Safety (`lkSfModeVCb_total_safe_rooted`):**
proves real compiled `lk_sf_mode_v_cb` total memory safety in `sfCanonΓplain` over
`lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv` and `sfSnapEnvInv`
(`UnivDeclStepTotalSafeBase.sfSafeEnvInv` + `sfEnvDepthOk`), directly discharging:
- Rooted Gate 1 (`lk_ro_recognize_wp_trigger` tracking `HeapReach` from `0 < roots e`),
- Gate 3 (`lk_sf_check_expr_std3`),
- Exact-state Gate 2 (`lk_sf_verify_env_pinned`),
- **REAL COMPILED `lk_sf_mode_v_check_proof`** via MR 83's
  `lk_sf_mode_v_check_proof_compiled_total_safe` with MR 116's unconditional
  `sfCanonΓL1_has_expr_equal_totalSafe` AND all 11 callee `.Has` obligations ALREADY plugged in
  (`0` `lk_expr_equal` hyp, `0` rooting hyp, `0` `SfModeVCheckProofSafe` hyp!), and
- Downstream `lk_sf_mode_v_run_jit` (`lk_sf_corevm_exec_cb` + result builders)! -/
theorem lkSfModeVCb_total_safe_rooted
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (apiP : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2PSub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {blk rsl ev roH pm cw cs pins np pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → blk + 296#64 ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
             pins np pExec pes mvM st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
          pins np pExec pes mvM st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, blk + 296#64, ()) m Q X := by
  apply sfCanonΓplain_has_mode_v_cb_rooted deps ro hL1Le hndRt
  dsimp only [lkSfModeVCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envData' : LkDecodeEnvData)
      (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
            (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
          pins np pExec pes mvM st' hBag' ⋆ F) m' →
      Q (0#64, ()) m' := fun werr' envData' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envData' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ blk + 296#64 = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => ⟨(hEnvSafe h).1, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  obtain ⟨hEnvStep0, hEnvDep0⟩ := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData := by
    obtain ⟨mE, hmE⟩ := rt_subMem_of_sep (by fperm hm : (envData.mem st envP ⋆ _) m)
    exact (sfSnapEnvInv_of_step_depth hmE hEnvStep0 hEnvDep0).2
  have hEnvNZM : ∃ R0, (cell64 wctx envP ⋆
      (if envP = 0#64 then emp else cell64 (envP + 48#64) 0#64) ⋆ R0) m := by
    rw [ite_eq_right henv0]
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 0#32 uc pi cpi cenv cver ⋆
         lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
           pins np pExec pes mvM st hBag ⋆ F)) m)
    obtain ⟨Renv, hmUp0⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hComb0 := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmUp0, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hComb0
    exact ⟨_, by framecalc using hComb0⟩
  obtain ⟨R0, hmEnv0⟩ := hEnvNZM
  refine ⟨envP, 0#64, R0, hmEnv0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv0 h; exact h rfl)]
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH pm cw cs
      pins np pExec pes mvM st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ F)) m)
  rcases hInv with ⟨hnp1, hnpLe, hpins0, hpesL, hDen0, mvTc, mvEnv, hBagEq0, hMvSafe0, hmBlk⟩
  obtain ⟨mTc0, mMid0, huM, hdM, hTcM0, hMidRest0⟩ := sep_iff.mp (by fperm hmBlk :
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
      (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
       univPinArrayMem pins pes)) mInv)
  obtain ⟨mMd, mPn, huP, hdP, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, hMid0⟩, hPn0⟩ :=
    sep_iff.mp hMidRest0
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
      mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd,
      sep_iff.mpr ⟨mTc0, mMid0, huM, hdM, hTcM0, sep_iff.mpr ⟨mMd, mPn, huP, hdP, hMid0, hPn0⟩⟩,
      hRest⟩
    framecalc using h1
  refine ⟨blk, blk + 216#64, blk + 248#64, roH, pm, cw, cs, pExec, u8, u9, u10, u11, u12, _,
    by framecalc using hmUnp, ?_⟩
  by_cases hmBad : blk = 0#64 ∨ blk + 216#64 = 0#64 ∨ blk + 248#64 = 0#64 ∨ pExec = 0#64 ∨ pm = 0#64
  · rw [ite_eq_left hmBad]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hEnvStep0, rfl⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hmBad]
  have ⟨hblk0, hb1⟩ := not_or.mp hmBad; have ⟨h216, hb2⟩ := not_or.mp hb1
  have ⟨h248, hb3⟩ := not_or.mp hb2; have ⟨hpEx0, hpm0⟩ := not_or.mp hb3
  refine ⟨rsl, ev, _, by unfold lkSfHookCfgMem at hmUnp; framecalc using hmUnp, ?_⟩
  have hPackCur : ∀ (t0' : BitVec 32) (t2' t3' t4' t5' t6' : BitVec 64)
      (envD' : LkDecodeEnvData) (mX : Mem 64),
      envD'.bag = envData.bag → UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 0#32 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆
        mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1 t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
        univPinArrayMem pins pes ⋆ F) mX →
      Q (0#64, ()) mX := fun t0' t2' t3' t4' t5' t6' envD' mX hbg' hES' hmX => by
    have hMidX : (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        (mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆
         lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 0#32 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1 t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12)
        (fun _ h => ⟨t0', t1, t2', t3', t4', t5', t6', u8, u9, u10, u11, u12, h⟩)
        (by framecalc using hmX)
    have hBodyX : (lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH
        pm cw cs pins np pExec pes mvM st hBag ⋆
        (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 0#32 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        univPinArrayMem pins pes)
        (fun _ h => ⟨hnp1, hnpLe, hpins0, hpesL, hDen0, mvTc, mvEnv, hBagEq0, hMvSafe0, h⟩)
        (by framecalc using hMidX)
    exact hRetZero 0#32 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; framecalc using hBodyX)
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hmUnp :
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F)) m)
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hc0 he0 henv0
  have hRslOpt : ∃ rslNm : LkName,
      rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64) := by
    cases hr : mvM.rslWpName with
    | none => have h0 := hDen0.1; rw [hr] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm => have h1 := hDen0.1; rw [hr] at h1; exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.1 nm hr⟩⟩
  have hEvOpt : ∃ evNm : LkName,
      ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64) := by
    cases hv : mvM.evalWpName with
    | none => have h0 := hDen0.2.1; rw [hv] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm => have h1 := hDen0.2.1; rw [hv] at h1; exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.2.1 nm hv⟩⟩
  obtain ⟨rslNm, hRslN⟩ := hRslOpt; obtain ⟨evNm, hEvN⟩ := hEvOpt
  -- Rooted Gate 1: discharge REAL `lk_ro_recognize_wp_trigger` tracking `HeapReach` from `roots`!
  refine lkRoRecognizeWpTrigger_mObj_rooted_total_safe h248 hRo heDen
    (TwoZoneReach.root (R := fun q => 0 < roots q) hERoot)
    heDep hRslN hEvN (by framecalc using hmSp) fun trRc kind' pN iN sL fu pf m1 htrOk hm1 => ?_
  dsimp only
  have hRep1 : ∀ (regs' : List RegionEntry) (mX : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObj ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F) mX →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
       mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F) mX := fun regs' mX hmX => by
    have h := hRepack regs' (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆
      mvTc.mem st blk rt 0#64 mvEnv ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F) mX (by framecalc using hmX)
    framecalc using h
  by_cases hrc : trRc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hrc]
  obtain ⟨tr, pfE, hkEq, hpLive, hRPn, hiLive, hRIn, _, _, hpfLive, hpfEq, hpfDep, hRPf⟩ :=
    htrOk (Classical.not_not.mp hrc)
  refine ⟨kind', _, by unfold lkSfWpTriggerMem at hm1; framecalc using hm1, ?_⟩
  by_cases hkBad : kind' ≠ 2#32 ∧ kind' ≠ 3#32
  · rw [ite_eq_left hkBad]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hkBad]
  have hRoCell : ∃ Rr1,
      (if kind' = 2#32 then cell64 (blk + 296#64 + 24#64) roH ⋆ Rr1 else Rr1) m1 := by
    by_cases h2 : kind' = 2#32
    · unfold lkSfModeVCtxMem at hm1; exact ⟨_, by rw [ite_eq_left h2]; framecalc using hm1⟩
    · exact ⟨fun _ => True, by rw [ite_eq_right h2]; trivial⟩
  obtain ⟨Rr1, hmRr1⟩ := hRoCell
  refine ⟨roH, Rr1, hmRr1, ?_⟩
  by_cases hroBad : kind' = 2#32 ∧ roH = 0#64
  · rw [ite_eq_left hroBad]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hroBad]
  have hroNz : kind' = 2#32 → roH ≠ 0#64 := fun h2 h0 => hroBad ⟨h2, h0⟩
  -- Gate 3 (`lk_sf_check_expr_std3`)
  dsimp only [lkCps, lkSfModeVCbGatesSpec]
  refine ⟨envP, blk + 216#64, blk + 248#64, pf, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem lkSfWpTriggerMem at hm1
    framecalc using hm1, ?_⟩
  refine lkSfCheckExprStd3_mObj_total_safe hEnvMv0 hRo (lkDecodeObjsRo_roExpr hRo hpfLive) hpfDep
    (by framecalc using hm1) fun stdOk regs1 m2 hm2 => ?_
  have hm2Inv := hRep1 regs1 m2 (by framecalc using hm2)
  dsimp only
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso]
    exact hPackCur kind' pN iN sL fu pf envData m2 rfl hEnvStep0 hm2Inv
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfHookCfgMem at hm2Inv; framecalc using hm2Inv, ?_⟩
  -- Exact-state Gate 2 (`lk_sf_verify_env_pinned`)
  refine lkSfVerifyEnvPinned_snapEnv_total_safe hnpLe hpesL hDen0.2.2.2.2.2.2 hEnvMv0
    (by framecalc using hm2Inv) fun pinOk envData1 m3 hEnvEq1 hm3 => ?_
  have hbg1 : envData1.bag = envData.bag := by rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1 := by
    rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvStep0
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur kind' pN iN sL fu pf envData1 m3 hbg1 hEnvStep1
      (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  -- Extract `cw` and `cs` live expressions & `HeapReach` directly from `hDen0` + `hMvRoots`!
  have hCwInfo : ∃ cwE : LkExpr, cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData1.bag (bagAdd mvTc.bag roots) q) cw := by
    cases hcw : mvM.csWithinHead with
    | none =>
      refine ⟨.sort .zero, fun hne => ?_⟩
      have h0 := hDen0.2.2.2.2.1; rw [hcw] at h0; exact absurd h0 hne
    | some eCw =>
      refine ⟨eCw, fun hne => ?_⟩
      have h1 := hDen0.2.2.2.2.1; rw [hcw] at h1
      have hrt : 0 < roots cw := hMvRoots cw (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos _))))))
      exact ⟨h1.2.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hrt))⟩
  have hCsInfo : ∃ csE : LkExpr, cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData1.bag (bagAdd mvTc.bag roots) q) cs := by
    cases hcs : mvM.csHead with
    | none =>
      refine ⟨.sort .zero, fun hne => ?_⟩
      have h0 := hDen0.2.2.2.2.2.1; rw [hcs] at h0; exact absurd h0 hne
    | some eCs =>
      refine ⟨eCs, fun hne => ?_⟩
      have h1 := hDen0.2.2.2.2.2.1; rw [hcs] at h1
      have hrt : 0 < roots cs := hMvRoots cs (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))))
      exact ⟨h1.2.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hrt))⟩
  obtain ⟨cwE, hCwR⟩ := hCwInfo; obtain ⟨csE, hCsR⟩ := hCsInfo
  -- Direct MR 83 + MR 116 compiled proof-gate discharge (`0` `lk_expr_equal` hyp, `0` rooting hyp!)
  dsimp only [lkCps, lkSfModeVExecSpec]
  refine sfFinalMvCheckProofSpec_total_safe_plugged deps apiP hL2PSub ro hL1Le hndRt hfl hsc
    core hDeqPost hrt0 hEnvStep1 hMvSafe0 hCwR hCsR hpLive hiLive hpfLive hRPn hRIn
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPf)
    (F := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆ univPinArrayMem pins pes ⋆ F)
    (by rw [hbg1, ← hBagEq0]; framecalc using hm3)
    fun prfOk werr' st' ex' mvTc' mvEnv' m4 hprR' hEnvS' hMvSafe' hPrfOk hm4 => ?_
  dsimp only
  have hpr' : LkDecodePreservesOn st st' roots
      (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hprR'.1.mono (fun _ h => h) fun q hq => by
      rcases hq with rfl | ⟨_, rfl⟩ | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr fun mPg hmPg =>
          sep_mem_of_left (by fperm hmPg :
            (F ⋆ (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆ univPinArrayMem pins pes)) mPg) hF)
  have hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen0 hpr'.1 hMvRoots
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := rt_modeV_repack_body hnp1 hnpLe hpins0 hpesL hMvRoots hDen' hMvSafe'
      (ex' := ex') (envBag := envData1.bag) (mX := m4)
      (R_out := lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆ F)
      (LkDecodePreservesOn.refl _ _ _) (by framecalc using hm4)
    exact hRetZero werr' envData1 st' ex' mvTc'.bag m4 hpr' (fun _ => ⟨hEnvS', hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hpDen', hiDen'⟩ := hPrfOk hco
  have hPmOpt : ∃ pE : LkExpr, lkDecodeModel.den st' pm (.expr pE) ∧ 0 < roots pm ∧
      lkDataIsGround pE.data = true := by
    cases hpm : mvM.prodMkHead with
    | none => have h0 := hDen'.2.2.2.1; rw [hpm] at h0; exact absurd h0 hpm0
    | some pE =>
      have h1 := hDen'.2.2.2.1; rw [hpm] at h1
      have hrtP : 0 < roots pm := hMvRoots pm (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hpm0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos _)))))
      exact ⟨pE, h1.2, hrtP, hMvMeta.2.2.2 pE hpm⟩
  obtain ⟨pE, hpEDen, hpERoot, hpEGnd⟩ := hPmOpt
  have hRoOpt : ∃ rE : LkExpr, kind' = 2#32 →
      lkDecodeModel.den st' roH (.expr rE) ∧ 0 < roots roH ∧ lkDataIsGround rE.data = true := by
    cases hro : mvM.resOkHead with
    | none =>
      exact ⟨.sort .zero, fun hk2 => by
        have h0 := hDen'.2.2.1; rw [hro] at h0; exact absurd h0 (hroNz hk2)⟩
    | some rE =>
      refine ⟨rE, fun hk2 => ?_⟩
      have h1 := hDen'.2.2.1; rw [hro] at h1
      have hrtR : 0 < roots roH := hMvRoots roH (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero (hroNz hk2)]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))
      exact ⟨h1.2, hrtR, hMvMeta.2.2.1 rE hro⟩
  obtain ⟨rE, hrEInfo⟩ := hRoOpt
  have hmJit : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
      cell64 (blk + 296#64 + 16#64) (blk + 248#64) ⋆ cell64 (blk + 296#64 + 24#64) roH ⋆
      cell64 (blk + 296#64 + 32#64) pm ⋆ cell64 (blk + 296#64 + 56#64) pExec ⋆
      cell64 (blk + 296#64 + 64#64) u8 ⋆ cell64 (blk + 296#64 + 72#64) u9 ⋆
      cell64 (blk + 248#64 + 8#64) pN ⋆ cell64 (blk + 248#64 + 16#64) iN ⋆
      cell64 (blk + 248#64 + 24#64) sL ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       cell (t := i32) (blk + 248#64) kind' ⋆ cell (t := i32) (blk + 248#64 + 4#64) t1 ⋆
       cell64 (blk + 248#64 + 32#64) fu ⋆ cell64 (blk + 248#64 + 40#64) pf ⋆
       cell64 (blk + 296#64) blk ⋆ cell64 (blk + 296#64 + 8#64) (blk + 216#64) ⋆
       cell64 (blk + 296#64 + 40#64) cw ⋆ cell64 (blk + 296#64 + 48#64) cs ⋆
       cell64 (blk + 296#64 + 80#64) u10 ⋆ cell64 (blk + 296#64 + 88#64) u11 ⋆
       cell64 (blk + 296#64 + 96#64) u12 ⋆ univPinArrayMem pins pes ⋆ F)) m4 := by
    unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm4; framecalc using hm4
  refine lkSfModeVRunJit_decode_total_safe hL1Le hndRt hExecAddr hpDen' hiDen'
    (fun hk2 => let ⟨h1, h2, h3⟩ := hrEInfo hk2
      ⟨h1, bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h2)), h3⟩)
    hpEDen (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hpERoot))) hpEGnd hmJit
    fun res st'' ex'' m5 hp'' hRes hm5 => ?_
  have hmBody5 : (lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv rt blk rsl ev roH
      pm cw cs pins np pExec pes mvM st'' mvTc'.bag ⋆
      (lkDecodeModel.inv rt st''
         (bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
           (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆ F)) m5 := by
    exact rt_modeV_repack_body hnp1 hnpLe hpins0 hpesL hMvRoots hDen' hMvSafe' hp''
      (kind' := kind') (t1 := t1) (pN := pN) (iN := iN) (sL := sL) (fu := fu) (pf := pf)
      (u8'' := 0#64) (u9'' := 0#64) (u10 := u10) (u11 := u11) (u12 := u12)
      (by unfold lkSfModeVCtxMem lkSfWpTriggerMem; framecalc using hm5)
  have hwf'' : LkHeapWf st''.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmBody5)).2.2.1
  have hEnvS'' : UnivDeclStepTotalSafeBase.sfSafeEnvInv st'' envP envData1 :=
    sfSafeEnvInv_preserve hEnvS'
      (hp''.mono (K1 := fun _ => True)
        (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ _ => trivial) hwf''
  have hmE5 := rt_envData_preserve_mem (fun q sz tk hl => hp''.2 q sz tk trivial hl)
    (by framecalc using hmBody5 : (envData1.mem st' envP ⋆ _) m5)
  have hba : bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) =
      bagAdd (bagAdd ex'' ex') (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) := by funext q; simp only [bagAdd]; omega
  rw [hba] at hmE5
  have hpTot : LkDecodePreservesOn st st'' roots
      (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hpr'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
      (fun _ _ => trivial))
  by_cases hres0 : res = 0#64
  · rw [ite_eq_left hres0]; subst hres0; rw [ite_eq_left rfl, bagAdd_empty_left] at hmE5
    refine ⟨hRetZero werr' envData1 st'' (bagAdd ex'' ex') mvTc'.bag m5 hpTot
        (fun _ => ⟨hEnvS'', hbg1⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5),
      rt_sfPropOom_wctx (by framecalc using hmE5) fun m6 hm6 =>
        hRetZero 1#32 envData1 st'' (bagAdd ex'' ex') mvTc'.bag m6 hpTot
          (fun _ => ⟨hEnvS'', hbg1⟩)
          (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6)⟩
  · rw [ite_eq_right hres0]
    exact hOut res werr' envData1 st'' (bagAdd ex'' ex') mvTc'.bag m5 hpTot
      (fun _ => ⟨hEnvS'', hbg1⟩) hRes (fun hne => absurd hwerr0' hne)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5)

/-! ## 4. Headline Theorem 2: Rooted NativeBin Callback (`lkSfNativeBinCb_total_safe_rooted`) -/

/-- Non-vacuous concrete spatial NativeBin context invariant carrying
`UnivSafeAddIndGlueBase.sfSafeMvTcInv`, spatial `SfNativeBinTableMem`, and `roots`-membership for
`sbaH`, `zbaH`, and every non-null `singH[i]` handle. -/
@[expose] def SfNativeBinRootedCtxInv (ro : RoState) (bins : List VerifiedNativeBin)
    (rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rsl ev roH pm cw cs : BitVec 64) (roots : Bag) (st : DecodeSt) (hBag : Bag)
    (m : Mem 64) : Prop :=
  blk ≠ 0#64 ∧ pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
  tbl ≠ 0#64 ∧ 1 ≤ bins.length ∧ bins.length ≤ 1024 ∧
  trBuf ≠ 0#64 ∧ singH ≠ 0#64 ∧ sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧
  ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
  (∃ headE : LkExpr, lkDecodeModel.den st u64H (.expr headE) ∧ lkDataIsGround headE.data = true) ∧
  (∃ sbaE : LkExpr, lkDecodeModel.den st sbaH (.expr sbaE)) ∧ 0 < roots sbaH ∧
  (∃ zbaE : LkExpr, lkDecodeModel.den st zbaH (.expr zbaE)) ∧ 0 < roots zbaH ∧
  ∃ (mvTc : LkDecodeTcStateData) (mvEnv mrd fl rsv : BitVec 64)
    (trWords shWords : List (BitVec 64)),
    hBag = mvTc.bag ∧
    UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc ∧
    trWords.length = 8 ∧ shWords.length = bins.length ∧
    (∀ i (hi : i < shWords.length), shWords[i]'hi ≠ 0#64 →
      (∃ shE : LkExpr, lkDecodeModel.den st (shWords[i]'hi) (.expr shE)) ∧
      0 < roots (shWords[i]'hi)) ∧
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
       sbaH zbaH u64H mrd fl rsv ⋆
     SfNativeBinTableMem ro bins tbl ⋆
     array64 trBuf trWords ⋆ array64 singH shWords ⋆
     univPinArrayMem pins pes) m

end

private theorem rt_nb_tableMem_unpack1 {ro : RoState} {tbl : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ R) m) :
    ∃ (ent : NativeBinEntryVal) (trigBs : List UInt8),
      ro.codeAddr bvSolveVerifiedBin.fn = some ent.fnPtr ∧
      ent.maxWork = BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap ∧
      ent.outLen = 0#64 ∧
      trigBs.length = ent.trigLen.toNat ∧ ent.trigLen.toNat < 2 ^ 64 ∧
      (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
       cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs ⋆ R) m ∧
      ∀ (R' : Mem 64 → Prop) (m' : Mem 64),
        (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
         cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
         cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
         bytes ent.trigPtr trigBs ⋆ R') m' →
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ R') m' := by
  obtain ⟨mT, mR, hu, hd, ⟨hLen, entries, hEntL, hEntOk, hmT⟩, hR⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨hAddr, hMax, hOut, hTrL, hTrLt⟩ := hEntOk 0 (by decide) (by simp)
  have hUnp : (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
      cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
      cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
      bytes ent.trigPtr trigBs ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mT, mR, hu, hd, hmT, hR⟩
    simp only [List.map, lkSfNativeBinTableMem, SfNativeBinTrigsMem, lkSfNativeBinEntryMem,
      sep_emp, BitVec.zero_mul, BitVec.add_zero] at h0 ⊢
    framecalc using h0
  refine ⟨ent, trigBs, hAddr, hMax, hOut, hTrL, hTrLt, hUnp, fun R' m' hm' => ?_⟩
  have hRe : ((lkSfNativeBinTableMem tbl [ent] ⋆ SfNativeBinTrigsMem [(ent, trigBs)]) ⋆ R') m' := by
    simp only [lkSfNativeBinTableMem, SfNativeBinTrigsMem, lkSfNativeBinEntryMem, sep_emp,
      BitVec.zero_mul, BitVec.add_zero] at hm' ⊢
    framecalc using hm'
  exact sep_mono (P := lkSfNativeBinTableMem tbl [ent] ⋆ SfNativeBinTrigsMem [(ent, trigBs)])
    (P' := SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl)
    (fun _ hx => ⟨hLen, [(ent, trigBs)], rfl, fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; exact ⟨hAddr, hMax, hOut, hTrL, hTrLt⟩, hx⟩) hRe

public section

/-- **Headline Rooted Kissat (`[bvSolveVerifiedBin]`) NativeBin Callback Total Safety
(`lkSfNativeBinCb_total_safe_rooted`):**
proves real compiled `lk_sf_native_bin_cb` total memory safety on `[bvSolveVerifiedBin]` in
`sfNativeBinPlainΓ` over `SfNativeBinRootedCtxInv`, directly discharging:
- Rooted Gate 4 (`lk_sf_nb_recognize_trigger` tracking `HeapReach` from `0 < roots e`),
- Gate 3 (`lk_sf_check_expr_std3`),
- Exact-state Gate 2 (`lk_sf_verify_env_pinned`),
- **REAL COMPILED `lk_sf_nb_check_proof`** via MR 83's `lk_sf_nb_check_proof_compiled_total_safe`
  with MR 116's unconditional `sfCanonΓL1_has_expr_equal_totalSafe` AND all 11 callee `.Has`
  obligations ALREADY plugged in (`0` `lk_expr_equal` hyp, `0` rooting hyp!), and
- Downstream `lk_sf_nb_run_bin` with `bvSolve_universal_qbe3WpSingleton` +
  `bvSolve_universal_alignedSlabIndep` ALREADY plugged in (`0` `Qbe3WpSingleton` hyp!)! -/
theorem lkSfNativeBinCb_total_safe_rooted
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (apiP : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2PSub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {rt wctx e cbCtx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hu64Root : 0 < roots u64H)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
             sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (b0 b1 : ByteArray) (workCap : Nat),
         NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
         lkDecodeModel.den st' rawR (.expr outE) ∧
         isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
          sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bvSolveVerifiedBin] "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q X := by
  apply sfNativeBinPlainΓ_has_native_bin_cb_full deps ro [bvSolveVerifiedBin] hL1Le hndRt
    (sfFinalNbCheckProofSpec_mono L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro)
    (sfFinalNbCheckProof_has_compiled L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro)
  dsimp only [lkSfNativeBinCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envData' : LkDecodeEnvData)
      (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
            (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
          sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st' hBag' ⋆ F) m' →
      Q (0#64, ()) m' := fun werr' envData' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envData' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => ⟨(hEnvSafe h).1, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  obtain ⟨hEnvStep0, hEnvDep0⟩ := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData := by
    obtain ⟨mE, hmE⟩ := rt_subMem_of_sep (by fperm hm : (envData.mem st envP ⋆ _) m)
    exact (sfSnapEnvInv_of_step_depth hmE hEnvStep0 hEnvDep0).2
  have hEnvNZM : ∃ R0, (cell64 wctx envP ⋆
      (if envP = 0#64 then emp else cell64 (envP + 48#64) 0#64) ⋆ R0) m := by
    rw [ite_eq_right henv0]
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 0#32 uc pi cpi cenv cver ⋆
         lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
           sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st hBag ⋆ F)) m)
    obtain ⟨Renv, hmUp0⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hComb0 := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmUp0, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hComb0
    exact ⟨_, by framecalc using hComb0⟩
  obtain ⟨R0, hmEnv0⟩ := hEnvNZM
  refine ⟨envP, 0#64, R0, hmEnv0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv0 h; exact h rfl)]
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
      sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ F)) m)
  rcases hInv with ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe,
    htr0, hsh0, hsba0, hzba0, hu640, hDen0, ⟨headE0, hHead0, hHeadGnd0⟩,
    ⟨sbaE0, hSba0⟩, hSbaR0, ⟨zbaE0, hZba0⟩, hZbaR0,
    mvTc, mvEnv, mrd, fl, rsv, trW, shW, hBagEq0, hMvSafe0, htrL, hshL, hShOk0, hmCtx⟩
  have hnp0 : np ≠ 0#64 := fun hz => by rw [hz] at hnp1; exact absurd hnp1 (by decide)
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
      lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
        trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 trBuf trW ⋆ array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F) m := by
    have h0' := sep_iff.mpr ⟨mInv, mRest, hu, hd, hmCtx, hRest⟩; framecalc using h0'
  refine ⟨blk, pins, np, tbl, BitVec.ofNat 64 [bvSolveVerifiedBin].length, trBuf, singH, sbaH,
    zbaH, u64H, mrd, fl, rsv, _, by framecalc using hmUnp, ?_⟩
  rw [ite_eq_right (by
    intro hbad; rcases hbad with h | h | h | h | h | h | h | h | h | h | h
    · exact hblk0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact htr0 h
    · exact hsh0 h
    · exact hsba0 h
    · exact hzba0 h
    · exact hu640 h)]
  have hPackCur : ∀ (trW' : List (BitVec 64)) (envD' : LkDecodeEnvData) (mX : Mem 64),
      trW'.length = 8 → envD'.bag = envData.bag →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 0#32 uc pi cpi cenv cver ⋆
        envD'.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
          trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        array64 trBuf trW' ⋆ array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F) mX →
      Q (0#64, ()) mX := fun trW' envD' mX htrL' hbg' hES' hmX => by
    have hPack : (SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf
        singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st hBag ⋆
        (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 0#32 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
          trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        array64 trBuf trW' ⋆ array64 singH shW ⋆ univPinArrayMem pins pes)
        (fun _ h => ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe, htr0, hsh0, hsba0,
          hzba0, hu640, hDen0, ⟨headE0, hHead0, hHeadGnd0⟩,
          ⟨sbaE0, hSba0⟩, hSbaR0, ⟨zbaE0, hZba0⟩, hZbaR0,
          mvTc, mvEnv, mrd, fl, rsv, trW', shW, hBagEq0, hMvSafe0, htrL', hshL, hShOk0, h⟩)
        (by framecalc using hmX)
    exact hRetZero 0#32 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; framecalc using hPack)
  -- Rooted Gate 4: discharge REAL `lk_sf_nb_recognize_trigger` tracking `HeapReach` from `roots`!
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hc0 he0 henv0
  refine lkSfNbRecognizeTrigger_decode_rooted_total_safe htrL heDen
    (TwoZoneReach.root (R := fun q => 0 < roots q) hERoot) heDep (by framecalc using hmUnp)
    (fun trW' m1 htrL' hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hPackCur trW' envData m1 htrL' rfl hEnvStep0 (by framecalc using hm1))
    fun idx hidx b0N b1N aHwpP t7 b0 b1 workCap n0 n1 aHwpE m1
        hfit hwLe hb0Den hb1Den hRB0 hRB1 hEnc0 hEnc1 haHwpDen hRPrf hPrfDep hm1 => ?_
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hidxSh : idx < shW.length := hshL.symm ▸ hidx
  have hShFlat : ∃ RshF, (cell64 (cbCtx + 48#64) singH ⋆ cell64 trBuf (BitVec.ofNat 64 idx) ⋆
      cell64 (singH + BitVec.ofNat 64 idx * 8#64) (shW[idx]'hidxSh) ⋆ RshF) m1 := by
    obtain ⟨mSh, mO1, huSh, hdSh, hShM, hO1⟩ := sep_iff.mp (by fperm hm1 :
      (array64 singH shW ⋆
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 0#32 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
         lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
           trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
         SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
         array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
           BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
         univPinArrayMem pins pes ⋆ F)) m1)
    obtain ⟨Rsh, hmSh⟩ := rt_array64_get hidxSh (by omega) (R := emp) (by rwa [sep_emp])
    have hComb1 := sep_iff.mpr ⟨mSh, mO1, huSh, hdSh, hmSh, hO1⟩
    unfold lkSfNativeBinCtxMem at hComb1; simp only [array64, sep_emp] at hComb1
    exact ⟨_, by framecalc using hComb1⟩
  obtain ⟨RshF, hm1Flat⟩ := hShFlat
  refine ⟨singH, BitVec.ofNat 64 idx, shW[idx]'hidxSh, RshF, hm1Flat, ?_⟩
  by_cases hsh0v : shW[idx]'hidxSh = 0#64
  · rw [ite_eq_left hsh0v]
    exact hPackCur _ envData m1 rfl rfl hEnvStep0 (by framecalc using hm1)
  rw [ite_eq_right hsh0v]
  -- Gate 3 (`lk_sf_check_expr_std3`)
  dsimp only [lkCps, lkSfNbCbGatesSpec]
  refine ⟨envP, trBuf, aHwpP, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm1
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1; framecalc using hm1, ?_⟩
  refine lkSfCheckExprStd3_decode_total_safe hEnvMv0
    (fun mObj hRo => lkDecodeObjsRo_roExpr hRo haHwpDen.2)
    hPrfDep (by framecalc using hm1) fun stdOk m2 hm2 => ?_
  dsimp only
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso]
    exact hPackCur _ envData m2 rfl rfl hEnvStep0 (by framecalc using hm2)
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; framecalc using hm2, ?_⟩
  -- Exact-state Gate 2 (`lk_sf_verify_env_pinned`)
  refine lkSfVerifyEnvPinned_snapEnv_total_safe hnpLe hpesL hDen0.2.2.2.2.2.2 hEnvMv0
    (by framecalc using hm2) fun pinOk envData1 m3 hEnvEq1 hm3 => ?_
  have hbg1 : envData1.bag = envData.bag := by rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1 := by
    rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvStep0
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur _ envData1 m3 rfl hbg1 hEnvStep1 (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  -- Extract `shW[idx]` live expr & `HeapReach` from `hShOk0`!
  obtain ⟨⟨shE0, hShDen0⟩, hShR0⟩ := hShOk0 idx hidxSh hsh0v
  -- Direct MR 83 + MR 116 compiled proof-gate discharge (`0` `lk_expr_equal`, `0` rooting hyp!)
  refine sfFinalNbCheckProofSpec_total_safe_plugged deps apiP hL2PSub [bvSolveVerifiedBin] ro
    hL1Le hndRt hfl hsc core hDeqPost hidxSh hrt0 hEnvStep1 hMvSafe0
    (fun _ => ⟨hShDen0.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hShR0))⟩)
    hSba0.2 (TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hSbaR0)))
    hZba0.2 (TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hZbaR0)))
    hb0Den.2 hb1Den.2 haHwpDen.2 hRB0 hRB1
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPrf)
    (F := SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ univPinArrayMem pins pes ⋆ F)
    (by rw [hbg1, ← hBagEq0]; framecalc using hm3)
    fun prfOk werr' st' ex' mvTc' mvEnv' m4 hprR' hEnvS' hMvSafe' hPrfOk hm4 => ?_
  dsimp only
  have hpr' : LkDecodePreservesOn st st' roots
      (fun q => q = blk ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hprR'.1.mono (fun _ h => h) fun q hq => by
      rcases hq with rfl | ⟨_, rfl⟩ | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr fun mPg hmPg =>
          sep_mem_of_left (by fperm hmPg :
            (F ⋆ (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ univPinArrayMem pins pes)) mPg)
            hF)
  have hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen0 hpr'.1 hMvRoots
  have hHead' : lkDecodeModel.den st' u64H (.expr headE0) := hpr'.1 u64H _ hu64Root hHead0
  have hSba' : lkDecodeModel.den st' sbaH (.expr sbaE0) := hpr'.1 sbaH _ hSbaR0 hSba0
  have hZba' : lkDecodeModel.den st' zbaH (.expr zbaE0) := hpr'.1 zbaH _ hZbaR0 hZba0
  have hShOk' : ∀ i (hi : i < shW.length), shW[i]'hi ≠ 0#64 →
      (∃ shE : LkExpr, lkDecodeModel.den st' (shW[i]'hi) (.expr shE)) ∧ 0 < roots (shW[i]'hi) :=
    fun i hi hne => let ⟨⟨eS, hdS⟩, hrS⟩ := hShOk0 i hi hne
      ⟨⟨eS, hpr'.1 _ _ hrS hdS⟩, hrS⟩
  have hRepackCtx : ∀ (st'' : DecodeSt) (v0' v1' : BitVec 64) (mX : Mem 64) (R_out : Mem 64 → Prop),
      LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))
        (fun _ => True) →
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
         trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap,
         aHwpP, t7] ⋆
       array64 singH shW ⋆ univPinArrayMem pins pes ⋆ R_out) mX →
      (SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH
        sbaH zbaH u64H pes mvM rsl ev roH pm cw cs roots st'' mvTc'.bag ⋆ R_out) mX := by
    intro st'' v0' v1' mX R_out hpr'' hmX
    have hTcM'' : (mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆
        (lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
           trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
         SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
         array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap,
           aHwpP, t7] ⋆
         array64 singH shW ⋆ univPinArrayMem pins pes ⋆ R_out)) mX :=
      sep_mono (P := mvTc'.mem st' blk rt 0#64 mvEnv')
        (fun _ h => rt_tcData_preserve (fun q sz tk hl => hpr''.2 q sz tk trivial hl) h)
        (by fperm hmX)
    have hMvSafe'' : UnivSafeAddIndGlueBase.sfSafeMvTcInv st'' blk mvEnv' mvTc' :=
      UnivSafeAddIndGlueBase.sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvSafe'
        (hpr''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
          fun _ _ => trivial)
    have hDen'' : ModeVBlobDen lkDecodeModel st'' rsl ev roH pm cw cs pes mvM :=
      modeVBlobDen_preserve_of_den hDen'
        (fun q v hq hd =>
          hpr''.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hd)
        hMvRoots
    have hHead'' : lkDecodeModel.den st'' u64H (.expr headE0) :=
      hpr''.1 u64H _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hu64Root))) hHead'
    have hSba'' : lkDecodeModel.den st'' sbaH (.expr sbaE0) :=
      hpr''.1 sbaH _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hSbaR0))) hSba'
    have hZba'' : lkDecodeModel.den st'' zbaH (.expr zbaE0) :=
      hpr''.1 zbaH _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hZbaR0))) hZba'
    have hShOk'' : ∀ i (hi : i < shW.length), shW[i]'hi ≠ 0#64 →
        (∃ shE : LkExpr, lkDecodeModel.den st'' (shW[i]'hi) (.expr shE)) ∧ 0 < roots (shW[i]'hi) :=
      fun i hi hne => let ⟨⟨eS, hdS⟩, hrS⟩ := hShOk' i hi hne
        ⟨⟨eS, hpr''.1 _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hrS))) hdS⟩, hrS⟩
    refine sep_mono (P := mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆
      lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
        trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
      array64 singH shW ⋆ univPinArrayMem pins pes) (fun _ h =>
      ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe, htr0, hsh0, hsba0, hzba0, hu640,
       hDen'', ⟨headE0, hHead'', hHeadGnd0⟩,
       ⟨sbaE0, hSba''⟩, hSbaR0, ⟨zbaE0, hZba''⟩, hZbaR0,
       mvTc', mvEnv', mrd, fl, rsv, _, shW, rfl, hMvSafe'', rfl, hshL, hShOk'', h⟩)
      (by framecalc using hTcM'')
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackCtx st' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m4 _
      (LkDecodePreservesOn.refl _ _ _) (by framecalc using hm4)
    exact hRetZero werr' envData1 st' ex' mvTc'.bag m4 hpr' (fun _ => ⟨hEnvS', hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hb0Den', hb1Den'⟩ := hPrfOk hco
  -- Unconditional Kissat `Qbe3WpSingleton` + `bvSolve_universal_alignedSlabIndep` (`0` hyps!)
  have hidx0 : idx = 0 := by simp at hidx; exact hidx
  have hbinEq : [bvSolveVerifiedBin][idx]'hidx = bvSolveVerifiedBin := by subst hidx0; rfl
  have hwp : Qbe3WpSingleton ([bvSolveVerifiedBin][idx]'hidx).unit.mod
      ([bvSolveVerifiedBin][idx]'hidx).fn b0 b1 (zeroByteArray workCap) := by
    rw [hbinEq]; exact bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  obtain ⟨rcSl, hSl⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
  obtain ⟨ent, trigBs, hAddr0, _, _, _, _, hmTblUnp, hTblPack⟩ :=
    rt_nb_tableMem_unpack1 (m := m4) (by framecalc using hm4)
  have hAddr : ro.codeAddr ([bvSolveVerifiedBin][idx]'hidx).fn = some ent.fnPtr := by
    rw [hbinEq]; exact hAddr0
  have hmRun : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
      cell64 (tbl + BitVec.ofNat 64 idx * 40#64 + 16#64) ent.fnPtr ⋆
      cell64 (cbCtx + 40#64) trBuf ⋆ cell64 (cbCtx + 24#64) tbl ⋆ cell64 (cbCtx + 72#64) u64H ⋆
      cell64 trBuf (BitVec.ofNat 64 idx) ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       cell64 cbCtx blk ⋆ cell64 (cbCtx + 8#64) pins ⋆ cell64 (cbCtx + 16#64) np ⋆
       cell64 (cbCtx + 32#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) ⋆
       cell64 (cbCtx + 48#64) singH ⋆ cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (cbCtx + 64#64) zbaH ⋆
       cell64 (cbCtx + 80#64) mrd ⋆ cell64 (cbCtx + 88#64) fl ⋆ cell64 (cbCtx + 96#64) rsv ⋆
       cell64 (trBuf + 48#64) aHwpP ⋆ cell64 (trBuf + 56#64) t7 ⋆
       array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F)) m4 := by
    rw [hidx0]; unfold lkSfNativeBinCtxMem at hmTblUnp
    simp only [array64, sep_emp, BitVec.add_assoc] at hmTblUnp; framecalc using hmTblUnp
  refine lkSfNbRunBin_decode_mem_total_safe (List.getElem_mem hidx) hAddr hfit hwLe hwp
    hb0Den' hb1Den' hEnc0 hEnc1 hHead'
    (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hu64Root))) hmRun
    (fun st'' ex'' v0' v1' m5 hpr'' hm5 => by
      have hmT5 := hTblPack _ m5 (by rw [hidx0] at hm5; framecalc using hm5)
      have hmCtx5 : (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
          lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
            trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
          SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
          array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap,
            aHwpP, t7] ⋆ array64 singH shW ⋆ univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv rt st''
             (bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆ F)) m5 := by
        rw [hidx0]; unfold lkSfNativeBinCtxMem; simp only [array64, sep_emp, BitVec.add_assoc]
        framecalc using hmT5
      have hmPack := hRepackCtx st'' v0' v1' m5 _ hpr'' hmCtx5
      have hEnvS'' : UnivDeclStepTotalSafeBase.sfSafeEnvInv st'' envP envData1 :=
        sfSafeEnvInv_preserve hEnvS' (hpr''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ _ => trivial)
          (lkDecodeInv_to_twoZoneExt_rc (by fperm hmPack)).2.2.1
      have hmE5 := rt_envData_preserve_mem (fun q sz tk hl => hpr''.2 q sz tk trivial hl)
        (by framecalc using hmPack : (envData1.mem st' envP ⋆ _) m5)
      refine rt_sfPropOom_wctx (by framecalc using hmE5) fun m6 hm6 => ?_
      have hBagA : bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) =
          bagAdd (bagAdd ex'' ex') (bagAdd envData1.bag (bagAdd mvTc'.bag roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hBagA] at hm6
      exact hRetZero 1#32 envData1 st'' (bagAdd ex'' ex') mvTc'.bag m6
        (hpr'.trans (hpr''.mono (fun _ hr =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr))) (fun _ _ => trivial)))
        (fun _ => ⟨hEnvS'', hbg1⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6))
    (fun outE st'' m5 hout0 hpr'' houtDen hm5 => by
      have hmT5 := hTblPack _ m5 (by rw [hidx0] at hm5; framecalc using hm5)
      have hNotSc := rt_den_app_not_scalar (m := m5) (by framecalc using hm5) houtDen
      have hGndOut : lkDataIsGround (LkExpr.app headE0 (.lit (.natVal
          (evalNativeBinRc ([bvSolveVerifiedBin][idx]'hidx).unit.mod
            ([bvSolveVerifiedBin][idx]'hidx).fn b0 b1 workCap hwp).toNat))).data = true :=
        lkDataIsGround_app hHeadGnd0 (lkDataIsGround_lit _)
      have hmCtx5 : (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
          lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
            trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
          SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
          array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
            BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
          array64 singH shW ⋆ univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv rt st''
             (bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr' uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆ F)) m5 := by
        rw [hidx0]; unfold lkSfNativeBinCtxMem; simp only [array64, sep_emp, BitVec.add_assoc]
        framecalc using hmT5
      have hmPack := hRepackCtx st'' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m5 _
        hpr'' hmCtx5
      have hEnvS'' : UnivDeclStepTotalSafeBase.sfSafeEnvInv st'' envP envData1 :=
        sfSafeEnvInv_preserve hEnvS' (hpr''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ _ => trivial)
          (lkDecodeInv_to_twoZoneExt_rc (by fperm hmPack)).2.2.1
      have hmE5 := rt_envData_preserve_mem (fun q sz tk hl => hpr''.2 q sz tk trivial hl)
        (by framecalc using hmPack : (envData1.mem st' envP ⋆ _) m5)
      have hBagA :
          bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) =
          bagAdd ex' (bagAdd (bagSingle outE) (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) := by
        funext q; simp only [bagAdd]; omega
      rw [hBagA] at hmE5
      exact hOut outE werr' envData1 st'' ex' mvTc'.bag m5
        (hpr'.trans (hpr''.mono (fun _ hr =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr))) (fun _ _ => trivial)))
        (fun _ => ⟨hEnvS'', hbg1⟩)
        (Or.inr ⟨_, rcSl, b0, b1, workCap, hSl, houtDen, hNotSc, hGndOut⟩)
        (fun hne => absurd hwerr0' hne)
        (by rw [ite_eq_right hout0, ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5))

end

#assert_std3 lkSfModeVCb_total_safe_rooted
#assert_std3 SfNativeBinRootedCtxInv
#assert_std3 lkSfNativeBinCb_total_safe_rooted

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop
