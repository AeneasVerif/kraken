/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4Ctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Real-Driver Mode-V Kissat `ctxRaw`/`opsRaw` Unsync
4-Adapters
(`SingleFile/UnivV2LoopAlignDriverAd4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Wires `UnivV2LoopAlignDriverAd4Ctx.lkSfV2Ad4_budgetApi_Γ1b_v2Drv_ctx` directly into ALL `4` real
compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`) with:
- live `ctxRaw` (`cCap ≥ 40`) & `opsRaw` (`oCap ≥ 56`) framed in `A_co` inside `ext`,
- live `blk` & `pins` framed in `rawOuter` inside `ext`,
- arbitrary stale outer `td.envVer` synced via `lk_sf_v2_sync_ctx_env`,
- **UNMASKED** `LkHeapLeOn (HeapReach H (rcSupp R_env)) H H'`,
- **ZERO** 25-`.Has`, **ZERO `hΓ₀`**, **ZERO `hΓ1b`**, **ZERO `hCacheWfBridge`**,
  **ZERO `hJitExec`**, **ZERO `hCbMiss`**, **ZERO `hNb5Safe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv)
open Env.AddDeclProofs (lkAddDeclTcOpsMem)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (MsStep RcReachMs)
open UnivTcTotalTermEnv (AllocFramedIn)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart)
open UnivMpzBoundLeReach
  (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff rcReachMs_mask_iff heapReach_mask_iff)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv lkSfV2AdTc_fns)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_strictSub)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2SimpleIndSafeBase (lk_sf_v2_sync_ctx_env_wp)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2LoopInvAlignState
open UnivV2LoopAlignDriverCbGate
open UnivV2LoopAlignDriverAd4Ctx
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverAd4 leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem da_cell64_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) : a ∈ m :=
  mem_dom_of_region_pos (by decide) (cell_to_region (b := 8) h)

private theorem da_pins_base {pins : BitVec 64} {pes : List PinEntryTuple} {m : Mem 64}
    (hne : 0 < pes.length) (h : univPinArrayMem pins pes m) : pins ∈ m := by
  cases pes with
  | nil => simp at hne
  | cons pe rest =>
    rcases pe with ⟨nm, ci, pk, pad, resv⟩
    unfold univPinArrayMem univPinEntryMem at h
    exact sep_mem_of_left (by fperm h : (cell64 pins nm ⋆ _) m) (fun _ hc => da_cell64_base hc)

private theorem da_reg_join {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n1 + n2 ≤ 2 ^ 64) (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region a (n1 + n2) ⋆ R) m := by
  have h0 : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m := by fperm hm
  rwa [region_merge_eq rfl hfit] at h0

private theorem da_ctx_to_region40 {p a0 a1 a2 a3 : BitVec 64} {a4 a5 : BitVec 32} {m : Mem 64}
    (hm : lkSfCtxMem p a0 a1 a2 a3 a4 a5 m) : region p 40 m := by
  unfold lkSfCtxMem at hm
  have h0 := sep_mono (P := cell64 p a0) (fun _ h => cell_to_region (b := 8) h) (by fperm hm)
  have h1 := sep_mono (P := cell64 (p + 8#64) a1) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h0)
  have h2 := sep_mono (P := cell64 (p + 16#64) a2) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h1)
  have h3 := sep_mono (P := cell64 (p + 24#64) a3) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h2)
  have h4 := sep_mono (P := cell (t := i32) (p + 32#64) a4) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h3)
  have h5 := sep_mono (P := cell (t := i32) (p + 36#64) a5) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h4)
  have m16 := da_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h5)
  have m24 := da_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide) (by fperm m16)
  have m32 := da_reg_join (a := p) (n1 := 24) (n2 := 8) (by decide) (by fperm m24)
  have m36 := da_reg_join (a := p) (n1 := 32) (n2 := 4) (by decide) (by fperm m32)
  have m40 := da_reg_join (a := p) (n1 := 36) (n2 := 4) (by decide)
    (by rw [← sep_emp (p := region (p + 36#64) 4)]; fperm m36)
  rwa [sep_emp] at m40

private theorem da_ops_to_region56 {p a0 a1 a2 a3 a4 a5 : BitVec 64} {a6 a7 : BitVec 32}
    {m : Mem 64} (hm : lkAddDeclTcOpsMem p a0 a1 a2 a3 a4 a5 a6 a7 m) : region p 56 m := by
  unfold lkAddDeclTcOpsMem at hm
  have h0 := sep_mono (P := cell64 p a0) (fun _ h => cell_to_region (b := 8) h) (by fperm hm)
  have h1 := sep_mono (P := cell64 (p + 8#64) a1) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h0)
  have h2 := sep_mono (P := cell64 (p + 16#64) a2) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h1)
  have h3 := sep_mono (P := cell64 (p + 24#64) a3) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h2)
  have h4 := sep_mono (P := cell64 (p + 32#64) a4) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h3)
  have h5 := sep_mono (P := cell64 (p + 40#64) a5) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h4)
  have h6 := sep_mono (P := cell (t := i32) (p + 48#64) a6) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h5)
  have h7 := sep_mono (P := cell (t := i32) (p + 52#64) a7) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h6)
  have m16 := da_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h7)
  have m24 := da_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide) (by fperm m16)
  have m32 := da_reg_join (a := p) (n1 := 24) (n2 := 8) (by decide) (by fperm m24)
  have m40 := da_reg_join (a := p) (n1 := 32) (n2 := 8) (by decide) (by fperm m32)
  have m48 := da_reg_join (a := p) (n1 := 40) (n2 := 8) (by decide) (by fperm m40)
  have m52 := da_reg_join (a := p) (n1 := 48) (n2 := 4) (by decide) (by fperm m48)
  have m56 := da_reg_join (a := p) (n1 := 52) (n2 := 4) (by decide)
    (by rw [← sep_emp (p := region (p + 52#64) 4)]; fperm m52)
  rwa [sep_emp] at m56

private theorem da_allocFramed_ctxOps {ctxRaw stRaw hooks opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le errSlot : BitVec 32} {cCap oCap : Nat} {A_co : AllocMap} {mCtxOps : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hAco : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap))
    (hm : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) mCtxOps) :
    AllocFramedIn A_co mCtxOps ∧ LkExtFramed A_co (Eq mCtxOps) := by
  have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32)
    (fun _ h => da_ctx_to_region40 h)
    (by fperm hm : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
       region (opsRaw + 56#64) (oCap - 56))) mCtxOps)
  have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
    (fun _ h => da_ops_to_region56 h)
    (by fperm h1 : (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      (region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
       region (opsRaw + 56#64) (oCap - 56))) mCtxOps)
  have hMrg : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps := by
    have hA : ((region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40)) ⋆
        (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56))) mCtxOps := by fperm h2
    rw [region_merge_eq (by omega : 40 + (cCap - 40) = cCap) (by omega),
        region_merge_eq (by omega : 56 + (oCap - 56) = oCap) (by omega)] at hA
    exact hA
  obtain ⟨mC, mO, huCO, hdCO, hmC, hmO⟩ := sep_iff.mp hMrg
  have hInC : ∀ i, i < cCap → ctxRaw + BitVec.ofNat 64 i ∈ mC := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hmC _).mpr ⟨i, hi, rfl⟩
  have hInO : ∀ j, j < oCap → opsRaw + BitVec.ofNat 64 j ∈ mO := fun j hj =>
    (UnivAddDeclIndWpBase.region_mem_iff hmO _).mpr ⟨j, hj, rfl⟩
  have hDisj : ∀ i j, i < cCap → j < oCap →
      ctxRaw + BitVec.ofNat 64 i ≠ opsRaw + BitVec.ofNat 64 j := fun i j hi hj heq => by
    have h1m := hInC i hi; have h2m := hInO j hj; rw [← heq] at h2m
    have hi0 := congrArg (·[ctxRaw + BitVec.ofNat 64 i]?) hdCO
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty,
      h2m, ↓reduceIte] at hi0
    have := ExtHashMap.mem_iff_isSome_getElem?.mp h1m; simp [hi0] at this
  have hAF : AllocFramedIn A_co mCtxOps := by
    intro q c hqc
    rcases hAco q c hqc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by omega,
        fun i hi => by
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hInC i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hAco q' c' hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact hDisj i j hi hj
    · refine ⟨by omega, by omega,
        fun i hi => by
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hInO i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hAco q' c' hq' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact fun h => hDisj j i hj hi h.symm
      · exact absurd rfl hne
  refine ⟨hAF, fun q c hqc mx hmx => ?_⟩
  subst hmx
  obtain ⟨hpos, _, hmem, _⟩ := hAF q c hqc
  simpa using hmem 0 hpos

private theorem da_load64_ro {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i64) (by decide) h)

private theorem da_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem da_syncCtxEnv_synced_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {st env envVer : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64} {P : Post []} {X : XPost}
    (henv : env ≠ 0#64)
    (hm : (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1)
    (hwp : Func.wpRoInd ro Γ Ψ lk_sf_v2_sync_ctx_env.body (st, env, ()) m1 P X) : P () m1 := by
  have hlEnv : loadVal (roLoadMem ro.mem m1) i64 (env + 40#64) = some envVer :=
    da_load64_ro (by fperm hm)
  have hlStE : loadVal (roLoadMem ro.mem m1) i64 (st + 16#64) = some env :=
    da_load64_ro (by fperm hm)
  have hlStV : loadVal (roLoadMem ro.mem m1) i64 (st + 208#64) =
      some (lkTcEnvVerTag env envVer) := da_load64_ro (by fperm hm)
  dsimp [lk_sf_v2_sync_ctx_env, Func.wpRoInd, lk_sf_v2_sync_ctx_env_body] at hwp
  have htop := hwp (fun x m' => x.1 = lkTcEnvVerTag env envVer ∧ m' = m1 → P () m1, ())
    ⟨fun ⟨cv, ⟨⟩⟩ m' hb hcond => by
      rcases hcond with ⟨rfl, rfl⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hb
      rcases hb with ⟨ce, hce, hb⟩
      have hceEq : ce = env := Option.some.inj (hlStE.symm.trans hce).symm
      have hb1 := hb.2 (by rw [hceEq]; simp)
      have hb2 := hb1 (fun _ m'' => P () m'', ()) ⟨fun _ _ h => h, trivial⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hb2
      rcases hb2 with ⟨cv0, hcv0, hb3⟩
      have hcvEq : cv0 = lkTcEnvVerTag env envVer := Option.some.inj (hlStV.symm.trans hcv0).symm
      exact hb3.2 (by rw [hcvEq]; simp), trivial⟩
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at htop
  have hnz := htop.1 (by simp [henv])
  rcases hnz with ⟨ev, hev, hnz⟩
  have hevEq : ev = envVer := Option.some.inj (hlEnv.symm.trans hev).symm
  rw [hevEq] at hnz
  exact hnz ⟨by unfold lkTcEnvVerTag; rw [ite_eq_right henv], rfl⟩

private theorem da_allocTc_unsync_lift {ro : RoState} {Ψ : CodeSpecEnv} {Γ_pre1 : Env}
    {ctx env st : BitVec 64} {safety : BitVec 32} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : env ≠ 0#64)
    (hm0Ctx : ∃ R, (cell64 ctx st ⋆ R) m0)
    (hSync0 : (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0
      (fun () m1 =>
        (∃ R, (cell64 ctx st ⋆ R) m1) ∧
        (∃ envVer R, (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1) ∧
        (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
          "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
          (ctx, env, 0#64, safety, ()) m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
      "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
      (ctx, env, 0#64, safety, ()) m0 Q X := by
  let Γs := extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env
  change (extendFnEnv ro Ψ Γs lk_sf_v2_alloc_tc) "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
    (ctx, env, 0#64, safety, ()) m0 Q X
  dsimp only [extendFnEnv, lk_sf_v2_alloc_tc]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
  dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
    lift2, liftCmp, CmpOp.evalBits]
  obtain ⟨R0, hm0C⟩ := hm0Ctx
  have hl0 : loadVal (roLoadMem ro.mem m0) i64 ctx = some st := da_load64_ro hm0C
  constructor
  · intro hc; exact absurd (by simpa using hc) hctx
  · intro _
    refine ⟨st, hl0, ?_⟩
    constructor
    · intro hc; exact absurd (by simpa using hc) hst
    · intro _
      refine ⟨st, hl0, ?_⟩
      refine ⟨_, fun _ _ _ _ => False, hSync0, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨⟩ m1 ⟨⟨R1, hm1C⟩, ⟨envVer, R1s, hm1S⟩, hAl1⟩
      dsimp only [extendFnEnv, lk_sf_v2_alloc_tc] at hAl1; rw [ite_eq_left rfl] at hAl1
      rcases hAl1 with ⟨_, _, hAl1⟩
      dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, liftCmp, CmpOp.evalBits] at hAl1
      have hl1 : loadVal (roLoadMem ro.mem m1) i64 ctx = some st := da_load64_ro hm1C
      have h1a := hAl1.2 (by simp [hctx])
      rcases h1a with ⟨st1, hst1, h1b⟩
      have hst1Eq : st1 = st := Option.some.inj (hl1.symm.trans hst1).symm
      have h1c := h1b.2 (by rw [hst1Eq]; simp [hst])
      rcases h1c with ⟨st2, hst2, P_s, E_s, hSync1, hk1, hE1⟩
      have hst2Eq : st2 = st := Option.some.inj (hl1.symm.trans hst2).symm
      rw [hst2Eq] at hSync1 hk1
      dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at hSync1; rw [ite_eq_left rfl] at hSync1
      rcases hSync1 with ⟨_, _, hSync1⟩
      exact hk1 () m1 (da_syncCtxEnv_synced_inv henv hm1S hSync1)

private theorem da_ad_unsync_prefix_lift
    {ro : RoState} {Ψ : CodeSpecEnv} {semL2 : Env → Env} {Γ1b : Env}
    {f : Fn} {pre post : List Fn}
    (hsplit : lkSfV2AdTc_fns =
      ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc] ++ pre) ++ f :: post)
    (hnotPost : f.name ∉ post.map Fn.name)
    (hnotPre : "lk_sf_v2_alloc_tc" ∉ pre.map Fn.name)
    {xs : Tup Val f.as} {ctx env st : BitVec 64} {safety : BitVec 32}
    {k_ad : Tup Val [i64] → Expr Val Cont f.rs}
    (hhead : f.body Val Cont xs =
      .call (as := [i64, i64, i64, i32]) (bs := [i64]) "lk_sf_v2_alloc_tc"
        (.var ctx, .var env, .imm 0#64, .var safety, ()) k_ad)
    {m0 : Mem 64} {Q : Post f.rs} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : env ≠ 0#64)
    (hm0Ctx : ∃ R, (cell64 ctx st ⋆ R) m0)
    (hSync0 : (extendFnEnv ro Ψ
        (foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)
          [lk_sf_v2_tc_err_to_ad_err])
        lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0
      (fun () m1 =>
        (∃ R, (cell64 ctx st ⋆ R) m1) ∧
        (∃ envVer R, (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1) ∧
        sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs m0 Q X := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have hx2 : EnvXFree Γ2 := extendSemEnv_xFree _ _ _
  let Γ1 := foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]
  let Γs := extendFnEnv ro Ψ Γ1 lk_sf_v2_sync_ctx_env
  let Γa := extendFnEnv ro Ψ Γs lk_sf_v2_alloc_tc
  let Γpre := foldFnEnv ro Ψ Γa pre
  have hUnf : ∀ mP Qp Xp, sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs mP Qp Xp ↔
      Func.wpRoInd ro Γpre Ψ f.body xs mP Qp (fun _ _ _ _ => False) := by
    intro mP Qp Xp
    unfold sfV2AdTcEnv; rw [hsplit, foldFnEnv_append ro Ψ hx2]
    rw [foldFnEnv_cons, foldFnEnv_eq_of_not_mem hnotPost]
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    have hEqPre : foldFnEnv ro Ψ Γ2 ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
        lk_sf_v2_alloc_tc] ++ pre) = Γpre := by
      rw [foldFnEnv_append ro Ψ hx2]; rfl
    rw [hEqPre]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩
  rw [hUnf]
  unfold Func.wpRoInd; rw [hhead]; dsimp only [wpRoInd, vals, Arg.val]
  let P_ad : Post [i64] := fun r m' => wpRoInd ro Γpre Ψ Q (fun _ _ _ _ => False) (k_ad r) m'
  refine ⟨P_ad, fun _ _ _ _ => False, ?_, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
  dsimp only [Γpre]; rw [foldFnEnv_eq_of_not_mem hnotPre]
  refine da_allocTc_unsync_lift hctx hst henv hm0Ctx ?_
  have hSyncMono : ∀ {P1 P2 : Post []},
      (extendFnEnv ro Ψ Γ1 lk_sf_v2_sync_ctx_env)
        "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0 P1 (fun _ _ _ _ => False) →
      (∀ r m', P1 r m' → P2 r m') →
      (extendFnEnv ro Ψ Γ1 lk_sf_v2_sync_ctx_env)
        "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0 P2 (fun _ _ _ _ => False) := by
    intro P1 P2 h himp
    dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at h ⊢; rw [ite_eq_left rfl] at h ⊢
    rcases h with ⟨_, _, h⟩
    exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (fun _ _ _ _ _ _ _ hp => hp) himp (fun _ _ _ _ hx => hx.elim) _ m0 h⟩
  refine hSyncMono hSync0 ?_
  rintro ⟨⟩ m1 ⟨hC1, hS1, hAd1⟩
  refine ⟨hC1, hS1, ?_⟩
  rw [hUnf] at hAd1
  unfold Func.wpRoInd at hAd1; rw [hhead] at hAd1; dsimp only [wpRoInd, vals, Arg.val] at hAd1
  rcases hAd1 with ⟨P1, E1, hAl1, hk1, _⟩
  dsimp only [Γpre] at hAl1; rw [foldFnEnv_eq_of_not_mem hnotPre] at hAl1
  dsimp only [Γa, extendFnEnv, lk_sf_v2_alloc_tc] at hAl1 ⊢; rw [ite_eq_left rfl] at hAl1 ⊢
  rcases hAl1 with ⟨_, _, hAl1⟩
  exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => h) hk1 (fun _ _ _ _ h => h.elim) _ m1 hAl1⟩

private theorem da_tcCacheBufs_mem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem da_tcStateMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (HA, ext) stRaw rt pool envRaw m) :
    td.mem (HB, ext) stRaw rt pool envRaw m := by
  have hM : ∀ (c : LkDecodeExprMapData) (mp : BitVec 64) {m1},
      c.mem (HA, ext) mp m1 → c.mem (HB, ext) mp m1 := fun c mp m1 h => by
    unfold LkDecodeExprMapData.mem at h ⊢; by_cases hes : c.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢; revert h; cases c.tokEs <;> exact fun h => h
  have hS : ∀ (s : LkDecodeExprPsetData) (sp : BitVec 64) {m1},
      s.mem (HA, ext) sp m1 → s.mem (HB, ext) sp m1 := fun s sp m1 h => by
    unfold LkDecodeExprPsetData.mem at h ⊢; by_cases hes : s.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢; revert h; cases s.tokEs <;> exact fun h => h
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h1 := sep_mono (P := td.c0.mem (HA, ext) (stRaw + 40#64)) (fun _ h => hM _ _ h) (by fperm hm)
  have h2 := sep_mono (P := td.c1.mem (HA, ext) (stRaw + 64#64)) (fun _ h => hM _ _ h) (by fperm h1)
  have h3 := sep_mono (P := td.c2.mem (HA, ext) (stRaw + 88#64)) (fun _ h => hM _ _ h) (by fperm h2)
  have h4 := sep_mono (P := td.c3.mem (HA, ext) (stRaw + 112#64)) (fun _ h => hM _ _ h)
    (by fperm h3)
  have h5 := sep_mono (P := td.c4.mem (HA, ext) (stRaw + 136#64)) (fun _ h => hM _ _ h)
    (by fperm h4)
  have h6 := sep_mono (P := td.s0.mem (HA, ext) (stRaw + 160#64)) (fun _ h => hS _ _ h)
    (by fperm h5)
  have h7 := sep_mono (P := td.s1.mem (HA, ext) (stRaw + 184#64)) (fun _ h => hS _ _ h)
    (by fperm h6)
  fperm h7

private theorem da_sfSafeTcInv_mono {H H' : LkHeapMap} {ext : AllocMap}
    {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData} {R_keep : BitVec 64 → Prop}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSub : ∀ q, 0 < td.bag q → R_keep q)
    (hle : LkHeapLeOn (HeapReach H R_keep) H H') :
    sfSafeTcInv (H', ext) stRaw envRaw td :=
  sfSafeTcInv_preserve (stA := (H, ext)) (stB := (H', ext)) (KeepRaw := fun _ => True) hTc
    ⟨fun q _v hq hd => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
      (TwoZoneReach.root (hSub q hq)) hd, fun _ _ _ _ h => h⟩

private theorem da_den_mono_on {H H' : LkHeapMap} {rest : Bag} {p : BitVec 64} {v : LkDecVal}
    (hle : LkHeapLeOn (HeapReach H (rcSupp rest)) H H') (hpos : 0 < rest p)
    (hd : lkDecodeModel.den (H, AllocMap.empty) p v) :
    lkDecodeModel.den (H', AllocMap.empty) p v :=
  lkDecodeDenNz_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos) hd

private theorem da_modeVBlobDen_mono {H H' : LkHeapMap}
    {rsl ev roH pm cw csH : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag}
    (hDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM)
    (hRoots : SfModeVRootsIn rsl ev roH pm cw csH pes rest)
    (hle : LkHeapLeOn (HeapReach H (rcSupp rest)) H H') :
    ModeVBlobDen lkDecodeModel (H', AllocMap.empty) rsl ev roH pm cw csH pes mvM :=
  modeVBlobDen_preserve_of_den hDen (fun _ _ hp hd => da_den_mono_on hle hp hd) hRoots

/-! ## 1. Real-Driver `ctxRaw`/`opsRaw`-Framed Mode-V Kissat Run Invariants -/

public section

/-- **Real-Driver Synced Mode-V Kissat Run Invariant (`v2DrvMvCtxRunMem`):**
accounts for 100% of real `c0_mheap_malloc` allocations in `ext`:
- `rawBase` (`stRaw`, `envRaw`, `ed.es`),
- `v2TcCacheBufs mvTc` & `rawOuter` (`blk`, `pins`, `F_outer`),
- `v2TcCacheBufs td`,
- `A_co` (`ctxRaw` of size `cCap ≥ 40` and `opsRaw` of size `oCap ≥ 56`)! -/
@[expose] def v2DrvMvCtxRunMem (ro : RoState)
    (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64)
    (cCap oCap : Nat) (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (R_env R_ad rest : Bag) (rawBase rawOuter A_co : AllocMap) (mTbl : Mem 64)
    (envPin : Mem 64 → Prop) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (ext : AllocMap) (ex : Bag) (mvEnv : BitVec 64)
    (td mvTc : LkDecodeTcStateData) (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  (SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
  ctxRaw ≠ 0#64 ∧ opsRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envRaw ≠ 0#64 ∧
  opsRaw + 48#64 ≠ 0#64 ∧ 40 ≤ cCap ∧ ctxRaw.toNat + cCap < 2 ^ 64 ∧
  56 ≤ oCap ∧ opsRaw.toNat + oCap < 2 ^ 64 ∧
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧ nbTbl ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  sfSafeTcInv (H, ext) stRaw envRaw td ∧
  sfSafeTcInv (H, ext) blk mvEnv mvTc ∧
  td.envVer = lkTcEnvVerTag envRaw envVer ∧
  td.ngIdx.toNat ≤ 0xFFFFFFFF ∧ mvTc.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  (∀ q c, rawOuter q = some c → q = blk ∨ q = pins ∨ ∀ mx, F_outer mx → q ∈ mx) ∧
  (∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap)) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
  v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))) ∧
  ext = allocMapUnion (allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
    rawOuter) (v2TcCacheBufs td))) A_co ∧
  (∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none) ∧
  (∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter)
    (v2TcCacheBufs td)) p = none ∨ A_co p = none) ∧
  ∃ (mEnv : Mem 64) (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    lkEnvLiveMemVerCov H R_env envRaw envVer lkenv mEnv ∧
    envPin mEnv ∧
    (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
     mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     Eq mEnv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     array64 (blk + 624#64) [csH] ⋆
     univPinArrayMem pins pes ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
     region (ctxRaw + 40#64) (cCap - 40) ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
     region (opsRaw + 56#64) (oCap - 56) ⋆
     F_outer) m

/-- **Real-Driver Unsynced Mode-V Kissat Run Invariant (`v2DrvMvCtxRunMemUnsync`):**
same as `v2DrvMvCtxRunMem` WITHOUT `td.envVer = lkTcEnvVerTag envRaw envVer`! -/
@[expose] def v2DrvMvCtxRunMemUnsync (ro : RoState)
    (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64)
    (cCap oCap : Nat) (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (R_env R_ad rest : Bag) (rawBase rawOuter A_co : AllocMap) (mTbl : Mem 64)
    (envPin : Mem 64 → Prop) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (ext : AllocMap) (ex : Bag) (mvEnv : BitVec 64)
    (td mvTc : LkDecodeTcStateData) (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  (SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
  ctxRaw ≠ 0#64 ∧ opsRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envRaw ≠ 0#64 ∧
  opsRaw + 48#64 ≠ 0#64 ∧ 40 ≤ cCap ∧ ctxRaw.toNat + cCap < 2 ^ 64 ∧
  56 ≤ oCap ∧ opsRaw.toNat + oCap < 2 ^ 64 ∧
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧ nbTbl ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  v2AlignTcInv (H, ext) stRaw envRaw td ∧
  v2AlignTcInv (H, ext) blk mvEnv mvTc ∧
  (∀ q c, rawOuter q = some c → q = blk ∨ q = pins ∨ ∀ mx, F_outer mx → q ∈ mx) ∧
  (∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap)) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
  v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))) ∧
  ext = allocMapUnion (allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
    rawOuter) (v2TcCacheBufs td))) A_co ∧
  (∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none) ∧
  (∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter)
    (v2TcCacheBufs td)) p = none ∨ A_co p = none) ∧
  ∃ (mEnv : Mem 64) (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    lkEnvLiveMemVerCov H R_env envRaw envVer lkenv mEnv ∧
    envPin mEnv ∧
    (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
     mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     Eq mEnv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     array64 (blk + 624#64) [csH] ⋆
     univPinArrayMem pins pes ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
     region (ctxRaw + 40#64) (cCap - 40) ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
     region (opsRaw + 56#64) (oCap - 56) ⋆
     F_outer) m

/-- **Real-Driver Dual-Cache & `A_co` Entry/Exit Bridge (`v2DrvMvCtx_cacheWfBridge_holds`):**
packs ANY `v2DrvMvCtxRunMem` into `v2DrvAdCtxPreInv` (with `H_pin := H` and `A := A_co`) and
unpacks ANY post-state back into `v2DrvMvCtxRunMem` with **UNMASKED**
`LkHeapLeOn (HeapReach H (rcSupp R_env)) H H_real'`! -/
theorem v2DrvMvCtx_cacheWfBridge_holds {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter A_co : AllocMap}
    {mTbl : Mem 64} {envPin : Mem 64 → Prop} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2DrvMvCtxRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
      mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m) :
    let extInv := v2KissatExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
      (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
      (blk + 624#64) rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer 0#32
    let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
      cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
      cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    ∃ H_ad : LkHeapMap,
      v2DrvAdCtxPreInv rt envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 (opsRaw + 48#64)
        le 0#32 errSlot lkenv R_env H envPin rawBase extInv H_ad R_ad A_co F_ops m ∧
      (∀ p e, LiveExprIn H p e → HeapReach H (rcSupp (rcFull R_env R_ad)) p →
        LiveExprIn H_ad p e ∧ RcReachMs R_env R_ad H_ad p) ∧
      (∀ p lps, LiveLpsIn H p lps → HeapReach H (rcSupp R_env) p →
        LiveLpsIn H_ad p lps ∧ HeapReach H_ad (rcSupp R_env) p) ∧
      (∀ (rOpt : Option (BitVec 64)) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        let R_ad' := match rOpt with
          | none => R_ad | some r => if r = 0#64 then R_ad else rcAdd1 R_ad r
        v2DrvAdCtxPreInv rt envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 (opsRaw + 48#64)
          le 0#32 errOut lkenv R_env H envPin rawBase extInv H' R_ad' A_co F_ops m' →
        ∃ (H_real' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData),
          LkHeapLeOn (HeapReach H (rcSupp R_env)) H H_real' ∧
          (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
          v2DrvMvCtxRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad' rest rawBase rawOuter
            A_co mTbl envPin F_outer H_real' ext' ex' mvEnv' td' mvTc' le errOut m') := by
  rcases hRun with ⟨hTbl, hCtxNe, hOpsNe, hStNe, hrtNe, henvNe, hOps48, hc40, hcFit, ho56, hoFit,
    hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
    hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg, hFrO, hAco, hAllocCl, hDenMv, hCsD, hRoots,
    hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC, hDisjBA, mEnv, hits, misses, rej,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hmEnv, hEnvPin, hRaw, hm⟩
  let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  let MvRest := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mR0)
  obtain ⟨mEnv', mR2, hu2, hd2, hmEnvEq, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    (Eq mEnv ⋆ _) mR1)
  subst hmEnvEq
  obtain ⟨mMvRest, mR3, hu3, hd3, hmMvRest, hmR3⟩ := sep_iff.mp (by fperm hmR2 : (MvRest ⋆ _) mR2)
  obtain ⟨mCtxOps, mR4, hu4, hd4, hmCtxOpsRaw, hmR4⟩ := sep_iff.mp (by fperm hmR3 :
    ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) ⋆ _) mR3)
  obtain ⟨hAFco, hFrAco⟩ := da_allocFramed_ctxOps hc40 hcFit ho56 hoFit hAco hmCtxOpsRaw
  obtain ⟨mOps, mCO1, huOps, hdOps, hmOps, hmCO1⟩ := sep_iff.mp (by
    unfold lkAddDeclTcOpsMem at hmCtxOpsRaw; fperm hmCtxOpsRaw : (F_ops ⋆ _) mCtxOps)
  have hmCtxOps : (sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆ Eq mOps ⋆
      (if opsRaw + 48#64 = 0#64 then emp else cell (t :=
        i32) (opsRaw + 48#64) errSlot)) mCtxOps := by
    rw [ite_eq_right hOps48]
    have h0 := sep_iff.mpr ⟨mOps, mCO1, huOps, hdOps, rfl, hmCO1⟩
    unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc hmMv
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let R_ext : BitVec 64 → Nat := bagAdd ex
    (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
      rest)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p) + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R_ad p
  have hInvTot : v2HeapInv H R_tot := by
    have h2 := v2HeapInv_add_scalar (s := 1#64)
      (v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))) (Or.inr (by decide))
    refine v2HeapInv_weaken (fun p => ?_) h2
    have h1 := hRcCs p; have h2p := hMvRcCs p
    dsimp only [R_tot, R_loc, R_ext, cs, R_pin, tcCs, R_pinMv, bagAdd, rcAdd1, rcUnit] at h1 h2p ⊢
    by_cases hp1 : p = 1#64
    · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
    · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
  let H_sub := lkHeapReachPart H (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hInvTot
  have hBufEqV2 : cs.bufLive = v2TcCacheBufs td := hBufEq
  have hMvBufEqV2 : tcCs.bufLive = v2TcCacheBufs mvTc := hMvBufEq
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hExtEq' : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co =
      ext := by
    rw [hExtEq]; dsimp only [A_ext]; rw [hBufEqV2, hMvBufEqV2]
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.2.2.1
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.2.2.1
  have hdMvRest : mMv.inter mMvRest = ∅ := by
    have hsep := sep_iff.mpr ⟨mMv, mR1, rfl, hd1, rfl,
      sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, rfl⟩⟩⟩
    obtain ⟨mA, mB, _, hdAB, hmA, hmB⟩ := sep_iff.mp
      (by fperm hsep : (Eq mMv ⋆ (Eq mMvRest ⋆ (Eq mEnv ⋆ Eq mR3))) (mMv.union mR1))
    obtain ⟨mC, mD, huCD, _, hmC, _⟩ := sep_iff.mp hmB
    subst hmA; subst hmC
    apply ExtHashMap.ext_getElem?; intro k
    have hk := congrArg (·[k]?) hdAB
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk ⊢
    cases hm1 : mMv[k]? with
    | none => simp
    | some v1 =>
      rw [hm1] at hk
      cases hm2 : mMvRest[k]? with
      | none =>
        have hnm : k ∉ mMvRest := fun h => by
          have := ExtHashMap.mem_iff_isSome_getElem?.mp h; simp [hm2] at this
        simp [hnm]
      | some v2 =>
        have hBmem : k ∈ mB := by
          rw [← huCD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2]))
        rw [ite_eq_left hBmem] at hk; cases hk
  let mExt := mMv.union mMvRest
  let extInv := v2KissatExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
    (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
    (blk + 624#64) rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer 0#32
  have hPlugExt : extInv H R_ext A_ext mExt := by
    refine ⟨hTbl, hFrO, hAllocCl, ex, hits, misses, rej, mvEnv, mvTc.envVer, tcCs, R_pinMv,
      mvTc.ngPfx, mvTc.ngIdx, mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
      h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
      hMvCsWf, hMvPfxDen.2, hMvNg, hDenMv, hCsD, hRoots, ?_⟩
    have hmExtSep := sep_iff.mpr ⟨mMv, mMvRest, rfl, hdMvRest, hmMvCs, hmMvRest⟩
    dsimp only [MvRest] at hmExtSep; fperm hmExtSep
  have hPreM : v2DrvAdCtxPreInv rt envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64
      (opsRaw + 48#64) le 0#32 errSlot lkenv R_env H envPin rawBase extInv (lkHeapMaskTwoZone H_sub)
      R_ad A_co F_ops m := by
    refine ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
      mCtxOps, mOps, mExt, mEnv, H_sub, H, cs, R_pin, R_ext, A_ext, td.ngPfx, td.ngIdx, pfxNm,
      rfl, LkHeapLeOn.refl _ H, hmCtxOps, hmOps, hAFco, hFrAco, hPlugExt, hmEnv, hEnvPin, hRaw,
      hSub, (by rw [← hMvBufEqV2] at hDisjRE; exact hDisjRE),
      (by rw [← hBufEqV2] at hDisjRC; exact hDisjRC),
      (by rw [← hMvBufEqV2, ← hBufEqV2] at hDisjEC; exact hDisjEC),
      (by rw [← hMvBufEqV2, ← hBufEqV2] at hDisjBA; exact hDisjBA),
      hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
      hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2,
      hCsWf, hPfxDen.2, hTdNg, ?_⟩
    rw [hExtEq']
    have h4 := sep_iff.mpr ⟨mCtxOps, mR4, hu4, hd4, rfl, hmR4⟩
    have h3 := sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, h4⟩
    have h2 := sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, h3⟩
    have h1 := sep_iff.mpr ⟨mMv, mR1, hu1, hd1, rfl, h2⟩
    have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs, h1⟩
    have hExtEqM : (Eq mMv ⋆ Eq mMvRest) = Eq mExt := by
      funext mx; apply propext; constructor
      · intro hx; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp hx; rw [← ha, ← hb] at hu; exact hu
      · intro hx; exact sep_iff.mpr ⟨mMv, mMvRest, hx, hdMvRest, rfl, rfl⟩
    have h0' : ((Eq mMv ⋆ Eq mMvRest) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆
        Eq mEnv ⋆ Eq mCtxOps)) m := by fperm h0
    rw [hExtEqM] at h0'; fperm h0'
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_tot)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  refine ⟨lkHeapMaskTwoZone H_sub, hPreM, ?_, ?_, ?_⟩
  · intro p e he hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) hRp
    refine ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) hRpTot he),
      rcReachMs_mask_iff.mpr ?_⟩
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, R_tot] at hq ⊢; omega)
      (fun _ hq => TwoZoneReach.root hq) p hRp
  · intro p lps hlp hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hRp
    refine ⟨liveLpsIn_mask_iff.mpr
      (liveLpsIn_mono_on hLePart (heapClosed_reach _ _) hRpTot hlp), ?_⟩
    have h1 : HeapReach H_sub (rcSupp R_env) p :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hRp
    have h2 := (rcReachMs_mask_iff (R_env := R_env) (R := fun _ => 0) (H := H_sub)).mpr
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h1)
    exact heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h2
  · intro rOpt errOut H' m' R_ad' hPre'
    rcases hPre' with ⟨_, _, _, _, _, mCtxOps', mF', mExt', mEnv', H_sub', H_real', cs', R_pin',
      R_ext', A_ext', ngPfx', ngIdx', pfxNm', hH'Eq, hLeEnv', hmCtxOps', hmF', _, _, hPlug',
      hmEnv', hEnvPin', hRaw', hSub', hdisjRE', hdisjRC', hdisjEC', hdisjBA', hwf', hnd', hmd',
        hmpz', hmpzLe',
      hcsSz', hrc', hLive', hcsWf', hng', hngIdx', hm0'⟩
    rcases hPlug' with ⟨hTbl', _, hAllocCl', exBag', hits', misses', rej', mvEnv', mvVer', tcCs',
      R_pinMv', ngPfxMv', ngIdxMv', pfxNmMv', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10',
      u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv',
      hRext'Eq, hAext'Eq, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hMvCsWf', hMvNg', hMvNgIdx', hDenMv', hCsD', _, hmExt'⟩
    let ext' := allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)) A_co
    have hBufSub' : ∀ q c, cs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have h1 : rawBase q = none := (hdisjRC' q).resolve_right (by rw [hq]; simp)
      have h2 : A_ext' q = none := (hdisjEC' q).resolve_right (by rw [hq]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, h2, hq]
    have hMvBufSub' : ∀ q c, tcCs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have hae : A_ext' q = some c := by rw [hAext'Eq]; unfold allocMapUnion; rw [hq]
      have h1 : rawBase q = none := (hdisjRE' q).resolve_right (by rw [hae]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, hae]
    obtain ⟨mZ', mR0', huZ', hdZ', hmZ', hmR0'⟩ := sep_iff.mp (by fperm hm0' :
      (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆ _) m')
    obtain ⟨mTd', mR1', huT', hdT', hmTd', hmR1'⟩ := sep_iff.mp (by fperm hmR0' :
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer)) ⋆ _) mR0')
    obtain ⟨hTc', hBufEq', hBagLe', hmTdDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hStNe hng' hcsWf' hBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmTd'
    obtain ⟨mMv', mExtRest', huM', hdM', hmMv', hmExtRest'⟩ := sep_iff.mp (by fperm hmExt' :
      ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv' ⋆
        lkNameGenMem (blk + 24#64) ngPfxMv' ngIdxMv' ⋆ tcCs'.mem blk ⋆
        cell64 (blk + 208#64) mvVer') ⋆ _) mExt')
    obtain ⟨hMvTc', hMvBufEq', hMvBagLe', hmMvDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hBlkNe hMvNg' hMvCsWf' hMvBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmMv'
    let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw envVer)
    let mvTc' := sfCachesToLkDecodeTc tcCs' ngPfxMv' ngIdxMv' mvVer'
    have hV2Tot' : v2HeapInv H_real'
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) +
          R_ext' p) + rcFull R_env R_ad' p) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    have hInv' : v2HeapInv H_real'
        (bagAdd exBag' (bagAdd (bagAdd td'.bag mvTc'.bag) (bagAdd rest (rcFull R_env R_ad')))) :=
      v2HeapInv_weaken (fun p => by
        have h1 := hBagLe' p; have h2 := hMvBagLe' p
        dsimp only [bagAdd, td', mvTc'] at h1 h2 ⊢; rw [hRext'Eq]
        dsimp only [bagAdd]; omega) hV2Tot'
    refine ⟨H_real', ext', exBag', mvEnv', td', mvTc', hLeEnv',
      (fun p e he => liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub')
        (liveExprIn_mask_iff.mp (hH'Eq ▸ he))),
      hTbl', hCtxNe, hOpsNe, hStNe, hrtNe, henvNe, hOps48, hc40, hcFit, ho56, hoFit,
      hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
      hRecAr, hTc', hMvTc', rfl, hngIdx', hMvNgIdx', hFrO, hAco, hAllocCl', hDenMv',
      hCsD', hRoots, hInv',
      (by dsimp only [ext', td', mvTc']; rw [hAext'Eq, hBufEq', hMvBufEq']),
      (by dsimp only [mvTc']; rw [hMvBufEq', ← hAext'Eq]; exact hdisjRE'),
      (by dsimp only [td']; rw [hBufEq']; exact hdisjRC'),
      (by dsimp only [td', mvTc']; rw [hBufEq', hMvBufEq', ← hAext'Eq]; exact hdisjEC'),
      (by dsimp only [td', mvTc']; rw [hBufEq', hMvBufEq', ← hAext'Eq]; exact hdisjBA'),
      mEnv', hits', misses', rej', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10', u11',
      u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv', hmEnv', hEnvPin',
        hRaw', ?_⟩
    have hmExtRe : (mvTc'.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer) mExt' := by
      have h0 := sep_iff.mpr ⟨mMv', mExtRest', huM', hdM', hmMvDec', hmExtRest'⟩; fperm h0
    have hmCORe : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errOut 0#32 ⋆
        region (opsRaw + 56#64) (oCap - 56)) mCtxOps' := by
      rw [ite_eq_right hOps48] at hmCtxOps'
      have h0 := sep_mono (P := Eq mF') (fun _ h => h ▸ hmF') (by fperm hmCtxOps')
      unfold sfCtxMem at h0; unfold lkSfCtxMem lkAddDeclTcOpsMem; fperm h0
    have hPre1 := sep_iff.mpr ⟨mZ', mR0', huZ', hdZ', hmZ',
      sep_iff.mpr ⟨mTd', mR1', huT', hdT', hmTdDec', hmR1'⟩⟩
    have h2 := sep_mono (P := Eq mExt') (fun _ h => h ▸ hmExtRe) (by fperm hPre1)
    have h3 := sep_mono (P := Eq mCtxOps') (fun _ h => h ▸ hmCORe) (by fperm h2)
    fperm h3

end

private theorem da_mvCtx_to_unsync {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter A_co : AllocMap} {mTbl : Mem 64}
    {envPin : Mem 64 → Prop} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (h : v2DrvMvCtxRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
      mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m) :
    v2DrvMvCtxRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
      mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m := by
  rcases h with ⟨hTbl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18,
    h19, h20, h21, h22, h23, h24, hTc, hMvTc, _, hTdNg, hMvNg, hFr, hAco, hCl, hDen, hCs,
    hRts, hInv, hExt, hD1, hD2, hD3, hD4, hMem⟩
  exact ⟨hTbl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, ⟨hTc, hTdNg⟩, ⟨hMvTc, hMvNg⟩, hFr, hAco, hCl, hDen, hCs,
    hRts, hInv, hExt, hD1, hD2, hD3, hD4, hMem⟩

private theorem da_mvCtx_sync_step {ro : RoState} {Ψ : CodeSpecEnv}
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {Γ1b : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (h1step : minFloor + stepCost ≤ maxB)
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter A_co : AllocMap} {mTbl : Mem 64}
    {envPin : Mem 64 → Prop} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m0 : Mem 64}
    (hRun : v2DrvMvCtxRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE
      pAI pCb pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase
      rawOuter A_co mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m0)
    {P : Post []}
    (hK : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd mvTc.bag (bagAdd rest
        (rcFull R_env R_ad)))))) H H1 →
      v2DrvMvCtxRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
        mTbl envPin F_outer H1 ext ex mvEnv td1 mvTc le errSlot m1 → P () m1) :
    (extendFnEnv ro Ψ
        (foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)
          [lk_sf_v2_tc_err_to_ad_err])
        lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (stRaw, envRaw, ()) m0 P (fun _ _ _ _ => False) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have hClr2 : Γ2.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
    intro xs m Q X hs
    dsimp only [Γ2, extendSemEnv]
    have hIn : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name := by decide
    rw [ite_eq_left hIn]
    exact sfL2_has_tc_state_clear_caches_v2 api hL1 hnd h1step xs m Q _ hs
  have hClr1 : (foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
    intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hClr2 xs m Q X hs
  have hClrM : Env.QuotProofs.SpecMono v2TcClearCachesSpec := by
    rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4, h5⟩ hi
    exact ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4,
      fun H' td' m' a b c d e f g => hi _ _ (h5 H' td' m' a b c d e f g)⟩
  dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, FullWpCanon.func_wp_to_wpRoInd ?_⟩
  refine lk_sf_v2_sync_ctx_env_wp _ hClrM hClr1 (stRaw, envRaw, ()) m0 P _ ?_
  rcases hRun with ⟨hTbl, hCtxNe, hOpsNe, hStNe, hrtNe, henvNe, hOps48, hc40, hcFit, ho56, hoFit,
    hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
    hRecAr, ⟨hTc, hTdNg⟩, ⟨hMvTc, hMvNg⟩, hFrO, hAco, hAllocCl, hDenMv, hCsD, hRoots,
    hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC, hDisjBA, mEnv, hits, misses, rej,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hmEnv, hEnvPin, hRaw, hm⟩
  let Rkeep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
  let Ftail := mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    Eq mEnv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    region (ctxRaw + 40#64) (cCap - 40) ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
    region (opsRaw + 56#64) (oCap - 56) ⋆ F_outer
  have hmCells : ∃ Rc, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) envVer ⋆ Rc) m0 := by
    obtain ⟨mE, mRest, hu, hd, hmEq, hmRest⟩ := sep_iff.mp (by fperm hm :
      (Eq mEnv ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _)) m0)
    subst hmEq
    obtain ⟨_, ⟨Rv0, hRv0⟩, _⟩ := lkEnvLiveMemVerCov_to_ver hmEnv
    have h1 := sep_iff.mpr ⟨mEnv, mRest, hu, hd, hRv0, hmRest⟩
    unfold LkDecodeTcStateData.mem at h1
    exact ⟨_, by fperm h1⟩
  obtain ⟨Rc0, hmCells0⟩ := hmCells
  dsimp only [lkSfSyncCtxEnvSpec]
  refine ⟨envRaw, td.envVer, envVer, Rc0, by rw [ite_eq_right henvNe]; exact hmCells0, ?_⟩
  simp only [henvNe, ↓reduceIte, ne_eq, not_true_eq_false, lkSfMixEnvVer]
  have hTagEq : lkTcEnvVerTag envRaw envVer = envVer ^^^ envRaw * 0x9E3779B97F4A7C15#64 := by
    unfold lkTcEnvVerTag; rw [ite_eq_right henvNe]
  by_cases hSync : td.envVer = lkTcEnvVerTag envRaw envVer
  · rw [ite_eq_right (Classical.not_not.mpr (hSync.trans hTagEq))]
    exact hK H td m0 (LkHeapLeOn.refl _ H)
      ⟨hTbl, hCtxNe, hOpsNe, hStNe, hrtNe, henvNe, hOps48, hc40, hcFit, ho56, hoFit,
       hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
       hRecAr, hTc, hMvTc, hSync, hTdNg, hMvNg, hFrO, hAco, hAllocCl, hDenMv, hCsD,
       hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
       mEnv, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hmEnv, hEnvPin, hRaw, hm⟩
  · rw [ite_eq_left (fun h => hSync (h.trans hTagEq.symm))]
    have hFrExt : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Ftail) := by
      intro q c hqc mx hmx
      rw [hExtEq] at hqc
      cases hr : rawBase q with
      | some c0 =>
        have hEq : c0 = c := by simp [allocMapUnion, hr] at hqc; exact hqc
        subst hEq
        rcases hRaw q c0 hr with rfl | hInE
        · exact sep_mem_of_left hmx fun _ hT => by
            unfold LkDecodeTcStateData.mem at hT
            exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc => da_cell64_base hc
        · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx : (Eq mEnv ⋆ _) mx)
            fun _ he => he ▸ hInE
      | none =>
        simp only [allocMapUnion, hr] at hqc
        cases hmv : v2TcCacheBufs mvTc q with
        | some c0 =>
          have hEq : c0 = c := by simp [hmv] at hqc; exact hqc
          subst hEq
          exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
            (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mx)
            fun _ hmM => da_tcCacheBufs_mem hMvTc q c0 hmv _ hmM
        | none =>
          simp only [hmv] at hqc
          cases ho : rawOuter q with
          | some c0 =>
            have hEq : c0 = c := by simp [ho] at hqc; exact hqc
            subst hEq
            rcases hFrO q c0 ho with rfl | rfl | hF
            · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
                (mvTc.mem (H, ext) q rt 0#64 mvEnv ⋆ _) mx) fun _ hmM => by
                unfold LkDecodeTcStateData.mem at hmM
                exact sep_mem_of_left (by fperm hmM : (cell64 q rt ⋆ _) _) fun _ hc =>
                  da_cell64_base hc
            · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
                (univPinArrayMem q pes ⋆ _) mx) fun _ hp => da_pins_base (by omega) hp
            · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
                (F_outer ⋆ _) mx) hF
          | none =>
            simp only [ho] at hqc
            cases htd : v2TcCacheBufs td q with
            | some c0 =>
              have hEq : c0 = c := by simp [htd] at hqc; exact hqc
              subst hEq
              exact sep_mem_of_left hmx fun _ hmT => da_tcCacheBufs_mem hTc q c0 htd _ hmT
            | none =>
              simp only [htd] at hqc
              rcases hAco q c hqc with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · obtain ⟨R, hmC⟩ : ∃ R, (cell64 q stRaw ⋆ R) mx :=
                  ⟨_, by dsimp only [Ftail] at hmx; unfold lkSfCtxMem at hmx; fperm hmx⟩
                exact sep_mem_of_left hmC fun _ hc => da_cell64_base hc
              · obtain ⟨R, hmO⟩ : ∃ R, (cell64 q pChk ⋆ R) mx :=
                  ⟨_, by dsimp only [Ftail] at hmx; unfold lkAddDeclTcOpsMem at hmx; fperm hmx⟩
                exact sep_mem_of_left hmO fun _ hc => da_cell64_base hc
    have hInv0 : v2HeapInv H (bagAdd td.bag Rkeep) :=
      v2HeapInv_weaken (fun q => by dsimp only [Rkeep, bagAdd]; omega) hInv
    refine ⟨rt, 0#64, envRaw, H, ext, Rkeep, td, Ftail, hTc, hInv0, hFrExt,
      by dsimp only [Ftail]; fperm hm, ?_⟩
    intro H1 td1 m1 hle1 _ hBufEq1 hNgEq1 _ ⟨hTc1, hInv1, _⟩ hm1
    unfold LkDecodeTcStateData.mem at hm1
    refine ⟨td1.envVer, _, by fperm hm1, fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envVer }
    have hTc2 : sfSafeTcInv (H1, ext) stRaw envRaw td2 := hTc1
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd, rcFull] at hq ⊢; omega
    have hleRest : LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hMvTc1 : sfSafeTcInv (H1, ext) blk mvEnv mvTc :=
      da_sfSafeTcInv_mono hMvTc (fun _ h => h) hleMv
    have hCl1 : LkMpzAllocClosedOn H1 (rcSupp rest) :=
      lkMpzAllocClosedOn_mono hleRest hAllocCl
    have hDen1 : ModeVBlobDen lkDecodeModel (H1,
      AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM :=
      da_modeVBlobDen_mono hDenMv hRoots hleRest
    have hCs1 : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H1, AllocMap.empty) csH
        (.expr shE) :=
      fun hne =>
        let ⟨shE, hsh⟩ := hCsD hne
        ⟨shE, da_den_mono_on hleRest
          (hRoots csH (by
            have h0 : 0 < bagOfOpt csH csH := by rw [bagOfOpt_ne_zero hne]; exact bagSingle_pos _
            exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_right (bagAdd_pos_left h0))))))) hsh⟩
    have hInv2 : v2HeapInv H1 (bagAdd ex (bagAdd (bagAdd td2.bag mvTc.bag)
        (bagAdd rest (rcFull R_env R_ad)))) :=
      v2HeapInv_weaken (fun q => by
        dsimp only [td2, LkDecodeTcStateData.bag, Rkeep, bagAdd]; omega) hInv1
    have hBufEq2 : v2TcCacheBufs td2 = v2TcCacheBufs td := hBufEq1
    have hmEnv1 : lkEnvLiveMemVerCov H1 R_env envRaw envVer lkenv mEnv :=
      lkEnvLiveMemVerCov_mono_on hInv.1.2.1
        (fun p hp => hInv.1.2.2.2.2.2.2.2 p (by dsimp only [rcSupp, bagAdd, rcFull] at hp ⊢; omega))
        hleEnv hmEnv
    have hm2Pack : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
        mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆
        Eq mEnv ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        region (opsRaw + 56#64) (oCap - 56) ⋆ F_outer) m2 := by
      have h0 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Ftail) m2 := by
        rw [← hTagEq] at hm2
        unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
      dsimp only [Ftail] at h0
      have h1 := sep_mono (P := mvTc.mem (H, ext) blk rt 0#64 mvEnv)
        (fun _ hx => da_tcStateMem_heap_irrel (HB := H1) hx) (by fperm h0)
      fperm h1
    exact hK H1 td2 m2 hle1
      ⟨hTbl, hCtxNe, hOpsNe, hStNe, hrtNe, henvNe, hOps48, hc40, hcFit, ho56, hoFit,
       hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
       hRecAr, hTc2, hMvTc1, rfl, by dsimp only [td2]; rw [hNgEq1]; exact hTdNg, hMvNg, hFrO, hAco,
       hCl1, hDen1, hCs1, hRoots, hInv2, by rw [hBufEq2]; exact hExtEq, hDisjRE,
       by rw [hBufEq2]; exact hDisjRC, by rw [hBufEq2]; exact hDisjEC,
       by rw [hBufEq2]; exact hDisjBA,
       mEnv, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hmEnv1, hEnvPin, hRaw, hm2Pack⟩

public section

/-- **Real-Driver Unsynced Mode-V Kissat ALL-4 V2 TC Adapters (`v2DrvMvCtx_4adapters_Γ1b_unsync`):**
discharges ALL `4` real compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,
is_def_eq}`) directly over `v2DrvMvCtxRunMemUnsync` with live `ctxRaw`/`opsRaw` in `A_co`,
live `blk`/`pins` in `rawOuter`, arbitrary stale outer `td.envVer`, AND **UNMASKED**
`LkHeapLeOn (HeapReach H (rcSupp R_env)) H H'` (**ZERO 25-`.Has`, ZERO `hΓ₀`, ZERO `hΓ1b`,
ZERO `hCacheWfBridge`, ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`**)! -/
theorem v2DrvMvCtx_4adapters_Γ1b_unsync
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter A_co : AllocMap} {mTbl : Mem 64}
    {envPin : Mem 64 → Prop} {F_outer : Mem 64 → Prop}
    (hPinCl : ∀ mA mB, envPin mA → UnivV2LoopAlignDriverRoPin.v2EnvCacheMut envRaw mA mB →
      envPin mB)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X) :
    let run := v2DrvMvCtxRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP
      pDE pAI pCb pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter A_co mTbl envPin
          F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter A_co mTbl envPin
          F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
        run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H' ext' ex' mvEnv' td' mvTc' le
          errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
        run R_ad rest rawBase rawOuter A_co mTbl envPin F_outer H' ext' ex' mvEnv' td' mvTc' le
          errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b := da_sfCanonΓL1_le_Γ1b ro Ψ1b
  have h1step : minFloor + stepCost ≤ maxB := by
    have hpos : 1 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    have hmul : stepCost ≤ tcMemSafeDagConst 0 * 129 * stepCost := by
      simpa using Nat.mul_le_mul_right stepCost hpos
    omega
  let hPlugOf := fun (H_pin : LkHeapMap) (le : BitVec 32) =>
    lkSfV2Ad4_budgetApi_Γ1b_v2Drv_ctx (rt := rt) (envP := envRaw)
      (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64) (mrd := 64#64)
      (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
      (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
      (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
      (singH := blk + 624#64) (rsl := rsl) (ev := ev) (csH := csH) (pExec := pExec) (le := le)
      (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (H_pin := H_pin) (pes := pes) (mvM := mvM)
      (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (mTbl := mTbl) (envPin := envPin)
      (F_outer := F_outer)
      api apiPlain ro Ψ_inner Ψ_tc Ψ1b hΨM hΨM1 hΨLe hΨNb hCkM hDqM hPinCl hB hBP
      hPresPlain hMonoPlain hPresΨ hCb0 hCb
  have hCtxOf : ∀ {R_ad H ext ex mvEnv td mvTc le errSlot m},
      v2DrvMvCtxRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
        mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m → ∃ R, (cell64 ctxRaw stRaw ⋆
          R) m := by
    intro _ _ _ _ _ _ _ _ _ _ h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
    exact ⟨_, by unfold lkSfCtxMem at hm; fperm hm⟩
  have hSyncCellsOf : ∀ {R_ad H ext ex mvEnv td mvTc le errSlot m},
      v2DrvMvCtxRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM R_env R_ad rest rawBase rawOuter A_co
        mTbl envPin F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∃ R, (cell64 ctxRaw stRaw ⋆ R) m) ∧
      (∃ envV R, (cell64 (envRaw + 40#64) envV ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envV) ⋆ R) m) := by
    intro _ H ext ex mvEnv td mvTc le errSlot m h
    refine ⟨hCtxOf (da_mvCtx_to_unsync h), ?_⟩
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hVer, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mEnv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _,
        hm⟩
    obtain ⟨mE, mRest, hu, hd, hmEq, hmRest⟩ := sep_iff.mp (by fperm hm :
      (Eq mEnv ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _)) m)
    subst hmEq
    obtain ⟨_, ⟨Rv0, hRv0⟩, _⟩ := lkEnvLiveMemVerCov_to_ver hmEnv
    have h1 := sep_iff.mpr ⟨mEnv, mRest, hu, hd, hRv0, hmRest⟩
    unfold LkDecodeTcStateData.mem at h1; rw [hVer] at h1
    exact ⟨envVer, _, by fperm h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R_ad e lp eV lpsV safety le errSlot H ext ex mvEnv td mvTc m Q he hRe hlp hRlp hRun hCont
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) ?_
    refine da_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_check) (pre := [lk_sf_v2_free_tc])
      (post := [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.2.1 hRun.2.2.2.1 hRun.2.2.2.2.2.1 (hCtxOf hRun) ?_
    refine da_mvCtx_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    obtain ⟨H_ad, hPre, hExL, hLpL, hExit⟩ := v2DrvMvCtx_cacheWfBridge_holds hRun1
    obtain ⟨he', hRe'⟩ := hExL e eV (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRe he)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) e hRe)
    obtain ⟨hlp', hRlp'⟩ := hLpL lp lpsV (liveLpsIn_mono_on hleE (heapClosed_reach _ _) hRlp hlp)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleE
        (fun _ hq => TwoZoneReach.root hq) lp hRlp)
    refine ⟨hC1, hS1, (hPlugOf H1 le).1 hPre he' hRe' hlp' hRlp'
      fun r errOut H' m' _ hRes hm' => ?_⟩
    obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe12, hExOut, hRun'⟩ :=
      hExit (some r) errOut H' m' hm'
    exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' (lkHeapLeOn_reach_trans hleE hLe12)
      (fun hr => let ⟨rE, hrE⟩ := hRes hr; ⟨rE, hExOut r rE hrE⟩) (da_mvCtx_to_unsync hRun')
  · intro R_ad se oe seV safety le errSlot H ext ex mvEnv td mvTc m Q hse hRse hoe hRun hCont
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
    refine da_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_ensure_sort) (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check])
      (post := [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.2.1 hRun.2.2.2.1 hRun.2.2.2.2.2.1 (hCtxOf hRun) ?_
    refine da_mvCtx_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    obtain ⟨H_ad, hPre, hExL, _, hExit⟩ := v2DrvMvCtx_cacheWfBridge_holds hRun1
    obtain ⟨hse', hRse'⟩ := hExL se seV (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRse hse)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) se hRse)
    have ⟨hoeL', hoeR'⟩ : LkLiveObjAtH H_ad oe ∧ (oe = 0#64 ∨ RcReachMs R_env R_ad H_ad oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeV⟩, hRoe⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · obtain ⟨hoe', hRoe'⟩ := hExL oe oeV
          (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRoe hoeV)
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
            (fun _ hq => TwoZoneReach.root hq) oe hRoe)
        exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoe', Or.inr hRoe'⟩
    refine ⟨hC1, hS1, (hPlugOf H1 le).2.1 hPre hse' hRse' hoeL' hoeR'
      fun r errOut H' m' _ hRes hm' => ?_⟩
    obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe12, hExOut, hRun'⟩ :=
      hExit (some r) errOut H' m' hm'
    exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' (lkHeapLeOn_reach_trans hleE hLe12)
      (fun hr => let ⟨uE, huE⟩ := hRes hr; ⟨uE, hExOut r (.sort uE) huE⟩) (da_mvCtx_to_unsync hRun')
  · intro R_ad ty tyV safety le errSlot H ext ex mvEnv td mvTc m Q hty hRty hRun hCont
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    refine da_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_prop)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort])
      (post := [lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.2.1 hRun.2.2.2.1 hRun.2.2.2.2.2.1 (hCtxOf hRun) ?_
    refine da_mvCtx_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    obtain ⟨H_ad, hPre, hExL, _, hExit⟩ := v2DrvMvCtx_cacheWfBridge_holds hRun1
    obtain ⟨hty', hRty'⟩ := hExL ty tyV (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRty hty)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) ty hRty)
    refine ⟨hC1, hS1, (hPlugOf H1 le).2.2.1 hPre hty' hRty'
      fun res errOut H' m' hRes _ hm' => ?_⟩
    obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe12, _, hRun'⟩ :=
      hExit none errOut H' m' hm'
    exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes
      (lkHeapLeOn_reach_trans hleE hLe12) (da_mvCtx_to_unsync hRun')
  · intro R_ad t s tV sV safety le errSlot H ext ex mvEnv td mvTc m Q ht hRt hs hRs hRun hCont
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    refine da_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_def_eq)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop])
      (post := [])
      (by rfl) (by decide) (by decide) rfl hRun.2.1 hRun.2.2.2.1 hRun.2.2.2.2.2.1 (hCtxOf hRun) ?_
    refine da_mvCtx_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    obtain ⟨H_ad, hPre, hExL, _, hExit⟩ := v2DrvMvCtx_cacheWfBridge_holds hRun1
    obtain ⟨ht', hRt'⟩ := hExL t tV (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRt ht)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) t hRt)
    obtain ⟨hs', hRs'⟩ := hExL s sV (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRs hs)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) s hRs)
    refine ⟨hC1, hS1, (hPlugOf H1 le).2.2.2 hPre ht' hRt' hs' hRs'
      fun res errOut H' m' hRes _ hm' => ?_⟩
    obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe12, _, hRun'⟩ :=
      hExit none errOut H' m' hm'
    exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes
      (lkHeapLeOn_reach_trans hleE hLe12) (da_mvCtx_to_unsync hRun')

end

#assert_std3 v2DrvMvCtxRunMem
#assert_std3 v2DrvMvCtxRunMemUnsync
#assert_std3 v2DrvMvCtx_cacheWfBridge_holds
#assert_std3 v2DrvMvCtx_4adapters_Γ1b_unsync

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4
