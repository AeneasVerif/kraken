/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRule
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitSafe
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Top-Level Composition & MR 128 TC Bridge
(`SingleFile/UnivV2SimpleIndSafeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) top-level composition for `SimpleInductV2`:

1. **Acyclic `32`-Function Environment (`sfV2SimpleIndEnv`):**
   Layers ALL `32` real compiled C0 functions of `lkSfV2SimpleIndMod` (`SimpleInductV2.lean`) via
   `foldFnEnv ro Ψ ΓBase lkSfV2SimpleInd_fns` (`0` mocks, `0` `Env.override`).
2. **Direct MR 128 `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` Bridge (`M = 0`, `fuel ≤ 128`):**
   - `v2PlainTc5_enter_rawExt`: unconditionally packs ANY `v2PlainTc5SafeEx` pre-state
     (`sfSafeEnvInv`, `sfSafeTcInv`, `v2HeapInv`, `v2ExtFramedSplit`) into MR 128's
     `SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv` (`hooks = 0#64`, `M = 0`, `fuel ≤ 128`,
     unconditional `extMono`, `extFramed`, and `RawBaseFramedIn`).
   - `v2PlainTc5_budgetApi_5entries_uncond`: unconditionally invokes ALL `5` real compiled C0 TC
     entry points (`lk_tc_whnf`, `lk_tc_infer`, `lk_tc_check`, `lk_tc_ensure_sort`,
     `lk_tc_is_def_eq`) in `semL2 Γ₀` via `sfMpzBoundLe_budgetApi_plain_7entries_rawExt`.
   - `v2Mr128CacheExitBridge_holds`: unconditionally proves the fixed `v2Mr128CacheExitBridge`
     from strengthened `SfMemSafeCachesWf` (`SfCachesSlabRcWf`) via
     `sfMemSafeCachesWf_to_lkDecodeTc` (`0` cache-exit hypotheses!).
   - `v2PlainTc5SafeEx_of_budgetApi`: wires MR 128's `sfMpzBoundLe_budgetApi_plain_7entries_rawExt`
     directly into `v2PlainTc5SafeEx (semL2 Γ₀) rt pool` with **ZERO** cache-exit hypotheses!
3. **Top-Level Total Memory Safety (`lk_sf_v2_ad_add_inductive_total_safe`):**
   Wires ALL `32` functions of `lkSfV2SimpleIndMod` inside `sfV2SimpleIndEnv` over MR 128's
   `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` (`M = 0`, `fuel = 128`, `XPost := False`,
   `0` leaks), parameterized ONLY by `hExt : v2SimpleIndL12ExternsOk ...` (ZERO cache-exit
   bridge hypotheses and ZERO open hypothesis structures!). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic TypeChecker.EngineWpFullRec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase UnivTcCicEnvWpInv UnivTcCicEnvWpCtors UnivTcCicEnvWpZoneEx
open UnivTcCicUnifiedWpBase
open UnivTcWhnfDeepWpBase (LkLiveObjAtH LkHeapNoDanglingH LkRcInv rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcTotalTermBase (SfTcMemSafeCfg LiveLctxChainMemSafe LiveLctxEntryMemSafe MsStep
  RcReachMs SfMemSafeCachesWf diagRc diagRc_zero)
open UnivTcTotalTermEnv (AllocFramedIn allocFramedIn_empty msLocRc)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart msTcFixedMem
  RawBaseFramedIn SfTcMemSafeInvAtMemReachEx)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone
  liveExprIn_mask_iff liveLpsIn_mask_iff rcReachMs_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod)
open UnivTcBudgetStepMemSafeTop (sfMpzBoundLe_budgetApi_plain_7entries_rawExt)
open UnivSafeSnapTcTotalBase (lkDecodeTcCacheBufs lkDecodeTcToSfCaches
  sfSafeTcInv_to_sfTcCaches sfSafeEnvInv_to_lkEnvLiveMemVerCov)
open UnivTcCacheExitBase UnivTcCacheExitSafe
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckType UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeCheckCtors
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildMinor
open UnivV2SimpleIndSafeBuildRuleBase UnivV2SimpleIndSafeBuildRule
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeDeclRec
open UnivV2SimpleIndSafeCheckRecBase UnivV2SimpleIndSafeCheckRec
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeAddIndPhases
open UnivV2SimpleIndSafeAddIndPhases13 UnivV2SimpleIndSafeAddInd
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeTop leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: `extendFnEnv` Lifting, `SpecMono`, & `AllocMap` Partitioning -/

private theorem v2_top_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem v2_top_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, v2_top_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem v2_top_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem v2_top_xfree_triv {as rs : List Ty} {P : Tup Val as → Mem 64 → Post rs → Prop} :
    Spec.XFree (fun xs m Q _ => P xs m Q) := fun _ _ _ _ _ h => h

private theorem v2_top_clearCaches_mono : SpecMono v2TcClearCachesSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hQ _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩

private theorem v2_top_syncCtxEnv_mono : SpecMono (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
  lkSfSyncCtxEnvSpec_mono v2_top_clearCaches_mono

private theorem v2_top_malloc_mono : SpecMono c0MheapMallocSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨regs, live, R, h1, h2⟩ hQ =>
    ⟨regs, live, R, h1, fun p m' hp => hQ _ _ (h2 p m' hp)⟩

private theorem v2_top_tcInit_mono : SpecMono sfTcInitSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem v2_top_inc_mono : SpecMono lkIncSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q1 Q2 _ _ h hQ; dsimp only [lkIncSpec] at h ⊢
  by_cases hs : x = 0#64 ∨ isTaggedScalar x = true
  · rw [ite_eq_left hs] at h ⊢; exact hQ _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem v2_top_tcDest_mono : SpecMono v2TcDestroySpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F,
    h1, h2, h3, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F, h1, h2, h3,
      fun H' m' x1 x2 x3 x4 => hQ _ _ (hk H' m' x1 x2 x3 x4)⟩

private theorem v2_top_free_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, h1⟩ hQ; refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact ⟨h1.1, fun m' hm' => hQ _ _ (h1.2 m' hm')⟩
  · rw [ite_eq_right hp] at h1 ⊢; rcases h1 with ⟨cap, hlive, hreg, hk⟩
    exact ⟨cap, hlive, hreg, fun regs' m' h3 h4 => hQ _ _ (hk regs' m' h3 h4)⟩

private theorem v2_top_cell64_mem_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem v2_top_cacheBufs_eq (td : LkDecodeTcStateData) :
    v2TcCacheBufs td = lkDecodeTcCacheBufs td := by
  funext q; rfl

private theorem v2_top_cacheBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) :
    ∀ q c, v2TcCacheBufs td q = some c → ext q = some c := by
  intro q c hq
  have hMap : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) mp ⋆ R) m → d.es ≠ 0#64 → ∀ c0, d.tokEs = some c0 → ext d.es = some c0 := by
    intro d mp R hdm hne c0 htok
    obtain ⟨_, _, _, _, hdm', _⟩ := sep_iff.mp hdm
    unfold LkDecodeExprMapData.mem at hdm'; rw [ite_eq_right hne, htok] at hdm'; exact hdm'.2.2.1.1
  have hPset : ∀ {d : LkDecodeExprPsetData} {sp : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) sp ⋆ R) m → d.es ≠ 0#64 → ∀ c0, d.tokEs = some c0 → ext d.es = some c0 := by
    intro d sp R hdm hne c0 htok
    obtain ⟨_, _, _, _, hdm', _⟩ := sep_iff.mp hdm
    unfold LkDecodeExprPsetData.mem at hdm'; rw [ite_eq_right hne, htok] at hdm'; exact hdm'.2.2.1.1
  have hIns : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (∀ q' c', A q' = some c' → ext q' = some c') →
      (es ≠ 0#64 → ∀ c0, tok = some c0 → ext es = some c0) →
      ∀ q' c', (if es = 0#64 then A else match tok with
        | some c0 => AllocMap.insert A es c0 | none => A) q' = some c' →
      ext q' = some c' := by
    intro A es tok hA hE q' c' hq'
    by_cases h0 : es = 0#64
    · rw [ite_eq_left h0] at hq'; exact hA q' c' hq'
    · rw [ite_eq_right h0] at hq'
      cases ht : tok with
      | none => rw [ht] at hq'; exact hA q' c' hq'
      | some c0 =>
        rw [ht] at hq'
        by_cases hqe : q' = es
        · subst hqe; simp [AllocMap.insert] at hq'; subst hq'; exact hE h0 c0 ht
        · simp [AllocMap.insert, hqe] at hq'; exact hA q' c' hq'
  unfold LkDecodeTcStateData.mem at hm; unfold v2TcCacheBufs at hq
  exact hIns (hIns (hIns (hIns (hIns (hIns (hIns (fun _ _ h => by simp [AllocMap.empty] at h)
    (hMap (by fperm hm : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) m)))
    (hMap (by fperm hm : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) m)))
    (hMap (by fperm hm : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) m)))
    (hMap (by fperm hm : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) m)))
    (hMap (by fperm hm : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) m)))
    (hPset (by fperm hm : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) m)))
    (hPset (by fperm hm : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) m)) q c hq

private theorem v2_top_envEntries_mem_base {es : BitVec 64} {slots : List LkEnvEntryVal}
    {m : Mem 64} (hne : slots ≠ []) (hm : lkEnvEntriesMem es slots m) : es ∈ m := by
  cases slots with
  | nil => exact absurd rfl hne
  | cons s ss =>
    unfold lkEnvEntriesMem LkEnvEntryVal.atPtr at hm
    exact sep_mem_of_left (by fperm hm : (cell64 es s.name ⋆ _) m)
      (fun _ => v2_top_cell64_mem_base)

private theorem v2_top_liveHeap_sub_liveObj {H H_sub : LkHeapMap}
    {s : BitVec 64} (hs : LkLiveObjAtH H s)
    (hr : s = 0#64 ∨ ∀ o, H s = some o → H_sub s = some o) :
    LkLiveObjAtH (lkHeapMaskTwoZone H_sub) s := by
  rcases hr with rfl | hmem
  · exact Or.inl rfl
  · rcases hs with rfl | hsc | ⟨o, ho⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨_, by unfold lkHeapMaskTwoZone; rw [hmem o ho]; rfl⟩)

private theorem v2_top_cell64_unique {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  have l1 := loadVal_cell64 h1
  have l2 := loadVal_cell64 h2
  rw [l1] at l2; exact Option.some.inj l2

private theorem v2_top_env_rawBase_mem {H : LkHeapMap} {ext : AllocMap}
    {envRaw : BitVec 64} {envData : LkDecodeEnvData} {rest : Bag} {lkenv : LkEnv}
    {mEnv mSlack mEnvAll : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hmAll : envData.mem (H, ext) envRaw mEnvAll)
    (hu : mEnv.union mSlack = mEnvAll) (hd : mEnv.inter mSlack = ∅)
    (hCov : lkEnvLiveMemVerCov H (bagAdd envData.bag rest) envRaw envData.ver lkenv mEnv)
    (hSlk : (if envData.es = 0#64 then emp
      else match envData.tokEs with
           | some allocSz => lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz
           | none => fun _ => False) mSlack) :
    envRaw ∈ mEnv ∧ (envData.es ≠ 0#64 → envData.es ∈ mEnv) := by
  constructor
  · rcases hCov.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
    exact sep_mem_of_left (by unfold lkEnvStructMem at hm; fperm hm : (cell64 envRaw _ ⋆ _) mEnv)
      (fun _ => v2_top_cell64_mem_base)
  · intro hes
    unfold LkDecodeEnvData.mem at hmAll; rw [ite_eq_right hes] at hmAll
    obtain ⟨hcapPos, _, _, _, _, htok, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hmAll hSlk
    rcases hmAll with ⟨_, _, hmAllSep⟩
    rcases hCov.1 with ⟨_, es1, cap1, len1, tombs1, ver1, up1, qi1, tl1, slots1,
      _, _, hlen1, _, _, _, hm1⟩
    have hEsEq : es1 = envData.es := v2_top_cell64_unique
      (by have h := sep_iff.mpr ⟨mEnv, mSlack, hu, hd, hm1, hSlk⟩
          unfold lkEnvStructMem at h; fperm h : (cell64 envRaw es1 ⋆ _) mEnvAll)
      (by unfold lkEnvFullMem lkEnvStructMem at hmAllSep
          fperm hmAllSep : (cell64 envRaw envData.es ⋆ _) mEnvAll)
    have hCapEq : cap1 = envData.cap := v2_top_cell64_unique
      (by have h := sep_iff.mpr ⟨mEnv, mSlack, hu, hd, hm1, hSlk⟩
          unfold lkEnvStructMem at h; fperm h : (cell64 (envRaw + 8#64) cap1 ⋆ _) mEnvAll)
      (by unfold lkEnvFullMem lkEnvStructMem at hmAllSep
          fperm hmAllSep : (cell64 (envRaw + 8#64) envData.cap ⋆ _) mEnvAll)
    subst hEsEq; subst hCapEq
    have hcapNe : envData.cap ≠ 0#64 := fun h => by
      rw [h] at hcapPos; simp at hcapPos
    rw [ite_eq_right hcapNe] at hm1
    have hslNe : slots1 ≠ [] := fun hnil => by
      rw [hnil] at hlen1; simp at hlen1; omega
    exact sep_mem_of_left (by fperm hm1 : (lkEnvEntriesMem envData.es slots1 ⋆ _) mEnv)
      (fun _ => v2_top_envEntries_mem_base hslNe)

private theorem v2_top_disj_union_left {m1 m2 m3 : Mem 64}
    (h : (m1.union m2).inter m3 = ∅) : m1.inter m3 = ∅ ∧ m2.inter m3 = ∅ := by
  constructor <;> (
    ext k
    have hk := congrArg (·[k]?) h
    simp only [ExtHashMap.union_eq, ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_union, ExtHashMap.getElem?_empty] at hk ⊢)
  · cases h1 : m1[k]? with
    | none => simp
    | some v1 => rw [h1] at hk; cases h3 : m3[k]? <;> simp_all
  · cases h2 : m2[k]? with
    | none => simp
    | some v2 => cases h1 : m1[k]? <;> rw [h1, h2] at hk <;> cases h3 : m3[k]? <;> simp_all

private theorem v2_top_disj_union_right {m1 m2 m3 : Mem 64}
    (h12 : m1.inter m2 = ∅) (h13 : m1.inter m3 = ∅) : m1.inter (m2.union m3) = ∅ := by
  ext k a; have hk12 := congrArg (·[k]?) h12; have hk13 := congrArg (·[k]?) h13
  simp only [ExtHashMap.union_eq, ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
    ExtHashMap.getElem?_empty] at hk12 hk13 ⊢
  cases h1 : m1[k]? <;> cases h2 : m2[k]? <;> cases h3 : m3[k]? <;> simp_all

private theorem v2_top_union_assoc (m1 m2 m3 : Mem 64) :
    (m1.union m2).union m3 = m1.union (m2.union m3) := by
  ext k a; simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases m3[k]? <;> cases m2[k]? <;> cases m1[k]? <;> rfl

private def v2SimpleIndFnNames : List String :=
  ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
   "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str", "lk_v2_ind_mk_short_name",
   "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams", "lk_v2_ind_check_no_mvar_fvar",
   "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
   "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
   "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq",
   "lk_v2_ind_mk_local_for", "lk_v2_ind_is_valid_app",
   "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
   "lk_v2_ind_destroy", "lk_v2_ind_add_const",
   "lk_v2_ind_check_type", "lk_v2_ind_check_flags_and_elim",
   "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors",
   "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
   "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec",
   "lk_sf_v2_ad_add_inductive"]

public section

/-! ## 1. Acyclic `32`-Function `SimpleInductV2` Environment (`sfV2SimpleIndEnv`) -/

/-- Exact `32`-function real compiled C0 environment for `lkSfV2SimpleIndMod` layered via
`foldFnEnv` over `ΓBase` (`0` mocks, `0` `Env.override`). -/
@[expose] def sfV2SimpleIndEnv (ro : RoState) (Ψ : CodeSpecEnv) (ΓBase : Env) : Env :=
  foldFnEnv ro Ψ ΓBase lkSfV2SimpleInd_fns

/-- Runtime + Name + List helper `.Has` group (`21` specs) for `lkSfV2SimpleIndMod`. -/
@[expose] def v2L12RtOk (Γ : Env) : Prop :=
  Γ.Has "c0_mheap_malloc" c0MheapMallocSpec ∧ Γ.Has "c0_mheap_free" c0MheapFreeSpec ∧
  Γ.Has "lk_is_scalar" lkIsScalarSpec ∧ Γ.Has "lk_obj_tag" lkObjTagSpec ∧
  Γ.Has "lk_ctor_get" lkCtorGetSpec ∧ Γ.Has "lk_inc" lkIncSpec ∧
  Γ.Has "lk_dec" lkDecExtCoreSpec ∧ Γ.Has "lk_box" lkBoxSpec ∧
  Γ.Has "lk_alloc_string" lkAllocStringSpec ∧ Γ.Has "lk_name_anon" lkNameAnonSpec ∧
  Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec ∧
  Γ.Has "lk_name_mk_str" lkNameMkStrExtSpec ∧ Γ.Has "lk_name_append_after" v2NameAppendAfterSpec ∧
  Γ.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec ∧
  Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec ∧ Γ.Has "lk_mk_rec_name" v2MkRecNameSpec ∧
  Γ.Has "lk_list_nil" lkListNilSpec ∧ Γ.Has "lk_list_len" lkListLenSpec ∧
  Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn) ∧
  Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn) ∧
  Γ.Has "lk_list_cons"
    (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p))

/-- Level + Expr + LocalCtx + NameGen helper `.Has` group (`27` specs) for `lkSfV2SimpleIndMod`. -/
@[expose] def v2L12ExprLvlOk (Γ : Env) : Prop :=
  Γ.Has "lk_level_zero" lkLevelZeroSpec ∧ Γ.Has "lk_level_mk_param" v2LevelMkParamSpec ∧
  Γ.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec ∧
  Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec ∧ Γ.Has "lk_level_is_never_zero" v2LevelUnaryPredSpec ∧
  Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec ∧
  Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec ∧ Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec ∧
  Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec ∧
  Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec ∧
  Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec ∧
  Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec ∧ Γ.Has "lk_expr_eqv" v2ExprEqvSpec ∧
  Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec ∧
  Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec ∧ Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec ∧
  Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec ∧ Γ.Has "lk_lctx_init" sfLctxInitSpec ∧
  Γ.Has "lk_lctx_destroy" v2LctxDestroySpec ∧ Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec ∧
  Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec ∧
  Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec ∧ Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec ∧
  Γ.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec ∧ Γ.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32) ∧
  Γ.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec ∧ Γ.Has "lk_ngen_destroy" v2NgenDestroySpec

/-- Decl + IndType + CtorDecl + CInfo getter/builder `.Has` group (`30` specs). -/
@[expose] def v2L12DeclCinfoOk (Γ : Env) : Prop :=
  Γ.Has "lk_decl_kind" lkObjTagSpec ∧ Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec ∧
  Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) ∧
  Γ.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) ∧
  Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2) ∧ Γ.Has "lk_indtype_name" (lkFieldGetSpec 0) ∧
  Γ.Has "lk_indtype_type" (lkFieldGetSpec 1) ∧ Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2) ∧
  Γ.Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24) ∧
  Γ.Has "lk_indtype_is_k" (lkScalarU8GetSpec 25) ∧
  Γ.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) ∧
  Γ.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) ∧
  Γ.Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28) ∧
  Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0) ∧ Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) ∧
  Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) ∧
  Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2) ∧ Γ.Has "lk_cval_mk" v2CvalMkSpec ∧
  Γ.Has "lk_ax_val_mk" v2AxValMkSpec ∧ Γ.Has "lk_induct_val_mk" v2InductValMkSpec ∧
  Γ.Has "lk_induct_val_finish" v2InductValFinishSpec ∧ Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec ∧
  Γ.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec ∧ Γ.Has "lk_rec_rule_mk" v2RecRuleMkSpec ∧
  Γ.Has "lk_rec_val_mk" v2RecValMkSpec ∧ Γ.Has "lk_rec_val_finish" v2RecValFinishSpec ∧
  Γ.Has "lk_cinfo_mk_ax"
    (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p) LkConstInfo.axInfo) ∧
  Γ.Has "lk_cinfo_mk_induct"
    (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
      LkConstInfo.inductInfo) ∧
  Γ.Has "lk_cinfo_mk_ctor"
    (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
      LkConstInfo.ctorInfo) ∧
  Γ.Has "lk_cinfo_mk_rec"
    (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
      LkConstInfo.recInfo)

/-- Environment + TC-lifecycle helper `.Has` group (`8` specs) for `lkSfV2SimpleIndMod`. -/
@[expose] def v2L12EnvTcOk (Γ : Env) : Prop :=
  Γ.Has "lk_env_contains" v2EnvContainsSpec ∧ Γ.Has "lk_env_find_rt" v2EnvFindRtSpec ∧
  Γ.Has "lk_env_add_const" v2EnvAddConstSpec ∧ Γ.Has "lk_env_erase" v2EnvEraseSpec ∧
  Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec ∧
  Γ.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
  Γ.Has "lk_tc_init" sfTcInitSpec ∧ Γ.Has "lk_tc_destroy" v2TcDestroySpec

/-- Plain `Prop` conjunction of all Layer-1/Layer-2 helper callee `.Has` contracts consumed by
`lkSfV2SimpleIndMod` (ZERO open `structure`/`inductive`/`class`/`abbrev .*Hyp`!). -/
@[expose] def v2SimpleIndL12ExternsOk (Γ : Env) : Prop :=
  v2L12RtOk Γ ∧ v2L12ExprLvlOk Γ ∧ v2L12DeclCinfoOk Γ ∧ v2L12EnvTcOk Γ

private theorem v2_top_ext_l12 {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    (h : v2SimpleIndL12ExternsOk Γ) (hf : v2SimpleIndFnNames.contains f.name = true) :
    v2SimpleIndL12ExternsOk (extendFnEnv ro Ψ Γ f) := by
  have hNe : ∀ (g : Sym), v2SimpleIndFnNames.contains g = false → g ≠ f.name :=
    fun g hg heq => by subst heq; rw [hf] at hg; cases hg
  have L : ∀ {g : Sym} {as rs : List Ty} {S : Spec as rs},
      S.XFree → Γ.Has g S → v2SimpleIndFnNames.contains g = false →
      (extendFnEnv ro Ψ Γ f).Has g S :=
    fun hxf hg hd => v2_top_ext_prev hxf hg (hNe _ hd)
  have Lt : ∀ {g : Sym} {as rs : List Ty} {P : Tup Val as → Mem 64 → Post rs → Prop},
      Γ.Has g (fun xs m Q _ => P xs m Q) → v2SimpleIndFnNames.contains g = false →
      (extendFnEnv ro Ψ Γ f).Has g (fun xs m Q _ => P xs m Q) :=
    fun hg hd => L v2_top_xfree_triv hg hd
  rcases h with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
      c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩⟩
  refine ⟨⟨Lt a1 (by decide), Lt a2 (by decide), Lt a3 (by decide), Lt a4 (by decide),
      Lt a5 (by decide), Lt a6 (by decide), L (fun _ _ _ _ _ h => h) a7 (by decide),
      Lt a8 (by decide), Lt a9 (by decide), Lt a10 (by decide), Lt a11 (by decide),
      Lt a12 (by decide), Lt a13 (by decide), Lt a14 (by decide), Lt a15 (by decide),
      Lt a16 (by decide), Lt a17 (by decide), Lt a18 (by decide), Lt a19 (by decide),
      Lt a20 (by decide), Lt a21 (by decide)⟩,
    ⟨Lt b1 (by decide), Lt b2 (by decide), Lt b3 (by decide), Lt b4 (by decide),
      Lt b5 (by decide), Lt b6 (by decide), Lt b7 (by decide), Lt b8 (by decide),
      Lt b9 (by decide), Lt b10 (by decide), Lt b11 (by decide), Lt b12 (by decide),
      Lt b13 (by decide), Lt b14 (by decide), Lt b15 (by decide), Lt b16 (by decide),
      Lt b17 (by decide), Lt b18 (by decide), Lt b19 (by decide), Lt b20 (by decide),
      Lt b21 (by decide), Lt b22 (by decide), Lt b23 (by decide), Lt b24 (by decide),
      Lt b25 (by decide), Lt b26 (by decide), Lt b27 (by decide)⟩,
    ⟨Lt c1 (by decide), Lt c2 (by decide), Lt c3 (by decide), Lt c4 (by decide),
      Lt c5 (by decide), Lt c6 (by decide), Lt c7 (by decide), Lt c8 (by decide),
      Lt c9 (by decide), Lt c10 (by decide), Lt c11 (by decide), Lt c12 (by decide),
      Lt c13 (by decide), Lt c14 (by decide), Lt c15 (by decide), Lt c16 (by decide),
      Lt c17 (by decide), Lt c18 (by decide), Lt c19 (by decide), Lt c20 (by decide),
      Lt c21 (by decide), Lt c22 (by decide), Lt c23 (by decide), Lt c24 (by decide),
      Lt c25 (by decide), Lt c26 (by decide), Lt c27 (by decide), Lt c28 (by decide),
      Lt c29 (by decide), Lt c30 (by decide)⟩,
    ⟨Lt d1 (by decide), Lt d2 (by decide), Lt d3 (by decide), Lt d4 (by decide),
      Lt d5 (by decide), Lt d6 (by decide), Lt d7 (by decide), Lt d8 (by decide)⟩⟩

/-! ## 2. Direct MR 128 `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` Bridge (`M = 0`,
  `fuel ≤ 128`) -/

/-- Fixed base raw-allocation address predicate for `v2PlainTc5SafeEx` (`tcRaw`, `stRaw`, `envRaw`,
and non-null `envData.es`). -/
@[expose] def v2Mr128IsBase (tcRaw stRaw envRaw : BitVec 64) (envData : LkDecodeEnvData)
    (q : BitVec 64) : Prop :=
  q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es)

/-- Fixed base `AllocMap` slice (`v2Mr128IsBase`) extracted from `ext`. -/
@[expose] noncomputable def v2Mr128RawBase (ext : AllocMap) (tcRaw stRaw envRaw : BitVec 64)
    (envData : LkDecodeEnvData) : AllocMap := by
  classical exact fun q => if v2Mr128IsBase tcRaw stRaw envRaw envData q then ext q else none

/-- Caller outer-frame `AllocMap` slice (`ext` minus `v2Mr128IsBase` and `v2TcCacheBufs td`). -/
@[expose] noncomputable def v2Mr128Aext (ext : AllocMap) (tcRaw stRaw envRaw : BitVec 64)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) : AllocMap := by
  classical
  exact fun q =>
    if v2Mr128IsBase tcRaw stRaw envRaw envData q ∨ (v2TcCacheBufs td q).isSome then none else ext q

/-- External resource invariant pinning `(F_slack ⋆ Eq mEnvSlk ⋆ F)` and `v2Mr128Aext` across a
`sfMpzBoundLe_budgetApi_plain_7entries_rawExt` TC call. -/
@[expose] def v2Mr128ExtInv (ext : AllocMap) (tcRaw stRaw envRaw : BitVec 64)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (mEnvSlk : Mem 64)
    (F_slack F : Mem 64 → Prop) :
    LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
  fun _ R_ext A_ext' mExt =>
    R_ext = (fun _ => 0) ∧ A_ext' = v2Mr128Aext ext tcRaw stRaw envRaw envData td ∧
    (F_slack ⋆ Eq mEnvSlk ⋆ F) mExt

/-- Honest MR 128 entry-to-exit pinning relation tying `(cfg, rawBase, extInv)` to the caller's
`(F_slack, F, envData, td, H, ext)`. -/
@[expose] def v2Mr128BridgePin (H : LkHeapMap) (ext : AllocMap)
    (tcRaw stRaw envRaw : BitVec 64) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (rest : Bag) (F_slack F : Mem 64 → Prop) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop) : Prop :=
  rawBase = v2Mr128RawBase ext tcRaw stRaw envRaw envData ∧
  cfg.heapEnvPin =
    (fun H1 => LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag rest))) H H1) ∧
  ∃ mEnv0 mEnvSlk mEnvAll,
    cfg.envMemPin = Eq mEnv0 ∧
    extInv = v2Mr128ExtInv ext tcRaw stRaw envRaw envData td mEnvSlk F_slack F ∧
    mEnv0.union mEnvSlk = mEnvAll ∧ mEnv0.inter mEnvSlk = ∅ ∧
    envData.mem (H, ext) envRaw mEnvAll ∧
    (∀ q, (∀ mF, F mF → q ∈ mF) → v2TcCacheBufs td q = none)

/-- **Unconditional MR 128 Entry Bridge (`v2PlainTc5_enter_rawExt`):**
converts ANY `v2PlainTc5SafeEx` pre-state (`sfSafeEnvInv`, `sfSafeTcInv`, `v2HeapInv`,
`v2ExtFramedSplit`) into MR 128's `SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv` at
`M = 0`, `hooks = 0#64`, `fuel ≤ 128`, with unconditional `extMono`, `extFramed`,
`RawBaseFramedIn`, and `v2Mr128BridgePin`! -/
theorem v2PlainTc5_enter_rawExt
    {rt pool envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64} {safety : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))))
    (hSplit : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m) :
    let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
    let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
    ∃ (lkenv : LkEnv) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
      (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop),
      cfg.tc = tcRaw ∧ cfg.st = stRaw ∧ cfg.rt = rt ∧ cfg.pool = pool ∧
      cfg.envP = envRaw ∧ cfg.envVer = envData.ver ∧ cfg.hooks = 0#64 ∧
      cfg.defSafety = safety ∧ cfg.natMax = (128#64 * 1024#64 * 1024#64) ∧
      cfg.M = 0 ∧ cfg.R_env = bagAdd envData.bag rest ∧ cfg.lkenv = lkenv ∧
      v2Mr128BridgePin H ext tcRaw stRaw envRaw envData td rest F_slack F cfg rawBase extInv ∧
      (∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0) ∧
      (∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0)) ∧
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean (fun _ => 0)
        AllocMap.empty emp lctxNodes.length fuel.toNat m := by
  dsimp only
  let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
  let H_sub := lkHeapReachPart H (rcSupp R_all)
  rcases hInv.1 with ⟨hwfH, hndH, hmdH, hmpzWfH, hmpzLeH, hcsSzH, hrcH, hliveH⟩
  obtain ⟨mZ, mRest0, hu0, hd0, hmZ, hmRest0⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       (td.mem (H, ext) stRaw rt pool envRaw ⋆
        (envData.mem (H, ext) envRaw ⋆ (F_slack ⋆ F))))) m)
  obtain ⟨mTc, mRest1, hu1, hd1, hmTc, hmRest1⟩ := sep_iff.mp hmRest0
  obtain ⟨mTd, mRest2, hu2, hd2, hmTd, hmRest2⟩ := sep_iff.mp hmRest1
  obtain ⟨mEnvAll, mSF, hu3, hd3, hmEnvAll, hmSF⟩ := sep_iff.mp hmRest2
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨lkenv, _, _, hSlotBack, hmEnvCovAll⟩ :=
    sfSafeEnvInv_to_lkEnvLiveMemVerCov (rest := rest) hwfH hEnv hmEnvAll
  obtain ⟨mEnv, mEnvSlk, huE, hdE, hmEnv, hmEnvSlk⟩ := sep_iff.mp hmEnvCovAll
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 := fun nm rv hf =>
    let ⟨s, hs, hu, hci⟩ := hSlotBack nm (.recInfo rv) hf; hAr s rv hs hu hci
  let cfg : SfTcMemSafeCfg :=
    { tc := tcRaw, st := stRaw, rt := rt, pool := pool, envP := envRaw, envVer := envData.ver,
      hooks := 0#64, defSafety := safety, natMax := 128#64 * 1024#64 * 1024#64, M := 0,
      R_env := bagAdd envData.bag rest, lkenv := lkenv,
      tc8Ne := htc8Ne, rtNe := hrtNe, envPNe := hEnv.1,
      natMaxLt := by decide, mGe := Or.inl rfl, recArityLt := hRecAr,
      envMemPin := Eq mEnv,
      heapEnvPin := fun H1 => LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag rest))) H H1,
      heapEnvPin_mono := fun hle h0 => lkHeapLeOn_reach_trans h0 hle }
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  let isBase : BitVec 64 → Prop := v2Mr128IsBase tcRaw stRaw envRaw envData
  let rawBase : AllocMap := v2Mr128RawBase ext tcRaw stRaw envRaw envData
  let A_ext : AllocMap := v2Mr128Aext ext tcRaw stRaw envRaw envData td
  let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    v2Mr128ExtInv ext tcRaw stRaw envRaw envData td mEnvSlk F_slack F
  have hEnvMem := v2_top_env_rawBase_mem hEnv hmEnvAll huE hdE hmEnv hmEnvSlk
  have hFDisjBuf : ∀ q, (∀ mF, F mF → q ∈ mF) → v2TcCacheBufs td q = none := fun q hqF => by
    cases hcb : v2TcCacheBufs td q with
    | none => rfl
    | some c =>
      exfalso
      have hqTd : q ∈ mTd := v2_cacheBufs_mem_td hcb hmTd
      have hqSF : q ∈ mSF := sep_mem_of_left (by fperm hmSF : (F ⋆ F_slack) mSF) hqF
      have hqR2 : q ∈ mRest2 := by
        rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hqSF
      exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTd, mRest2, rfl, hd2, rfl, rfl⟩)
        (fun _ h => h ▸ hqTd) (fun _ h => h ▸ hqR2) rfl
  have hRawFramed : RawBaseFramedIn cfg rawBase mEnv := by
    intro q c hq
    have hq' : isBase q ∧ ext q = some c := by
      dsimp only [rawBase, v2Mr128RawBase] at hq; split at hq; exact ⟨‹_›, hq⟩; cases hq
    rcases hq'.1 with rfl | rfl | rfl | ⟨hne, rfl⟩
    · left; intro dyn' ngP ngI m0 hm0
      exact sep_mem_of_left (by
        unfold msTcFixedMem lkTypeCheckerMem at hm0; fperm hm0 :
          (cell64 q stRaw ⋆ _) m0) (fun _ => v2_top_cell64_mem_base)
    · left; intro dyn' ngP ngI m0 hm0
      exact sep_mem_of_left (by
        unfold msTcFixedMem at hm0; fperm hm0 :
          (cell64 q rt ⋆ _) m0) (fun _ => v2_top_cell64_mem_base)
    · exact Or.inr hEnvMem.1
    · exact Or.inr (hEnvMem.2 hne)
  have hAextInF : ∀ q c, A_ext q = some c → (∀ mF, F mF → q ∈ mF) ∧ ext q = some c := by
    intro q c hq
    have ⟨hnot, hextq⟩ : ¬(isBase q ∨ (v2TcCacheBufs td q).isSome) ∧ ext q = some c := by
      dsimp only [A_ext, v2Mr128Aext] at hq; split at hq; cases hq; exact ⟨‹_›, hq⟩
    refine ⟨?_, hextq⟩
    rcases hSplit q c hextq with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
    · exact absurd (Or.inl (Or.inl rfl)) hnot
    · exact absurd (Or.inl (Or.inr (Or.inl rfl))) hnot
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hnot
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr ⟨hne, rfl⟩)))) hnot
    · exact absurd (Or.inr (by simp [hbuf])) hnot
    · exact hF
  have hExtFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) := by
    rintro _ _ _ m0 ⟨_, rfl, hmExt⟩ q c hqc mx hmx
    subst hmx
    exact sep_mem_of_left (by fperm hmExt : (F ⋆ _) m0) (hAextInF q c hqc).1
  have hBufSub : ∀ q c, cs.bufLive q = some c → ext q = some c := fun q c hq =>
    v2_top_cacheBufs_sub_ext hmTd q c (by rw [v2_top_cacheBufs_eq, ← hBufEq]; exact hq)
  have hBaseDisjBuf : ∀ q, rawBase q = none ∨ cs.bufLive q = none := by
    intro q
    by_cases hq : rawBase q = none
    · exact Or.inl hq
    · right
      cases hcs : cs.bufLive q with
      | none => rfl
      | some c =>
        exfalso
        obtain ⟨c0, hrc0⟩ := Option.ne_none_iff_exists'.mp hq
        have hcb : v2TcCacheBufs td q = some c := by
          rw [v2_top_cacheBufs_eq, ← hBufEq]; exact hcs
        have hqBuf : q ∈ mTd := v2_cacheBufs_mem_td hcb hmTd
        have hqIsBase : isBase q := by
          dsimp only [rawBase, v2Mr128RawBase] at hrc0; split at hrc0; assumption; cases hrc0
        rcases hqIsBase with hEq | hEq | hEq | ⟨hne, hEq⟩
        · have hqTc : q ∈ mTc := by
            rw [hEq]
            exact sep_mem_of_left (by
              unfold sfTcMem at hmTc; fperm hmTc :
                (cell64 tcRaw stRaw ⋆ _) mTc) (fun _ => v2_top_cell64_mem_base)
          have hqR1 : q ∈ mRest1 := by
            rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hqBuf
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTc, mRest1, rfl, hd1, rfl, rfl⟩)
            (fun _ h => h ▸ hqTc) (fun _ h => h ▸ hqR1) rfl
        · subst hEq
          obtain ⟨mCs, mHdr, _, hdCH, hmCs, hmHdr⟩ := sep_iff.mp (by fperm hmTdCs :
            (cs.mem q ⋆ (cell64 q rt ⋆ cell64 (q + 8#64) pool ⋆ cell64 (q + 16#64) envRaw ⋆
             lkNameGenMem (q + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (q + 208#64) td.envVer)) mTd)
          have hqH : q ∈ mHdr := sep_mem_of_left (by fperm hmHdr : (cell64 q rt ⋆ _) mHdr)
            (fun _ => v2_top_cell64_mem_base)
          have hqC : q ∈ mCs := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed hCsWf q c hcs mCs
            hmCs
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mCs, mHdr, rfl, hdCH, rfl, rfl⟩)
            (fun _ h => h ▸ hqC) (fun _ h => h ▸ hqH) rfl
        · have hqR2 : q ∈ mRest2 := by
            rw [hEq, ← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
            exact Or.inl (by
              rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hEnvMem.1)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTd, mRest2, rfl, hd2, rfl, rfl⟩)
            (fun _ h => h ▸ hqBuf) (fun _ h => h ▸ hqR2) rfl
        · have hqR2 : q ∈ mRest2 := by
            rw [hEq, ← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
            exact Or.inl (by
              rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
              exact Or.inl (hEnvMem.2 hne))
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTd, mRest2, rfl, hd2, rfl, rfl⟩)
            (fun _ h => h ▸ hqBuf) (fun _ h => h ▸ hqR2) rfl
  have hBaseDisjExt : ∀ q, rawBase q = none ∨ A_ext q = none := fun q => by
    dsimp only [rawBase, A_ext, v2Mr128RawBase, v2Mr128Aext]
    by_cases hb : isBase q
    · right; rw [ite_eq_left (Or.inl hb)]
    · left; rw [ite_eq_right hb]
  have hExtDisjBuf : ∀ q, A_ext q = none ∨ cs.bufLive q = none := fun q => by
    by_cases hbuf : (v2TcCacheBufs td q).isSome
    · left; dsimp only [A_ext, v2Mr128Aext]; rw [ite_eq_left (Or.inr hbuf)]
    · right; rw [hBufEq, ← v2_top_cacheBufs_eq]
      cases h : v2TcCacheBufs td q with | none => rfl | some _ => simp [h] at hbuf
  have hUnionEq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive))
      AllocMap.empty = ext := by
    funext q
    simp only [allocMapUnion, AllocMap.empty]
    cases hrb : rawBase q with
    | some c =>
      dsimp only [rawBase, v2Mr128RawBase] at hrb; split at hrb; exact hrb.symm; cases hrb
    | none =>
      cases hae : A_ext q with
      | some c =>
        dsimp only [A_ext, v2Mr128Aext] at hae; split at hae; cases hae; exact hae.symm
      | none =>
        cases hcb : cs.bufLive q with
        | some c => exact (hBufSub q c hcb).symm
        | none =>
          by_cases hb : isBase q
          · dsimp only [rawBase, v2Mr128RawBase] at hrb; rw [ite_eq_left hb] at hrb; exact hrb.symm
          · have hnotb : (v2TcCacheBufs td q).isSome = false := by
              rw [v2_top_cacheBufs_eq, ← hBufEq, hcb]; rfl
            dsimp only [A_ext, v2Mr128Aext] at hae
            rw [ite_eq_right (by
              rintro (h1 | h2); exact hb h1; simp [hnotb] at h2)] at hae
            exact hae.symm
  let dyn : SfTcDyn :=
    { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := mrd,
      fl := fuel, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  have hlhNe : lh ≠ 0#64 := by
    cases hLctx with
    | nil => decide
    | cons _ hc _ _ => exact hc.1
  have hRtotEq : (fun p => (msLocRc dyn cs R_pin td.ngPfx p + (fun _ => 0) p) +
      rcFull cfg.R_env (fun _ => 0) p) = R_all := by
    funext p
    have hdiag0 : diagRc dyn p = 0 := congrFun (diagRc_zero dyn rfl rfl rfl) p
    have hcsEq := hRcCs p
    dsimp only [bagAdd] at hcsEq
    have hLhEq : rcUnit lh p = v2BagOfOptPtr lh p := by
      unfold rcUnit v2BagOfOptPtr bagSingle
      rw [ite_eq_right hlhNe]
    dsimp only [msLocRc, dyn, cs, R_pin, cfg, rcFull, R_all, bagAdd]
    rw [hdiag0, ← hcsEq, ← hLhEq]; omega
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.2.2.1
  have hDisjSlkEnv : mEnvSlk.inter mSF = ∅ := (v2_top_disj_union_left (huE.symm ▸ hd3)).2
  have hmExtAll : (F_slack ⋆ Eq mEnvSlk ⋆ F) (mEnvSlk.union mSF) := by
    have h1 := sep_iff.mpr ⟨mEnvSlk, mSF, rfl, hDisjSlkEnv, rfl, hmSF⟩
    fperm h1
  have hTcEq : lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
      dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax mTc := by
    unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem at hmTc
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
    dsimp only [cfg, dyn]; fperm hmTc
  have hmPack : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
    (msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆
     Eq (mEnvSlk.union mSF) ⋆ Eq ∅)) m := by
    rw [hUnionEq]
    have hmE_all : (Eq mEnv ⋆ Eq (mEnvSlk.union mSF)) mRest2 := by
      have hDisjE : mEnv.inter (mEnvSlk.union mSF) = ∅ :=
        v2_top_disj_union_right hdE (v2_top_disj_union_left (huE.symm ▸ hd3)).1
      have hUE : mEnv.union (mEnvSlk.union mSF) = mRest2 := by
        rw [← v2_top_union_assoc, huE, hu3]
      exact sep_iff.mpr ⟨mEnv, mEnvSlk.union mSF, hUE, hDisjE, rfl, rfl⟩
    have hm2 := sep_iff.mpr ⟨mTd, mRest2, hu2, hd2, hVer ▸ hmTdCs, hmE_all⟩
    have hm1 := sep_iff.mpr ⟨mTc, mRest1, hu1, hd1, hTcEq, hm2⟩
    have hm0 := sep_iff.mpr ⟨mZ, mRest0, hu0, hd0, hmZ, hm1⟩
    have hmEmp : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆
         Eq (mEnvSlk.union mSF))) m := by
      unfold msTcFixedMem; dsimp only [cfg]; fperm hm0
    have hEmp : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆
         Eq (mEnvSlk.union mSF))) ⋆ Eq ∅) m :=
      sep_iff.mpr ⟨m, ∅,
        by ext k a; simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union],
        by ext k a; simp [ExtHashMap.inter_eq], hmEmp, rfl⟩
    fperm hEmp
  exact ⟨lkenv, cfg, rawBase, extInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, mEnv, mEnvSlk, mEnvAll, rfl, rfl, huE, hdE, hmEnvAll, hFDisjBuf⟩,
    (fun _ h => h), (fun {H0 R0 A0 m0} h => @hExtFramed H0 R0 A0 m0 h),
    H_sub,
    ⟨∅, mEnvSlk.union mSF, mEnv, H, dyn, cs, R_pin, fun _ => 0, A_ext, td.ngPfx, td.ngIdx,
     pfxNm, lctxNodes, emp_iff.mpr rfl, allocFramedIn_empty ∅, lkExtFramed_empty _,
     ⟨rfl, rfl, hmExtAll⟩, ⟨hmEnv, rfl, LkHeapLeOn.refl _ H⟩, hRawFramed,
     hRtotEq.symm ▸ v2HeapInv_strictSub hInv,
     hBaseDisjExt, hBaseDisjBuf, hExtDisjBuf, fun _ => Or.inr rfl,
     hwfH, hndH, hmdH, hmpzWfH, hmpzLeH, hcsSzH,
     hRtotEq.symm ▸ hrcH, hRtotEq.symm ▸ hliveH, hCsWf, Nat.le_refl _,
     fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, hLctx, Or.inl rfl,
     hPfxDen.2, hNg, hmPack⟩,
    rfl⟩

/-- **Unconditional MR 128 5-TC-Entry Invocation (`v2PlainTc5_budgetApi_5entries_uncond`):**
for ANY `api : SfL2BudgetApi semL2 lkSfTcEngineSccMod ...` within stack budget at `M = 0, fl = 128`,
invokes ALL `5` real compiled C0 TC entry points (`lk_tc_whnf`, `lk_tc_infer`, `lk_tc_check`,
`lk_tc_ensure_sort`, `lk_tc_is_def_eq`) directly from `v2PlainTc5SafeEx`'s exact pre-state (`0`
cache-exit assumptions!). -/
theorem v2PlainTc5_budgetApi_5entries_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64} {safety : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64) (hflLe : fuel.toNat ≤ 128)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))))
    (hSplit : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m) :
    let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
    let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
    ∃ (lkenv : LkEnv) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
      (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop),
      let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
      cfg.tc = tcRaw ∧ cfg.st = stRaw ∧ cfg.rt = rt ∧ cfg.pool = pool ∧
      cfg.envP = envRaw ∧ cfg.envVer = envData.ver ∧ cfg.hooks = 0#64 ∧
      cfg.M = 0 ∧ cfg.R_env = bagAdd envData.bag rest ∧ cfg.lkenv = lkenv ∧
      v2Mr128BridgePin H ext tcRaw stRaw envRaw envData td rest F_slack F cfg rawBase extInv ∧
      invMs H_clean (fun _ => 0) AllocMap.empty emp lctxNodes.length fuel.toNat m ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ₀ "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ₀ "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LiveLpsIn H lp lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) lp →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, e, lp, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {e s : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LkLiveObjAtH H s → (s = 0#64 ∨ HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s) →
        (∀ r H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
        semL2 Γ₀ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, e, s, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {t s : BitVec 64} {tE sE : LkExpr} {Q : Post [i32]},
        LiveExprIn H t tE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) t →
        LiveExprIn H s sE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s →
        (∀ res H' m', MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (fun _ => 0) AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          Q (res, ()) m') →
        semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, t, s, ()) m Q
          (fun _ _ _ _ => False)) := by
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, _, _, hM, hRenv, hlk,
    hPin, hExtMono, hExtFr, hInvC⟩ :=
    v2PlainTc5_enter_rawExt hrtNe htc8Ne hEnv hTc hVer hAr hNg hLctx hInv hSplit hm
  have h7 := sfMpzBoundLe_budgetApi_plain_7entries_rawExt api cfg rawBase extInv
    (fun hle h => hExtMono hle h) (fun h => hExtFr h) Ψ hhk hΓ₀ (fl := 128) (hM ▸ hB)
  let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
  let H_sub := lkHeapReachPart H (rcSupp R_all)
  have hSub := v2HeapInv_strictSub hInv
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_all)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  have hReachLift : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      HeapReach H (rcSupp R_all) x := fun hr =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, R_all, bagAdd] at hq ⊢; omega) hr
  have hReachMask : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      RcReachMs cfg.R_env (fun _ => 0) (lkHeapMaskTwoZone H_sub) x := fun {x} hr => by
    rw [rcReachMs_mask_iff]
    have hr' : HeapReach H (rcSupp (rcFull cfg.R_env (fun _ => 0))) x :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull, hRenv]; omega) hr
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
      (hLePart.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, rcFull, hRenv, R_all, bagAdd] at hq ⊢; omega) hp)
      (fun _ hq => TwoZoneReach.root hq) _ hr'
  have hExprLift : ∀ {x : BitVec 64} {eE : LkExpr},
      LiveExprIn H x eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      LiveExprIn (lkHeapMaskTwoZone H_sub) x eE := fun he hr =>
    liveExprIn_mask_iff.mpr
      (liveExprIn_mono_on hLePart v2Step (hReachLift hr) he)
  have hLpsLift : ∀ {x : BitVec 64} {lps : List LkName},
      LiveLpsIn H x lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      LiveLpsIn (lkHeapMaskTwoZone H_sub) x lps := fun hl hr =>
    liveLpsIn_mask_iff.mpr
      (liveLpsIn_mono_on hLePart v2Step (hReachLift hr) hl)
  refine ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
    hInvC,
    (fun he hr hQ => htc ▸ h7.2.2.2.2.1 hflLe hInvC (hExprLift he hr) (hReachMask hr) hQ),
    (fun he hr hQ => htc ▸ h7.2.2.2.2.2.1 hflLe hInvC (hExprLift he hr) (hReachMask hr)
      (fun r H' m' hst hm' hr' =>
        hQ r H' m' hst hm' (fun hne => let ⟨_, _, _, rE, hrE⟩ := hr' hne; ⟨rE, hrE⟩))),
    (fun he hre hl hrl hQ => htc ▸ h7.1 hflLe hInvC (hExprLift he hre) (hReachMask hre)
      (hLpsLift hl hrl)
      (by
        have hrm := hReachMask hrl
        exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega) hrm)
      hQ),
    (fun he hre hs hrs hQ => htc ▸ h7.2.1 hflLe hInvC (hExprLift he hre) (hReachMask hre)
      (v2_top_liveHeap_sub_liveObj hs (hrs.imp id fun hr o ho => hSub.2.2.2 _ o (hReachLift hr) ho))
      (hrs.imp id hReachMask) hQ),
    (fun ht hrt' hs hrs hQ => htc ▸ h7.2.2.2.1 hflLe hInvC
      (hExprLift ht hrt') (hReachMask hrt') (hExprLift hs hrs) (hReachMask hrs) hQ)⟩

/-- Honest post-call MR 128 cache-exit contract converting any post-state of
`SfTcMemSafeInvAtMemReachCleanEx` (tied to entry via `v2Mr128BridgePin`) back to
`v2PlainTc5SafeEx`'s `LkDecodeTcStateData` post-state (`0` vacuous over-quantification, `0` open
structures!). -/
@[expose] def v2Mr128CacheExitBridge (rt pool : BitVec 64) : Prop :=
  ∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh fuel : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
    {lkenv : LkEnv} {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {r : BitVec 64} {H_clean' : LkHeapMap} {m' : Mem 64},
    let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
    let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
    rt ≠ 0#64 → tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → fuel.toNat ≤ 128 →
    sfSafeEnvInv (H, ext) envRaw envData → sfSafeTcInv (H, ext) stRaw envRaw td →
    td.envVer = lkTcEnvVerTag envRaw envData.ver → v2EnvRecArityOk (H, ext) envData →
    td.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H lctxNodes lh →
    v2HeapInv H R_all → v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F →
    cfg.tc = tcRaw → cfg.st = stRaw → cfg.rt = rt → cfg.pool = pool →
    cfg.envP = envRaw → cfg.envVer = envData.ver → cfg.hooks = 0#64 →
    cfg.M = 0 → cfg.R_env = bagAdd envData.bag rest → cfg.lkenv = lkenv →
    v2Mr128BridgePin H ext tcRaw stRaw envRaw envData td rest F_slack F cfg rawBase extInv →
    SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean (fun _ => 0)
      AllocMap.empty emp lctxNodes.length fuel.toNat m →
    MsStep cfg.R_env (fun _ => 0) H_clean H_clean' →
    SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean'
      (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
      AllocMap.empty emp lctxNodes.length fuel.toNat m' →
    ∃ (H' : LkHeapMap) (ext' : AllocMap)
      (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
      (err' pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64)
      (td' : LkDecodeTcStateData),
      (∀ {eE : LkExpr}, LiveExprIn H_clean' r eE → LiveExprIn H' r eE) ∧
      LkDecodePreservesReach (H, ext) (H', ext') (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, F mF → q ∈ mF) ∧
      (∀ q c, ext' q = some c → v2TcCacheBufs td' q = some c ∨ ext q = some c) ∧
      sfSafeEnvInv (H', ext') envRaw envData ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      v2EnvRecArityOk (H', ext') envData ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
        (bagAdd td'.bag (bagAdd envData.bag rest)))) ∧
      v2ExtFramedSplit ext' tcRaw stRaw envRaw envData td' F ∧
      LkExtFramed ext'
        (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
           de1' de2' dnm' hooks' nms' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F_slack ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F_slack ⋆ F) m'

/-- **Unconditional Discharge of `v2Mr128CacheExitBridge` (`v2Mr128CacheExitBridge_holds`):**
discharges `v2Mr128CacheExitBridge rt pool` cleanly from strengthened `SfMemSafeCachesWf`
(`SfCachesSlabRcWf`) via `sfMemSafeCachesWf_to_lkDecodeTc` (`0` cache-exit hypotheses!). -/
theorem v2Mr128CacheExitBridge_holds (rt pool : BitVec 64) :
    v2Mr128CacheExitBridge rt pool := by
  intro H ext envRaw stRaw tcRaw lh fuel envData td lctxNodes rest F_slack F m
    lkenv cfg rawBase extInv r H_clean' m' R_all H_clean
    _ htcNe _ _ hEnv hTc _ hAr _ _ _ hSplit
    htc hst hrt hpl henv hvr _ hM hRenv _ hPin _ _ hInvC'
  unfold v2Mr128BridgePin at hPin
  rcases hPin with ⟨hRawEq, hHeapPinEq, mEnv0, mEnvSlk, mEnvAll, hEnvPinEq, hExtInvEq,
    huE, hdE, hmEnvAll, hFDisjBuf⟩
  rcases hInvC' with ⟨H_sub',
    ⟨mF', mExt', mEnv', H_real', dyn', cs', R_pin', R_ext', A_ext', ngPfx', ngIdx', pfxNm',
     lctxNodes', hmF', _, _, hmExt', hmEnv', _, hSub', hdisjRE', hdisjRC', hdisjEC', _,
     hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf', _, _, _, _, _, _, _, _,
     hng', hngIdx', hmem'⟩, hMaskEq⟩
  rw [hExtInvEq] at hmExt'
  rcases hmExt' with ⟨hRext0, hAextEq, hmExtSp⟩
  have hmF0 : mF' = ∅ := emp_iff.mp hmF'
  have hmEnvEq : mEnv' = mEnv0 := by
    have hp := hmEnv'.2.1; rw [hEnvPinEq] at hp; exact hp.symm
  have hLeEnv : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag rest))) H H_real' := by
    have hp := hmEnv'.2.2; rw [hHeapPinEq] at hp; exact hp
  let ext' : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)
  have hExt'Eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive))
      AllocMap.empty = ext' := by
    funext q; dsimp only [ext']; unfold allocMapUnion AllocMap.empty
    cases rawBase q <;> cases A_ext' q <;> cases cs'.bufLive q <;> rfl
  rw [hExt'Eq, hmF0, hmEnvEq] at hmem'
  have hBufSub' : ∀ q c, cs'.bufLive q = some c → ext' q = some c := fun q c hq => by
    have h1 : rawBase q = none := (hdisjRC' q).resolve_right (by rw [hq]; simp)
    have h2 : A_ext' q = none := (hdisjEC' q).resolve_right (by rw [hq]; simp)
    dsimp only [ext']; unfold allocMapUnion; rw [h1, h2, hq]
  have hAextInF : ∀ q c, A_ext' q = some c → (∀ mF, F mF → q ∈ mF) ∧ ext q = some c := by
    intro q c hq; rw [hAextEq] at hq
    have ⟨hnot, hextq⟩ :
        ¬(v2Mr128IsBase tcRaw stRaw envRaw envData q ∨ (v2TcCacheBufs td q).isSome) ∧
          ext q = some c := by
      unfold v2Mr128Aext at hq; split at hq; cases hq; exact ⟨‹_›, hq⟩
    refine ⟨?_, hextq⟩
    rcases hSplit q c hextq with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
    · exact absurd (Or.inl (Or.inl rfl)) hnot
    · exact absurd (Or.inl (Or.inr (Or.inl rfl))) hnot
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hnot
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr ⟨hne, rfl⟩)))) hnot
    · exact absurd (Or.inr (by simp [hbuf])) hnot
    · exact hF
  have hKeepExt : ∀ q c,
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, F mF → q ∈ mF) →
      ext q = some c → ext' q = some c := fun q c hK hextq => by
    by_cases hb : v2Mr128IsBase tcRaw stRaw envRaw envData q
    · have hrb : rawBase q = some c := by
        rw [hRawEq]; unfold v2Mr128RawBase; rw [ite_eq_left hb]; exact hextq
      dsimp only [ext']; unfold allocMapUnion; rw [hrb]
    · have hqF : ∀ mF, F mF → q ∈ mF := by
        rcases hK with rfl | rfl | rfl | ⟨hne, rfl⟩ | hF
        · exact absurd (Or.inl rfl) hb
        · exact absurd (Or.inr (Or.inl rfl)) hb
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hb
        · exact absurd (Or.inr (Or.inr (Or.inr ⟨hne, rfl⟩))) hb
        · exact hF
      have hrb0 : rawBase q = none := by
        rw [hRawEq]; unfold v2Mr128RawBase; rw [ite_eq_right hb]
      have hcb0 : (v2TcCacheBufs td q).isSome = false := by rw [hFDisjBuf q hqF]; rfl
      have hae : A_ext' q = some c := by
        rw [hAextEq]; unfold v2Mr128Aext
        rw [ite_eq_right (by rintro (h1 | h2); exact hb h1; simp [hcb0] at h2)]; exact hextq
      dsimp only [ext']; unfold allocMapUnion; rw [hrb0, hae]
  -- Extract TC-state chunk and apply `sfMemSafeCachesWf_to_lkDecodeTc`
  have hmemUnp : (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆
      (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool cfg.defSafety dyn'.er dyn'.lpP
         dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
         cfg.hooks cfg.natMax ⋆
       ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envData.ver)) ⋆
        (Eq mEnv0 ⋆ Eq mExt')))) m' := by
    have hEmpDrop : ∀ (P : Mem 64 → Prop), (P ⋆ Eq (∅ : Mem 64)) m' → P m' := fun P h => by
      obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp h
      subst hm2
      have hEq : m1.union ∅ = m1 := by
        ext k; simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      rw [hEq] at hu; exact hu ▸ hm1
    have h0 := hEmpDrop _ (by fperm hmem' : (_ ⋆ Eq (∅ : Mem 64)) m')
    unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at h0
    unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem
    rw [htc, hst, hrt, hpl, henv, hvr] at h0; fperm h0
  obtain ⟨mZ', mR0', hu0', hd0', hmZ', hmR0'⟩ := sep_iff.mp hmemUnp
  obtain ⟨mTc', mR1', hu1', hd1', hmTc', hmR1'⟩ := sep_iff.mp hmR0'
  obtain ⟨mTd', mR2', hu2', hd2', hmTd', hmR2'⟩ := sep_iff.mp hmR1'
  obtain ⟨hTc', hBufEq', hBagLe', hmTdDec'⟩ :=
    sfMemSafeCachesWf_to_lkDecodeTc hTc.1 hng' hcsWf' hBufSub'
      (fun _ _ h => ce_ext_some_bounds hmZ' h) hmTd'
  let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw envData.ver)
  -- Recombine `Eq mEnv0 ⋆ Eq mExt'` into `envData.mem (H_real', ext') envRaw ⋆ F_slack ⋆ F`
  have hmEnvAll' : envData.mem (H_real', ext') envRaw mEnvAll := by
    unfold LkDecodeEnvData.mem at hmEnvAll ⊢
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hmEnvAll ⊢; exact hmEnvAll
    · rw [ite_eq_right hes] at hmEnvAll ⊢
      cases htok : envData.tokEs with
      | none => rw [htok] at hmEnvAll; exact False.elim hmEnvAll
      | some c =>
        rw [htok] at hmEnvAll
        refine ⟨hmEnvAll.1, ⟨hKeepExt envData.es c (Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩))))
          hmEnvAll.2.1.1, hmEnvAll.2.1.2⟩, hmEnvAll.2.2⟩
  have hmEnvSF' : (envData.mem (H_real', ext') envRaw ⋆ F_slack ⋆ F) mR2' := by
    have h1 := sep_mono (P := Eq mExt') (fun _ h => h ▸ hmExtSp)
      (by fperm hmR2' : (Eq mExt' ⋆ Eq mEnv0) mR2')
    have h2 : ((Eq mEnv0 ⋆ Eq mEnvSlk) ⋆ (F_slack ⋆ F)) mR2' := by fperm h1
    have h3 := sep_mono (P := Eq mEnv0 ⋆ Eq mEnvSlk)
      (P' := envData.mem (H_real', ext') envRaw) (fun mx hmx => by
        obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hmx
        rw [← hm1, ← hm2] at hu; rw [← hu, huE]; exact hmEnvAll') h2
    fperm h3
  have hmFinal' : (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆
      sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool cfg.defSafety dyn'.er dyn'.lpP
        dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
        cfg.hooks cfg.natMax ⋆
      td'.mem (H_real', ext') stRaw rt pool envRaw ⋆
      envData.mem (H_real', ext') envRaw ⋆ F_slack ⋆ F) m' := by
    have h2 := sep_iff.mpr ⟨mTd', mR2', hu2', hd2', hmTdDec', hmEnvSF'⟩
    have h1 := sep_iff.mpr ⟨mTc', mR1', hu1', hd1', hmTc', h2⟩
    have h0 := sep_iff.mpr ⟨mZ', mR0', hu0', hd0', hmZ', h1⟩
    fperm h0
  -- Prove `LkDecodePreservesReach`, `sfSafeEnvInv`, `v2EnvRecArityOk`, `v2HeapInv`,
  -- `v2ExtFramedSplit`.
  have hPres : LkDecodePreservesReach (H, ext) (H_real', ext') (bagAdd envData.bag rest)
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, F mF → q ∈ mF) :=
    ⟨⟨fun q v hq hd =>
        lkDecodeDenNz_mono_on hLeEnv (heapClosed_reach H _) (TwoZoneReach.root hq) hd,
      fun ptr sz tok hK ⟨he, h2, h3⟩ => ⟨hKeepExt ptr tok hK he, h2, h3⟩⟩, hLeEnv⟩
  have hEnv' : sfSafeEnvInv (H_real', ext') envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (hPres.1.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => h)) hwf'
  have hAr' : v2EnvRecArityOk (H_real', ext') envData := by
    intro s rv hs hu hci'
    have hRecs := hEnv.2.2
    by_cases hes : envData.es = 0#64
    · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hRecs hes
      obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd s hs hu
      have hcPos : 0 < envData.bag s.cinfo := by
        unfold LkDecodeEnvData.bag; generalize envData.slots = ss at hs ⊢
        induction ss with
        | nil => cases hs
        | cons x xs ih =>
          dsimp only [bagOfEnvSlots]
          rcases List.mem_cons.mp hs with rfl | htl
          · rw [ite_eq_left hu]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
          · by_cases hx : (x.state &&& 3#64) = 1#64
            · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
            · rw [ite_eq_right hx]; exact ih htl
      have hcBag : 0 < bagAdd envData.bag rest s.cinfo := bagAdd_pos_left hcPos
      have hciNe : s.cinfo ≠ 0#64 := by
        cases ci0 <;> (rcases hci0 with ⟨_, hc, _⟩; exact hc.1)
      have hci0' : LiveCInfoIn H_real' s.cinfo ci0 :=
        (hPres.1.1 s.cinfo (.cinfo ci0) hcBag ⟨hciNe, hci0⟩).2
      have hciEq : ci0 = .recInfo rv :=
        liveCInfoIn_func hwf' hci0' hci'
      exact hAr s rv hs hu (hciEq ▸ hci0)
  have hInv' : v2HeapInv H_real' (bagAdd (v2BagOfOptPtr r)
      (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1 dyn'.d2 dyn'.dn)
        (bagAdd td'.bag (bagAdd envData.bag rest)))) := by
    let R_ret := if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r
    let R_tot' : BitVec 64 → Nat :=
      fun p => (msLocRc dyn' cs' R_pin' ngPfx' p + R_ext' p) + rcFull cfg.R_env R_ret p
    have hV2Tot : v2HeapInv H_real' R_tot' :=
      ⟨⟨hwf', hnd', hM ▸ hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    refine v2HeapInv_weaken (fun p => ?_) hV2Tot
    have hBagP := hBagLe' p
    have hOptLe : ∀ x : BitVec 64, v2BagOfOptPtr x p ≤ rcUnit x p := fun x => by
      unfold v2BagOfOptPtr bagEmpty bagSingle rcUnit
      by_cases hx : x = 0#64
      · rw [ite_eq_left hx]; omega
      · rw [ite_eq_right hx]; by_cases hp : p = x <;> simp [hp]
    have hOptEq : ∀ x : BitVec 64, v2BagOfOptPtr x p = UnivTcTotalTermBase.rcUnitOpt x p :=
      fun x => by
        unfold v2BagOfOptPtr bagEmpty bagSingle UnivTcTotalTermBase.rcUnitOpt rcUnit
        by_cases hx : x = 0#64
        · simp [hx]
        · by_cases hp : p = x
          · subst hp; simp [hx]
          · simp [hx, hp]
    have hRetLe : v2BagOfOptPtr r p ≤ R_ret p := by
      dsimp only [R_ret]; unfold v2BagOfOptPtr bagEmpty bagSingle rcAdd1
      by_cases hr : r = 0#64
      · rw [ite_eq_left hr, ite_eq_left hr]; exact Nat.le_refl 0
      · rw [ite_eq_right hr, ite_eq_right hr]; by_cases hp : p = r <;> simp [hp]
    dsimp only [R_tot', msLocRc, diagRc, rcFull, bagAdd, v2BagOfTcTmp]
    rw [hRenv, hOptEq dyn'.d1, hOptEq dyn'.d2, hOptEq dyn'.dn]
    dsimp only [td', bagAdd]
    have h1 := hOptLe dyn'.head
    omega
  have hExtSubOld : ∀ q c, ext' q = some c → v2TcCacheBufs td' q = some c ∨ ext q = some c := by
    intro q c hq
    dsimp only [ext'] at hq; unfold allocMapUnion at hq
    cases hrb : rawBase q with
    | some c1 =>
      rw [hrb] at hq; cases hq; right
      rw [hRawEq] at hrb; unfold v2Mr128RawBase at hrb; split at hrb; exact hrb; cases hrb
    | none =>
      rw [hrb] at hq
      cases hae : A_ext' q with
      | some c2 => rw [hae] at hq; cases hq; exact Or.inr (hAextInF q c hae).2
      | none => rw [hae] at hq; left; rw [hBufEq']; exact hq
  have hSplit' : v2ExtFramedSplit ext' tcRaw stRaw envRaw envData td' F := by
    intro q c hq
    dsimp only [ext'] at hq; unfold allocMapUnion at hq
    cases hrb : rawBase q with
    | some c1 =>
      rw [hrb] at hq; cases hq
      rw [hRawEq] at hrb; unfold v2Mr128RawBase at hrb
      split at hrb
      · rcases ‹v2Mr128IsBase tcRaw stRaw envRaw envData q› with rfl | rfl | rfl | ⟨hne, rfl⟩
        · exact Or.inl ⟨htcNe, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
      · cases hrb
    | none =>
      rw [hrb] at hq
      cases hae : A_ext' q with
      | some c2 => rw [hae] at hq; cases hq
                   exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hAextInF q c hae).1))))
      | none => rw [hae] at hq
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hBufEq'.symm ▸ hq)))))
  have hExtFr' : LkExtFramed ext'
      (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool cfg.defSafety dyn'.er dyn'.lpP
         dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
         cfg.hooks cfg.natMax ⋆
       td'.mem (H_real', ext') stRaw rt pool envRaw ⋆
       envData.mem (H_real', ext') envRaw ⋆ F_slack ⋆ F) := by
    intro q c hqc mx hmx
    rcases hSplit' q c hqc with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hqF
    · exact sep_mem_of_left (by
        unfold sfTcMem at hmx; fperm hmx : (cell64 q stRaw ⋆ _) mx)
        (fun _ => v2_top_cell64_mem_base)
    · exact sep_mem_of_left (by
        unfold LkDecodeTcStateData.mem at hmx; fperm hmx : (cell64 q rt ⋆ _) mx)
        (fun _ => v2_top_cell64_mem_base)
    · exact sep_mem_of_left (by fperm hmx : (envData.mem (H_real', ext') q ⋆ _) mx)
        (fun mE hmE => by
          unfold LkDecodeEnvData.mem at hmE
          by_cases hes : envData.es = 0#64
          · rw [ite_eq_left hes] at hmE
            exact sep_mem_of_left
              (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 q _ ⋆ _) mE)
              (fun _ => v2_top_cell64_mem_base)
          · rw [ite_eq_right hes] at hmE
            cases htk : envData.tokEs with
            | none => rw [htk] at hmE; exact False.elim hmE
            | some ac =>
              rw [htk] at hmE
              exact sep_mem_of_left
                (by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE.2.2 : (cell64 q _ ⋆ _) mE)
                (fun _ => v2_top_cell64_mem_base))
    · exact sep_mem_of_left (by fperm hmx : (envData.mem (H_real', ext') envRaw ⋆ _) mx)
        (fun mE hmE => by
          unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
          obtain ⟨hcapPos, _, _, _, _, htok, hslen, _⟩ := hEnv.2.2 hne
          rw [htok] at hmE
          have hneSl : envData.slots ≠ [] := fun hnil => by rw [hnil] at hslen; simp at hslen; omega
          exact sep_mem_of_left (by fperm hmE.2.2 : (lkEnvSlots envData.es envData.slots ⋆ _) mE)
            (fun _ hS => by
              cases hsl : envData.slots with
              | nil => exact absurd hsl hneSl
              | cons s ss =>
                rw [hsl] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
                exact sep_mem_of_left (by fperm hS : (cell64 envData.es s.name ⋆ _) _)
                  (fun _ => v2_top_cell64_mem_base)))
    · exact sep_mem_of_left (by fperm hmx : (td'.mem (H_real', ext') stRaw rt pool envRaw ⋆ _) mx)
        (fun _ hmT => v2_cacheBufs_mem_td hbuf hmT)
    · exact sep_mem_of_left (by fperm hmx : (F ⋆ _) mx) hqF
  exact ⟨H_real', ext', dyn'.head, dyn'.numIdx, pool, cfg.defSafety, dyn'.er, dyn'.lpP,
    dyn'.recD, dyn'.maxRecD, dyn'.fl, dyn'.err, dyn'.pad, dyn'.d1, dyn'.d2, dyn'.dn,
    cfg.hooks, cfg.natMax, td',
    (fun he => liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub')
      (liveExprIn_mask_iff.mp (hMaskEq ▸ he))),
    hPres, hExtSubOld, hEnv', hTc', hAr', hngIdx', hInv', hSplit', hExtFr', hmFinal'⟩

/-- **Direct Unconditional MR 128 `v2PlainTc5SafeEx` Discharge (`v2PlainTc5SafeEx_of_budgetApi`):**
discharges `v2PlainTc5SafeEx (semL2 Γ₀) rt pool` from MR 128's
`sfMpzBoundLe_budgetApi_plain_7entries_rawExt` (`M = 0`, `fuel ≤ 128`) with **ZERO** cache-exit
bridge hypotheses and **ZERO** open structures! -/
theorem v2PlainTc5SafeEx_of_budgetApi
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    v2PlainTc5SafeEx (semL2 Γ₀) rt pool := by
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e safety eE envData td lctxNodes rest F_slack F m
      Q
      hPre he hre hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, hWhnf, _, _, _, _⟩ :=
      v2PlainTc5_budgetApi_5entries_uncond api Ψ hΓ₀ hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hWhnf he hre fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e safety eE envData td lctxNodes rest F_slack F m
      Q
      hPre he hre hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, hInfer, _, _, _⟩ :=
      v2PlainTc5_budgetApi_5entries_uncond api Ψ hΓ₀ hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hInfer he hre fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e lp safety eE lps envData td lctxNodes rest
      F_slack F m Q
      hPre he hre hl hrl hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, hCheck, _, _⟩ :=
      v2PlainTc5_budgetApi_5entries_uncond api Ψ hΓ₀ hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hCheck he hre hl hrl fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨rE, hrE'⟩ := hrE hne; ⟨rE, hLiftE hrE'⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel e s safety eE envData td lctxNodes rest F_slack F
      m Q
      hPre he hre hs hrs hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, _, hSort, _⟩ :=
      v2PlainTc5_budgetApi_5entries_uncond api Ψ hΓ₀ hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hSort he hre hs hrs fun r Hc' m' hStep hInvC' hrE => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hLiftE, hRest⟩ :=
        hExit hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
      exact hQ r H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩
        (fun hne => let ⟨uE, huE⟩ := hrE hne; ⟨uE, hLiftE huE⟩)
  · intro H ext envRaw stRaw tcRaw lh ln mrd fuel t s safety tE sE envData td lctxNodes rest F_slack
      F m Q
      hPre ht hrt' hs hrs hQ
    rcases hPre with ⟨hrtNe, htcNe, htc8Ne, hflLe, hEnv, hTc, hVer, hAr, hNg, hLctx, hInv, hSp, _,
      hm⟩
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, _, _, hDefEq⟩ :=
      v2PlainTc5_budgetApi_5entries_uncond api Ψ hΓ₀ hB hrtNe htc8Ne hflLe
        hEnv hTc hVer hAr hNg hLctx hInv hSp hm
    exact hDefEq ht hrt' hs hrs fun res Hc' m' hStep hInvC' => by
      obtain ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', _, hRest⟩ :=
        hExit (r := 0#64) hrtNe htcNe htc8Ne hflLe hEnv hTc hVer hAr hNg hLctx hInv hSp
          htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep (by simpa using hInvC')
      exact hQ res H' ext' m' ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
        de1', de2', dnm', hooks', nms', td', hRest⟩

/-! ## 3. Complete `32`-Function Acyclic Composition (`lk_sf_v2_ad_add_inductive_total_safe`) -/

/-- Lift `v2PlainTc5SafeEx` cleanly across `extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)`! -/
theorem v2PlainTc5SafeEx_extendSemEnv {semL2 : Env → Env} {Γ₀ : Env} {rt pool : BitVec 64}
    (h : v2PlainTc5SafeEx (semL2 Γ₀) rt pool) :
    v2PlainTc5SafeEx (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) rt pool := by
  have hMem : ∀ (f : Fn), f ∈ lkTcFullRecMod.fns → f.name ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    fun f hf => List.mem_map.mpr ⟨f, lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod f hf, rfl⟩
  have h1 : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    hMem lk_tc_whnf (by
      simp [lkTcFullRecMod, lkTcFullRecFns,
        TypeChecker.EngineWpCore2.lkTcCoreRecFns, TypeChecker.EngineWpInfer.lkTcInferRemFns,
      TypeChecker.EngineWpWhnf.lkTcWhnfRemFns, TypeChecker.EngineWpRecursor.lkTcRecursorRemFns,
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns])
  have h2 : "lk_tc_infer" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    hMem lk_tc_infer (by
      simp [lkTcFullRecMod, lkTcFullRecFns,
        TypeChecker.EngineWpCore2.lkTcCoreRecFns, TypeChecker.EngineWpInfer.lkTcInferRemFns,
      TypeChecker.EngineWpWhnf.lkTcWhnfRemFns, TypeChecker.EngineWpRecursor.lkTcRecursorRemFns,
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns])
  have h3 : "lk_tc_check" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    hMem lk_tc_check (by
      simp [lkTcFullRecMod, lkTcFullRecFns,
        TypeChecker.EngineWpCore2.lkTcCoreRecFns, TypeChecker.EngineWpInfer.lkTcInferRemFns,
      TypeChecker.EngineWpWhnf.lkTcWhnfRemFns, TypeChecker.EngineWpRecursor.lkTcRecursorRemFns,
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns])
  have h4 : "lk_tc_ensure_sort" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    hMem lk_tc_ensure_sort (by
      simp [lkTcFullRecMod, lkTcFullRecFns,
        TypeChecker.EngineWpCore2.lkTcCoreRecFns, TypeChecker.EngineWpInfer.lkTcInferRemFns,
      TypeChecker.EngineWpWhnf.lkTcWhnfRemFns, TypeChecker.EngineWpRecursor.lkTcRecursorRemFns,
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns])
  have h5 : "lk_tc_is_def_eq" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    hMem lk_tc_is_def_eq (by
      simp [lkTcFullRecMod, lkTcFullRecFns,
        TypeChecker.EngineWpCore2.lkTcCoreRecFns, TypeChecker.EngineWpInfer.lkTcInferRemFns,
      TypeChecker.EngineWpWhnf.lkTcWhnfRemFns, TypeChecker.EngineWpRecursor.lkTcRecursorRemFns,
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns])
  exact ⟨fun a b c d => by
    unfold extendSemEnv; rw [ite_eq_left h1]; exact h.1 a b c d,
      fun a b c d => by unfold extendSemEnv; rw [ite_eq_left h2]; exact h.2.1 a b c d,
    fun a b c d e f => by
      unfold extendSemEnv; rw [ite_eq_left h3]; exact h.2.2.1 a b c d e f,
        fun a b c d e f => by unfold extendSemEnv; rw [ite_eq_left h4]; exact h.2.2.2.1 a b c d e f,
    fun a b c d e f => by unfold extendSemEnv; rw [ite_eq_left h5]; exact h.2.2.2.2 a b c d e f⟩

/-- Lift `v2PlainTc5SafeEx` across a single `extendFnEnv ro Ψ Γ f` when `f` is not a TC entry. -/
theorem v2PlainTc5SafeEx_extendFnEnv (ro : RoState) (Ψ : CodeSpecEnv) {Γ : Env} {f : Fn}
    {rt pool : BitVec 64} (h : v2PlainTc5SafeEx Γ rt pool)
    (h1 : "lk_tc_whnf" ≠ f.name) (h2 : "lk_tc_infer" ≠ f.name) (h3 : "lk_tc_check" ≠ f.name)
    (h4 : "lk_tc_ensure_sort" ≠ f.name) (h5 : "lk_tc_is_def_eq" ≠ f.name) :
    v2PlainTc5SafeEx (extendFnEnv ro Ψ Γ f) rt pool :=
  ⟨fun a b c d => by
    unfold extendFnEnv; rw [ite_eq_right h1]; exact h.1 a b c d,
      fun a b c d => by unfold extendFnEnv; rw [ite_eq_right h2]; exact h.2.1 a b c d,
   fun a b c d e f => by
     unfold extendFnEnv; rw [ite_eq_right h3]; exact h.2.2.1 a b c d e f,
       fun a b c d e f => by unfold extendFnEnv; rw [ite_eq_right h4]; exact h.2.2.2.1 a b c d e f,
   fun a b c d e f => by unfold extendFnEnv; rw [ite_eq_right h5]; exact h.2.2.2.2 a b c d e f⟩

private theorem v2_top_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (v2_top_ext_prev hxf h hnot.1) hnot.2

private theorem v2_top_tc5_ext_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {rt pool : BitVec 64} (h : v2PlainTc5SafeEx Γ rt pool)
    (hnot : (fs.map Fn.name).all (fun s =>
      decide (s ≠ "lk_tc_whnf") && decide (s ≠ "lk_tc_infer") && decide (s ≠ "lk_tc_check") &&
      decide (s ≠ "lk_tc_ensure_sort") && decide (s ≠ "lk_tc_is_def_eq")) = true) :
    v2PlainTc5SafeEx (fs.foldl (extendFnEnv ro Ψ) Γ) rt pool := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnot
    exact ih (v2PlainTc5SafeEx_extendFnEnv ro Ψ h hnot.1.1.1.1.1.symm hnot.1.1.1.1.2.symm
      hnot.1.1.1.2.symm hnot.1.1.2.symm hnot.1.2.symm) hnot.2

private theorem v2_top_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
    (fs : List Fn) (g : Sym) (as rs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hne : fs ≠ []) :
    foldFnEnv ro Ψ Γ fs g as rs xs m Q X =
      (fs.foldl (extendFnEnv ro Ψ) Γ) g as rs xs m Q X := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    suffices ∀ (G : Env) (l : List Fn), EnvXFree G →
        foldFnEnv ro Ψ G l g as rs xs m Q X = (l.foldl (extendFnEnv ro Ψ) G) g as rs xs m Q X by
      exact this (extendFnEnv ro Ψ Γ f) rest (extendFnEnv_xFree ro Ψ Γ f)
    intro G l hxf
    induction l generalizing G with
    | nil =>
      dsimp only [foldFnEnv, List.foldl]
      exact propext ⟨fun h => hxf _ _ _ _ _ _ _ _ h, fun h => hxf _ _ _ _ _ _ _ _ h⟩
    | cons a as' ih =>
      exact ih (extendFnEnv ro Ψ G a) (extendFnEnv_xFree ro Ψ G a)

/-- **Parametric `sfV2SimpleIndEnv` Master Total Memory Safety
(`lk_sf_v2_ad_add_inductive_env_total_safe`):**
composes ALL `32` real compiled C0 functions of `lkSfV2SimpleIndMod` inside
`sfV2SimpleIndEnv ro Ψ ΓBase` (`XPost := False`, `M = 0`, `fuel = 128`, `0` leaks, `0` mocks,
`0` `Env.override`, plain `∀` args, ZERO open hypothesis structures!). -/
theorem lk_sf_v2_ad_add_inductive_env_total_safe
    (ro : RoState) (Ψ : CodeSpecEnv) (ΓBase : Env) (rt pool : BitVec 64)
    (hExt : v2SimpleIndL12ExternsOk ΓBase)
    (hTc5 : v2PlainTc5SafeEx ΓBase rt pool) :
    (sfV2SimpleIndEnv ro Ψ ΓBase).Has "lk_sf_v2_ad_add_inductive"
      (lkSfV2AdAddInductiveSpec rt pool) := by
  have hFnsEq : lkSfV2SimpleInd_fns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
       lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
       lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
       lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
       lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
       lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
       lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
       lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
       lk_v2_ind_destroy, lk_v2_ind_add_const,
       lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
       lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
       lk_v2_ind_build_minor, lk_v2_ind_build_rule,
       lk_v2_ind_declare_rec, lk_v2_ind_check_rec,
       lk_sf_v2_ad_add_inductive] := rfl
  intro xs m Q X hs
  unfold sfV2SimpleIndEnv
  rw [v2_top_foldFnEnv_eq_foldl ro Ψ ΓBase lkSfV2SimpleInd_fns _ _ _ _ _ _ _ (by rw [hFnsEq]; simp)]
  rw [hFnsEq]
  let e := extendFnEnv ro Ψ
  let G0 := ΓBase; let G1 := e G0 lk_sf_v2_tc_err_to_ad_err
  let G2 := e G1 lk_sf_v2_sync_ctx_env; let G3 := e G2 lk_sf_v2_alloc_tc
  let G4 := e G3 lk_sf_v2_free_tc; let G5 := e G4 lk_v2_ind_dec_arr
  let G6 := e G5 lk_v2_ind_mk_short_str; let G7 := e G6 lk_v2_ind_mk_short_name
  let G8 := e G7 lk_v2_ind_name_in_list; let G9 := e G8 lk_v2_ind_check_dup_lparams
  let G10 := e G9 lk_v2_ind_check_no_mvar_fvar; let G11 := e G10 lk_v2_ind_mk_app_n
  let G12 := e G11 lk_v2_ind_has_occ; let G13 := e G12 lk_v2_ind_tc_whnf
  let G14 := e G13 lk_v2_ind_tc_infer; let G15 := e G14 lk_v2_ind_tc_check
  let G16 := e G15 lk_v2_ind_tc_ensure_sort; let G17 := e G16 lk_v2_ind_tc_is_def_eq
  let G18 := e G17 lk_v2_ind_mk_local_for; let G19 := e G18 lk_v2_ind_is_valid_app
  let G20 := e G19 lk_v2_ind_check_positivity; let G21 := e G20 lk_v2_ind_is_rec_arg
  let G22 := e G21 lk_v2_ind_destroy; let G23 := e G22 lk_v2_ind_add_const
  let G24 := e G23 lk_v2_ind_check_type; let G25 := e G24 lk_v2_ind_check_flags_and_elim
  let G26 := e G25 lk_v2_ind_check_ctors; let G27 := e G26 lk_v2_ind_declare_ind_ctors
  let G28 := e G27 lk_v2_ind_build_minor; let G29 := e G28 lk_v2_ind_build_rule
  let G30 := e G29 lk_v2_ind_declare_rec; let G31 := e G30 lk_v2_ind_check_rec
  have E : ∀ {Γ f}, v2SimpleIndL12ExternsOk Γ → v2SimpleIndFnNames.contains f.name = true →
      v2SimpleIndL12ExternsOk (extendFnEnv ro Ψ Γ f) := fun h hf => v2_top_ext_l12 h hf
  have hE1 : v2SimpleIndL12ExternsOk G1 := E hExt (by decide)
  have hE2 : v2SimpleIndL12ExternsOk G2 := E hE1 (by decide)
  have hE3 : v2SimpleIndL12ExternsOk G3 := E hE2 (by decide)
  have hE4 : v2SimpleIndL12ExternsOk G4 := E hE3 (by decide)
  have hE5 : v2SimpleIndL12ExternsOk G5 := E hE4 (by decide)
  have hE6 : v2SimpleIndL12ExternsOk G6 := E hE5 (by decide)
  have hE7 : v2SimpleIndL12ExternsOk G7 := E hE6 (by decide)
  have hE8 : v2SimpleIndL12ExternsOk G8 := E hE7 (by decide)
  have hE9 : v2SimpleIndL12ExternsOk G9 := E hE8 (by decide)
  have hE10 : v2SimpleIndL12ExternsOk G10 := E hE9 (by decide)
  have hE11 : v2SimpleIndL12ExternsOk G11 := E hE10 (by decide)
  have hE12 : v2SimpleIndL12ExternsOk G12 := E hE11 (by decide)
  have hE13 : v2SimpleIndL12ExternsOk G13 := E hE12 (by decide)
  have hE14 : v2SimpleIndL12ExternsOk G14 := E hE13 (by decide)
  have hE15 : v2SimpleIndL12ExternsOk G15 := E hE14 (by decide)
  have hE16 : v2SimpleIndL12ExternsOk G16 := E hE15 (by decide)
  have hE17 : v2SimpleIndL12ExternsOk G17 := E hE16 (by decide)
  have hE18 : v2SimpleIndL12ExternsOk G18 := E hE17 (by decide)
  have hE19 : v2SimpleIndL12ExternsOk G19 := E hE18 (by decide)
  have hE20 : v2SimpleIndL12ExternsOk G20 := E hE19 (by decide)
  have hE21 : v2SimpleIndL12ExternsOk G21 := E hE20 (by decide)
  have hE22 : v2SimpleIndL12ExternsOk G22 := E hE21 (by decide)
  have hE23 : v2SimpleIndL12ExternsOk G23 := E hE22 (by decide)
  have hE24 : v2SimpleIndL12ExternsOk G24 := E hE23 (by decide)
  have hE25 : v2SimpleIndL12ExternsOk G25 := E hE24 (by decide)
  have hE26 : v2SimpleIndL12ExternsOk G26 := E hE25 (by decide)
  have hE27 : v2SimpleIndL12ExternsOk G27 := E hE26 (by decide)
  have hE28 : v2SimpleIndL12ExternsOk G28 := E hE27 (by decide)
  have hE29 : v2SimpleIndL12ExternsOk G29 := E hE28 (by decide)
  have hE30 : v2SimpleIndL12ExternsOk G30 := E hE29 (by decide)
  have hE31 : v2SimpleIndL12ExternsOk G31 := E hE30 (by decide)
  have hF1 : G1.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h => lk_sf_v2_tc_err_to_ad_err_wp G0 a b c _ h)
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_sf_v2_sync_ctx_env_wp G1 v2_top_clearCaches_mono hE1.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_sf_v2_alloc_tc_wp G2 v2_top_syncCtxEnv_mono v2_top_malloc_mono v2_top_tcInit_mono
        v2_top_inc_mono hF2 hE2.1.1 hE2.2.2.2.2.2.2.2.2.2.1 hE2.1.2.2.2.2.2.1 a b c _ h)
  have hF4 : G4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_sf_v2_free_tc_wp G3 v2_top_tcDest_mono v2_top_free_mono
        hE3.2.2.2.2.2.2.2.2.2.2 hE3.1.2.1 a b c _ h)
  have hF5 : G5.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_dec_arr_wp G4 hE4.1.2.2.2.2.2.2.1 a b c _ h)
  have hF6 : G6.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_mk_short_str_wp G5 hE5.1.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF7 : G7.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_mk_short_name_wp G6 hF6 hE6.1.2.2.2.2.2.2.2.2.2.1
        hE6.1.2.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF8 : G8.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_name_in_list_wp G7 hE7.1.2.2.1 hE7.1.2.2.2.2.1
        hE7.1.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF9 : G9.Has "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_check_dup_lparams_wp G8 hE8.1.2.2.1 hE8.1.2.2.2.2.1 hF8 a b c _ h)
  have hF10 : G10.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_check_no_mvar_fvar_wp G9 hE9.1.2.2.1 hE9.2.1.2.2.2.2.2.2.1
        hE9.2.1.2.2.2.2.2.2.2.1 a b c _ h)
  have hF11 : G11.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_mk_app_n_wp G10 hE10.1.2.2.2.2.2.1
        hE10.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF12 : G12.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_has_occ_wp G11 hE11.1.2.2.1 hE11.1.1 hE11.1.2.1 hE11.1.2.2.2.1
        hE11.1.2.2.2.2.1 hE11.1.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hTc12 : v2PlainTc5SafeEx G12 rt pool :=
    v2_top_tc5_ext_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _]) hTc5 (by decide)
  have hTc13 : v2PlainTc5SafeEx G13 rt pool := v2_top_tc5_ext_many (fs := [_]) hTc12 (by decide)
  have hTc14 : v2PlainTc5SafeEx G14 rt pool := v2_top_tc5_ext_many (fs := [_]) hTc13 (by decide)
  have hTc15 : v2PlainTc5SafeEx G15 rt pool := v2_top_tc5_ext_many (fs := [_]) hTc14 (by decide)
  have hTc16 : v2PlainTc5SafeEx G16 rt pool := v2_top_tc5_ext_many (fs := [_]) hTc15 (by decide)
  have hF1_12 : G12.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF1 (by decide)
  have hF3_12 : G12.Has "lk_sf_v2_alloc_tc" _ :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF3 (by decide)
  have hF4_12 : G12.Has "lk_sf_v2_free_tc" _ :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) v2_top_xfree_triv hF4 (by decide)
  have hF13 : G13.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_tc_whnf_wp G12 hF3_12 hF4_12 hF1_12 hE12.1.2.2.2.2.2.2.1 hTc12)
  have hF14 : G14.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_tc_infer_wp G13
        (v2_top_ext_prev v2_top_xfree_triv hF3_12 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hF4_12 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hF1_12 (by decide))
        hE13.1.2.2.2.2.2.2.1 hTc13)
  have hF15 : G15.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_tc_check_wp G14
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hF3_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hF4_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hF1_12 (by decide))
        hE14.1.2.2.2.2.2.2.1 hTc14)
  have hF16 : G16.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_tc_ensure_sort_wp G15
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hF3_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hF4_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hF1_12 (by decide))
        hE15.1.2.2.2.2.2.2.1 hTc15)
  have hF17 : G17.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_tc_is_def_eq_wp G16
        (v2_top_ext_fn_many (fs := [_, _, _, _]) v2_top_xfree_triv hF3_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _]) v2_top_xfree_triv hF4_12 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _]) v2_top_xfree_triv hF1_12 (by decide))
        hTc16)
  have hF18 : G18.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE17
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, hBi, _, _, _, _, _, _, _, _, _, _, _, hMkCd, _, _,
      _, _, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_mk_local_for_wp G17 hRt.2.2.2.2.1 hBi hMkCd)
  have hF19 : G19.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE18
    rcases hRt with ⟨_, _, hSc, hTag, hGet, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqv, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_is_valid_app_wp G18 hSc hTag hGet hEqv
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF12 (by decide)))
  have hF20 : G20.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) := by
    obtain ⟨hRt, hEL, _, _⟩ := hE19
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_check_positivity_wp G19 hInc hDec hTag hGet
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF13 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF12 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hF18 (by decide)) hInst hF19)
  have hF21 : G21.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool) := by
    obtain ⟨hRt, hEL, _, _⟩ := hE20
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_is_rec_arg_wp G20 hInc hDec hTag hGet
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF13 (by decide))
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hF18 (by decide))
        hInst (v2_top_ext_prev v2_top_xfree_triv hF19 (by decide)))
  have hF22 : G22.Has "lk_v2_ind_destroy" lkV2IndDestroySpec := by
    obtain ⟨hRt, hEL, _, hET⟩ := hE21
    rcases hRt with ⟨_, hFree, _, _, _, _, hDec, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLctxD, _, _, _, _, _, _,
      _, hNgD⟩
    rcases hET with ⟨_, _, _, hErase, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_destroy_wp G21 hErase
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF5 (by decide))
        hDec hLctxD hNgD hFree)
  have hF23 : G23.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec := by
    obtain ⟨_, _, _, hET⟩ := hE22
    rcases hET with ⟨_, _, hAdd, _⟩
    exact v2_top_ext_self v2_top_xfree_triv (lk_v2_ind_add_const_wp G22 hAdd)
  have hF24 : G24.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool) := by
    obtain ⟨hRt, hEL, _, hET⟩ := hE23
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, _, _, _, _, _, _, hMkRec, _⟩
    rcases hEL with ⟨_, _, hLp2L, _, hNz, _, _, _, hLoose, _, hStruct, hInst, _, _, _, hMkC, _⟩
    rcases hET with ⟨hCont, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_check_type_wp G23 hCont hMkRec hStruct hLoose
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF10 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) v2_top_xfree_triv hF15 (by decide))
        hDec hLp2L
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF13 (by
          decide))
        hTag (v2_top_ext_fn_many (fs := [_, _, _, _, _]) v2_top_xfree_triv hF18 (by decide))
        hGet hInst hInc
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF16 (by decide))
        hNz hMkC)
  have hF25 : G25.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE24
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, _, _, _, _, _, _, hAppIdx, _⟩
    rcases hEL with ⟨hLvlZ, hMkPar, _, _, _, hNormZ, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, hImp, hK, hPrj, hEta, hLE, _, hCty, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_check_flags_and_elim_wp G24 hImp hK hPrj hEta hLE hNormZ hScal hGet hCty hTag
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF12 (by decide))
        hInc hDec
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF7 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF8 (by decide))
        hAppIdx hMkPar hLvlZ)
  have hF26 : G26.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, hET⟩ := hE25
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, _, _, _, hNEq, _⟩
    rcases hEL with ⟨_, _, _, hGeq, _, hNormZ, _, _, hLoose, _, hStruct, hInst, _, _, _, _, _, _, _,
      _, hLctxTy, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, hCval, hAx, _, _, _,
      _, _, _, _, hCiAx, _⟩
    rcases hET with ⟨hCont, _, hAdd, hEr, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_check_ctors_wp G25 hInc hDec hCval hAx hCiAx hAdd hEr hCont hScal hGet hCnm hCty
        hNEq hStruct hLoose
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF10 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF15 (by decide))
        hTag hLctxTy
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) v2_top_xfree_triv hF17 (by decide))
        hInst
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF14 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF16 (by decide))
        hGeq hNormZ
        (v2_top_ext_fn_many (fs := [_, _, _, _, _]) v2_top_xfree_triv hF20 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF18 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF19 (by decide)))
  have hF27 : G27.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc := by
    obtain ⟨hRt, _, hDC, _⟩ := hE26
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, hBox, _, _, _, _, _, _, _, _,
      hNil, _, hConsNm, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, hCval, _, hIndMk,
      hIndFin, hCtorMk, hCtorU, _, _, _, _, hCiInd, hCiCtor, _⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_declare_ind_ctors_src_wp G26 hInc hDec hNil hConsNm hCval hBox hIndMk hIndFin
        hCiInd (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hF23 (by decide))
        hScal hGet hCnm hCty hTag hCtorMk hCtorU hCiCtor)
  have hm5_27 : G27.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      v2_top_xfree_triv hF5 (by decide)
  have hm11_27 : G27.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      v2_top_xfree_triv hF11 (by decide)
  have hm13_27 : G27.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _])
      v2_top_xfree_triv hF13 (by decide)
  have hm14_27 : G27.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
      v2_top_xfree_triv hF14 (by decide)
  have hm18_27 : G27.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF18 (by decide)
  have hm19_27 : G27.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec :=
    v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) v2_top_xfree_triv hF19 (by decide)
  have hF28 : G28.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE27
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, hAnon, _, _, hAppAft, _, hRepPfx, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, hFindD, _,
      hMkCd, hMkPi, _, hUserNm, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _⟩
    exact v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_build_minor_wp hTag hDec hInc hm5_27 hm19_27
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF21 (by decide))
        hm11_27 hMkC hMkApp hMkPi hGet hCnm hCty hFindD hUserNm hAppAft hAnon hRepPfx hMkCd
        hm18_27 hInst hm14_27 hm13_27 a b c _ h)
  have hF29 : G29.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE28
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, hBox, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, _, _, _,
      _, hMkLam, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, _, _, _, _, _, _,
      hMkRule, _⟩
    exact v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_build_rule_wp hTag hDec hInc
        (v2_top_ext_prev v2_top_xfree_triv hm5_27 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hm19_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF21 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hm11_27 (by decide))
        hMkC hMkApp hMkLam hGet hCnm hCty
        (v2_top_ext_prev v2_top_xfree_triv hm18_27 (by decide)) hInst
        (v2_top_ext_prev v2_top_xfree_triv hm14_27 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hm13_27 (by decide)) hBox hMkRule a b c _ h)
  have hF30 : G30.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE29
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, hBox, _, _, _, _, _, _, _, _, hNil, _,
      hConsNm, hConsLvl, hConsRule⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, hInfImp, hMkSort, _, hMkApp,
      _, _, _, _, hMkCd, hMkPi, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCval, _, _, _, _, _, _,
      hRvMk, hRvFin, _, _, _, hCiRec⟩
    exact v2_top_ext_self v2_top_xfree_triv
      (lk_v2_ind_declare_rec_wp G29 hScal hTag hGet hInc hDec
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hm5_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _]) v2_top_xfree_triv hF6 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _]) v2_top_xfree_triv hF7 (by decide))
        hNil hConsNm hConsLvl hConsRule
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hm11_27 (by decide))
        hMkApp hMkSort hMkPi hMkCd hInfImp
        (v2_top_ext_prev v2_top_xfree_triv hF28 (by decide)) hF29
        hCval hBox hRvMk hRvFin hCiRec
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF23 (by decide))
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hm13_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _]) v2_top_xfree_triv hm18_27 (by decide)) hInst)
  have hF31 : G31.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, hET⟩ := hE30
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, _⟩
    rcases hEL with ⟨_, _, hLp2L, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, hCiLps, hCiTy, _⟩
    rcases hET with ⟨_, hFindRt, _⟩
    exact v2_top_ext_self v2_top_xfree_triv (fun a b c h =>
      lk_v2_ind_check_rec_wp hScal hTag hDec hInc
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm5_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm19_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm11_27 (by decide))
        hMkC hMkApp hGet hCnm hCty hFindRt hCiLps hCiTy hLp2L
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm18_27 (by decide)) hInst
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF15 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm14_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _]) v2_top_xfree_triv hm13_27 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
          v2_top_xfree_triv hF17 (by decide))
        a b c _ h)
  obtain ⟨hRt, hEL, hDC, hET⟩ := hE31
  rcases hRt with ⟨hMal, hFree, hScal, _, hGet, _, _, _, _, _, _, _, _, _, _, _, _, hListLen, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLctxI, hLctxD, _, _, _, _, _,
    _, hNgI, _⟩
  rcases hDC with ⟨hDK, hDU, hDLp, hDNp, hDTy, hINm, hITy, hICt, _⟩
  rcases hET with ⟨_, _, _, _, hClean, _⟩
  have hF32 : (extendFnEnv ro Ψ G31 lk_sf_v2_ad_add_inductive).Has "lk_sf_v2_ad_add_inductive"
      (lkSfV2AdAddInductiveSpec rt pool) :=
    v2_top_ext_self v2_top_xfree_triv
      (lk_sf_v2_ad_add_inductive_wp G31 rt pool hScal hDK hDU hDNp hDTy hDLp hGet
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _])
          v2_top_xfree_triv hF9 (by decide))
        hICt hListLen hINm hITy hMal hFree hLctxI hLctxD hNgI
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _]) v2_top_xfree_triv hF24 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _]) v2_top_xfree_triv hF25 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _, _]) v2_top_xfree_triv hF26 (by decide))
        (v2_top_ext_fn_many (fs := [_, _, _, _]) v2_top_xfree_triv hF27 (by decide))
        (v2_top_ext_prev v2_top_xfree_triv hF30 (by decide))
        hF31 hClean
        (v2_top_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) v2_top_xfree_triv hF22 (by decide)))
  exact hF32 xs m Q X hs

/-- **Master `SimpleInductV2` Total Memory Safety (`lk_sf_v2_ad_add_inductive_total_safe`):**
wires `lk_sf_v2_ad_add_inductive` inside `sfV2SimpleIndEnv` over MR 128's
`sfMpzBoundLe_budgetApi_plain_7entries_rawExt` (`M = 0`, `fuel = 128`, `XPost := False`, `0` leaks),
parameterized ONLY by `hExt : v2SimpleIndL12ExternsOk ...` (ZERO cache-exit bridge hypotheses
and ZERO open hypothesis structures!). -/
theorem lk_sf_v2_ad_add_inductive_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hExt : v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_env_total_safe ro Ψ
    (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) rt pool hExt
    (v2PlainTc5SafeEx_extendSemEnv (v2PlainTc5SafeEx_of_budgetApi api Ψ rt pool hΓ₀ hB))

#assert_std3 sfV2SimpleIndEnv
#assert_std3 v2L12RtOk
#assert_std3 v2L12ExprLvlOk
#assert_std3 v2L12DeclCinfoOk
#assert_std3 v2L12EnvTcOk
#assert_std3 v2SimpleIndL12ExternsOk
#assert_std3 v2Mr128IsBase
#assert_std3 v2Mr128RawBase
#assert_std3 v2Mr128Aext
#assert_std3 v2Mr128ExtInv
#assert_std3 v2Mr128BridgePin
#assert_std3 v2PlainTc5_enter_rawExt
#assert_std3 v2PlainTc5_budgetApi_5entries_uncond
#assert_std3 v2Mr128CacheExitBridge
#assert_std3 v2Mr128CacheExitBridge_holds
#assert_std3 v2PlainTc5SafeEx_of_budgetApi
#assert_std3 v2PlainTc5SafeEx_extendSemEnv
#assert_std3 v2PlainTc5SafeEx_extendFnEnv
#assert_std3 lk_sf_v2_ad_add_inductive_env_total_safe
#assert_std3 lk_sf_v2_ad_add_inductive_total_safe

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTop
