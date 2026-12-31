/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3a
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePipe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 10: Header / Stage-1 / Stage-2 Bridge
  (`SingleFile/UnivV2IndObsFull0TcS1Bridge`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`f0S1EntryReadyAt`, `f0_s1EntryReady_to_wireSt0Ready`, `f0_s1HdrEnv`, &
   `f0_header_lift_s1Ready`:**
   lifts entry-level `v2IndTcEngS1CacheReady ∧ v2IndTcEngNgenOk` across the full compiled header
   of `lk_sf_v2_ad_add_inductive` directly to `m43` (simultaneously delivering
   `loadVal m43 i64 (st + 16#64) = some envRaw`, `v2IndTcEngWireSt0Ready`, and
   `v2IndTcEngNgenOk`!).
2. **`f0LiveParChainExact`, `f0S1PureParChain`, `f0_s2_preserves_pureParChain`, &
   `f0_pureParChain_to_stage3ParChainOk`:**
   lightweight pure-data Stage-1/2 bridge predicates and frame lemmas: defines the exact
   reverse-cons parameter `lctx` chain (`f0LiveParChainExact`) and Stage-1/2 invariant
   (`f0S1PureParChain`, established by `f0_s1_pureParChain_of_canon` in
   `UnivV2IndObsFull0TcS1Walk`), frames `f0S1PureParChain` across Stage 2
   (`f0_s2_preserves_pureParChain`), and combines it with `v2Stage1CheckOk` to discharge
   `f0Stage3ParChainOk` (`f0_pureParChain_to_stage3ParChainOk`) for
   `v2IndFull0Tc_stage3_check_ctors_castB`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFull0TcS1Bridge leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Bridge

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
  LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj
  v2Obs_not_trProj_of_noStructProj)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open UnivV2IndObsLiveCorePipe
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady v2IndTcEngWireSt0Ready
  v2IndTcEng_cachesValidB_monoOn)
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk v2IndTcEng_s3LctxOk_nil)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta (v2TcSemCachesValidB_transfer v2Sort6Bound v2Sort6Bound_to_sort7Type)
open UnivV2Tc4Part2BridgeB (v2ModeVTcCachesValidB)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_name_det sameMem_expr_det)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcWrappers
open UnivV2IndObsFull0TcStage3a (f0Stage3ParChainOk)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public Stage-1 Entry Readiness & Exact Pure Parameter-Chain Definitions -/

public section

/-- Entry readiness at Stage-1 (`m0` after header init): combines `v2IndTcEngS1CacheReady` with
rotation-compatible `v2IndTcEngNgenOk` on `td`! -/
@[expose] def f0S1EntryReadyAt (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (m0 : Mem 64) : Prop :=
  ∀ (envRaw stRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (R1 R2 R3 : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ R1) m0 →
    LkLiveHeapInv rt H m0 → sfSafeEnvInv (H, ext) envRaw ed →
    sfSafeTcInv (H, ext) stRaw envRaw td →
    (ed.mem (H, ext) envRaw ⋆ R2) m0 →
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m0 →
    v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H td ∧
    ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat

theorem f0_s1EntryReady_to_wireSt0Ready {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType} {m0 : Mem 64}
    (hSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0)
    (hRdy : f0S1EntryReadyAt budSub env lkenv rt pool st lps m0) :
    v2IndTcEngWireSt0Ready budSub env lkenv rt pool st lps lkIt m0 :=
  ⟨hSt0, fun envRaw stRaw H ext ed td R1 R2 R3 hCells hLh hEnv hTc hEd hTd =>
    (hRdy envRaw stRaw H ext ed td R1 R2 R3 hCells hLh hEnv hTc hEd hTd).1⟩

/-- Exact reverse-cons parameter `lctx` linked-list correspondence (`0` `VExpr` / `HasTypeCastB`
dependence during Stage 1/2!). -/
@[expose] def f0LiveParChainExact (H : LkHeapMap) (lh : BitVec 64) :
    List (BitVec 64) → List LkName → List LkExpr → Prop
  | [], [], [] => lh = 1#64
  | p :: ps, fid :: fids, domE :: doms =>
      p = lh ∧
      ∃ (dp np ip fp up tp : BitVec 64) (idx : Nat) (un : LkName) (bi : LkBinderInfo),
        LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H ip idx ∧ LiveNameIn H fp fid ∧ LiveNameIn H up un ∧ LiveExprIn H tp domE ∧
        f0LiveParChainExact H np ps fids doms
  | _, _, _ => False

/-- Pure-data Stage-1/2 output invariant: exact reverse-cons parameter `lctx` chain +
`v2IndTcEngNgenOk` on `td`, lifted cleanly across Stage 2 and combined with `v2Stage1CheckOk`
to produce `f0Stage3ParChainOk`! -/
@[expose] def f0S1PureParChain (lps : List LkName) (rt pool st : BitVec 64) (m : Mem 64) : Prop :=
  ∀ (envRaw stRaw nparams lh ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (td : LkDecodeTcStateData) (lctxN par : List (BitVec 64)) (R_c R_t : Mem 64 → Prop),
    loadVal m i64 (st + 48#64) = some nparams →
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 200#64) ngIdx ⋆ cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par ⋆
     R_c) m →
    LkLiveHeapInv rt H m → sfSafeTcInv (H, ext) stRaw envRaw td →
    LiveLctxChainMemSafe H lctxN lh →
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R_t) m →
    par.length = 16 →
    (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat) ∧
    ∃ (parFids : List LkName) (parDomEs : List LkExpr),
      lctxN.length = parFids.length ∧ parFids.length = nparams.toNat ∧
      parDomEs.length = parFids.length ∧ parFids.length ≤ 16 ∧ parFids.Nodup ∧
      (∀ k (hk : k < parFids.length) (hkl : k < par.length) (fid : LkName),
        LiveExprIn H (par[k]'hkl) (.fvar fid) → fid = parFids[k]'hk) ∧
      (∀ k (hk : k < parFids.length),
        ∃ n, parFids[k]'hk = .num lkKernelFreshName n ∧ n < ngIdx.toNat) ∧
      (∀ k (hk : k < parDomEs.length),
        lkExprLC (parDomEs[k]'hk) ∧ tcNoLitProjMData (parDomEs[k]'hk) = true ∧
        v2ObsExprNoLet (parDomEs[k]'hk) = true ∧
        v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) (parDomEs[k]'hk)) ∧
      f0LiveParChainExact H lh lctxN parFids.reverse parDomEs.reverse

/-- Header-exposed wrapper environment attaching BOTH `loadVal m i64 (st + 16#64) = some envRaw`
AND `f0S1EntryReadyAt budSub env lkenv rt pool st lps m` at `lk_v2_ind_check_type` entry! -/
@[expose] def f0_s1HdrEnv (Γe : Env) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envRaw : BitVec 64) (declV : LkDecl) : Env :=
  fun f as bs xs m Q X =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      loadVal m i64 (st + 16#64) = some envRaw ∧
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
        f0S1EntryReadyAt budSub env lkenv rt pool st lps' m) ∧
      Γe f as bs xs m Q X
    else Γe f as bs xs m Q X

end

/-! ## 2. Same-Memory Transfer & Header Lift (`f0_header_lift_s1Ready`) -/

public theorem s1b_liveHeap_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨_, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

public theorem s1b_sameMem_td_eq {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {td1 td2 : LkDecodeTcStateData}
    {R3 R4 : Mem 64 → Prop} {m : Mem 64}
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m) :
    td1.ngPfx = td2.ngPfx ∧ td1.ngIdx = td2.ngIdx ∧
    td1.c0.slots = td2.c0.slots ∧ td1.c1.slots = td2.c1.slots ∧
    td1.c2.slots = td2.c2.slots ∧ td1.c3.slots = td2.c3.slots ∧
    td1.c4.slots = td2.c4.slots ∧ td1.s0.slots = td2.s0.slots ∧
    td1.s1.slots = td2.s1.slots := by
  have hC64 : ∀ {a v1 v2 : BitVec 64} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun h1 h2 =>
    Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
  have hC32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun h1 h2 =>
    Option.some.inj ((loadVal_cell (t := i32) (by decide) h1).symm.trans
      (loadVal_cell (t := i32) (by decide) h2))
  have hMapEq : ∀ {base : BitVec 64} {d1 d2 : LkDecodeExprMapData} {P1 P2 : Mem 64 → Prop},
      sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 →
      (d1.mem (H1, ext1) base ⋆ P1) m → (d2.mem (H2, ext2) base ⋆ P2) m → d1.slots = d2.slots := by
    intro base d1 d2 P1 P2 h1 h2 hd1 hd2
    obtain ⟨m1, r1, hu1, hdj1, hm1, hr1⟩ := sep_iff.mp hd1
    obtain ⟨m2, r2, hu2, hdj2, hm2, hr2⟩ := sep_iff.mp hd2
    unfold LkDecodeExprMapData.mem at hm1 hm2
    by_cases hes1 : d1.es = 0#64
    · rw [ite_eq_left hes1] at hm1
      have hM1 : (lkExprMapMem base 0#64 d1.cap d1.len ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2, hr1⟩
      have hes2 : d2.es = 0#64 := by
        by_cases h0 : d2.es = 0#64
        · exact h0
        · rw [ite_eq_right h0, (h2.2 h0).2.2.2.2.2.1] at hm2
          have hM2 : ((lkExprMapMem base d2.es d2.cap d2.len ⋆ lkExprMapSlotsMem d2.es d2.slots ⋆
              UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
                (Slab.allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
            (by unfold lkExprMapMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprMapMem base d1.es d1.cap d1.len ⋆ lkExprMapSlotsMem d1.es d1.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 24)
            (Slab.allocCap (d1.cap.toNat * 24))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprMapMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
          (by unfold lkExprMapMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprMapMem base d2.es d2.cap d2.len ⋆ lkExprMapSlotsMem d2.es d2.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
            (Slab.allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by rw [hm1.1, hm2.1, hCapEq]
      rw [← hEsEq] at hM2
      have go : ∀ {p : BitVec 64} {xs ys : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
          xs.length = ys.length → (lkExprMapSlotsMem p xs ⋆ Q1) m →
          (lkExprMapSlotsMem p ys ⋆ Q2) m → xs = ys := by
        intro p xs; induction xs generalizing p with
        | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
        | cons x xs ih =>
          intro ys Q1 Q2 hl hx hy; cases ys with
          | nil => simp at hl
          | cons y ys =>
            unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hx hy
            have hk : x.key = y.key := hC64 (by fperm hx) (by fperm hy)
            have hv : x.val = y.val := hC64 (by fperm hx) (by fperm hy)
            have hkh : x.kh = y.kh := hC32 (by fperm hx) (by fperm hy)
            have hst : x.st = y.st := hC32 (by fperm hx) (by fperm hy)
            have hxy : x = y := by cases x; cases y; simp at hk hv hkh hst; simp [*]
            subst hxy; exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
      exact go hLenEq (by fperm hM1) (by fperm hM2)
  have hPsetEq : ∀ {base : BitVec 64} {d1 d2 : LkDecodeExprPsetData} {P1 P2 : Mem 64 → Prop},
      sfSafeExprPsetInv (H1, ext1) d1 → sfSafeExprPsetInv (H2, ext2) d2 →
      (d1.mem (H1, ext1) base ⋆ P1) m → (d2.mem (H2, ext2) base ⋆ P2) m → d1.slots = d2.slots := by
    intro base d1 d2 P1 P2 h1 h2 hd1 hd2
    obtain ⟨m1, r1, hu1, hdj1, hm1, hr1⟩ := sep_iff.mp hd1
    obtain ⟨m2, r2, hu2, hdj2, hm2, hr2⟩ := sep_iff.mp hd2
    unfold LkDecodeExprPsetData.mem at hm1 hm2
    by_cases hes1 : d1.es = 0#64
    · rw [ite_eq_left hes1] at hm1
      have hM1 : (lkExprPsetMem base 0#64 d1.cap d1.len ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2, hr1⟩
      have hes2 : d2.es = 0#64 := by
        by_cases h0 : d2.es = 0#64
        · exact h0
        · rw [ite_eq_right h0, (h2.2 h0).2.2.2.2.2.1] at hm2
          have hM2 : ((lkExprPsetMem base d2.es d2.cap d2.len ⋆ lkExprPsetSlotsMem d2.es d2.slots ⋆
              UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
                (Slab.allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
            (by unfold lkExprPsetMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprPsetMem base d1.es d1.cap d1.len ⋆ lkExprPsetSlotsMem d1.es d1.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 32)
            (Slab.allocCap (d1.cap.toNat * 32))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprPsetMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
          (by unfold lkExprPsetMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprPsetMem base d2.es d2.cap d2.len ⋆ lkExprPsetSlotsMem d2.es d2.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
            (Slab.allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by rw [hm1.1, hm2.1, hCapEq]
      rw [← hEsEq] at hM2
      have go : ∀ {p : BitVec 64} {xs ys : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
          xs.length = ys.length → (lkExprPsetSlotsMem p xs ⋆ Q1) m →
          (lkExprPsetSlotsMem p ys ⋆ Q2) m → xs = ys := by
        intro p xs; induction xs generalizing p with
        | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
        | cons x xs ih =>
          intro ys Q1 Q2 hl hx hy; cases ys with
          | nil => simp at hl
          | cons y ys =>
            unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hx hy
            have ha : x.a = y.a := hC64 (by fperm hx) (by fperm hy)
            have hb : x.b = y.b := hC64 (by fperm hx) (by fperm hy)
            have hha : x.ha = y.ha := hC32 (by fperm hx) (by fperm hy)
            have hhb : x.hb = y.hb := hC32 (by fperm hx) (by fperm hy)
            have hst : x.st = y.st := hC64 (by fperm hx) (by fperm hy)
            have hxy : x = y := by cases x; cases y; simp at ha hb hha hhb hst; simp [*]
            subst hxy; exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
      exact go hLenEq (by fperm hM1) (by fperm hM2)
  unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm1 hm2
  exact ⟨hC64 (by fperm hm1) (by fperm hm2), hC64 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.1 hTc2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq hTc1.2.2.2.2.2.2.2.2.2 hTc2.2.2.2.2.2.2.2.2.2 (by fperm hm1) (by fperm hm2)⟩

private theorem s1b_s1CacheReady_transfer {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {ed1 ed2 : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {Re1 Re2 Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ Re1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ Re2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (h1 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed1 H1 td1) :
    v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed2 H2 td2 := by
  obtain ⟨_, _, hVerE, _⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hVerT := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  rcases h1 with hStale | ⟨pfx1, hPfx1, hVal1⟩
  · exact Or.inl (by rw [← hVerT, ← hVerE]; exact hStale)
  · right
    obtain ⟨hNgPfx, hNgIdx, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
      s1b_sameMem_td_eq hTc1 hTc2 hTd1 hTd2
    obtain ⟨mObj1, _, hRo1, hmO1⟩ := s1b_liveHeap_ro hLh1
    obtain ⟨mObj2, _, hRo2, hmO2⟩ := s1b_liveHeap_ro hLh2
    obtain ⟨pfx2, _, hPfx2⟩ := hTc2.2.2.1
    have hPfxEq : pfx1 = pfx2 := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hPfx1 (hNgPfx ▸ hPfx2)
    subst hPfxEq
    refine ⟨pfx1, hPfx2, fun us hlen hok => ?_⟩
    have hC1 := hVal1 us hlen hok
    have hMapTr : ∀ {mp1 mp2 : LkDecodeExprMapData},
        sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
        mp1.slots = mp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp2).es, e.state ≠ 0#32 →
          (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
          (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
          (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE) := by
      intro mp1 mp2 hM1 hM2 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ mp1.slots := hEq.symm ▸ hs2
      have hes1 : mp1.es ≠ 0#64 := fun h0 => by rw [(hM1.1 h0).2.2.1] at hs1'; cases hs1'
      have hes2 : mp2.es ≠ 0#64 := fun h0 => by rw [(hM2.1 h0).2.2.1] at hs2; cases hs2
      have hsSt : s.st = 1#32 := ((hM1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      obtain ⟨_, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs2 hsSt
      exact ⟨fun kE hk2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hk0 hk2) ▸ hk0,
        fun vE hv2' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv0 hv2') ▸ hv0,
        fun vE hv1' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv1' hv2) ▸ hv2⟩
    have hPsetTr : ∀ {sp1 sp2 : LkDecodeExprPsetData},
        sfSafeExprPsetInv (H1, ext1) sp1 → sp1.slots = sp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp2).es, e.state ≠ 0#64 →
          (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
          (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE) := by
      intro sp1 sp2 hP1 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ sp1.slots := hEq.symm ▸ hs2
      have hes1 : sp1.es ≠ 0#64 := fun h0 => by rw [(hP1.1 h0).2.2.1] at hs1'; cases hs1'
      have hsSt : s.st = 1#64 := ((hP1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      exact ⟨fun aE ha2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 ha0 ha2) ▸ ha0,
        fun bE hb2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hb0 hb2) ▸ hb0⟩
    have hC1' : UnivV2Tc4Part2Meta.v2TcSemCachesValidB budSub env lkenv lps
        (fun i => us.getD i 0) pfx1 pfx1 td2.ngIdx.toNat td2.ngIdx.toNat SfFVarStore.empty H1
        (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td2) := by
      unfold v2ModeVTcCachesValidB at hC1
      unfold UnivV2Tc4Part2Meta.v2TcSemCachesValidB UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches
        UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset
        at hC1 ⊢
      rw [← hNgIdx, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1]; exact hC1
    refine v2TcSemCachesValidB_transfer ?_ ?_ hC1'
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with (((h0 | h1') | h2') | h3') | h4'
      · exact hMapTr hTc1.2.2.2.1 hTc2.2.2.2.1 hc0 e h0 hst
      · exact hMapTr hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 hc1 e h1' hst
      · exact hMapTr hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hc2 e h2' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hc3 e h3' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 hc4 e h4' hst
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with h0 | h1'
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.1 hs0 e h0 hst
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.2 hs1 e h1' hst

private theorem s1b_sep_of_subMem {P : Mem 64 → Prop} {m mP : Mem 64}
    (hP : P mP) (hSub : ∀ (p : BitVec 64) (b : UInt8), mP[p]? = some b → m[p]? = some b) :
    (P ⋆ (fun _ => True)) m := by
  let mR : Mem 64 := m.filter (fun p _ => !(p ∈ mP))
  refine sep_iff.mpr ⟨mP, mR, ?_, ?_, hP, trivial⟩
  · apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hp : mP[p]? with
    | some b =>
      have hmemP : p ∈ mP := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hmrNone : mR[p]? = none := ExtHashMap.getElem?_eq_none fun hr => by
        dsimp only [mR] at hr; rw [ExtHashMap.mem_filter] at hr; simp [hmemP] at hr
      rw [hmrNone, Option.none_or, hSub p b hp]
    | none =>
      have hnm : p ∉ mP := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      rw [Option.or_none]
      by_cases hmem : p ∈ m
      · have hmemR : p ∈ mR := by
          dsimp only [mR]; rw [ExtHashMap.mem_filter]; exact ⟨hmem, by simp [hnm]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hmemR, ExtHashMap.getElem?_eq_some_getElem hmem]
        dsimp only [mR]; rw [ExtHashMap.getElem_filter]
      · have hnmR : p ∉ mR := fun hr => hmem (ExtHashMap.mem_filter.mp hr).1
        rw [ExtHashMap.getElem?_eq_none hnmR, ExtHashMap.getElem?_eq_none hmem]
  · simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hp1, hp2⟩; dsimp only [mR] at hp2; rw [ExtHashMap.mem_filter] at hp2; simp [hp1] at hp2

private theorem s1b_wr_keep_eq {t : Ty} {a : BitVec 64} {v : Val t} {mKeep mx : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (hw : ∃ old F, (cell (t := t) a old ⋆ F) mx ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k1 m')
    (hk : ∀ m', (∀ p, p ∈ m' ↔ p ∈ mx) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), ((scalarToBytes t v).At a)[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') :
    ∃ old F, (cell (t := t) a old ⋆ F) mx ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k2 m' := by
  obtain ⟨old, F, hm0, hk1⟩ := hw
  obtain ⟨mO, mR, hu0, hd0, hmO, hmR⟩ := sep_iff.mp hm0
  refine ⟨old, Eq mR, sep_iff.mpr ⟨mO, mR, hu0, hd0, hmO, rfl⟩, fun m' hm1 => ?_⟩
  obtain ⟨mV, mR', hu1, hd1, hmV, rfl⟩ := sep_iff.mp hm1
  have hDomO : ∀ p, p ∈ mO ↔ ∃ i < t.bytes, p = a + BitVec.ofNat 64 i := fun p => by
    rw [← hmO]; change p ∈ (scalarToBytes t old).At a ↔ _
    rw [mem_At_iff, scalarToBytes_length]
  have hDomV : ∀ p, p ∈ mV ↔ ∃ i < t.bytes, p = a + BitVec.ofNat 64 i := fun p => by
    rw [← hmV]; change p ∈ (scalarToBytes t v).At a ↔ _
    rw [mem_At_iff, scalarToBytes_length]
  refine hk m'
    (fun p => by
      rw [← hu1, ← hu0, ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, hDomV, hDomO])
    (fun p b hp => by
      have hpK : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hNotO : p ∉ mO := fun h => let ⟨i, hi, heq⟩ := (hDomO p).mp h; hDisj p hpK i hi heq
      have hNotV : p ∉ mV := fun h => let ⟨i, hi, heq⟩ := (hDomV p).mp h; hDisj p hpK i hi heq
      have hmx := hSub p b hp
      rw [← hu0, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotO, Option.or_none] at hmx
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotV, Option.or_none, hmx])
    (fun p b hp => by
      have hmv : mV[p]? = some b := by rw [← hmV]; exact hp
      have hpV : p ∈ mV := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hmv])
      have hNotR : p ∉ mR := fun hr => by
        have hi : p ∈ mV.inter mR := ExtHashMap.mem_inter_iff.mpr ⟨hpV, hr⟩
        rw [hd1] at hi; exact absurd hi (by simp)
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotR, Option.none_or, hmv])
    (hk1 m' (sep_iff.mpr ⟨mV, mR, hu1, hd1, hmV, hmR⟩))

private theorem s1b_wr_k2 {t : Ty} {a : BitVec 64} {v : Val t} {m16 mKeep mE mx : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hD : ∀ p, p ∈ mx ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
    (hE : ∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → mx[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (hDE : ∀ p, p ∈ mE → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (hw : ∃ old F, (cell (t := t) a old ⋆ F) mx ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k1 m')
    (hk : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') :
    ∃ old F, (cell (t := t) a old ⋆ F) mx ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k2 m' :=
  s1b_wr_keep_eq (t := t) (mKeep := mKeep.union mE)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases he : mE[p]? with
      | some b' => rw [he, Option.some_or] at hp; cases hp; exact hE p b he
      | none => rw [he, Option.none_or] at hp; exact hS p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h1 => hDK p h1 i hi) (fun h2 => hDE p h2 i hi)) hw
    fun m' hDm hU _ hk1 =>
      hk m' (fun p => (hDm p).trans (hD p)) (fun p b hp => by
        by_cases hme : p ∈ mE
        · obtain ⟨b', hb'⟩ :=
            Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hme)
          have hEq : b' = b := Option.some.inj ((hE p b' hb').symm.trans (hS p b hp))
          exact hU p b (by
            rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hb', hEq, Option.some_or])
        · exact hU p b (by
            rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hme,
              Option.none_or, hp]))
        (fun p b hp => hU p b (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])) hk1

private theorem s1b_pipeLift_s1Hdr {Γe : Env} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {st rt pool envRaw outErr : BitVec 64} {declV : LkDecl} {Qx : Post [i32]} {mx : Mem 64}
    (hLd : loadVal mx i64 (st + 16#64) = some envRaw)
    (hRdy : ∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
      f0S1EntryReadyAt budSub env lkenv rt pool st lps' mx)
    (hPipe : v2AdPipeline Γe st rt envRaw outErr Qx mx) :
    v2AdPipeline (f0_s1HdrEnv Γe budSub env lkenv rt pool envRaw declV)
      st rt envRaw outErr Qx mx := by
  let Γ' := f0_s1HdrEnv Γe budSub env lkenv rt pool envRaw declV
  have hNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {my Qy Xy},
      f ≠ "lk_v2_ind_check_type" → Γe f as bs xs my Qy Xy → Γ' f as bs xs my Qy Xy :=
    fun hne h => by dsimp only [Γ', f0_s1HdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  obtain ⟨Q0, hQ0, hk0⟩ := hPipe
  have hFin : ∀ rc my, v2AdFin Γe st rt envRaw outErr Qx rc my →
      v2AdFin Γ' st rt envRaw outErr Qx rc my := fun rc my hf => by
    unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        let ⟨Qa, hQa, hka⟩ := h2
        ⟨Qa, hNe (by decide) hQa, fun r m' hq =>
          let ⟨Qb, hQb, hkb⟩ := hka r m' hq; ⟨Qb, hNe (by decide) hQb, hkb⟩⟩
    · rw [ite_eq_right h0] at hf ⊢
      let ⟨Qb, hQb, hkb⟩ := hf; exact ⟨Qb, hNe (by decide) hQb, hkb⟩
  have h6 : ∀ rc my, v2AdStage6 Γe st rt envRaw outErr Qx rc my →
      v2AdStage6 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => hFin r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact hFin rc my hs
  have h5 : ∀ rc my, v2AdStage5 Γe st rt envRaw outErr Qx rc my →
      v2AdStage5 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h6 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h6 rc my hs
  have h4 : ∀ rc my, v2AdStage4 Γe st rt envRaw outErr Qx rc my →
      v2AdStage4 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h5 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h5 rc my hs
  have h3 : ∀ rc my, v2AdStage3 Γe st rt envRaw outErr Qx rc my →
      v2AdStage3 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h4 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h4 rc my hs
  have hS2 : ∀ rc my, v2AdStage2 Γe st rt envRaw outErr Qx rc my →
      v2AdStage2 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h3 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h3 rc my hs
  refine ⟨Q0, ?_, fun r m' hq => hS2 r.1 m' (hk0 r m' hq)⟩
  dsimp only [Γ', f0_s1HdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact ⟨hLd, hRdy, hQ0⟩

private theorem s1b_header_lift_lctx_ngen {Γc : Env} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {tcCtx rt pool envRaw outErr st stRaw hooks mrdP fuelP : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat} {declV : LkDecl}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {mT m41 : Mem 64} {Q : Post [i32]}
    (hConj : v2ObsEnvConj Γc)
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hFr0 : LkExtFramed ext0 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      ed0.mem (H0, ext0) envRaw ⋆ sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hCache0 : ∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
      v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed0 H0 td0)
    (hNgOk0 : ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat)
    (hExtIns : ∀ q c, ext0 q = some c → (ext0.insert st stCap) q = some c)
    (hStInT : st ∈ mT)
    (hm41Split : ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ Eq mT)) m41)
    (h41 : let Γe := lcp_exposeEnv Γc rt pool
      v2Call0 Γe "lk_lctx_init" [i64, i64] (st + 168#64, pool, ()) (fun m42 =>
        v2Call1 Γe "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ()) (fun ok m43 =>
          if ok = 0#32 then
            v2Call0 Γe "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) (fun m44 =>
              v2Call0 Γe "c0_mheap_free" [i64, i64] (rt, st, ())
                (v2AdRetErr outErr 15#32 Q) m44) m43
          else v2AdPipeline Γe st rt envRaw outErr Q m43) m42) m41) :
    let Γh := f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw declV
    v2Call0 Γh "lk_lctx_init" [i64, i64] (st + 168#64, pool, ()) (fun m42 =>
      v2Call1 Γh "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ()) (fun ok m43 =>
        if ok = 0#32 then
          v2Call0 Γh "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) (fun m44 =>
            v2Call0 Γh "c0_mheap_free" [i64, i64] (rt, st, ())
              (v2AdRetErr outErr 15#32 Q) m44) m43
        else v2AdPipeline Γh st rt envRaw outErr Q m43) m42) m41 := by
  let Γe := lcp_exposeEnv Γc rt pool
  have hNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {mx : Mem 64} {Qx : Post bs}
      {Xx : XPost}, f ≠ "lk_v2_ind_check_type" →
      Γe f as bs xs mx Qx Xx →
      f0_s1HdrEnv Γe budSub env lkenv rt pool envRaw declV f as bs xs mx Qx Xx :=
    fun hne h => by
      unfold f0_s1HdrEnv; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  obtain ⟨mLctxBase, mRest41, hu41, hd41, hmLctxBase, hmRest41⟩ := sep_iff.mp (by fperm hm41Split :
    (region (st + 168#64) 24 ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 192#64) 16 ⋆ cell64 (st + 16#64) envRaw ⋆
      cell64 (st + 4912#64) stRaw ⋆ Eq mT)) m41)
  have hmLctxCells : ∃ h0 n0 p0 : BitVec 64,
      (sfLocalCtxMem (st + 168#64) h0 n0 p0 ⋆ Eq mRest41) m41 := by
    rw [region_split_at (p := st + 168#64) (a := 8) (b := 24) (by omega) (by omega),
      region_split_at (p := st + 168#64 + 8#64) (a := 8) (b := 24 - 8) (by omega) (by omega)]
      at hmLctxBase
    obtain ⟨m0, m12, hu0, hd0, hm0, hm12⟩ := sep_iff.mp hmLctxBase
    obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hm12
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hm0
    obtain ⟨v1, hv1⟩ := region_to_cell_bits (b := 8) hm1
    obtain ⟨v2, hv2⟩ := region_to_cell_bits (b := 8) hm2
    have h184 : st + 168#64 + 8#64 + 8#64 = st + 168#64 + 16#64 :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
    rw [h184] at hv2
    refine ⟨v0, v1, v2, sep_iff.mpr ⟨mLctxBase, mRest41, hu41, hd41, ?_, rfl⟩⟩
    unfold sfLocalCtxMem
    change cell64 _ _ _ at hv0 hv1 hv2
    have h12 := sep_iff.mpr ⟨m1, m2, hu1, hd1, hv1, hv2⟩
    have h012 := sep_iff.mpr ⟨m0, m12, hu0, hd0, hv0, h12⟩; fperm h012
  obtain ⟨h0L, n0L, p0L, hmLctx41⟩ := hmLctxCells
  obtain ⟨Ql, hQl, hkL⟩ := h41
  have hQlC : Γc "lk_lctx_init" [i64, i64] [] (st + 168#64, pool, ()) m41 Ql
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)] at hQl
  have hLctxRun : Γc "lk_lctx_init" [i64, i64] [] (st + 168#64, pool, ()) m41
      (fun _ m42 => (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mRest41) m42)
      (fun _ _ _ _ => False) :=
    hLctx _ _ _ _ ⟨h0L, n0L, p0L, Eq mRest41, hmLctx41, fun _ hm => hm⟩
  refine ⟨fun r m42 => Ql r m42 ∧ (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mRest41) m42,
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQlC hLctxRun), fun r42 m42 ⟨hql, hm42⟩ => ?_⟩
  have h42 := hkL r42 m42 hql
  have hm42Full : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      region (st + 192#64) 16 ⋆
      (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ ed0.mem (H0, ext0) envRaw ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
       cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ Eq mT)) m42 := by
    have h0 := sep_mono_r (fun _ hx => hx ▸ hmRest41) hm42; fperm h0
  obtain ⟨mNgBase, mNgRest, hu42, hd42, hmNgBase, hmNgRest⟩ := sep_iff.mp (by fperm hm42Full :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region (st + 192#64) 16) ⋆
     (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ ed0.mem (H0, ext0) envRaw ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ Eq mT)) m42)
  have hFr42 : LkExtFramed (ext0.insert st stCap) (region (st + 192#64) 16 ⋆ Eq mNgRest) := by
    intro q c hq mx hmx
    obtain ⟨_, mR, huR, _, _, rfl⟩ := sep_iff.mp hmx
    rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
    by_cases hqs : q = st
    · subst hqs
      obtain ⟨_, mRestT, huT, _, rfl, _⟩ := sep_iff.mp (by fperm hmNgRest : (Eq mT ⋆ _) mNgRest)
      rw [← huT, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hStInT
    · rw [AllocMap.insert_ne _ hqs] at hq
      obtain ⟨m0F, mRestF, huF, _, hm0F, _⟩ := sep_iff.mp (by fperm hmNgRest :
        ((td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) ⋆ _) mNgRest)
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (hFr0 q c hq m0F (by fperm hm0F))
  obtain ⟨Qn, hQn, hkN⟩ := h42
  have hQnC : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Qn
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)] at hQn
  have hNgRun : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => r.1 ≠ 0#32 →
        loadVal m43 i64 (st + 16#64) = some envRaw ∧
        ∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
          f0S1EntryReadyAt budSub env lkenv rt pool st lps' m43)
      (fun _ _ _ _ => False) :=
    hNgen _ _ _ _ ⟨H0, ext0.insert st stCap, bagAdd td0.bag (bagAdd ed0.bag R0), Eq mNgRest,
      hInv0, hFr42,
      sep_iff.mpr ⟨mNgBase, mNgRest, hu42, hd42, hmNgBase, rfl⟩ |> fun hx => by fperm hx,
      fun _ _ _ _ _ hne => absurd rfl hne,
      fun pfx _ H' m43 hSub hInv' _ hm43 _ => by
        have h0 := sep_mono_r (fun _ hx => hx ▸ hmNgRest) (by fperm hm43 :
          ((LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
            sfNameGenMem (st + 192#64) pfx 0#64) ⋆ Eq mNgRest) m43)
        refine ⟨loadVal_cell64 (by fperm h0 : (cell64 (st + 16#64) envRaw ⋆ _) m43),
          fun lps' np' lkIt' hDecl envRaw' stRaw' H ext ed td R1 R2 R3 hCells hLh hEnv hTc hEd
              hTd => ?_⟩
        have hEqEnv : envRaw' = envRaw := Option.some.inj
          ((loadVal_cell64 (by fperm hCells)).symm.trans
            (loadVal_cell64 (by fperm h0 : (cell64 (st + 16#64) envRaw ⋆ _) m43)))
        have hEqSt : stRaw' = stRaw := Option.some.inj
          ((loadVal_cell64 (by fperm hCells)).symm.trans
            (loadVal_cell64 (by fperm h0 : (cell64 (st + 4912#64) stRaw ⋆ _) m43)))
        subst envRaw'; subst stRaw'
        have hLh' : LkLiveHeapInv rt H' m43 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm h0) hInv'.1.2.2.2.2.2.1
        have hEnv' : sfSafeEnvInv (H', ext0.insert st stCap) envRaw ed0 :=
          sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv0
            (lkDecodePreservesOn_of_heapLeOn (fun q o _ hq => hSub q o trivial hq)
              (fun p c _ hp => hExtIns p c hp)) hInv'.1.1
        have hTc' : sfSafeTcInv (H', ext0.insert st stCap) stRaw envRaw td0 :=
          sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc0
            (lkDecodePreservesOn_of_heapLeOn (fun q o _ hq => hSub q o trivial hq)
              (fun p c _ hp => hExtIns p c hp))
        have ⟨R_e0, hEd0'⟩ : ∃ R, (ed0.mem (H', ext0.insert st stCap) envRaw ⋆ R) m43 := by
          have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H0) (HB := H'))
            (by fperm h0 : (ed0.mem (H0, ext0) envRaw ⋆ _) m43)
          exact ⟨_, sep_mono (fun _ h => by
            unfold LkDecodeEnvData.mem at h ⊢
            by_cases hes : ed0.es = 0#64
            · rw [ite_eq_left hes] at h ⊢; exact h
            · rw [ite_eq_right hes] at h ⊢
              cases htok : ed0.tokEs with
              | none => simp only [htok] at h ⊢
              | some c =>
                simp only [htok] at h ⊢
                exact ⟨h.1, ⟨hExtIns _ _ h.2.1.1, h.2.1.2⟩, h.2.2⟩)
            h1⟩
        have ⟨R_t0, hTd0'⟩ :
            ∃ R, (td0.mem (H', ext0.insert st stCap) stRaw rt pool envRaw ⋆ R) m43 :=
          ⟨_, sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H') (extB := ext0.insert st stCap)
            (fun q c _ hq => hExtIns q c hq))
            (by fperm h0 : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m43)⟩
        have hCache' : v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed0 H' td0 := by
          rcases hCache0 lps' np' lkIt' hDecl with hStale | ⟨pfx0, hPfx0, hVal0⟩
          · exact Or.inl hStale
          · refine Or.inr ⟨pfx0, liveNameIn_mono_on (S := HeapReach H0 (rcSupp td0.bag))
              (fun q o _ hq => hSub q o trivial hq) (heapClosed_reach H0 _)
              (TwoZoneReach.root (by
                simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega))
              hPfx0, fun us hlen hok => v2IndTcEng_cachesValidB_monoOn hTc0 hInv'.1.1
              (fun q o _ hq => hSub q o trivial hq) (hVal0 us hlen hok)⟩
        obtain ⟨pfx0, hPfx0, hNg0⟩ := hNgOk0
        have hPfx0' : LiveNameIn H' td0.ngPfx pfx0 :=
          liveNameIn_mono_on (S := HeapReach H0 (rcSupp td0.bag))
            (fun q o _ hq => hSub q o trivial hq) (heapClosed_reach H0 _)
            (TwoZoneReach.root (by
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega))
            hPfx0
        obtain ⟨hNgPfxEq, hNgIdxEq, _, _, _, _, _, _, _⟩ := s1b_sameMem_td_eq hTc' hTc hTd0' hTd
        obtain ⟨pfx2, _, hPfx2⟩ := hTc.2.2.1
        have hPfxEq : pfx0 = pfx2 :=
          v2ObsWire_liveHeapInv_name_det hLh' hLh hPfx0' (hNgPfxEq ▸ hPfx2)
        exact ⟨s1b_s1CacheReady_transfer hLh' hLh hEnv' hEnv hTc' hTc hEd0' hEd hTd0' hTd hCache',
          pfx2, hPfx2, hPfxEq ▸ hNgIdxEq ▸ hNg0⟩⟩
  refine ⟨fun r m43 => Qn r m43 ∧ (r.1 ≠ 0#32 →
      loadVal m43 i64 (st + 16#64) = some envRaw ∧
      ∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
        f0S1EntryReadyAt budSub env lkenv rt pool st lps' m43),
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQnC hNgRun), fun ⟨ok, ()⟩ m43 ⟨hqn, hld43⟩ => ?_⟩
  have h43 := hkN (ok, ()) m43 hqn; dsimp only at h43 ⊢
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0] at h43 ⊢
    obtain ⟨Qa, hQa, hka⟩ := h43
    exact ⟨Qa, hNe (by decide) hQa, fun r44 m44 hqa =>
      let ⟨Qb, hQb, hkb⟩ := hka r44 m44 hqa; ⟨Qb, hNe (by decide) hQb, hkb⟩⟩
  · rw [ite_eq_right hok0] at h43 ⊢
    have ⟨hEnv43, hRdy43⟩ := hld43 hok0
    exact s1b_pipeLift_s1Hdr hEnv43 hRdy43 h43

public theorem f0_header_lift_s1Ready {Γc : Env} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsHeaderCallees Γc)
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hS1Ready0 : ∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
      (cell64 tcCtx stRaw ⋆ R_c) m →
      LkLiveHeapInv rt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
      sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
      (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ R_t) m →
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
        v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed0 H0 td0) ∧
      ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat)
    (hPre : v2AdAddInductiveSpec (lcp_exposeEnv Γc rt pool)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec
      (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw declV)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False) := by
  let Γe := lcp_exposeEnv Γc rt pool
  let Γ' := f0_s1HdrEnv Γe budSub env lkenv rt pool envRaw declV
  obtain ⟨hMono, hConj, _, _, _, _, _, _, _, _, _, _, _, _, hMal, hLctx, hNgen⟩ := hCal
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    _, _, _, _, _, hEnv0, hTc0, _, _, _, _, _, _, hInv0, _, hFr0, hm0, _, _⟩ := hEntry
  have hLh0 : LkLiveHeapInv rt H0 m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
  have ⟨hCache0, hNgOk0⟩ := hS1Ready0 stRaw H0 ext0 ed0 td0 _ _ _
    (by unfold sfCtxMem at hm0; fperm hm0) hLh0 hEnv0 hTc0 (by fperm hm0) (by fperm hm0)
  have hNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {mx Qx Xx},
      f ≠ "lk_v2_ind_check_type" → Γe f as bs xs mx Qx Xx → Γ' f as bs xs mx Qx Xx :=
    fun hne h => by dsimp only [Γ', f0_s1HdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  have hRo : ∀ {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {mx : Mem 64}
      {k1 k2 : Val b → Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_rec" → f ≠ "lk_env_update_clean_induct_block" →
      f ≠ "lk_v2_ind_destroy" → lcp_roFn f = true → f ≠ "lk_v2_ind_check_type" →
      v2Call1 Γe f as b xs k1 mx → (∀ r, k1 r mx → k2 r mx) → v2Call1 Γ' f as b xs k2 mx := by
    intro f as b xs mx k1 k2 h1 h2 h3 h4 h5 ⟨Q0, hQ0, hk0⟩ hK
    dsimp only [Γe, lcp_exposeEnv] at hQ0
    rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
      dite_eq_right (fun hc => h3 hc.1), ite_eq_left h4] at hQ0
    refine ⟨fun r m' => m' = mx ∧ Q0 r m', hNe h5 (by
      dsimp only [Γe, lcp_exposeEnv]
      rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
        dite_eq_right (fun hc => h3 hc.1), ite_eq_left h4]
      exact hMono _ _ _ _ _ _ _ _ (fun _ _ ⟨hm, hq⟩ => ⟨hm, hm, hq⟩) hQ0),
      fun r m' ⟨hmEq, hq⟩ => by cases hmEq; exact hK r.1 (hk0 r mx hq)⟩
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  by_cases hnn : tcCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hnn] at hPre ⊢; exact hPre
  rw [ite_eq_right hnn] at hPre ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) hPre fun scD h1 => ?_
  by_cases hsc : scD ≠ 0#32; · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h1 fun dk h2 => ?_
  by_cases hdk : dk ≠ 6#32; · rw [ite_eq_left hdk] at h2 ⊢; exact h2
  rw [ite_eq_right hdk] at h2 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h2 fun iu h3 => ?_
  by_cases hiu : iu ≠ 0#32; · rw [ite_eq_left hiu] at h3 ⊢; exact h3
  rw [ite_eq_right hiu] at h3 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h3 fun npb h4 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h4 fun scN h5 => ?_
  by_cases hscN : scN = 0#32; · rw [ite_eq_left hscN] at h5 ⊢; exact h5
  rw [ite_eq_right hscN] at h5 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h5 fun tys h6 => ?_
  by_cases hnpU : (16#64 : BitVec 64).ult (npb >>> 1) = true
  · rw [ite_eq_left hnpU] at h6 ⊢; exact h6
  rw [ite_eq_right hnpU] at h6 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h6 fun scT h7 => ?_
  by_cases hscT : scT ≠ 0#32; · rw [ite_eq_left hscT] at h7 ⊢; exact h7
  rw [ite_eq_right hscT] at h7 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h7 fun tl h8 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h8 fun scTl h9 => ?_
  by_cases hscTl : scTl = 0#32; · rw [ite_eq_left hscTl] at h9 ⊢; exact h9
  rw [ite_eq_right hscTl] at h9 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h9 fun lpsP h10 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h10 fun drc h11 => ?_
  by_cases hdrc : drc ≠ 0#32; · rw [ite_eq_left hdrc] at h11 ⊢; exact h11
  rw [ite_eq_right hdrc] at h11 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h11 fun itP h12 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h12 fun ctP h13 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h13 fun ncP h14 => ?_
  by_cases hncU : (64#64 : BitVec 64).ult ncP = true
  · rw [ite_eq_left hncU] at h14 ⊢; exact h14
  rw [ite_eq_right hncU] at h14 ⊢
  obtain ⟨pst, Fpst, hmPst, h15⟩ := h14; refine ⟨pst, Fpst, hmPst, ?_⟩
  by_cases hpst : pst = 0#64; · rw [ite_eq_left hpst] at h15 ⊢; exact h15
  rw [ite_eq_right hpst] at h15 ⊢
  obtain ⟨Qmal, hQmal, hkMal⟩ := h15
  have hQmalC : Γc "c0_mheap_malloc" [i64, i64] [i64] (rt, 4952#64, ()) m Qmal
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)]
      at hQmal
  have hMalRun : Γc "c0_mheap_malloc" [i64, i64] [i64] (rt, 4952#64, ()) m
      (fun r m16 => r.1 = 0#64 ∨
        ∃ stCap, r.1 ≠ 0#64 ∧ 4952 ≤ stCap ∧ r.1.toNat + stCap < 2 ^ 64 ∧
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert r.1 stCap) ⋆
           region r.1 stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
           (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
            sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
            (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m16)
      (fun _ _ _ _ => False) :=
    hMal _ _ _ _ (lkTwoZoneExt_malloc_buf (by fperm hm0) fun st mx hres => by
      rcases hres with ⟨rfl, _⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, _, _, hmx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨cap, hne, hsz, hfit, by fperm hmx⟩)
  refine ⟨fun r m16 => Qmal r m16 ∧ (r.1 = 0#64 ∨
      ∃ stCap, r.1 ≠ 0#64 ∧ 4952 ≤ stCap ∧ r.1.toNat + stCap < 2 ^ 64 ∧
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert r.1 stCap) ⋆
         region r.1 stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
         (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m16),
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQmalC hMalRun), fun r16 m16 ⟨hqm, hmal⟩ => ?_⟩
  rcases r16 with ⟨st, ⟨⟩⟩
  have h16 := hkMal (st, ()) m16 hqm; dsimp only at h16 hmal ⊢
  by_cases hst0 : st = 0#64; · rw [ite_eq_left hst0] at h16 ⊢; exact h16
  rw [ite_eq_right hst0] at h16 ⊢
  rcases hmal with rfl | ⟨stCap, _, hcap4952, hstFit, hm16⟩; · exact absurd rfl hst0
  rw [region_split_at (p := st) (a := 168) (b := stCap) (by omega) (by omega),
    region_split_at (p := st + 168#64) (a := 24) (b := stCap - 168) (by omega) (by omega),
    region_split_at (p := st + 168#64 + 24#64) (a := 16) (b := stCap - 168 - 24)
      (by omega) (by omega)] at hm16
  have h192 : st + 168#64 + 24#64 = st + 192#64 :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
  have h208 : st + 192#64 + 16#64 = st + 208#64 :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
  have hsub : stCap - 168 - 24 - 16 = stCap - 208 := by omega
  rw [h192, h208, hsub] at hm16
  obtain ⟨mKeep, mWr, huK, hdK, hmKeep, hmWr⟩ := sep_iff.mp (by fperm hm16 :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
     (region st 168 ⋆ region (st + 208#64) (stCap - 208))) m16)
  obtain ⟨mLo, mHi, huW, _, hmLo, hmHi⟩ := sep_iff.mp hmWr
  have hInReg : ∀ {a : BitVec 64} {n : Nat} {mR : Mem 64} (_hn : n < 2 ^ 64), region a n mR →
      ∀ j < n, a + BitVec.ofNat 64 j ∈ mR := by
    intro a n mR hn ⟨bs, hlen, hmR⟩ j hj
    rw [hmR, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
    have ha := a.isLt
    have hsubA : (a + BitVec.ofNat 64 j - a).toNat = j := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [hsubA]; simp [hlen, hj]
  have hLoD : ∀ (off w : Nat), off + w ≤ 168 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hle p hp i hi heq
    have hIn : p ∈ mLo := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i = st + BitVec.ofNat 64 (off + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmLo (off + i) (by omega)
    have hInR : p ∈ mWr := by
      rw [← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hIn
    have h0 := congrArg (fun mp => p ∈ mp) hdK
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hInR] at h0
  have hHiD : ∀ (off w : Nat), 208 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq
    have hIn : p ∈ mHi := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          st + 208#64 + BitVec.ofNat 64 (off - 208 + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmHi (off - 208 + i) (by omega)
    have hInR : p ∈ mWr := by
      rw [← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hIn
    have h0 := congrArg (fun mp => p ∈ mp) hdK
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hInR] at h0
  let mEnvCell : Mem 64 := (scalarToBytes i64 envRaw).At (st + 16#64)
  let mStCell : Mem 64 := (scalarToBytes i64 stRaw).At (st + 4912#64)
  have hCellDisj : ∀ (baseOff off w : Nat) (v0 : BitVec 64),
      baseOff + 8 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ (scalarToBytes i64 v0).At (st + BitVec.ofNat 64 baseOff) →
      ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro baseOff off w v0 hlo hhi p hp i hi heq
    rw [mem_At_iff, scalarToBytes_length] at hp
    obtain ⟨j, hj, rfl⟩ := hp; change j < 8 at hj
    have h2 : ((st + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 j) -
        (st + BitVec.ofNat 64 baseOff)).toNat = j := by
      have : st + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 j - (st + BitVec.ofNat 64 baseOff) =
          BitVec.ofNat 64 j := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 : ((st + BitVec.ofNat 64 off + BitVec.ofNat 64 i) -
        (st + BitVec.ofNat 64 baseOff)).toNat = off + i - baseOff := by
      have hSub : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (st + BitVec.ofNat 64 baseOff) =
          BitVec.ofNat 64 (off + i - baseOff) := by
        have h1 : BitVec.ofNat 64 off + BitVec.ofNat 64 i =
            BitVec.ofNat 64 baseOff + BitVec.ofNat 64 (off + i - baseOff) :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
        bv_omega
      rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at h2; omega
  have hSub16 : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m16[p]? = some b := by
    intro p b hp
    have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
    have hnr : p ∉ mWr := fun hpr => by
      have hi : p ∈ mKeep.inter mWr := ExtHashMap.mem_inter_iff.mpr ⟨hpm, hpr⟩
      rw [hdK] at hi; exact absurd hi (by simp)
    rw [← huK, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hnr, Option.none_or, hp]
  have hRd : ∀ {a : BitVec 64} {mx : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, Fr, hm, hk⟩ hK => ⟨v, Fr, hm, hK v hk⟩
  have hStep64 : ∀ {off : Nat} {v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      24 ≤ off → (off + 8 ≤ 168 ∨ (208 ≤ off ∧ off + 8 ≤ 4952)) →
      (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr64 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun hlo hRng hD hS hE hw hk =>
      s1b_wr_k2 (t := i64) hD hS hE (hRng.elim (hLoD _ 8) fun ⟨a, b⟩ => hHiD _ 8 a b)
        (hCellDisj 16 _ 8 envRaw hlo (by omega)) hw hk
  have hStep32 : ∀ {off : Nat} {v : BitVec 32} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      24 ≤ off → (off + 4 ≤ 168 ∨ (208 ≤ off ∧ off + 4 ≤ 4952)) →
      (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr32 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr32 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun hlo hRng hD hS hE hw hk =>
      s1b_wr_k2 (t := i32) hD hS hE (hRng.elim (hLoD _ 4) fun ⟨a, b⟩ => hHiD _ 4 a b)
        (hCellDisj 16 _ 4 envRaw hlo (by omega)) hw hk
  unfold v2AdInitFields at h16 ⊢
  refine s1b_wr_keep_eq (t := i64) hSub16
    (fun p hp i hi h => hLoD 0 8 (by omega) p hp i hi (by simpa using h)) h16
    fun _ hD1 hS _ h => ?_
  refine s1b_wr_keep_eq (t := i64) hS (hLoD 8 8 (by omega)) h fun _ hD2 hS _ h => ?_
  refine s1b_wr_keep_eq (t := i64) hS (hLoD 16 8 (by omega)) h fun _ hD3 hS hE h => ?_
  have hD : ∀ p, p ∈ _ ↔ p ∈ m16 := fun p => (hD3 p).trans ((hD2 p).trans (hD1 p))
  refine hRd h fun _ h =>
    hStep64 (off := 24) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRd h fun _ h =>
    hStep64 (off := 32) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 40) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 48) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 56) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ h => ?_
  refine hStep64 (off := 64) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ h => ?_
  refine hStep64 (off := 72) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 80) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 88) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 96) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 104) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 112) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 120) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 128) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 136) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 140) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 144) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 148) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 152) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 156) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 160) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 164) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  unfold v2AdInitTail at h ⊢
  have hHi64 : ∀ {off : Nat} {v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      208 ≤ off → off + 8 ≤ 4952 → (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr64 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun h1 h2 => hStep64 (by omega) (Or.inr ⟨h1, h2⟩)
  refine hHi64 (off := 208) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 216) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 224) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 232) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 240) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 248) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 256) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 264) (by omega) (by omega) hD hS hE h fun m34 hD hS hE h => ?_
  -- Reading `tcCtx + 0` yields `stRaw` from `sfCtxMem tcCtx stRaw ...` inside `mKeep`!
  have hKeep34 := s1b_sep_of_subMem hmKeep hS
  refine v2Obs_rd64_step (by unfold sfCtxMem at hKeep34; fperm hKeep34 :
    (cell64 tcCtx stRaw ⋆ _) m34) h fun h => ?_
  -- Write `stRaw` to `st + 4912#64`, capturing `mStCell` while keeping `mKeep.union mEnvCell`!
  have hDisjKE : mKeep.inter mEnvCell = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hpK, hpE⟩; dsimp only [mEnvCell] at hpE
    rw [mem_At_iff, scalarToBytes_length] at hpE
    obtain ⟨i, hi, rfl⟩ := hpE; exact hLoD 16 8 (by omega) _ hpK i hi rfl
  refine s1b_wr_keep_eq (t := i64) (mKeep := mKeep.union mEnvCell)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases he : mEnvCell[p]? with
      | some b' => rw [he, Option.some_or] at hp; cases hp; exact hE p b he
      | none => rw [he, Option.none_or] at hp; exact hS p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h1 => hHiD 4912 8 (by omega) (by omega) p h1 i hi)
        (fun h2 => hCellDisj 16 4912 8 envRaw (by omega) (by omega) p h2 i hi)) h
    fun m35 hD35 hKE35 hSt35 h => ?_
  have hD' : ∀ p, p ∈ m35 ↔ p ∈ m16 := fun p => (hD35 p).trans (hD p)
  have hS' : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m35[p]? = some b :=
    fun p b hp => by
      have hne : p ∉ mEnvCell := fun h2 => by
        have hi : p ∈ mKeep.inter mEnvCell :=
          ExtHashMap.mem_inter_iff.mpr ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp]), h2⟩
        rw [hDisjKE] at hi; exact absurd hi (by simp)
      exact hKE35 p b (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hne, Option.none_or, hp])
  have hE' : ∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m35[p]? = some b :=
    fun p b hp =>
      hKE35 p b (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])
  let mBoth := mEnvCell.union mStCell
  have hDisjES : mEnvCell.inter mStCell = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨h1, h2⟩; dsimp only [mStCell] at h2
    rw [mem_At_iff, scalarToBytes_length] at h2
    obtain ⟨i, hi, rfl⟩ := h2; exact hCellDisj 16 4912 8 envRaw (by omega) (by omega) _ h1 i hi rfl
  have hB35 : ∀ (p : BitVec 64) (b : UInt8), mBoth[p]? = some b → m35[p]? = some b :=
    fun p b hp => by
    dsimp only [mBoth] at hp; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
    cases hs : mStCell[p]? with
    | some b' => rw [hs, Option.some_or] at hp; cases hp; exact hSt35 p b hs
    | none => rw [hs, Option.none_or] at hp; exact hE' p b hp
  have hTail64 : ∀ {off : Nat} {v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      4920 ≤ off → off + 8 ≤ 4952 → (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mBoth[p]? = some b → mx[p]? = some b) →
      v2Wr64 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mBoth[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun hlo hhi hDm hSm hBm hw hk =>
      s1b_wr_k2 (t := i64) hDm hSm hBm (hHiD _ 8 (by omega) hhi) (fun p hp i hi => by
        dsimp only [mBoth] at hp; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
        exact hp.elim (fun h1 => hCellDisj 16 _ 8 envRaw (by omega) hhi p h1 i hi)
          (fun h2 => hCellDisj 4912 _ 8 stRaw (by omega) hhi p h2 i hi)) hw hk
  have hTail32 : ∀ {off : Nat} {v : BitVec 32} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      4920 ≤ off → off + 4 ≤ 4952 → (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mBoth[p]? = some b → mx[p]? = some b) →
      v2Wr32 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mBoth[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr32 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun hlo hhi hDm hSm hBm hw hk =>
      s1b_wr_k2 (t := i32) hDm hSm hBm (hHiD _ 4 (by omega) hhi) (fun p hp i hi => by
        dsimp only [mBoth] at hp; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
        exact hp.elim (fun h1 => hCellDisj 16 _ 4 envRaw (by omega) hhi p h1 i hi)
          (fun h2 => hCellDisj 4912 _ 4 stRaw (by omega) hhi p h2 i hi)) hw hk
  refine hTail64 (off := 4920) (by decide) (by decide) hD' hS' hB35 h fun _ hD hS hB h => ?_
  refine hTail64 (off := 4928) (by decide) (by decide) hD hS hB h fun _ hD hS hB h => ?_
  refine hTail64 (off := 4936) (by decide) (by decide) hD hS hB h fun _ hD hS hB h => ?_
  refine hTail32 (off := 4944) (by decide) (by decide) hD hS hB h fun _ hD hS hB h => ?_
  refine hTail32 (off := 4948) (by decide) (by decide) hD hS hB h fun m41 hD41 hS41 hB41 h41 => ?_
  have hDisjKB : mKeep.inter mBoth = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hpK, hpB⟩; dsimp only [mBoth] at hpB
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hpB
    rcases hpB with h1 | h2
    · have hi : p ∈ mKeep.inter mEnvCell := ExtHashMap.mem_inter_iff.mpr ⟨hpK, h1⟩
      rw [hDisjKE] at hi; exact absurd hi (by simp)
    · dsimp only [mStCell] at h2; rw [mem_At_iff, scalarToBytes_length] at h2
      obtain ⟨i, hi, rfl⟩ := h2; exact hHiD 4912 8 (by omega) (by omega) _ hpK i hi rfl
  have hStIn41 : st ∈ m41 := (hD41 st).mpr (by
    rw [← huK, ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ← huW, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inr (Or.inl (by simpa using hInReg (by omega) hmLo 0 (by omega))))
  have hStNotK : st ∉ mKeep := fun h => hLoD 0 8 (by omega) st h 0 (by omega) (by simp)
  have hExtIns : ∀ q c, ext0 q = some c → (ext0.insert st stCap) q = some c := fun q c hq => by
    have hne : q ≠ st := fun hEq => by
      rw [hEq] at hq
      obtain ⟨m0F, mRestF, huF, _, hm0F, _⟩ := sep_iff.mp (by fperm hmKeep :
        ((td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) ⋆ _) mKeep)
      have hIn : st ∈ mKeep := by
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (hFr0 st c hq m0F (by fperm hm0F))
      exact hStNotK hIn
    rwa [AllocMap.insert_ne _ hne]
  have hStNotB : st ∉ mBoth := fun h => by
    dsimp only [mBoth] at h; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at h
    have h0 : ∀ (off : Nat) (v0 : BitVec 64), 0 < off → off + 8 ≤ 4952 →
        st ∉ (scalarToBytes i64 v0).At (st + BitVec.ofNat 64 off) := fun off v0 hpos hhi hM => by
      rw [mem_At_iff, scalarToBytes_length] at hM; obtain ⟨i, hi, heq⟩ := hM; change i < 8 at hi
      have hSub :
          st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - st = BitVec.ofNat 64 (off + i) := by
        have h1 : BitVec.ofNat 64 off + BitVec.ofNat 64 i = BitVec.ofNat 64 (off + i) :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
        bv_omega
      have hc := congrArg (fun x => (x - st).toNat) heq
      rw [hSub, BitVec.sub_self, BitVec.toNat_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hc; omega
    exact h.elim (h0 16 envRaw (by omega) (by omega)) (h0 4912 stRaw (by omega) (by omega))
  have hKB := s1b_sep_of_subMem (m := m41) (P := Eq (mKeep.union mBoth))
    (mP := mKeep.union mBoth) rfl (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases hb : mBoth[p]? with
      | some b' => rw [hb, Option.some_or] at hp; cases hp; exact hB41 p b hb
      | none => rw [hb, Option.none_or] at hp; exact hS41 p b hp)
  obtain ⟨_, mT, huU, hdU, rfl, _⟩ := sep_iff.mp hKB
  have hStInT : st ∈ mT := by
    rw [← huU, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hStIn41
    rcases hStIn41 with (h | h) | h
    · exact absurd h hStNotK
    · exact absurd h hStNotB
    · exact h
  have hm41Split : ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ Eq mT)) m41 := by
    have hBoth : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw) mBoth :=
      sep_iff.mpr ⟨mEnvCell, mStCell, rfl, hDisjES, rfl, rfl⟩
    have hA := sep_iff.mpr ⟨mKeep, mBoth, rfl, hDisjKB, hmKeep, hBoth⟩
    have hB := sep_iff.mpr ⟨mKeep.union mBoth, mT, huU, hdU, hA, rfl⟩
    fperm hB
  exact s1b_header_lift_lctx_ngen hConj hLctx hNgen hEnv0 hTc0 hInv0
    (fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only; fperm hmx)) hCache0 hNgOk0
    hExtIns hStInT hm41Split h41

/-! ## 3. Stage-2 Frame Preservation & Pure-Chain → `f0Stage3ParChainOk` Bridge -/

private theorem s1b_liveParChain_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H S) H H') :
    ∀ {lh : BitVec 64} {lctxN : List (BitVec 64)} {fids : List LkName} {doms : List LkExpr},
      (lh ≠ 1#64 → HeapReach H S lh) →
      f0LiveParChainExact H lh lctxN fids doms →
      f0LiveParChainExact H' lh lctxN fids doms
  | _, [], [], [], _, h => h
  | _, p :: ps, fid :: fids, domE :: doms, hR,
    ⟨hEq, dp, np, ip, fp, up, tp, idx, un, bi, hcP, hcD, hIdx, hFp, hUp, hTp, htl⟩ => by
    subst hEq
    have hRp : HeapReach H S p := hR (fun h1 => by rw [h1] at hcP; exact absurd hcP.2.1 (by decide))
    have eD := (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)).1
    have eN := (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 1) (by simp) (by simp)).1
    have eI := (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 0) (by simp) (by simp)).1
    have eF := (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 1) (by simp) (by simp)).1
    have eU := (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 2) (by simp) (by simp)).1
    have eT := (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 3) (by simp) (by simp)).1
    have hRd := TwoZoneReach.step hRp eD
    exact ⟨rfl, dp, np, ip, fp, up, tp, idx, un, bi,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRp hcP,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRd hcD,
      liveNatIn_mono_on hle (TwoZoneReach.step hRd eI) hIdx,
      liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hRd eF) hFp,
      liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hRd eU) hUp,
      liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hRd eT) hTp,
      s1b_liveParChain_mono hle (fun _ => TwoZoneReach.step hRp eN) htl⟩
  | _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, [], _, h | _, [], _ :: _, _, _, h
  | _, [], [], _ :: _, _, h => False.elim h

private theorem s1b_liveParChain_sameMem {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m) :
    ∀ {lh : BitVec 64} {lctxN1 lctxN2 : List (BitVec 64)} {fids : List LkName} {doms : List LkExpr},
      LiveLctxChainMemSafe H1 lctxN1 lh → LiveLctxChainMemSafe H2 lctxN2 lh →
      f0LiveParChainExact H1 lh lctxN1 fids doms →
      lctxN1 = lctxN2 ∧ f0LiveParChainExact H2 lh lctxN2 fids doms := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := s1b_liveHeap_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := s1b_liveHeap_ro hLh2
  intro lh lctxN1 lctxN2 fids doms hLc1 hLc2 hEx1
  induction hLc1 generalizing lctxN2 fids doms with
  | nil =>
    cases hLc2 with
    | nil =>
      cases fids <;> cases doms <;> first | exact ⟨rfl, hEx1⟩ | exact False.elim hEx1
    | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
  | @cons p dp1 np1 rest1 _ _ hc1 _ htl1 ih =>
    cases hLc2 with
    | nil => exact absurd hc1.2.1 (by decide)
    | @cons _ dp2 np2 rest2 _ _ hc2 hent2 htl2 =>
      cases fids with
      | nil => cases hEx1
      | cons fid fids =>
        cases doms with
        | nil => cases hEx1
        | cons domE doms =>
          obtain ⟨_, dpA, npA, ipA, fpA, upA, tpA, idxA, unA, biA, hcP1, hcD1, hIdx1, hFp1, hUp1,
            hTp1, hRest1⟩ := hEx1
          have ⟨_, hOs1, hScP⟩ :=
            UnivV2SoundStepLeafCloseDet.sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcP1 hc2
          injection hOs1 with hdpE h1; injection h1 with hnpE _
          have ⟨_, hOs1', _⟩ :=
            UnivV2SoundStepLeafCloseDet.sameMem_ctor_eq hRo1 hRo1 hm1 hm1 hc1 hcP1
          injection hOs1' with hdpE' h1'; injection h1' with hnpE' _
          subst hdpE; subst hnpE; subst hdpE'; subst hnpE'
          rcases hent2 with
            ⟨ip2, fp2, up2, tp2, idx2, un2, ty2, bi2, hcD2, hIdx2, hFp2, hUp2, hTp2⟩ |
            ⟨_, _, _, _, _, _, _, _, _, hcD2, _, _, _, _, _⟩
          · have ⟨_, hOsD, hScD⟩ :=
              UnivV2SoundStepLeafCloseDet.sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2
            injection hOsD with hipE h2; injection h2 with hfpE h3; injection h3 with hupE h4
            injection h4 with htpE _; subst hipE; subst hfpE; subst hupE; subst htpE
            have hfEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hFp1 hFp2
            have huEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hUp1 hUp2
            have htEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 hTp1 hTp2
            have hiEq := UnivV2SoundStepLeafCloseDet.sameMem_nat_det hRo1 hRo2 hm1 hm2 hIdx1 hIdx2
            subst hfEq; subst huEq; subst htEq; subst hiEq
            have ⟨hTlEq, hTlEx⟩ := ih htl2 hRest1
            exact ⟨congrArg (p :: ·) hTlEq, rfl, dp1, np1, ipA, fpA, upA, tpA, idxA, unA, biA,
              (hScP rfl).symm ▸ hc2, (hScD rfl).symm ▸ hcD2, hIdx2, hFp2, hUp2, hTp2, hTlEx⟩
          · exact absurd
              (UnivV2SoundStepLeafCloseDet.sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2).1
              (by decide)

public theorem f0_s2_preserves_pureParChain {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop} {m1 : Mem 64}
    (hFlags : Γc.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hSt1 : V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hPure1 : f0S1PureParChain lps rt pool st m1) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m2) (fun _ _ _ _ => False) := by
  obtain ⟨hLpsNd, _, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', isNz, isImp0, isK0, hasPrj0, hasEta0,
    hasLE0, isRec0, tmpErr', par', ta, seen0, added0, idx0, min0, H1, ext1, ed1, td1, lctxN',
    pfxNm, uRes, parFids0, Δpar0, rest, F, h1⟩ := hSt1.1
  rcases h1 with ⟨_, _, _, _, _, hncEq, _, _, _, hparL, _, _, _, _, _, _, hFids0L, _, _, _,
    hLps1, hLpsR1, hIndT1, _, hIndNm1, hIndNmR1, _, _, hCtors1, hCtorsR1, _, _, _, _, _, _,
    hRl1, hRlR1, _, _, _, hParF1, _, _, _, _, _, hPre1, _, _⟩
  have hPre1_ := hPre1
  obtain ⟨_, _, _, _, hTc1, _, _, hLc1, hInv1, _, hFr1, hm1⟩ := hPre1_
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
  have hNp1 : loadVal m1 i64 (st + 48#64) = some nparams := by
    have hm1' : (cell64 (st + 48#64) nparams ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
         td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed1.mem (H1, ext1) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
         sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic' ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ cell64 (st + 216#64) nindices ⋆
         array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
           (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
            cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
            cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
            cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
            cell (t := i32) (st + 160#64) isRec0 ⋆
            v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1; fperm hm1
    exact loadVal_cell64 hm1'
  have hCells1 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh' ⋆
      cell64 (st + 200#64) ngIdx' ⋆ cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par' ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
       ed1.mem (H1, ext1) envRaw ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
       cell64 (st + 168#64 + 8#64) ln' ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
       cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
       cell64 (st + 4912#64 + 24#64) 128#64 ⋆ cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
       cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic' ⋆
       cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
         (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
          cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
          cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
          cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
          cell (t := i32) (st + 160#64) isRec0 ⋆
          v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m1 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem sfCtxMem
      at hm1
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hm1; fperm hm1
  have hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ ed1.mem (H1, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
         (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
           (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
             (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
              cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
              cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
              cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
              cell (t := i32) (st + 160#64) isRec0 ⋆
              v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))))
        m1 := by
    unfold v2IndTcSliceMem at hm1; fperm hm1
  obtain ⟨⟨tdPfx1, hTdPfx1, hNgOk1⟩, parFids, parDomEs, hLcLen, hNpLen, hDomLen, hLe16, hNd,
    hParDet1, hParRng, hDomProps, hExact1⟩ :=
    hPure1 envRaw stRaw nparams lh' ngIdx' H1 ext1 td1 lctxN' par' _ _ hNp1 hCells1 hLh1 hTc1
      hLc1 hTd1 hparL
  let Rall := bagAdd td1.bag (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh')
    (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)))
  have hLift : ∀ p, HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest))) p →
      HeapReach H1 (rcSupp Rall) p := fun _ =>
    heapReach_mono_roots fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
  let Frest := ed1.mem (H1, ext1) envRaw ⋆ td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    cell (t := i32) (st + 164#64) tmpErr' ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64
      0#32 0#32 ⋆ cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) nparams ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  have hEqMem : ∀ mx, (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H1 ext1 ed1 td1
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))) mx ↔
      (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors rl' 0#64 isNz isImp0
        isK0 hasPrj0 hasEta0 hasLE0 isRec0 nindices Frest) mx := fun mx => by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2CfSliceMem
    dsimp only [Frest]; constructor <;> intro h <;> fperm h
  refine hFlags (st, ()) m1 _ _ ⟨rt, pool, lparams, nparams, indType, indName, ctors, nctors, rl',
    isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, nindices, H1, ext1, Rall, lps, lkIt,
    lkIt.name, uRes, Frest, hLpsNd, hncEq, hLps1, hLift _ hLpsR1, hIndT1, hIndNm1,
    hLift _ hIndNmR1, hCtors1, hLift _ hCtorsR1, hRl1, hLift _ hRlR1, hInv1,
    fun q c hq mx hmx => hFr1 q c hq mx ((hEqMem mx).mpr hmx),
    sep_mono_r (fun mx hmx => (hEqMem mx).mp hmx) hm1,
    fun _ el2 isI2 isK2 hp2 he2 hl2 ir2 H2 m2 hSub12 hInv2 _ hm2 _ envRaw2 stRaw2 np2 lh2 ngIdx2 Hx
      extx tdx
        lctxNx parx R_c R_t hNp2 hCells2 hLhx hTcx hLcx hTdx hparxL => ?_⟩
  have hLe12 : LkHeapLeOn (HeapReach H1 (rcSupp Rall)) H1 H2 := hSub12
  have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
  have hC2 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 168#64) lh' ⋆ cell64 (st + 200#64) ngIdx' ⋆
      cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par' ⋆
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
       cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) rl' ⋆
       cell64 (st + 120#64) el2 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
       cell (t := i32) (st + 140#64) isI2 ⋆ cell (t := i32) (st + 144#64) isK2 ⋆
       cell (t := i32) (st + 148#64) hp2 ⋆ cell (t := i32) (st + 152#64) he2 ⋆
       cell (t := i32) (st + 156#64) hl2 ⋆ cell (t := i32) (st + 160#64) ir2 ⋆
       cell64 (st + 216#64) nindices ⋆ ed1.mem (H1, ext1) envRaw ⋆
       td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ cell64 (st + 168#64 + 8#64) ln' ⋆
       cell64 (st + 168#64 + 16#64) pool ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
       cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
       cell64 (st + 4912#64 + 24#64) 128#64 ⋆ cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
       cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆ cell64 (st + 104#64) ic' ⋆
       cell64 (st + 192#64) ngPfx ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆
       cell64 (st + 96#64) lv' ⋆ cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) nparams ⋆
       v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)) m2 := by
    unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2
    unfold sfLocalCtxMem sfNameGenMem sfCtxMem at hm2
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hm2; fperm hm2
  have hEq64 : ∀ {a v1 v2 : BitVec 64} {G1 G2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ G1) m2 → (cell64 a v2 ⋆ G2) m2 → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have he1 : envRaw2 = envRaw := hEq64 (by fperm hCells2) (by fperm hC2)
  have he2 : np2 = nparams := Option.some.inj (hNp2.symm.trans (loadVal_cell64 (by fperm hC2)))
  have he3 : lh2 = lh' := hEq64 (by fperm hCells2) (by fperm hC2)
  have he4 : ngIdx2 = ngIdx' := hEq64 (by fperm hCells2) (by fperm hC2)
  have he5 : stRaw2 = stRaw := hEq64 (by fperm hCells2) (by fperm hC2)
  subst envRaw2; subst np2; subst lh2; subst ngIdx2; subst stRaw2
  have hParEq : parx = par' := by
    have go : ∀ {a : BitVec 64} {xs ys : List (BitVec 64)} {G1 G2 : Mem 64 → Prop},
        xs.length = ys.length → (array64 a xs ⋆ G1) m2 → (array64 a ys ⋆ G2) m2 → xs = ys := by
      intro a xs; induction xs generalizing a with
      | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
      | cons x xs ih =>
        intro ys G1 G2 hl hx hy; cases ys with
        | nil => simp at hl
        | cons y ys =>
          unfold array64 at hx hy
          have hxy := hEq64 (by fperm hx) (by fperm hy); subst hxy
          exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
    exact go (by omega) (by fperm hCells2) (by fperm hC2)
  subst parx
  have hTd2Mem : (td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ _) m2 :=
    sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H2))
      (by unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2; fperm hm2)
  have hTc2 : sfSafeTcInv (H2, ext1) stRaw envRaw td1 :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
  obtain ⟨hNgPfxEq, hNgIdxEq, _, _, _, _, _, _, _⟩ := s1b_sameMem_td_eq hTc2 hTcx hTd2Mem hTdx
  have hTdPfx2 : LiveNameIn H2 td1.ngPfx tdPfx1 :=
    liveNameIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
      simp only [Rall, LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega))
      hTdPfx1
  obtain ⟨pfxX, _, hPfxX⟩ := hTcx.2.2.1
  have hPfxEq : tdPfx1 = pfxX :=
    v2ObsWire_liveHeapInv_name_det hLh2 hLhx hTdPfx2 (hNgPfxEq ▸ hPfxX)
  have hShR1 : lh' ≠ 1#64 → HeapReach H1 (rcSupp Rall) lh' :=
    pl_lctx_lh_reach hLc1 fun q hq => by simp only [Rall, bagAdd]; omega
  have hLc2 : LiveLctxChainMemSafe H2 lctxN' lh' := by
    cases hLc1 with
    | nil => exact .nil
    | cons hnin hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
        omega)) (.cons hnin hc hent htl)
  have hExact2 := s1b_liveParChain_mono hLe12 hShR1 hExact1
  have ⟨hLctxEq, hExactX⟩ := s1b_liveParChain_sameMem hLh2 hLhx hLc2 hLcx hExact2
  subst lctxNx
  refine ⟨⟨pfxX, hPfxX, hPfxEq ▸ hNgIdxEq ▸ hNgOk1⟩, parFids, parDomEs, hLcLen, hNpLen, hDomLen,
    hLe16, hNd, fun k hk hkl fid hFvX => ?_, hParRng, hDomProps, hExactX⟩
  obtain ⟨mObj2, _, hRo2, hmO2⟩ := s1b_liveHeap_ro hLh2
  obtain ⟨mObjX, _, hRoX, hmOX⟩ := s1b_liveHeap_ro hLhx
  have hK1 := (hParF1 k (by omega) hkl (by omega)).1
  have hEqFid : parFids0[k]'(by omega) = parFids[k]'hk := hParDet1 k hk hkl _ hK1
  have hParK2 : LiveExprIn H2 (par'[k]'hkl) (.fvar (parFids[k]'hk)) :=
    liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
      have hne : par'[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hK1).1
      have hPos : ∀ (n j : Nat) (xs : List (BitVec 64)) (_ : j < n) (hj : j < xs.length),
          xs[j]'hj ≠ 0#64 → 0 < v2BagOfArrPrefix n xs (xs[j]'hj) := by
        intro n; induction n with
        | zero => intro _ _ h; omega
        | succ n ihn =>
          intro j xs hj hjl hne0
          cases xs with
          | nil => simp at hjl
          | cons x tl =>
            unfold v2BagOfArrPrefix
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero] at hne0 ⊢
              simp only [bagAdd, v2BagOfOptPtr, hne0, ↓reduceIte, bagSingle]; omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hne0 ⊢
              simp only [bagAdd]
              have := ihn j' tl (by omega) (by simp at hjl; omega) hne0; omega
      have hp := hPos nparams.toNat k par' (by omega) hkl hne
      simp only [Rall, v2CtOwnedBag, rcSupp, bagAdd]; omega)) (hEqFid ▸ hK1)
  have hEqE := sameMem_expr_det hRoX hRo2 hmOX hmO2 hFvX hParK2
  injection hEqE

private theorem s1b_liveParChain_fvarTy_in {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLh : LkLiveHeapInv rt H m) :
    ∀ {lh : BitVec 64} {lctxN : List (BitVec 64)} {fids : List LkName} {doms : List LkExpr},
      f0LiveParChainExact H lh lctxN fids doms →
      ∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE →
        ∃ j, ∃ (hj : j < fids.length) (hjd : j < doms.length),
          id = fids[j]'hj ∧ tyE = doms[j]'hjd
  | _, [], [], [], _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, hmem, _⟩ => nomatch hmem
  | lh, p :: ps, fid :: fids, domE :: doms, h,
    id, tyE, ⟨q, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hmem, hcP0, hcD0, _, hFp0, _,
      hTp0⟩ => by
    obtain ⟨mObj, _, hRo, hmO⟩ := s1b_liveHeap_ro hLh
    obtain ⟨_, dp, np, ip, fp, up, tp, idx, un, bi, hcP, hcD, hIdx, hFp, hUp, hTp, htl⟩ := h
    have hDet : ∀ {a : BitVec 64} {t1 t2 os1 os2 sc1 sc2},
        LkTwoZoneCtor H LkPersistMap.empty a t1 os1 sc1 →
        LkTwoZoneCtor H LkPersistMap.empty a t2 os2 sc2 → os1 = os2 := fun ha hb => by
      rcases ha.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
      · rcases hb.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
        · cases h
      · cases h
    rcases List.mem_cons.mp hmem with rfl | htlM
    · have h1 := hDet hcP hcP0; injection h1 with hdp _; subst hdp
      have h2 := hDet hcD hcD0; injection h2 with _ h2a; injection h2a with hfp h2b
      injection h2b with _ h2c; injection h2c with htp _; subst hfp htp
      exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
        sameMem_name_det hRo hRo hmO hmO hFp0 hFp, sameMem_expr_det hRo hRo hmO hmO hTp0 hTp⟩
    · obtain ⟨j, hj, hjd, hId, hTy⟩ := s1b_liveParChain_fvarTy_in hLh htl id tyE
        ⟨q, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, htlM, hcP0, hcD0, ‹_›, hFp0, ‹_›, hTp0⟩
      exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.succ_lt_succ hjd, hId, hTy⟩
  | _, _ :: _, [], _, h, _, _, _ | _, _ :: _, _ :: _, [], h, _, _, _
  | _, [], _ :: _, _, h, _, _, _ | _, [], [], _ :: _, h, _, _, _ => False.elim h

public theorem f0_pureParChain_to_stage3ParChainOk
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool} {m2 : Mem 64}
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (h1Chk : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hNpLe : params.length ≤ 16)
    (hNpCell : loadVal m2 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length))
    (hPure : f0S1PureParChain lps rt pool st m2) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ envRaw stRaw lh ngIdx H2 ext2 td2 lctxN2 par parFids parDomEs R_c R_t,
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 200#64) ngIdx ⋆
       cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par ⋆ R_c) m2 →
      LkLiveHeapInv rt H2 m2 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
      LiveLctxChainMemSafe H2 lctxN2 lh →
      (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
      par.length = 16 → parFids.length = params.length → parDomEs.length = params.length →
      parFids.Nodup →
      (∀ k (hk : k < params.length) (hkl : k < par.length) (hkf : k < parFids.length)
          (hkd : k < parDomEs.length),
        LiveExprIn H2 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H2 lctxN2 (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
        TrExprS env lkenv lps
          ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
          (parDomEs[k]'hkd) (params[k]'hk)) →
      f0Stage3ParChainOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps H2 lctxN2 lh
        parFids parDomEs
        ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩ ngIdx td2 := by
  intro vIt0 vd0 envRaw stRaw lh ngIdx H2 ext2 td2 lctxN2 par parFids parDomEs R_c R_t
    hCells hLh hTc hLc hTd hparL hFidsL hDomsL hFidsNd hParEach
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun j => us1.getD j 0
  obtain ⟨hTdNgOk, parFidsP, parDomEsP, hLcLen, hNpLen, hDomLen, hLe16, hNdP, hParDet, hParRng,
    hDomProps, hExact⟩ := hPure envRaw stRaw (BitVec.ofNat 64 params.length) lh ngIdx H2 ext2 td2
    lctxN2 par _ _ hNpCell hCells hLh hTc hLc hTd hparL
  have hNpPar : (BitVec.ofNat 64 params.length).toNat = params.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hFidsEq : parFids = parFidsP := by
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    exact hParDet k hk2 (by omega) _ (hParEach k (by omega) (by omega) hk1 (by omega)).1
  subst parFidsP
  have hDomsEq : parDomEs = parDomEsP := by
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    obtain ⟨j, hj, hjd, hId, hTy⟩ := s1b_liveParChain_fvarTy_in hLh hExact _ _
      (hParEach k (by omega) (by omega) (by omega) hk1).2.1
    simp only [List.length_reverse] at hj hjd
    rw [List.getElem_reverse] at hId hTy
    have hIdxEq : k = parFids.length - 1 - j := by
      have hnd := List.pairwise_iff_getElem.mp hFidsNd
      rcases Nat.lt_trichotomy k (parFids.length - 1 - j) with hlt | heq | hgt
      · exact False.elim (hnd k (parFids.length - 1 - j) (by omega) (by omega) hlt hId)
      · exact heq
      · exact False.elim (hnd (parFids.length - 1 - j) k (by omega) (by omega) hgt hId.symm)
    rw [hTy]; congr 1; omega
  subst parDomEsP
  have hInPar : ∀ id tyE, v2ObsLctxFvarTy H2 lctxN2 id tyE →
      ∃ k, ∃ (hk : k < parFids.length) (hkd : k < parDomEs.length),
        id = parFids[k]'hk ∧ tyE = parDomEs[k]'hkd := by
    intro id tyE hTy
    obtain ⟨j, hj, hjd, hId, hTyE⟩ := s1b_liveParChain_fvarTy_in hLh hExact id tyE hTy
    simp only [List.length_reverse] at hj hjd
    rw [List.getElem_reverse] at hId hTyE
    exact ⟨parFids.length - 1 - j, by omega, by omega, hId, by
      rw [hTyE]; congr 1; omega⟩
  have hEnvFreshInd : env.constants (lkNameToVName lkIt.name) = none := by
    simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name h1Chk.2.2.1
  have hEnvLe : env.LE envInd := ⟨fun nm c hc => by
    have hNe : nm ≠ lkNameToVName lkIt.name := fun h => by rw [h, hEnvFreshInd] at hc; cases hc
    simpa [envInd, VInductDecl.addIndTypes, VEnv.addConstRaw, vd0, vIt0, hNe] using hc,
    fun _ h => h⟩
  have hBudLe : ∀ nm us0, env.constants nm ≠ none → budSub.okConst nm us0 →
      budInd.okConst nm us0 := fun nm us0 hne hok0 => by
    have hNe : nm ≠ lkNameToVName lkIt.name := fun h => hne (h ▸ hEnvFreshInd)
    simp [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames, hNe, hok0]
  have hNoTmp : v2Obs_noStructProj lkenvTmp := fun nm iv hf => by
    by_cases hEq : nm = lkIt.name
    · subst hEq
      have hS := @UnivV2IndObsStage4.v2Obs_lkenv_setConst_self_s4 lkenv
        (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hS
      dsimp only [lkenvTmp] at hf; rw [hS] at hf; cases hf
    · have hN := @UnivV2IndObsStage4.v2Obs_lkenv_setConst_ne_s4 lkenv
        (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) nm hEq
      dsimp only [lkenvTmp] at hf; rw [hN] at hf; exact hNoStruct nm iv hf
  have hParCtxWf : UnivMetaIndPreserveCrWf.CtxWfCastB (fun j => j ≤ 8) budInd envInd
      (fun _ _ _ _ _ _ => False) lps.length v1 params.reverse := by
    have h0 := UnivV2IndObsWireStage3.v2ObsWire_ctxWfCastB_of_teleWFB (vd0 := vd0)
      (okInd := v2Obs_okInd1 lps) hEnvLe hBudLe .nil
      (h1Chk.2.2.2.2.2 us1 List.length_replicate rfl).2.1
    rwa [List.append_nil] at h0
  have hTeleU : ∀ {k : Nat} (hk : k < params.length),
      ∃ uA, uA.eval v1 ≤ 8 ∧
        HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1
          (params.take k).reverse (params[k]'hk) (.sort uA) := by
    have goC : ∀ {Γ : List VExpr},
        UnivMetaIndPreserveCrWf.CtxWfCastB (fun j => j ≤ 8) budInd envInd
          (fun _ _ _ _ _ _ => False) lps.length v1 Γ →
        ∀ (xs : List VExpr), Γ = xs.reverse →
        ∀ k (hk : k < xs.length), ∃ uA, uA.eval v1 ≤ 8 ∧
          HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1
            (xs.take k).reverse (xs[k]'hk) (.sort uA) := by
      intro Γ hC; induction hC with
      | nil => intro xs hEq _ hk; cases xs with | nil => exact nomatch hk | cons _ _ => simp at hEq
      | @cons Γ' x uX hC0 hU hTy ih =>
        intro xs hEq k hk
        have hxs : xs = Γ'.reverse ++ [x] := by
          have h1 := congrArg List.reverse hEq
          simpa using h1.symm
        subst hxs
        by_cases hlt : k < Γ'.reverse.length
        · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
          exact ih Γ'.reverse (by simp) k hlt
        · have hkEq : k = Γ'.reverse.length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
          subst hkEq
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
            List.reverse_reverse, List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact ⟨uX, hU, hTy⟩
    exact goC hParCtxWf params rfl
  have hS3Lctx :
      ∀ (k : Nat) (_hk : k ≤ params.length) (lhK : BitVec 64) (nsK : List (BitVec 64)),
        LiveLctxChainMemSafe H2 nsK lhK →
        f0LiveParChainExact H2 lhK nsK (parFids.take k).reverse (parDomEs.take k).reverse →
        v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H2 nsK lhK
          ⟨((parFids.take k).zip (params.take k)).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩ := by
    intro k; induction k with
    | zero =>
      intro _ lhK nsK _ hEx
      cases nsK with
      | nil =>
        have hEq1 : lhK = 1#64 := hEx; subst hEq1
        exact v2IndTcEng_s3LctxOk_nil H2
      | cons _ _ => exact False.elim hEx
    | succ k ih =>
      intro hk lhK nsK hLcK hEx
      rw [List.take_succ_eq_append_getElem (by omega : k < parFids.length), List.reverse_append,
        List.reverse_singleton, List.singleton_append,
        List.take_succ_eq_append_getElem (by omega : k < parDomEs.length), List.reverse_append,
        List.reverse_singleton, List.singleton_append] at hEx
      cases nsK with
      | nil => exact False.elim hEx
      | cons p ps =>
        obtain ⟨hEqP, dp, np, ip, fp, up, tp, idx, un, bi, hcP, hcD, hIdx, hFp, hUp, hTp, hTl⟩ :=
          hEx
        subst hEqP
        have hLcTl : LiveLctxChainMemSafe H2 ps np := by
          cases hLcK with
          | cons _ hcP' _ hRest =>
            obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcP hcP'
            injection hOs with _ hnp1; injection hnp1 with hnpEq _; subst hnpEq; exact hRest
        have hPrev := ih (by omega) np ps hLcTl hTl
        let Δk : VLCtx := ⟨((parFids.take k).zip (params.take k)).reverse.map
          (fun p => (some p.1, .vlam p.2))⟩
        have hΔSucc : (⟨((parFids.take (k + 1)).zip (params.take (k + 1))).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩ : VLCtx) =
            Δk.pushLam (some (parFids[k]'(by omega))) (params[k]'(by omega)) := by
          dsimp only [Δk, VLCtx.pushLam]
          rw [List.take_succ_eq_append_getElem (by omega : k < parFids.length),
            List.take_succ_eq_append_getElem (by omega : k < params.length),
            List.zip_append (by simp; omega)]
          simp [List.reverse_append]
        rw [hΔSucc]
        have hToV : Δk.toVCtx = (params.take k).reverse := by
          have goV : ∀ (xs : List LkName) (ys : List VExpr), xs.length = ys.length →
              (⟨(xs.zip ys).reverse.map (fun p => (some p.1, .vlam p.2))⟩ : VLCtx).toVCtx =
                ys.reverse := by
            intro xs; induction xs with
            | nil => intro ys hl; cases ys <;> simp at hl; rfl
            | cons x xs ihx =>
              intro ys hl; cases ys with
              | nil => simp at hl
              | cons y ys =>
                have hA : ∀ a b : List (Option LkName × VLocalDecl),
                    vLCtxToVCtx (a ++ b) = vLCtxToVCtx a ++ vLCtxToVCtx b := fun a b => by
                  induction a with
                  | nil => rfl
                  | cons e _ iha => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, iha]
                simpa [VLCtx.toVCtx, List.reverse_cons, hA, vLCtxToVCtx] using
                  ihx ys (by simpa using hl)
          exact goV _ _ (by simp; omega)
        have hTrInd : TrExprS envInd lkenvTmp lps Δk (parDomEs[k]'(by omega))
            (params[k]'(by omega)) := by
          have goTr : ∀ {Δ' : VLCtx} {e : LkExpr} {e' : VExpr},
              v2ObsExprNoLet e = true →
              TrExprS env lkenv lps Δ' e e' → TrExprS envInd lkenvTmp lps Δ' e e' := by
            intro Δ' e e' hNl hT; induction hT with
            | bvar h => exact .bvar h
            | fvar h => exact .fvar h
            | sort h => exact .sort h
            | const h => exact .const h
            | app _ _ ih1 ih2 =>
              simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
              exact .app (ih1 hNl.1) (ih2 hNl.2)
            | lam _ _ ih1 ih2 =>
              simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
              exact .lam (ih1 hNl.1) (ih2 hNl.2)
            | forallE _ _ ih1 ih2 =>
              simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
              exact .forallE (ih1 hNl.1) (ih2 hNl.2)
            | letE _ _ _ _ => cases hNl
            | lit => exact .lit
            | mdata _ ih => exact .mdata (ih hNl)
            | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNoStruct hp)
          exact goTr (hDomProps k (by omega)).2.2.1
            (hParEach k (by omega) (by omega) (by omega) (by omega)).2.2
        obtain ⟨uA, hUa, hTyA⟩ := hTeleU (k := k) (by omega)
        have hFreshK : ∀ e ∈ Δk.entries, e.1 ≠ some (parFids[k]'(by omega)) := by
          intro e he hEq; dsimp only [Δk] at he
          simp only [List.mem_map, List.mem_reverse] at he
          obtain ⟨⟨f, A⟩, hm, rfl⟩ := he; dsimp only at hEq; injection hEq with hf; subst hf
          have hmf := (List.of_mem_zip hm).1
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmf
          rw [List.getElem_take] at hget
          exact (List.pairwise_iff_getElem.mp hFidsNd) j k (by simp at hj; omega) (by omega)
            (by simp at hj; omega) hget
        have hFvarP :
            v2ObsLctxFvarTy H2 (p :: ps) (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) :=
          ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, List.mem_cons_self, hcP, hcD, hIdx, hFp, hUp,
            hTp⟩
        have ⟨nK, hNkEq, _⟩ := hParRng k (by omega)
        refine ⟨⟨hLcK, ⟨hFreshK, hPrev.1.2.1⟩,
            (fun e he => by
              rcases List.mem_cons.mp he with rfl | ht
              · trivial
              · exact hPrev.1.2.2.1 e ht),
            (fun pfx fid A tl hEq => by
              cases pfx with
              | nil =>
                injection hEq with hH hTl; injection hH with hF hA
                injection hF with hF; injection hA with hA; subst hF; subst hA; subst hTl
                exact ⟨parDomEs[k]'(by omega), hFvarP, hTrInd⟩
              | cons _ pfx' =>
                injection hEq with _ hTl
                obtain ⟨tyE, hFv, hTr⟩ := hPrev.1.2.2.2.1 pfx' fid A tl hTl
                obtain ⟨q, dp', np', ip', fp', up', tp', idx', un', bi', hq, hRest⟩ := hFv
                exact ⟨tyE, ⟨q, dp', np', ip', fp', up', tp', idx', un', bi',
                  List.mem_cons_of_mem _ hq, hRest⟩, hTr⟩),
            fun us _ hOkUs => by
              have hEqU : us = us1 := hOkUs; subst hEqU
              exact .cons (hPrev.1.2.2.2.2 us1 List.length_replicate rfl) hUa
                (show HasTypeCastB _ _ _ _ _ _ Δk.toVCtx _ _ by rw [hToV]; exact hTyA)⟩,
          by simp only [VLCtx.pushLam, List.length_cons]; exact congrArg Nat.succ hPrev.2.1,
          ⟨dp, np, ip, fp, up, tp, idx, parFids[k]'(by omega), un, parDomEs[k]'(by omega), bi, uA,
            hcP, hcD, hIdx, hFp, hUp, hTp, rfl, (hDomProps k (by omega)).1,
            (fun pref _ => UnivV2IndObsStage13SemProps.v2Obs_trExprCohSub_of_noStructProj
              hNoTmp _ _),
            hTrInd, hUa, (show HasTypeCastB _ _ _ _ _ _ Δk.toVCtx _ _ by rw [hToV]; exact hTyA),
            hPrev.2.2.1⟩,
          v2ObsWire_lctxAllFvarPfx_push ⟨dp, np, _, hcP, ip, fp, up, tp, _, nK, hcD,
            hNkEq ▸ hFp⟩ hPrev.2.2.2.1,
          fun id tyE hTy => by
            have hExCur : f0LiveParChainExact H2 p (p :: ps)
                (parFids[k]'(by omega) :: (parFids.take k).reverse)
                (parDomEs[k]'(by omega) :: (parDomEs.take k).reverse) :=
              ⟨rfl, dp, np, ip, fp, up, tp, idx, un, bi, hcP, hcD, hIdx, hFp, hUp, hTp, hTl⟩
            obtain ⟨j, hj, hjd, hId, hTyE⟩ := s1b_liveParChain_fvarTy_in hLh hExCur id tyE hTy
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero] at hTyE; subst hTyE
              exact ⟨v2Sort6Bound_to_sort7Type (hDomProps k (by omega)).2.2.2,
                (hDomProps k (by omega)).2.1, (hDomProps k (by omega)).2.2.1⟩
            | succ j =>
              simp only [List.getElem_cons_succ] at hTyE
              have hj' : j < (parDomEs.take k).reverse.length := by
                simp only [List.length_cons] at hjd; omega
              have hMem : tyE ∈ (parDomEs.take k).reverse := by
                rw [hTyE]; exact List.getElem_mem hj'
              rw [List.mem_reverse] at hMem
              obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hMem
              rw [List.getElem_take] at hget; subst hget
              have hmL : m < parDomEs.length := by simp at hm; omega
              exact ⟨v2Sort6Bound_to_sort7Type (hDomProps m hmL).2.2.2,
                (hDomProps m hmL).2.1, (hDomProps m hmL).2.2.1⟩⟩
  have hLctxOk := hS3Lctx params.length (Nat.le_refl _) lh lctxN2 hLc
    (by rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)])
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hLctxOk
  exact ⟨hLctxOk, hInPar, hParRng, fun k hkd => ⟨(hDomProps k hkd).1, (hDomProps k hkd).2.2.2⟩,
    hTdNgOk⟩

#assert_std3 s1b_liveHeap_ro
#assert_std3 s1b_sameMem_td_eq
#assert_std3 f0S1EntryReadyAt
#assert_std3 f0_s1EntryReady_to_wireSt0Ready
#assert_std3 f0LiveParChainExact
#assert_std3 f0S1PureParChain
#assert_std3 f0_s1HdrEnv
#assert_std3 f0_header_lift_s1Ready
#assert_std3 f0_s2_preserves_pureParChain
#assert_std3 f0_pureParChain_to_stage3ParChainOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Bridge
