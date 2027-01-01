/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS3Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 2d:
  Compiled Stage-3 Walk (`SingleFile/UnivV2MultiIndQuotS3`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Exports **`v2Miq_extra_stage3_walk`**: walks real compiled `lk_v2_ind_check_ctors` on
`sfV2IndCanonPreEnv` starting from `v2All5ZeroHypSt2` + `v2MiqExtraIndDecl`, using
`v2ObsWire_envAddConst_of_canon`, `v2LiveCore_envErase_qiBit_of_canon`,
`v2ObsWire_tcCheck_ver_of_canon`, and `IndS3Base.zs3_*` — delivering **exact `V2IndObsWireSt3`**,
**`v2Stage3CheckOk`** (at ANY `budSub`, ZERO `okDefEq`!), **`v2ObsEnvMetaMatch ed3 lkenv`**, and
`loadVal m3 i64 (st + 16#64) = some envRaw`, enabling 100% verbatim reuse of Stages 4, 5, and 6!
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
    throwError "SingleFile.UnivV2MultiIndQuotS3 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotS3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub lkHeapReachPart)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage13SemProps
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3Main
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono
  v2ObsLctxAllCdecl v2Obs_lctxAllCdecl_mono)
open UnivV2IndObsWireBase (V2IndObsWireSt3 v2ObsEnvMetaMatch v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_envMeta_eq v2ObsWire_mem_envData_eq v2ObsWire_mem_lctxAllCdecl_transfer
  v2ObsWire_mem_tdEnvVer_eq)
open UnivV2IndObsWireEnv (v2ObsWire_envAddConst_of_canon)
open UnivV2IndObsWireTcVer (v2ObsWire_tcCheck_ver_of_canon)
open UnivV2IndObsLiveCoreStage3Qi (v2LiveCore_envErase_qiBit_of_canon)
open UnivV2SoundStepLeafCloseInd (v2Obs_posHelperCallees_of_canon)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec UnivV2All5ZeroHypIndS1Base
open UnivV2All5ZeroHypIndS2 UnivV2All5ZeroHypIndS3Base
open UnivV2MultiIndQuotDom UnivV2MultiIndQuotSpec
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers -/

private def zs3_okSbf : LkExpr → Bool
  | .sort _ => true
  | .bvar _ => true
  | .forallE _ d b _ => zs3_okSbf d && zs3_okSbf b
  | _ => false

private theorem zs3_trExprS_det_sbf {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {e : LkExpr}, zs3_okSbf e = true →
      ∀ {Δ v1 v2}, TrExprS env lkenv lps Δ e v1 → TrExprS env lkenv lps Δ e v2 → v1 = v2
  | .sort _, _, _, _, _, .sort h1, .sort h2 => by rw [h1] at h2; cases h2; rfl
  | .bvar _, _, _, _, _, .bvar h1, .bvar h2 => by rw [h1] at h2; cases h2; rfl
  | .forallE _ d b _, hok, _, _, _, .forallE hd1 hb1, .forallE hd2 hb2 => by
    simp only [zs3_okSbf, Bool.and_eq_true] at hok
    have hdEq := zs3_trExprS_det_sbf hok.1 hd1 hd2
    subst hdEq
    exact congrArg (VExpr.forallE _) (zs3_trExprS_det_sbf hok.2 hb1 hb2)
  | .fvar _, h, _, _, _, _, _ | .mvar _, h, _, _, _, _, _ | .const _ _, h, _, _, _, _, _
  | .app _ _, h, _, _, _, _, _ | .lam _ _ _ _, h, _, _, _, _, _
  | .letE _ _ _ _ _, h, _, _, _, _, _ | .lit _, h, _, _, _, _, _
  | .mdata _ _, h, _, _, _, _, _ | .proj _ _ _, h, _, _, _, _, _ => by cases h

private theorem zs3_not_lit_names {hasNat hasEqRefl : Bool} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true) :
    lkNameToVName lkIt.name ≠ vNameNatZero ∧
    lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList := by
  have p := v2Miq_extraIndDecl_pre hInd
  exact ⟨p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1⟩

private theorem zs3_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne.symm]
  congr 1; generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, eq_of_beq hp]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem zs3_upNameAt_of_twoZone {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hNm : LiveNameIn H p nm) (hNmR : HeapReach H (rcSupp R) p) :
    Env.ProofsUpstreamBase.UpNameAt m p nm := by
  have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hInv
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
    fun q o hq hH => ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hq]; exact hH,
      rfl, rfl, rfl, rfl⟩
  exact liveNameIn_to_upNameAt (lkLiveHeapInv_of_sub hLh hSub.1) hSub.2.1
    (liveNameIn_mono_on hLeP (heapClosed_reach H _) hNmR hNm)

private theorem zs3_bagOfArrPrefix_pos {arr : List (BitVec 64)} {n i : Nat}
    (hi : i < n) (hil : i < arr.length) (hne : arr[i]'hil ≠ 0#64) :
    0 < v2BagOfArrPrefix n arr (arr[i]'hil) := by
  induction n generalizing arr i with
  | zero => omega
  | succ n ih =>
    cases arr with
    | nil => simp at hil
    | cons a tl =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
        omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at hne ⊢; simp only [v2BagOfArrPrefix, bagAdd]
        have := ih (arr := tl) (i := i') (by omega) (by simp at hil; omega) hne; omega

private theorem zs3_nodup_snoc {α : Type} {xs : List α} {a : α}
    (hNd : xs.Nodup) (hNin : ∀ j (hj : j < xs.length), xs[j]'hj ≠ a) : (xs ++ [a]).Nodup :=
  List.nodup_append.mpr ⟨hNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun x hx y hy hxy => by
      subst hxy; rw [List.mem_singleton.mp hy] at hx
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hx
      exact hNin j hj hEq⟩

private theorem zs3_mkPre8 {st rt pool envRaw stRaw lh' ln' nparams indName ic' ngPfx ngIdx'
    nindices lparams origTy ctors rl' rn' aci : BitVec 64}
    {tmpErr' isImp' hasPrj' hasLE' : BitVec 32}
    {par' ta seen0 lctxN' : List (BitVec 64)}
    {H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap} {envData envData7 : LkDecodeEnvData}
    {td1 : LkDecodeTcStateData} {Rrest : Bag} {Fcc : Mem 64 → Prop} {m6 m8 : Mem 64}
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H6 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m6)
    (hExtKeep7 : ∀ q c, (∀ mF, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) mF →
      q ∈ mF) → ext1 q = some c → ext7 q = some c)
    (hExtNew7 : ∀ q c, ext7 q = some c →
      (envData7.es ≠ 0#64 ∧ q = envData7.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext1 q = some c))
    (hEnv7 : sfSafeEnvInv (H7, ext7) envRaw envData7)
    (hAr7 : v2EnvRecArityOk (H7, ext7) envData7)
    (hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H6 H8)
    (hle78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) H7 H8)
    (hInv8 : v2HeapInv H8 (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ envData7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8) :
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m8 := by
  have hSp8 : v2ExtFramedSplit ext7 0#64 stRaw envRaw envData7 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) := by
    intro q c hq
    rcases hExtNew7 q c hq with ⟨hes7, rfl⟩ | ⟨hne0, hq1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes7, rfl⟩)))
    · rcases hPre6.2.2.2.2.2.2.2.2.2.1 q c hq1 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hEnv8 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv7
    (lkDecodePreservesOn_of_heapLeOn (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h) hInv8.1.1
  have hAr8 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv7 hAr7 hInv8.1.1
    (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hTc8 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe68.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
  have hLctx8 : LiveLctxChainMemSafe H8 lctxN' lh' := by
    cases hPre6.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe68 (heapClosed_reach H6 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  have hm8Tc : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8 := by
    have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H8))
      (by fperm hm8 : (envData7.mem (H7, ext7) envRaw ⋆ _) m8)
    have h2 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H8) (extB := ext7)
      (fun q c hmem hq => hExtKeep7 q c (fun mx hmx =>
        sep_mem_of_left (by fperm hmx) fun _ => hmem _) hq))
      (by fperm h1 : (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆ _) m8)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hEnv8, hTc8, hAr8, hPre6.2.2.2.2.2.2.1, hLctx8, hInv8,
    hSp8, fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8 q c hq
      mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8Tc⟩

/-! ## 2. Stage-3 End (`zs3_checkCtorsEnd_walk`) & Per-Ctor Walk (`zs3_ctorOnFresh_walk`) -/

private theorem zs3_checkCtorsEnd_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn : BitVec 64} {rc te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {P : Post [i32]}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hPost : ∀ (H' : LkHeapMap) (ed' : LkDecodeEnvData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H' →
      ed'.ver = ed.ver + 1#64 →
      V2IndObsEnvTableAligned m' ed' lkenv →
      v2ObsEnvSlotsMatch H' ed' lkenv →
      v2ObsEnvMetaMatch ed' lkenv →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed' td lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      P (rc, ()) m') :
    v2IndCheckCtorsEnd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt P rc m := by
  let RnonEnv := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCheckCtorsEnd
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    ?_⟩⟩⟩
  have hInvS : v2HeapInv H (bagAdd ed.bag RnonEnv) := by
    have hEq : bagAdd ed.bag RnonEnv = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) := by funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hFrS : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆
      (td.mem (H, ext) stRaw rt pool envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
         (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
           (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))) :=
    fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
      (by unfold v2IndTcSliceMem; fperm hmx)
  obtain ⟨Qer, hQer, hKer⟩ := v2LiveCore_envErase_qiBit_of_canon (pool := pool) deps api hL2Sub ro
    hL1Le hB128 hL1Wf hSemM hSemA rfl hIndAbs hPre.2.2.2.1 hPre.2.2.2.2.2.1 hIndNm
    (heapReach_mono_roots (fun q hq => by simp only [RnonEnv, rcSupp, bagAdd] at hq ⊢; omega)
      hIndNmR) hInvS hFrS (by unfold v2IndTcSliceMem at hm; fperm hm) hAl hSlot
  refine ⟨Qer, hQer, fun ⟨r, ⟨⟩⟩ m' hq => ?_⟩
  obtain ⟨H', ed', hLe, hEsEq, hVer', hEnv', hAr', hInv', _, hm', hAl', hSlot', hQi', hTl'⟩ :=
    hKer (r, ()) m' hq
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed'.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
    have hEq : bagAdd td.bag (bagAdd ed'.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) = bagAdd ed'.bag RnonEnv := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv'
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [RnonEnv, rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
  have hLc' : LiveLctxChainMemSafe H' lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [RnonEnv, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed' td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) := by
    intro q c hq
    rcases hPre.2.2.2.2.2.2.2.2.2.1 q c hq with h | h | h | ⟨h0, rfl⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hEsEq ▸ h0, hEsEq.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hmTc' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext ed' td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by fperm hm' : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m')
    unfold v2IndTcSliceMem; fperm h1
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed' td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv', hTc', hAr', hPre.2.2.2.2.2.2.1, hLc', hInv'', hSp',
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq
       mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hmTc'⟩
  have hMeta' : v2ObsEnvMetaMatch ed' lkenv :=
    ⟨by rw [hQi']; exact hMeta.1, by rw [hTl']; exact hMeta.2⟩
  exact hPost H' ed' m' hLe hVer' hAl' hSlot' hMeta' hPre'

private theorem zs3_ctorOnFresh_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn cs seen_n cnmP ctyP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    {P : Post [i32]} {onCont : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hIndAbs : lkenv.find? lkIt.name = none) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (_hseenL : seen.length = 64)
    (hSnLt : seen_n.toNat < seen.length) (hngB : ngIdx.toNat + 16640 ≤ 0xFFFFFFFF)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) lparams)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hCtyL : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ctyP)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par[j]'hjl))
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hErrEnd : ∀ rc' m', rc' ≠ 0#32 → P (rc', ()) m')
    (hNext : ∀ (rc2 te3 : BitVec 32) (ngF : BitVec 64) (ta2 : List (BitVec 64))
      (HG : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (mG : Mem 64),
      ta2.length = 32 → ngF.toNat ≤ ngIdx.toNat + 16640 → ngIdx.toNat ≤ ngF.toNat →
      (rc2 = 0#32 → tdF.envVer = lkTcEnvVerTag envRaw ed.ver) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HG →
      V2IndObsEnvTableAligned mG ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch HG ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te3 HG extF ed tdF lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par ta2
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnmP) F)) mG →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl => onCont tl rc2) mG) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2IndCtorOnFresh Γc st rt cs seen_n cnmP ctyP (v2IndCheckCtorsEnd Γc st rt P) onCont m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  obtain ⟨hRt, hE, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, _, _, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hE with ⟨_, _, _, _, _, _, _, _, hLoose, _, hStruct, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _⟩
  have hNoMv := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.1
  have hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec :=
    (v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA).2.2.2.2.2.1
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCtorOnFresh
  obtain ⟨RsS, hSS1, hSS2⟩ := v2Obs_array64_split_idx seen (st + 1584#64) seen_n.toNat hSnLt cnmP
  have hAddrS : st + 1584#64 + seen_n * 8#64 =
      st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8) :=
    congrArg (st + 1584#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
  let FseenDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
    cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
    cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ RsS ⋆ F
  refine ⟨seen[seen_n.toNat]'hSnLt,
    LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
      ed.mem (H, ext) envRaw ⋆ FseenDom,
    by rw [hAddrS]; dsimp only [FseenDom]
       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
       rw [hSS1] at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  let seen1 := seen.set seen_n.toNat cnmP
  have hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) :=
    v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8))
        (seen[seen_n.toNat]'hSnLt) cnmP (F := FseenDom) mx
        (by dsimp only [FseenDom]; unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
            rw [hSS2] at hmx; fperm hmx)
        fun mx1 hmx1 => h0 mx1 (by dsimp only [FseenDom] at hmx1
                                   unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
                                   rw [hSS1]; fperm hmx1)
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m1 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
       hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by rw [hAddrS] at hm1; dsimp only [FseenDom] at hm1
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
        rw [hSS2]; fperm hm1⟩
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp :=
    v2Obs_envTableAligned_of_leOn hPre.2.2.2.1 (LkHeapLeOn.refl _ H)
      ((show bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre.2.2.2.2.2.2.2.2.1)
      ((show bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre1.2.2.2.2.2.2.2.2.1)
      (by unfold v2IndTcSliceMem at hm; fperm hm)
      (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1') hAl
  refine ⟨_, v2_cc_check_struct_step hStruct hPre1 hCtyL
    (heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hCtyR)
    fun sr m2 hPre2 => ?_, fun _ _ h => h⟩
  have hAl2 : V2IndObsEnvTableAligned m2 ed lkenvTmp :=
    v2Obs_envTableAligned_of_leOn hPre1.2.2.2.1 (LkHeapLeOn.refl _ H)
      ((show bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre1.2.2.2.2.2.2.2.2.1)
      ((show bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre2.2.2.2.2.2.2.2.2.1)
      (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1')
      (by have hm2' := hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm2'; fperm hm2') hAl1
  have hEnd2 : ∀ rc', rc' ≠ 0#32 → v2IndCheckCtorsEnd Γc st rt P rc' m2 := fun rc' hrc' =>
    zs3_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs hIndNm
      hIndNmR hAl2 hSlot hMeta hPre2 fun _ _ m' _ _ _ _ _ _ => hErrEnd rc' m' hrc'
  dsimp only
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr]
    exact hEnd2 _ (by split <;> decide)
  rw [ite_eq_right hsr]
  have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
  have hLh2 : LkLiveHeapInv rt H m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  refine v2Obs_call1_of_has hLoose (v2_expr_has_loose_bvars_spec hLh2 hCtyL fun lb => ?_)
  dsimp only
  by_cases hlb : lb ≠ 0#32
  · rw [ite_eq_left hlb]; exact hEnd2 13#32 (by decide)
  rw [ite_eq_right hlb]
  refine v2Obs_call1_of_has hNoMv ⟨rt, H, c0.type, hLh2, hCtyL, fun nf _ => ?_⟩
  dsimp only
  by_cases hnf : nf ≠ 0#32
  · rw [ite_eq_left hnf]; exact hEnd2 nf hnf
  rw [ite_eq_right hnf]
  refine ⟨lparams, _, by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm2; fperm hm2, ?_⟩
  refine v2Call1_mono (v2ObsWire_tcCheck_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA hPre2 hCtyL
    (heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hCtyR)
    hLpsL
    (heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hLpsR))
    fun chk m3 ⟨te3, H3, ext3, td3, hPost3, hchk0, hchkNe⟩ => ?_
  have hPre3 := v2Obs_tcPost_to_tcPre hPre2.1 hPre2.2.1 hPre2.2.2.1 hPost3
  have hLe23 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H3 := hPost3.1.2
  have hLe23_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
    hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  by_cases hc0 : chk = 0#64
  · rw [ite_eq_left hc0]
    have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
    have hPre3' := v2_pos_tcPre_rebag (R2 := Rown) (fun q => by
      simp only [hc0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) hPre3
    have hAl3 : V2IndObsEnvTableAligned m3 ed lkenvTmp :=
      v2Obs_envTableAligned_of_leOn hPre2.2.2.2.1
        (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
        (v2HeapInv_weaken (R1 := bagAdd ed.bag (bagAdd td.bag Rkeep))
          (fun q => by simp only [Rkeep, Rown, bagAdd]; omega) hPre2.2.2.2.2.2.2.2.2.1)
        (v2HeapInv_weaken (R1 := bagAdd ed.bag (bagAdd td3.bag Rkeep))
          (fun q => by simp only [Rkeep, Rown, bagAdd]; omega) hPre3'.2.2.2.2.2.2.2.2.1)
        (by unfold v2IndTcSliceMem at hm2; fperm hm2)
        (by have hm3' := hPre3'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm3'; fperm hm3')
        hAl2
    have hSlot3 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre2.2.2.2.1
      hPre3'.2.2.2.2.2.2.2.2.1.1.1 hLe23 hSlot
    exact zs3_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs
      (liveNameIn_mono_on hLe23_k (heapClosed_reach H _) hIndNmR hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe23_k (fun _ hq => TwoZoneReach.root hq)
        indName hIndNmR)
      hAl3 hSlot3 hMeta hPre3' fun _ _ m' _ _ _ _ _ _ => hErrEnd te3 m' (hchk0 hc0)
  rw [ite_eq_right hc0]
  have hTd3Ver : td3.envVer = lkTcEnvVerTag envRaw ed.ver := (hchkNe hc0).2.1
  refine ⟨_, v2_pos_dec_extra_step hDec hc0 hPre3 fun _ H4 m4 hLe34 hPre4 => ?_, fun _ _ h => h⟩
  have hLe24 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H4 :=
    LkHeapLeOn.trans hLe23 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe23 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
  have h176 : st + 168#64 + 8#64 = st + 176#64 := by bv_omega
  refine ⟨lh, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm4; fperm hm4, ?_⟩
  dsimp only
  refine ⟨ln,
    LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3 ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) te3 ⋆ cell64 (st + 168#64) lh ⋆
      cell64 (st + 168#64 + 16#64) pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F) ⋆
      td3.mem (H4, ext3) stRaw rt pool envRaw ⋆ ed.mem (H4, ext3) envRaw,
    by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm4; rw [h176] at hm4
       fperm hm4, ?_⟩
  have hLhNe0 := (v2_pos_lctx_live_info hPre4.2.2.2.2.2.2.2.1).1
  have hLhObj := (v2_pos_lctx_live_info hPre4.2.2.2.2.2.2.2.1).2.1
  refine ⟨_, v2_pos_inc_step hInc hLhNe0 hPre4 hLhObj (Or.inr (Or.inr (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLhNe0, bagSingle, ↓reduceIte]; omega))))
    fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
  let H5 := H4.incAtN lh 1
  have hLe25 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H5 :=
    LkHeapLeOn.trans hLe24 (hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe24 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hLe25_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H5 :=
    hLe25.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hCty5 := liveExprIn_mono_on hLe25_k (heapClosed_reach H _) hCtyR hCtyL
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty5).1
  have hCtyR5 : HeapReach H5 (rcSupp (bagAdd td3.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) Rown))))) ctyP :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe25_k (fun _ hq => TwoZoneReach.root hq)
        ctyP hCtyR)
  refine ⟨_, v2_pos_inc_step hInc hCtyNe hPre5 (liveExprIn_liveObjAtH hCty5)
    (Or.inr (Or.inr hCtyR5)) fun m6 hLe56 hPre6 => ?_, fun _ _ h => h⟩
  let H6 := H5.incAtN ctyP 1
  have hLe26 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H6 :=
    LkHeapLeOn.trans hLe25 (hLe56.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe25 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hLe26_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
    hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLift26 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H6 (rcSupp Rkeep) p := fun p hp =>
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLe26_k (fun _ hq => TwoZoneReach.root hq) p hp
  have hLhR2 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) lh := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
      omega)
  have hCty6 := liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hCtyR hCtyL
  refine ⟨nparams.toNat + 65, zs3_tele_ver_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hst192 hnpLe hniLe hparL H6
    (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
        ↓reduceIte]; omega)) hPfx)
    (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift26 _ hIndNmR)
    (liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hIcR hIc) (hLift26 _ hIcR)
    (liveLevelIn_mono_on hLe26_k (heapClosed_reach H _) hRlR hRl) (hLift26 _ hRlR)
    (fun j hj hjl => let ⟨fid, hpL, hpIn, hpR⟩ := hParF j hj hjl
      ⟨fid, liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hpR hpL,
        v2FvarInLctx_mono hLe26 hPre.2.2.2.2.2.2.2.1 hLhR2 hpIn, hLift26 _ hpR⟩)
    hPre6.2.2.2.2.2.2.2.1 (ng0 := ngIdx) (ngCap := ngIdx.toNat + 16640) hngB
    (fun curF iF lhF lnF ngF rcT teF taF lctxNF HF extF tdF mF htaF hngF hngGeF hLe6F hRcF hCurOkF
      hPreF =>
      zs3_afterTele_ver hDec hValApp hnpLe hniLe hparL htaF hPre6.2.2.2.2.2.2.2.1
        (liveNameIn_mono_on hLe26_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift26 _ hIndNmR)
        (liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hIcR hIc) (hLift26 _ hIcR)
        (fun j hj hjl => let ⟨fid, hpL, _, hpR⟩ := hParF j hj hjl
          ⟨fid, liveExprIn_mono_on hLe26_k (heapClosed_reach H _) hpR hpL, hLift26 _ hpR⟩)
        hLe6F (fun h0 => (hRcF h0).1) hCurOkF hPreF
        fun rc2 ta2 HG mG hta2 hRcImp hLe6G hPreG => by
          have hLe2G : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H HG :=
            LkHeapLeOn.trans hLe26 (hLe6G.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe26
                (fun _ hq => TwoZoneReach.root hq) p hp)
          exact hNext rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hngGeF
            (fun h0 => (hRcF (hRcImp h0)).2) hLe2G
            (v2Obs_envTableAligned_of_leOn hPre2.2.2.2.1
              (hLe2G.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
              (v2HeapInv_weaken (R1 := bagAdd ed.bag (bagAdd td.bag Rkeep))
                (fun q => by simp only [Rkeep, Rown, bagAdd]; omega) hPre2.2.2.2.2.2.2.2.2.1)
              (v2HeapInv_weaken (R1 := bagAdd ed.bag (bagAdd tdF.bag Rkeep))
                (fun q => by simp only [Rkeep, Rown, bagAdd]; omega) hPreG.2.2.2.2.2.2.2.2.1)
              (by unfold v2IndTcSliceMem at hm2; fperm hm2)
              (by have hmG' := hPreG.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hmG'
                  fperm hmG') hAl2)
            (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre2.2.2.2.1
              hPreG.2.2.2.2.2.2.2.2.1.1.1 hLe2G hSlot) hPreG)
    (nparams.toNat + 65) ctyP 0#64 lh ln ngIdx te3 ta lctxN H6 ext3 td3 c0.type m6
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0]; omega)
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0]; omega) htaL
    (by have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0, Nat.zero_sub]; omega)
    (Nat.le_refl _) (fun _ => ⟨rfl, rfl⟩) (fun _ h => h) hTd3Ver hCtyNe hCty6
    (LkHeapLeOn.refl _ H6) hPre6⟩

/-! ## 3. Stage-3 Constructor Loop (`zs3_checkCtorsLoop_walk`) & Public Walk -/

private theorem zs3_checkCtorsLoop_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop} {P : Post [i32]}
    (hIndAbs : lkenv.find? lkIt.name = none) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16)
    (H0 : LkHeapMap) (ng0 : BitVec 64) (hErrEnd : ∀ rc' m', rc' ≠ 0#32 → P (rc', ()) m')
    (hOkEnd : ∀ (ngF : BitVec 64) (teF : BitVec 32) (taF seenF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (edF : LkDecodeEnvData) (tdF : LkDecodeTcStateData)
      (mF : Mem 64),
      taF.length = 32 → seenF.length = 64 → ngF.toNat + 2700000 ≤ 0xFFFFFFFF →
      ng0.toNat ≤ ngF.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) H0 HF →
      (lkIt.ctors.map LkConstructor.name).Nodup →
      (∀ c ∈ lkIt.ctors, lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
        c.name ≠ LkName.str lkIt.name "rec".toUTF8.toList) →
      (∀ j (hj : j < lkIt.ctors.length) (hl : j < seenF.length),
        LiveNameIn HF (seenF[j]'hl) (lkIt.ctors[j]'hj).name ∧
        HeapReach HF (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          (seenF[j]'hl)) →
      (∃ v_td d, 1 ≤ d ∧ d ≤ 3 ∧ edF.ver = v_td + BitVec.ofNat 64 d ∧
        tdF.envVer = lkTcEnvVerTag envRaw v_td) →
      V2IndObsEnvTableAligned mF edF lkenv → v2ObsEnvSlotsMatch HF edF lkenv →
      v2ObsEnvMetaMatch edF lkenv →
      v2IndTcPre st rt pool envRaw stRaw lh ln teF HF extF edF tdF lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seenF F)) mF →
      P (0#32, ()) mF) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
    let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
    ∀ (k : Nat) (pre rem : List LkConstructor) (cs seen_n ngIdx : BitVec 64) (rc te : BitVec 32)
      (ta seen : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      rem.length ≤ k → lkIt.ctors = pre ++ rem → seen_n.toNat = pre.length →
      pre.length + rem.length ≤ 64 → ta.length = 32 → seen.length = 64 →
      ngIdx.toNat + rem.length * 16640 + 2700000 ≤ 0xFFFFFFFF → ng0.toNat ≤ ngIdx.toNat →
      (pre.map LkConstructor.name).Nodup →
      (∀ c ∈ pre, lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
        c.name ≠ LkName.str lkIt.name "rec".toUTF8.toList) →
      (rc = 0#32 → ∃ v_td d0, d0 ≤ 2 ∧ ed.ver = v_td + BitVec.ofNat 64 d0 ∧
        td.envVer = lkTcEnvVerTag envRaw v_td) →
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) rem cs →
      HeapReach H (rcSupp Rkeep) cs →
      (∀ j (hj : j < pre.length) (hl : j < seen.length),
        LiveNameIn H (seen[j]'hl) (pre[j]'hj).name ∧ HeapReach H (rcSupp Rkeep) (seen[j]'hl)) →
      LiveLpsIn H lparams lps → HeapReach H (rcSupp Rkeep) lparams →
      LiveNameIn H ngPfx pfxNm → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) → HeapReach H (rcSupp Rkeep) ic →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) → HeapReach H (rcSupp Rkeep) rn →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
        ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
          HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt P) k cs seen_n rc m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  obtain ⟨hRt, _, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, hIsSc, _, hGet, _, _, _, _, _, hNEq, _, _, _, _, _, _, _, _, _, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCtorNm, hCtorTy, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  have hEnvCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
    zs1_l1_to_canon deps api hL2Sub ro hL1Le hB128
      (sfCanonΓL1_has_env_contains_local ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
  dsimp only
  intro k; induction k with
  | zero =>
    intro pre rem cs seen_n ngIdx rc te ta seen H ext td m hk hSplit hSnEq hSum htaL hseenL hngB
      hngGe0 hPreNd hPreFr hVerRc hLe0 hCsL _ hSeenLive _ _ _ hIndNm hIndNmR _ _ _ _ _ _ _ hAl hSlot
      hPre
    have hNil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    subst hNil; have hCs1 : cs = 1#64 := hCsL; subst hCs1
    have hPreEq : pre = lkIt.ctors := by simpa using hSplit.symm
    subst hPreEq
    unfold v2IndCheckCtorsLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc mx ⟨hsc, hmx⟩ => ?_
    cases hsc; cases hmx
    refine ⟨Or.inl (by decide), zs3_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA hIndAbs hIndNm hIndNmR hAl hSlot hMeta hPre fun H' ed' m' hLe' hVer' hAl' hSlot'
        hMeta' hPre' => ?_⟩
    by_cases hrc0 : rc = 0#32
    · subst hrc0
      obtain ⟨v_td, d0, hd0, hedVer, htdVer⟩ := hVerRc rfl
      have hLeH : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
        hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega
      have hLe0' : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' :=
        LkHeapLeOn.trans hLe0 (hLeH.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
            p hp)
      exact hOkEnd ngIdx te ta seen H' ext ed' td m' htaL hseenL (by simp at hngB; omega) hngGe0
        hLe0'
        hPreNd hPreFr (fun j hj hl =>
          let ⟨hL, hR⟩ := hSeenLive j hj hl
          ⟨liveNameIn_mono_on hLeH (heapClosed_reach H _) hR hL,
           heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH (fun _ hq => TwoZoneReach.root hq)
             _ hR⟩)
        ⟨v_td, d0 + 1, by omega, by omega, by rw [hVer', hedVer]; bv_omega, htdVer⟩
        hAl' hSlot' hMeta' hPre'
    · exact hErrEnd rc m' hrc0
  | succ k ih =>
    intro pre rem cs seen_n ngIdx rc te ta seen H ext td m hk hSplit hSnEq hSum htaL hseenL hngB
      hngGe0 hPreNd hPreFr hVerRc hLe0 hCsL hCsR hSeenLive hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR
      hRl hRlR hRn hRnR hParF hAl hSlot hPre
    have hEndErr : ∀ rc', rc' ≠ 0#32 → v2IndCheckCtorsEnd Γc st rt P rc' m := fun rc' hrc' =>
      zs3_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs hIndNm
        hIndNmR hAl hSlot hMeta hPre fun _ _ m' _ _ _ _ _ _ => hErrEnd rc' m' hrc'
    unfold v2IndCheckCtorsLoop
    cases rem with
    | nil =>
      have hCs1 : cs = 1#64 := hCsL; subst hCs1
      have hPreEq : pre = lkIt.ctors := by simpa using hSplit.symm
      subst hPreEq
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
        (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
            exact ⟨rfl, rfl⟩)) fun sc mx ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx; rw [ite_eq_right (fun h => absurd h.1 (by decide))]
      exact zs3_checkCtorsEnd_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs
        hIndNm hIndNmR hAl hSlot hMeta hPre fun H' ed' m' hLe' hVer' hAl' hSlot' hMeta' hPre' => by
        by_cases hrc0 : rc = 0#32
        · subst hrc0
          obtain ⟨v_td, d0, hd0, hedVer, htdVer⟩ := hVerRc rfl
          have hLeH : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
            hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega
          have hLe0' : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' :=
            LkHeapLeOn.trans hLe0 (hLeH.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                (fun _ hq => TwoZoneReach.root hq) p hp)
          exact hOkEnd ngIdx te ta seen H' ext ed' td m' htaL hseenL (by simp at hngB; omega) hngGe0
            hLe0'
            hPreNd hPreFr (fun j hj hl =>
              let ⟨hL, hR⟩ := hSeenLive j hj hl
              ⟨liveNameIn_mono_on hLeH (heapClosed_reach H _) hR hL,
               heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH
                 (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
            ⟨v_td, d0 + 1, by omega, by omega, by rw [hVer', hedVer]; bv_omega, htdVer⟩
            hAl' hSlot' hMeta' hPre'
        · exact hErrEnd rc m' hrc0
    | cons c0 restC =>
      rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, ctyP, hcCtor, hCnmL, hCtyL⟩, hTlL⟩
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 0#32 ∧ mx = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩))
        fun sc mx ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx
      by_cases hrc0 : rc = 0#32
      · subst hrc0; rw [ite_eq_left ⟨rfl, rfl⟩]
        have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
        have hLh : LkLiveHeapInv rt H m :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have ⟨eC0, _, _, hGetC0⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
        have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
        have ⟨eCnm, _, hGetCnm, _⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by simp)
        have ⟨eCty, _, hGetCty, _⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by simp)
        have hCnmR : HeapReach H (rcSupp Rkeep) cnmP :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCnm
        have hCtyR : HeapReach H (rcSupp Rkeep) ctyP :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCty
        have hTlR : HeapReach H (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR eTl
        refine v2Obs_call1_of_has hGet (hGetC0 (by decide) m hLh _ _ ?_)
        refine v2Obs_call1_of_has hCtorNm (hGetCnm m hLh _ _ ?_)
        refine v2Obs_call1_of_has hCtorTy (hGetCty m hLh _ _ ?_)
        dsimp only; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hFDupEq : v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) =
            (cell64 (st + 8#64) pool ⋆ array64 (st + 1584#64) seen ⋆
              (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
               cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
               cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
               array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 112#64) rl ⋆ cell64 (st + 128#64) rn ⋆
               cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
               cell (t := i32) (st + 156#64) hasLE ⋆ F)) := by
          funext mx; apply propext; unfold v2IndPosExtraMem v2CcExtraMem
          constructor <;> intro h <;> fperm h
        refine ⟨seen_n.toNat, zs3_dupLoop_walk hNEq hseenL
          (by simp only [List.length_cons] at hSum; omega)
          (seenNms := pre.map LkConstructor.name) (by simp [hSnEq])
          (fun j hj hl _ => by
            have hjp : j < pre.length := by omega
            have hAt : (pre.map LkConstructor.name)[j]'(by simp; exact hjp) = (pre[j]'hjp).name :=
              List.getElem_map _
            rw [hAt]; exact hSeenLive j hjp hl)
          hCnmL hCnmR (hFDupEq ▸ hPre) (fun drc hDrc0 => ?_) seen_n.toNat 0#64 (by simp)
          (Nat.zero_le _) (fun j hj _ => by simp at hj)⟩
        unfold v2IndCtorAfterDup
        by_cases hdrc : drc ≠ 0#32
        · rw [ite_eq_left hdrc]; exact hEndErr drc hdrc
        rw [ite_eq_right hdrc]
        have hNotInPre : ∀ j (hj : j < pre.length), (pre[j]'hj).name ≠ c0.name := fun j hj => by
          have h0 := hDrc0 (Classical.not_not.mp hdrc) j (by simp; exact hj)
          rwa [List.getElem_map] at h0
        refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
          ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩⟩
        have hUpCnm : Env.ProofsUpstreamBase.UpNameAt m cnmP c0.name :=
          zs3_upNameAt_of_twoZone hPre.2.2.2.2.2.2.2.2.1 (by fperm hm) hCnmL
            (heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢
                                                  omega) hCnmR)
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun ec mEc => mEc = m ∧ (ec = 0#32 → lkenvTmp.find? c0.name = none)) hEnvCont
          (v2Obs_env_contains_aligned (pool := pool) hPre.2.2.2.1
            (by unfold v2IndTcSliceMem at hm; fperm hm) hUpCnm hAl))
          fun ec mEc ⟨hmEc, hEc0⟩ => ?_
        cases hmEc
        by_cases hec : ec ≠ 0#32
        · rw [ite_eq_left hec]; exact hEndErr 2#32 (by decide)
        rw [ite_eq_right hec]
        have hTmpAbs : lkenvTmp.find? c0.name = none := hEc0 (Classical.not_not.mp hec)
        have hC0NeInd : c0.name ≠ lkIt.name := fun he => by
          rw [he] at hTmpAbs; simp [lkenvTmp, LkEnv.find?, LkEnv.setConst] at hTmpAbs
          exact hTmpAbs.1 rfl
        have hC0Abs : lkenv.find? c0.name = none := by
          rwa [zs3_lkenv_setConst_ne hC0NeInd] at hTmpAbs
        refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
          ⟨rn, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
                     fperm hm, ?_⟩⟩
        refine ⟨_, v2_cc_name_eq_step hNEq hPre hCnmL
          (heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢
                                                omega) hCnmR) hRn
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hRnR)
          ?_, fun _ _ h => h⟩
        dsimp only
        by_cases heqr : c0.name = LkName.str lkIt.name "rec".toUTF8.toList
        · rw [ite_eq_left heqr, ite_eq_left (by decide)]; exact hEndErr 2#32 (by decide)
        rw [ite_eq_right heqr, ite_eq_right (by decide)]
        have hSnLt : seen_n.toNat < seen.length := by simp at hSum; omega
        have hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : seen_n.toNat + 1 < 2 ^ 64)]
        let seen1 := seen.set seen_n.toNat cnmP
        have hSeen1L : seen1.length = 64 := by simp [seen1, hseenL]
        exact zs3_ctorOnFresh_walk (cs := cs) (cnmP := cnmP) deps api hL2Sub ro hL1Le hB128 hL1Wf
          hSemM hSemA hIndAbs hMeta hst192 hnpLe hniLe hparL htaL hseenL hSnLt
          (by simp at hngB; omega) hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCtyL hCtyR
          hParF hAl hSlot hPre hErrEnd
          fun rc2 teF ngF ta2 HG extF tdF mG hta2 hngF hngGeF hVerG hLe2G hAlG hSlotG hPreG => by
            have hLe2G_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H HG :=
              hLe2G.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega
            have hLe0G : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HG :=
              LkHeapLeOn.trans hLe0 (hLe2G_k.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
                  (fun _ hq => TwoZoneReach.root hq) p hp)
            have hLift2G : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach HG (rcSupp Rkeep) p :=
              fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe2G_k
                (fun _ hq => TwoZoneReach.root hq) p hp
            have hLhR2 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) lh := fun _ =>
              TwoZoneReach.root (by
                have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                  ↓reduceIte]; omega)
            have hmG := hPreG.2.2.2.2.2.2.2.2.2.2.2
            have hLhG : LkLiveHeapInv rt HG mG :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hmG) hPreG.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hcConsG := lkTwoZoneCtor_monoOn hLe2G_k.to_lkHeapMonoOn hCsR hcCons
            have ⟨_, _, _, hGetTlG⟩ :=
              v2_ctor_obj_cell64 (rt := rt) hcConsG (k := 1) (by simp) (by simp)
            refine v2Obs_call1_of_has hGet (hGetTlG (by decide) mG hLhG _ _ ?_)
            exact ih (pre ++ [c0]) restC tlP (seen_n + 1#64) ngF rc2 teF ta2 seen1 HG extF tdF mG
              (by simp at hk; omega)
              (by rw [List.append_assoc, List.singleton_append]; exact hSplit)
              (by rw [hSn1, List.length_append, List.length_singleton, hSnEq])
              (by simp at hSum ⊢; omega) hta2 hSeen1L (by simp at hngB ⊢; omega)
              (Nat.le_trans hngGe0 hngGeF)
              (by rw [List.map_append, List.map_singleton]
                  exact zs3_nodup_snoc hPreNd (fun j hj => by
                    rw [List.getElem_map]; exact hNotInPre j (by simpa using hj)))
              (fun c hc => by
                rcases List.mem_append.mp hc with h1 | h2
                · exact hPreFr c h1
                · rw [List.mem_singleton.mp h2]; exact ⟨hC0Abs, hC0NeInd, heqr⟩)
              (fun h0 => ⟨ed.ver, 0, Nat.zero_le 2, by bv_omega, hVerG h0⟩)
              hLe0G
              (v2Obs_listRealizes_monoOn_s1
                (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty) hLe2G_k
                (heapClosed_reach H _) (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe2G_k
                  (heapClosed_reach H _) hq) hTlR hTlL)
              (hLift2G tlP hTlR)
              (fun j hj hl => by
                rw [List.length_append, List.length_singleton] at hj
                by_cases hje : j = pre.length
                · subst hje
                  have hSetEq : seen1[pre.length]'hl = cnmP := by
                    simp only [seen1, ← hSnEq, List.getElem_set_self]
                  rw [hSetEq, List.getElem_append_right (Nat.le_refl _)]
                  simp only [Nat.sub_self, List.getElem_cons_zero]
                  exact ⟨liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hCnmR hCnmL,
                    hLift2G cnmP hCnmR⟩
                · have hjp : j < pre.length := by omega
                  simp only [seen1, List.getElem_set_ne (by omega : seen_n.toNat ≠ j),
                    List.getElem_append_left hjp]
                  obtain ⟨hL, hR⟩ := hSeenLive j hjp (by simp [seen1] at hl; exact hl)
                  exact ⟨liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hR hL, hLift2G _ hR⟩)
              (liveLpsIn_mono_on hLe2G_k (heapClosed_reach H _) hLpsR hLpsL) (hLift2G _ hLpsR)
              (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) (TwoZoneReach.root (by
                have hne := v2_pos_liveName_ne_zero hPfx
                simp only [Rkeep, Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                  ↓reduceIte]; omega)) hPfx)
              (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift2G _ hIndNmR)
              (liveExprIn_mono_on hLe2G_k (heapClosed_reach H _) hIcR hIc) (hLift2G _ hIcR)
              (liveLevelIn_mono_on hLe2G_k (heapClosed_reach H _) hRlR hRl) (hLift2G _ hRlR)
              (liveNameIn_mono_on hLe2G_k (heapClosed_reach H _) hRnR hRn) (hLift2G _ hRnR)
              (fun j hj hjl => let ⟨fid, hpL, hpIn, hpR⟩ := hParF j hj hjl
                ⟨fid, liveExprIn_mono_on hLe2G_k (heapClosed_reach H _) hpR hpL,
                  v2FvarInLctx_mono hLe2G hPre.2.2.2.2.2.2.2.1 hLhR2 hpIn, hLift2G _ hpR⟩)
              hAlG hSlotG hPreG
      · rw [ite_eq_right (fun h => hrc0 h.2)]; exact hEndErr rc hrc0

private theorem zs3_le_trans_sub {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hR1 : ∀ q, rcSupp R3 q → rcSupp R1 q) (hR2 : ∀ q, rcSupp R3 q → rcSupp R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  let h12' := h12.anti fun _ => heapReach_mono_roots hR1
  LkHeapLeOn.trans h12' (h23.anti fun p hp => heapReach_mono_roots hR2
    (heapReach_mono_leOn_sub (heapClosed_reach H1 _) h12' (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem zs3_ctor_names_nodup_v {ctors : List LkConstructor}
    (hCtNd : (ctors.map LkConstructor.name).Nodup) :
    (ctors.map (fun c => lkNameToVName c.name)).Nodup := by
  have hMap : ctors.map (fun c => lkNameToVName c.name) =
      (ctors.map LkConstructor.name).map lkNameToVName := by simp [List.map_map]
  rw [hMap]
  have hInj : ∀ a b : LkName, lkNameToVName a = lkNameToVName b → a = b := fun a b hab => by
    have h1 := congrArg vNameToLkName hab
    rwa [vNameToLkName_lkNameToVName, vNameToLkName_lkNameToVName] at h1
  have go : ∀ {xs : List LkName}, xs.Nodup → (xs.map lkNameToVName).Nodup := by
    intro xs; induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hn; rw [List.nodup_cons] at hn; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨b, hb, hab⟩ := List.mem_map.mp hm
        hn.1 (hInj b a hab ▸ hb), ih hn.2⟩
  exact go hCtNd

private theorem zs3_ctor_fresh_v {lkenv : LkEnv} {lkIt : LkInductiveType}
    (hCtFr : ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
      c.name ≠ LkName.str lkIt.name "rec".toUTF8.toList) :
    ∀ c ∈ lkIt.ctors, lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec := fun c hc =>
  let ⟨h1, h2, h3⟩ := hCtFr c hc
  ⟨h1, fun he => h2 (by
    have := congrArg vNameToLkName he
    rwa [vNameToLkName_lkNameToVName, vNameToLkName_lkNameToVName] at this),
   fun he => h3 (by
     have hRecEq := lkMkRecName_eq_vNameMkRec lkIt.name
     have h1 := congrArg vNameToLkName he
     rw [vNameToLkName_lkNameToVName, ← hRecEq] at h1; exact h1)⟩

private theorem zs3_env_le_addIndTypes {env : Spec.VEnv} {lkenv : LkEnv} {lkIt : LkInductiveType}
    {uvars : Nat} {params indices : List VExpr} {vCtors : List VInductCtor} {resLvl : VLevel}
    {hasLEB isKB : Bool}
    (hIndAbs : lkenv.find? lkIt.name = none) (hFresh : EnvFreshAligned lkenv env) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := UnivV2IndObsDischargeL1.v2Obs_singleVd uvars params vIt resLvl
      hasLEB isKB
    env.LE (vd.addIndTypes env) := by
  refine ⟨fun nm c hc => ?_, fun _ h => by
    simpa [VInductDecl.addIndTypes, VEnv.addConstRaw,
      UnivV2IndObsDischargeL1.v2Obs_singleVd] using h⟩
  have hFrV : env.constants (lkNameToVName lkIt.name) = none := by
    simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name hIndAbs
  have hNe : nm ≠ lkNameToVName lkIt.name := fun h => by rw [h, hFrV] at hc; cases hc
  simpa [VInductDecl.addIndTypes, VEnv.addConstRaw,
    UnivV2IndObsDischargeL1.v2Obs_singleVd, hNe] using hc

private theorem zs3_wireSt3_cells_transfer
    {lkenv : LkEnv} {rt pool envRaw stRaw st lh' ln' : BitVec 64} {teF : BitVec 32}
    {HF : LkHeapMap} {extF : AllocMap} {edF : LkDecodeEnvData} {tdF : LkDecodeTcStateData}
    {lctxN' : List (BitVec 64)} {RF : Bag} {FF : Mem 64 → Prop} {mF : Mem 64}
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh' ln' teF HF extF edF tdF lctxN' RF FF mF)
    (hSlotF : v2ObsEnvSlotsMatch HF edF lkenv) (hCdF : v2ObsLctxAllCdecl HF lctxN')
    (hVerF : ∃ v_td d, 1 ≤ d ∧ d ≤ 3 ∧ edF.ver = v_td + BitVec.ofNat 64 d ∧
      tdF.envVer = lkTcEnvVerTag envRaw v_td)
    {envRaw3 stRaw3 lh3 : BitVec 64} {H3 : LkHeapMap} {ext3 : AllocMap}
    {ed3 : LkDecodeEnvData} {td3 : LkDecodeTcStateData} {lctxN3 : List (BitVec 64)}
    {R_c R_e R_t : Mem 64 → Prop}
    (hCells : (cell64 (st + 16#64) envRaw3 ⋆ cell64 (st + 168#64) lh3 ⋆
      cell64 (st + 4912#64) stRaw3 ⋆ R_c) mF)
    (hLh3 : LkLiveHeapInv rt H3 mF) (hEnv3 : sfSafeEnvInv (H3, ext3) envRaw3 ed3)
    (hLc3 : LiveLctxChainMemSafe H3 lctxN3 lh3)
    (hEd3 : (ed3.mem (H3, ext3) envRaw3 ⋆ R_e) mF)
    (hTd3 : (td3.mem (H3, ext3) stRaw3 rt pool envRaw3 ⋆ R_t) mF) :
    v2ObsEnvSlotsMatch H3 ed3 lkenv ∧ v2ObsLctxAllCdecl H3 lctxN3 ∧
    ∃ v_td d, 1 ≤ d ∧ d ≤ 3 ∧ ed3.ver = v_td + BitVec.ofNat 64 d ∧
      td3.envVer = lkTcEnvVerTag envRaw3 v_td := by
  have hmF := hPre3.2.2.2.2.2.2.2.2.2.2.2
  have hLhF : LkLiveHeapInv rt HF mF :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hmF) hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hEnvEq3 : envRaw3 = envRaw := Option.some.inj
    ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmF; fperm hmF)))
  have hStEq3 : stRaw3 = stRaw := Option.some.inj
    ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hmF; fperm hmF)))
  have hLhEq3 : lh3 = lh' := Option.some.inj
    ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hmF; fperm hmF)))
  subst envRaw3; subst stRaw3; subst lh3
  obtain ⟨_, hEdFMem⟩ : ∃ R, (edF.mem (HF, extF) envRaw ⋆ R) mF :=
    ⟨_, by unfold v2IndTcSliceMem at hmF; fperm hmF⟩
  obtain ⟨_, hTdFMem⟩ : ∃ R, (tdF.mem (HF, extF) stRaw rt pool envRaw ⋆ R) mF :=
    ⟨_, by unfold v2IndTcSliceMem at hmF; fperm hmF⟩
  have hVerEq3 := (v2ObsWire_mem_envData_eq hEnv3 hPre3.2.2.2.1 hEd3 hEdFMem).2.2.1
  have hTdVerEq3 := v2ObsWire_mem_tdEnvVer_eq hTd3 hTdFMem
  exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLhF hLh3 hPre3.2.2.2.1 hEnv3 hEdFMem hEd3 hSlotF,
    (v2ObsWire_mem_lctxAllCdecl_transfer hLhF hLh3 hPre3.2.2.2.2.2.2.2.1 hLc3 hCdF).2,
    let ⟨v_td, d, hd1, hd3, hv1, hv2⟩ := hVerF
    ⟨v_td, d, hd1, hd3, by rw [hVerEq3, hv1], by rw [hTdVerEq3, hv2]⟩⟩

private theorem zs3_match_ind_foralls {hasNat hasEqRefl : Bool} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params paramsS indices indicesS : List VExpr} {resLvl resLvlS : VLevel}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps params.length [lkIt] false) = true)
    (hParSLen : paramsS.length = params.length)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hIndTrS : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (paramsS ++ indicesS) (.sort resLvlS))) :
    params = paramsS ∧ indices = indicesS ∧ resLvl = resLvlS := by
  have hOkSbf : zs3_okSbf lkIt.type = true := by
    unfold v2MiqExtraIndDecl at hInd
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hInd
    rcases hInd with (⟨_, hEq⟩ | hNat) | ⟨_, hStr | hBa⟩
    · cases lps with | nil => cases hEq | cons u tl =>
      cases tl with | cons _ _ => cases hEq | nil =>
      cases hpl : params.length with | zero => rw [hpl] at hEq; cases hEq | succ n1 =>
      cases n1 with | zero => rw [hpl] at hEq; cases hEq | succ n2 =>
      cases n2 with | succ _ => rw [hpl] at hEq; cases hEq | zero =>
      rw [hpl] at hEq; simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true] at hEq
      have hM := hEq.1.2
      rcases hTy : lkIt.type with _ | _ | _ | _ | _ | _ | _ | ⟨_, d0, b0, _⟩ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      rcases d0 with _ | _ | _ | ⟨l0⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      rcases l0 with _ | _ | _ | _ | ⟨_⟩ | _ <;> try (rw [hTy] at hM; cases hM)
      rcases b0 with _ | _ | _ | _ | _ | _ | _ | ⟨_, d1, b1, _⟩ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      rcases d1 with ⟨i1⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      cases i1 with | succ _ => rw [hTy] at hM; cases hM | zero =>
      rcases b1 with _ | _ | _ | _ | _ | _ | _ | ⟨_, d2, b2, _⟩ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      rcases d2 with ⟨i2⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      rcases i2 with _ | ⟨_ | _⟩ <;> try (rw [hTy] at hM; cases hM)
      rcases b2 with _ | _ | _ | ⟨l2⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        try (rw [hTy] at hM; cases hM)
      cases l2 <;> try (rw [hTy] at hM; cases hM)
      rfl
    · cases lps with | cons _ _ => cases hNat | nil =>
      cases hpl : params.length with | succ _ => rw [hpl] at hNat; cases hNat | zero =>
      rw [hpl] at hNat; simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hNat
      rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hNat.1.1.1.1.1.1.2]; rfl
    · cases lps with | cons _ _ => cases hStr | nil =>
      cases hpl : params.length with | succ _ => rw [hpl] at hStr; cases hStr | zero =>
      rw [hpl] at hStr; simp only [v2MiqIsCanonStringDecl, Bool.and_eq_true] at hStr
      rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hStr.1.1.1.1.1.1.2]; rfl
    · cases lps with | cons _ _ => cases hBa | nil =>
      cases hpl : params.length with | succ _ => rw [hpl] at hBa; cases hBa | zero =>
      rw [hpl] at hBa; simp only [v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hBa
      rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hBa.1.1.1.1.1.1.2]; rfl
  have hEqV : VExpr.foralls (params ++ indices) (.sort resLvl) =
      VExpr.foralls (paramsS ++ indicesS) (.sort resLvlS) :=
    zs3_trExprS_det_sbf hOkSbf hIndTr hIndTrS
  have hFor : ∀ (xs ys : List VExpr) (u1 u2 : VLevel),
      VExpr.foralls xs (.sort u1) = VExpr.foralls ys (.sort u2) → xs = ys ∧ u1 = u2 := by
    intro xs; induction xs with
    | nil =>
      intro ys u1 u2 he; cases ys with
      | nil => injection he with hu; exact ⟨rfl, hu⟩ | cons _ _ => cases he
    | cons a xs ih =>
      intro ys u1 u2 he; cases ys with
      | nil => cases he
      | cons b ys =>
        injection he with hab htl
        obtain ⟨hxs, hu⟩ := ih ys u1 u2 htl; exact ⟨by rw [hab, hxs], hu⟩
  obtain ⟨hApp, hRL⟩ := hFor (params ++ indices) (paramsS ++ indicesS) resLvl resLvlS hEqV
  have hP : params = paramsS := by
    have h1 := congrArg (List.take params.length) hApp
    simpa [List.take_left, hParSLen] using h1
  subst hP; exact ⟨rfl, List.append_cancel_left hApp, hRL⟩

public section

/-- **Compiled Stage-3 Walk (`v2Miq_extra_stage3_walk`)**:
walks real compiled `lk_v2_ind_check_ctors` on `sfV2IndCanonPreEnv` starting from
`v2All5ZeroHypSt2` + `v2MiqExtraIndDecl`, delivering exact `V2IndObsWireSt3`,
`v2Stage3CheckOk` (at ANY `budSub`, ZERO `okDefEq`!), `v2ObsEnvMetaMatch ed3 lkenv`, and
`loadVal m3 i64 (st + 16#64) = some envRaw`! -/
theorem v2Miq_extra_stage3_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {hasNat hasEqRefl : Bool} {m2 : Mem 64} {Q2 : Post [i32]}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps params.length [lkIt] false) = true)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hSt2 : v2All5ZeroHypSt2 env lkenv rt pool envRaw st lps lkIt params indices resLvl
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hQ2 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
      "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        loadVal m3 i64 (st + 16#64) = some envRaw ∧
        (∃ vCtors,
          v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
        (∀ envRaw' H3 ext3 ed3 R_c R_e,
          (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3, ext3) envRaw' ed3 →
          (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3 lkenv)))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSpec := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.2.1
  obtain ⟨hRt, _, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, _, _, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCval, hAxVal, _, _, _, _, _,
    _, _, hCiAx, _, _, _⟩
  refine hConj hQ2 (hSpec (st, ()) m2 _ _ ?_)
  obtain ⟨hFull2, hEnv2Ld, _, hData2⟩ := hSt2
  rcases hFull2 with ⟨hNd, hIndAbs, hRecAbs, hPiSort, envRaw2, stRaw, lparams, nparams, indType,
    indName, origTy, ctors, nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta, h⟩
  rcases h with ⟨seen0, added0, idx0, min0, H2, ext1, envData, td1, lctxN', pfxNm, uRes, parFids,
    _, rest, F, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseen0L, hadd0L, hidx0L, hmin0L, hngLe, hFidsL, _, _, _, h⟩
  rcases h with ⟨hLps2, hLpsR2, hIndT2, hIndTR2, hIndNm2, hIndNmR2, hOrig2, hOrigR2, hCtors2,
    hCtorsR2, h⟩
  rcases h with ⟨hPfx2, hRnNe, hRn2, hLvNe, hLv2, hRlNe, hRl2, hRlR2, hResTr, hIcNe, hIc2,
    hParFv2, hParOk2, hFreshAt2, hLctxNd2, h⟩
  rcases h with ⟨hElNe, hElInfo, hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, h⟩
  rcases h with ⟨hKEq, hLEEq, _, _, _, _, hNoRecDom, _, _, hIndTr, hPre2, hAl2, hHook2⟩
  obtain ⟨paramsS, indicesS, resLvlS, vCtors, hParSLen, _, _, hClean, hIndTrS, _, hCMap, hPosAll,
    hCtorTr, hS3Of⟩ :=
    v2Miq_extraIndDecl_specs (budSub := budSub) hInd hIndAbs hRecAbs hFresh hCl hNatInv hNoRfInv
  obtain ⟨rfl, rfl, rfl⟩ := zs3_match_ind_foralls hInd hParSLen hIndTr hIndTrS
  have hPreInd := v2Miq_extraIndDecl_pre hInd
  have hFlags0 : lkIt.isK = false ∧ lkIt.hasLargeElim = false :=
    ⟨hPreInd.2.2.2.2.2.2.2.2.1, hPreInd.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hNotLit := zs3_not_lit_names hInd
  have hCtorAr : ∀ c ∈ lkIt.ctors,
      nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64 :=
    fun c hc => hParLen ▸ hPreInd.2.2.2.2.2.2.2.2.2.2.2.2 c hc
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl')
    (bagAdd (v2BagOfArrPrefix nparams.toNat par')
      (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
        (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hRkeepEq : Rkeep = bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) := by
    simp only [Rkeep, hRownEq]
  let Fcc := cell64 (st + 96#64) lv' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  have hPreCc : v2IndTcPre st rt pool envRaw2 stRaw lh' ln' tmpErr' H2 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m2 := by
    rw [hRownEq]
    exact (@v2Obs_st2_to_ccExtra_eq st lparams origTy lv' rl' rn' ctors nctors indType elimLvl'
      nparams isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' idx0 min0 added0 seen0 F) ▸ hPre2
  have hm2 := hPreCc.2.2.2.2.2.2.2.2.2.2.2
  have hEnvRawEq : envRaw2 = envRaw := Option.some.inj
    ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2)).symm.trans
      hEnv2Ld)
  subst envRaw2
  have ⟨hSlot2, hMeta2, hCd2, hTdVer2⟩ :=
    hData2 stRaw lh' H2 ext1 envData td1 lctxN' _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm2; fperm hm2)
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPreCc.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1)
    hPreCc.2.2.2.1 hPreCc.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm2; fperm hm2) (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm2
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps2).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrig2).1
  have hLpsRk : HeapReach H2 (rcSupp Rkeep) lparams := hRkeepEq ▸ hLpsR2
  have hIndTRk : HeapReach H2 (rcSupp Rkeep) indType := hRkeepEq ▸ hIndTR2
  have hIndNmRk : HeapReach H2 (rcSupp Rkeep) indName := hRkeepEq ▸ hIndNmR2
  have hOrigRk : HeapReach H2 (rcSupp Rkeep) origTy := hRkeepEq ▸ hOrigR2
  have hCtorsRk : HeapReach H2 (rcSupp Rkeep) ctors := hRkeepEq ▸ hCtorsR2
  have hRlRk : HeapReach H2 (rcSupp Rkeep) rl' := hRkeepEq ▸ hRlR2
  have hRnRk : HeapReach H2 (rcSupp Rkeep) rn' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnNe, bagSingle,
      ↓reduceIte]; omega)
  have hIcRk : HeapReach H2 (rcSupp Rkeep) ic' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hIcNe, bagSingle,
      ↓reduceIte]; omega)
  have hLvRk : HeapReach H2 (rcSupp Rkeep) lv' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvNe, bagSingle,
      ↓reduceIte]; omega)
  have hElRk : HeapReach H2 (rcSupp Rkeep) elimLvl' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hElNe, bagSingle,
      ↓reduceIte]; omega)
  have hParRk : ∀ j (hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl => by
    obtain ⟨hfv, _⟩ := hParFv2 j hj hjl (by omega)
    have hpos := zs3_bagOfArrPrefix_pos hj hjl (v2Obs_liveExpr_ctor_s1 hfv).1
    exact TwoZoneReach.root (by simp only [Rkeep, Rrest, rcSupp, bagAdd]; omega)
  have hLhR2 : lh' ≠ 1#64 → HeapReach H2 (rcSupp Rkeep) lh' := fun _ =>
    TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hPreCc.2.2.2.2.2.2.2.1).1
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
      omega)
  -- Walk Stage-3 prologue (`lk_inc`x3 → `cval` → `ax_val` → `cinfo` → `env_add_const` → `dec`)
  unfold v2IndCheckCtorsSpec; dsimp only
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2, ?_⟩⟩
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreCc (v2_liveName_liveObj hIndNm2)
    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk)))
    fun mA hLeA hPreA => ?_, fun _ _ h => h⟩
  let HA := H2.incAtN indName 1
  have hmA := hPreA.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lparams, _, by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmA; fperm hmA, ?_⟩
  have hLpsA := liveLpsIn_mono_on hLeA (heapClosed_reach H2 _)
    (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk)
    hLps2
  have hLpsRA : HeapReach HA (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLeA (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢
                                                      omega) hLpsRk))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreA (v2_liveLps_liveObj hLpsA).2 (Or.inr (Or.inr hLpsRA))
    fun mB hLeAB hPreB => ?_, fun _ _ h => h⟩
  let HB := HA.incAtN lparams 1
  have hLe2B : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HB :=
    zs3_le_trans_sub hLeA hLeAB
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hLe2B_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 HB :=
    hLe2B.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hmB := hPreB.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨origTy, _, by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmB; fperm hmB, ?_⟩
  have hOrigB := liveExprIn_mono_on hLe2B_k (heapClosed_reach H2 _) hOrigRk hOrig2
  have hOrigRB : HeapReach HB (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd
      (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B_k (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigRk)
  refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreB (liveExprIn_liveObjAtH hOrigB)
    (Or.inr (Or.inr hOrigRB)) fun mC hLeBC hPreC => ?_, fun _ _ h => h⟩
  let HC := HB.incAtN origTy 1
  have hLe2C : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HC :=
    zs3_le_trans_sub hLe2B hLeBC (fun _ h => h)
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hLe2C_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 HC :=
    hLe2C.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hPreC' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
    (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) (fun q => by simp only [bagAdd]; omega) hPreC
  have hmC := hPreC'.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmC; fperm hmC,
    ⟨lparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC
                    fperm hmC,
    ⟨origTy, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC
                   fperm hmC, ?_⟩⟩⟩
  refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreC'
    (liveNameIn_mono_on hLe2C_k (heapClosed_reach H2 _) hIndNmRk hIndNm2)
    (liveLpsIn_mono_on hLe2C_k (heapClosed_reach H2 _) hLpsRk hLps2)
    (liveExprIn_mono_on hLe2C_k (heapClosed_reach H2 _) hOrigRk hOrig2)
    fun cval H4 m4 hLeC4 hcval hPre4 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0]; exact fun h0 => absurd h0 (by decide)
  rw [ite_eq_right hcv0]
  refine ⟨_, v2_cc_ax_val_mk_step hAxVal hcv0 hPre4 (hcval hcv0)
    fun aval H5 m5 hLe45 haval hPre5 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hav0 : aval = 0#64
  · rw [ite_eq_left hav0]; exact fun h0 => absurd h0 (by decide)
  rw [ite_eq_right hav0]
  refine ⟨_, v2_cc_cinfo_mk_ax_step hCiAx hav0 hPre5 (haval hav0)
    fun aci H6 m6 hLe56 haci hPre6 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases haci0 : aci = 0#64
  · rw [ite_eq_left haci0]; exact fun h0 => absurd h0 (by decide)
  rw [ite_eq_right haci0]
  have hLeC5 := zs3_le_trans_sub (R3 := bagAdd envData.bag Rkeep) hLeC4 hLe45
    (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
    (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hLeC6 : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd envData.bag Rkeep))) HC H6 :=
    zs3_le_trans_sub hLeC5 hLe56 (fun _ h => h)
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H6 :=
    zs3_le_trans_sub hLe2C hLeC6 (fun _ h => h) (fun _ h => h)
  have hAl6 : V2IndObsEnvTableAligned m6 envData lkenv :=
    v2Obs_envTableAligned_of_leOn hPreCc.2.2.2.1
      (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      ((show bagAdd envData.bag (bagAdd td1.bag Rkeep) =
          bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) from by
          funext q; simp only [Rkeep, bagAdd]; omega) ▸ hPreCc.2.2.2.2.2.2.2.2.1)
      ((show bagAdd envData.bag (bagAdd td1.bag (bagAdd (v2BagOfOptPtr aci) Rkeep)) =
          bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
            (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) from by
          funext q; simp only [Rkeep, bagAdd]; omega) ▸ hPre6.2.2.2.2.2.2.2.2.1)
      (by unfold v2IndTcSliceMem at hm2; fperm hm2)
      (by have hm6' := hPre6.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm6'; fperm hm6')
      hAl2
  have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPreCc.2.2.2.1
    hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe26 hSlot2
  have hm6 := hPre6.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; fperm hm6,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6, ?_⟩⟩
  let RnonEnv6 := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
    (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
  let Fadd6 := td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))
  have hInv6S : v2HeapInv H6 (bagAdd envData.bag RnonEnv6) := by
    have hEq : bagAdd envData.bag RnonEnv6 = bagAdd td1.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
      funext q; simp only [RnonEnv6, bagAdd]; omega
    exact hEq ▸ hPre6.2.2.2.2.2.2.2.2.1
  have hSp6Add : v2EnvExtSplit ext1 envRaw envData Fadd6 :=
    v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H6) hPre6.2.2.2.2.2.2.2.2.2.1)
      fun _ hq mx hmx => hq mx (by dsimp only [Fadd6] at hmx; fperm hmx)
  refine v2Call1_mono (v2ObsWire_envAddConst_of_canon (pool := pool) deps api hL2Sub ro hL1Le hB128
    hPre6.1 hPre6.2.2.2.1 hPre6.2.2.2.2.2.1 (fun _ h => by cases h) (haci haci0)
    (TwoZoneReach.root (by
      simp only [RnonEnv6, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right haci0, bagSingle,
        ↓reduceIte]; omega)) hInv6S hSp6Add
    (by unfold v2IndTcSliceMem at hm6; dsimp only [Fadd6]; fperm hm6) hAl6 hSlot6)
    fun arc m7 ⟨H7, ext7, ed7, hSub67, hExtKeep7, hExtNew7, hEnv7, hAr7, hInv7, hFr7, hm7,
      hAddOk⟩ => ?_
  have hInv7D : v2HeapInv H7 (rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci) := by
    have hEq : rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci = bagAdd ed7.bag RnonEnv6 := by
      funext q; simp only [RnonEnv6, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right haci0,
        bagSingle]; split <;> omega
    exact hEq ▸ hInv7
  refine ⟨_, hDec (rt, aci, ()) m7 _ _ (v2HeapInv_dec hFr7 hInv7D (by fperm hm7)
    fun _ H8 m8 hle78 _ hInv8 hm8 => ?_), fun _ _ h => h⟩
  by_cases harc : arc ≠ 0#32
  · rw [ite_eq_left harc]; exact fun h0 => by by_cases h1 : arc = 1#32 <;> simp [h1] at h0
  rw [ite_eq_right harc]
  obtain ⟨hEd7Ver, hAl7, hSlot7, hQi7, hTl7⟩ := hAddOk (Classical.not_not.mp harc)
  have hMeta7 : v2ObsEnvMetaMatch ed7 lkenv :=
    ⟨by rw [hQi7]; exact hMeta2.1, by rw [hTl7]; exact hMeta2.2⟩
  have hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 :=
    zs3_le_trans_sub (hSub67.anti fun _ _ => trivial) hle78 (fun _ h => h)
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hLe28 : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 :=
    zs3_le_trans_sub hLe26 hLe68
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
  have hPre8 := zs3_mkPre8 hPre6 hExtKeep7 hExtNew7 hEnv7 hAr7 hLe68 hle78 hInv8
    (by dsimp only [Fadd6] at hm8; fperm hm8)
  have hAl8 : V2IndObsEnvTableAligned m8 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) :=
    v2Obs_envTableAligned_of_leOn hEnv7
      (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      hInv7 (by have hEq : bagAdd ed7.bag (bagAdd td1.bag Rkeep) =
                  bagAdd td1.bag (bagAdd ed7.bag Rkeep) := by funext q; simp only [bagAdd]; omega
                exact hEq ▸ hInv8)
      hm7 (by have hm8' := hPre8.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm8'; fperm hm8')
      hAl7
  have hSlot8 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag Rkeep) hEnv7 hInv8.1.1
    (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlot7
  have hLift8 : ∀ p, HeapReach H2 (rcSupp Rkeep) p → HeapReach H8 (rcSupp Rkeep) p := fun p hp =>
    heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28 (fun _ hq => TwoZoneReach.root hq) p hp
  have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ctors, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm8
                       fperm hm8,
    ⟨lkIt.ctors.length, zs3_checkCtorsLoop_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hIndAbs hMeta7 hst192 hnpLe hniLe hparL H2 ngIdx' (fun rc' _ hne h0 => absurd h0 hne)
      (fun ngF teF taF seenF HF extF edF tdF mF htaF hseenF hngF hngGeAll hLe2F hCtNd hCtFr hSeenF
        hVerF hAlF hSlotF hMetaF hPreF _ => by
        have hLiftF : ∀ p, HeapReach H2 (rcSupp Rkeep) p → HeapReach HF (rcSupp Rkeep) p :=
          fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2F
            (fun _ hq => TwoZoneReach.root hq) p hp
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh' ln' teF HF extF edF tdF lctxN'
            (bagAdd (v2BagOfOptPtr elimLvl')
              (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest))
            (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngF nindices par' taF
              (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
                (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
                 cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
                 cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
                 cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
                 cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
                 v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seenF F)))
            mF := by
          rw [← hRownEq]
          exact (@v2Obs_st2_to_ccExtra_eq st lparams origTy lv' rl' rn' ctors nctors indType
            elimLvl' nparams isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' idx0 min0 added0 seenF
            F).symm ▸ hPreF
        have hWfF := hPre3.2.2.2.2.2.2.2.2.1.1.1
        have hCdF : v2ObsLctxAllCdecl HF lctxN' :=
          v2Obs_lctxAllCdecl_mono hLe2F hPreCc.2.2.2.2.2.2.2.1 hLhR2 hCd2
        have hmF := hPre3.2.2.2.2.2.2.2.2.2.2.2
        have hCtNdV := zs3_ctor_names_nodup_v hCtNd
        have hCtFrV := zs3_ctor_fresh_v hCtFr
        have hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
            vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB := by
          rw [hKEq, hLEEq, hFlags0.1, hFlags0.2]
          exact hS3Of isRecB isImpredB hasProjsB hCtNdV hCtFrV hNoRecDom
        have hEnvLe := zs3_env_le_addIndTypes (uvars := lps.length) (params := params)
          (indices := indices) (vCtors := vCtors) (resLvl := resLvl) (hasLEB := hasLEB)
          (isKB := isKB) hIndAbs hFresh
        have hSem3 : V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB :=
          ⟨hNd, hIndAbs, hRecAbs, hCtNd,
           fun c hc => ⟨(hCtFr c hc).1, (hCtFr c hc).2.1, (hCtFrV c hc).2.2⟩,
           hCMap, Env.QuotProofs.trExprS_mono_env hEnvLe (fun _ _ h => h) hIndTr,
           fun ci lkC vC h1 h2 => by
             rw [hKEq, hLEEq, hFlags0.1, hFlags0.2]; exact hCtorTr ci lkC vC h1 h2⟩
        have hSt3 : V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB mF :=
          ⟨hSem3, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors, ngPfx,
           ngF, lh', ln', ic', nindices, lv', rl', rn', elimLvl', isNz, isImp', isK', hasPrj',
           hasEta', hasLE', isRec', teF, par', taF, seenF, added0, idx0, min0, HF, extF, edF, tdF,
           lctxN', pfxNm, uRes, rest, F,
           hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, htaF,
           hseenF, hadd0L, hidx0L, hmin0L, hngF, hCtorAr,
           fun k hk hkl => let ⟨hL, hR⟩ := hSeenF k hk hkl; ⟨hL, hRkeepEq ▸ hR⟩,
           liveLpsIn_mono_on hLe2F (heapClosed_reach H2 _) hLpsRk hLps2,
           hRkeepEq ▸ hLiftF _ hLpsRk,
           v2Obs_indType_realizes_monoOn_s1 hLe2F (heapClosed_reach H2 _) hIndTRk hIndT2,
           hRkeepEq ▸ hLiftF _ hIndTRk,
           liveNameIn_mono_on hLe2F (heapClosed_reach H2 _) hIndNmRk hIndNm2,
           hRkeepEq ▸ hLiftF _ hIndNmRk,
           liveExprIn_mono_on hLe2F (heapClosed_reach H2 _) hOrigRk hOrig2,
           hRkeepEq ▸ hLiftF _ hOrigRk,
           v2Obs_listRealizes_monoOn_s1
             (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty) hLe2F
             (heapClosed_reach H2 _)
             (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe2F (heapClosed_reach H2 _) hq)
             hCtorsRk hCtors2,
           hRkeepEq ▸ hLiftF _ hCtorsRk,
           liveNameIn_mono_on hLe2F (heapClosed_reach H2 _) (TwoZoneReach.root (by
             have hne := v2_pos_liveName_ne_zero hPfx2
             simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
               ↓reduceIte]; omega)) hPfx2,
           hRnNe, liveNameIn_mono_on hLe2F (heapClosed_reach H2 _) hRnRk hRn2,
           hLvNe, liveLevelsIn_mono_on hLe2F (heapClosed_reach H2 _) hLvRk hLv2,
           hRlNe, liveLevelIn_mono_on hLe2F (heapClosed_reach H2 _) hRlRk hRl2,
           hRkeepEq ▸ hLiftF _ hRlRk, hResTr,
           hIcNe, liveExprIn_mono_on hLe2F (heapClosed_reach H2 _) hIcRk hIc2,
           fun k hk hkl =>
             let ⟨hFv, hIn⟩ := hParFv2 k hk hkl (by omega)
             ⟨parFids[k]'(by omega),
              liveExprIn_mono_on hLe2F (heapClosed_reach H2 _) (hParRk k hk hkl) hFv,
              v2FvarInLctx_mono hLe2F hPreCc.2.2.2.2.2.2.2.1 hLhR2 hIn⟩,
           v2Obs_parLctxOk_mono hLe2F hPreCc.2.2.2.2.2.2.2.1 hLhR2
             (fun k hk hkl => hParRk k (hParLen ▸ hk) hkl) hParOk2,
           v2ObsLctxFreshAt_mono hLe2F hWfF hPreCc.2.2.2.2.2.2.2.1 hLhR2 hngGeAll hFreshAt2,
           v2ObsLctxNoDup_mono hLe2F hWfF hPreCc.2.2.2.2.2.2.2.1 hLhR2 hLctxNd2,
           hPiSort, hElNe,
           (hElInfo.imp (fun h => ⟨h.1, h.2.1, liveLevelIn_mono_on hLe2F (heapClosed_reach H2 _)
              hElRk h.2.2⟩) (fun h => ⟨h.1, let ⟨uNm, hu1, hu2⟩ := h.2
              ⟨uNm, hu1, liveLevelIn_mono_on hLe2F (heapClosed_reach H2 _) hElRk hu2⟩⟩)),
           hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, hKEq, hLEEq,
           hPre3, hAlF, hHook2⟩
        have hWire3 : V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB mF :=
          ⟨hSt3, hClean, hNotLit.1, hNotLit.2.1, hNotLit.2.2,
           (by rw [hKEq, hLEEq, hFlags0.1, hFlags0.2]; exact hPosAll),
           fun _ _ _ _ _ _ _ _ _ _ _ hCells hLh3 hEnv3 hLc3 hEd3 hTd3 =>
             zs3_wireSt3_cells_transfer hPre3 hSlotF hCdF hVerF hCells hLh3 hEnv3 hLc3 hEd3 hTd3⟩
        refine ⟨loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmF; fperm hmF),
          ⟨vCtors, hS3, hWire3⟩, fun envRaw3 H3 ext3 ed3 R_c R_e hCell3 hEnv3 hEd3 => by
            have hEnvEq3 : envRaw3 = envRaw := Option.some.inj
              ((loadVal_cell64 hCell3).symm.trans
                (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmF; fperm hmF)))
            subst envRaw3
            obtain ⟨_, hEdFMem⟩ : ∃ R, (edF.mem (HF, extF) envRaw ⋆ R) mF :=
              ⟨_, by unfold v2IndTcSliceMem at hmF; fperm hmF⟩
            have hMetaEq := v2ObsWire_mem_envMeta_eq hEnv3 hPre3.2.2.2.1 hEd3 hEdFMem
            exact ⟨hMetaEq.1 ▸ hMetaF.1, hMetaEq.2 ▸ hMetaF.2⟩⟩)
      lkIt.ctors.length [] lkIt.ctors ctors 0#64 ngIdx' 0#32 tmpErr' ta seen0 H8 ext7 td1 m8
      (Nat.le_refl _) rfl rfl (by simp; omega) htaL hseen0L (by omega) (Nat.le_refl _)
      List.nodup_nil
      (fun _ h => nomatch h)
      (fun _ => hEd7Ver.elim (fun h1 => ⟨envData.ver, 1, by omega, h1, hTdVer2⟩)
        (fun h2 => ⟨envData.ver, 2, by omega, h2, hTdVer2⟩))
      hLe28
      (v2Obs_listRealizes_monoOn_s1 (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
        hLe28 (heapClosed_reach H2 _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hq)
        hCtorsRk hCtors2)
      (hLift8 _ hCtorsRk) (fun _ h => by simp at h)
      (liveLpsIn_mono_on hLe28 (heapClosed_reach H2 _) hLpsRk hLps2) (hLift8 _ hLpsRk)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx2
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
          ↓reduceIte]; omega)) hPfx2)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hIndNmRk hIndNm2) (hLift8 _ hIndNmRk)
      (liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) hIcRk hIc2) (hLift8 _ hIcRk)
      (liveLevelIn_mono_on hLe28 (heapClosed_reach H2 _) hRlRk hRl2) (hLift8 _ hRlRk)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hRnRk hRn2) (hLift8 _ hRnRk)
      (fun j hj hjl => let ⟨hL, hIn⟩ := hParFv2 j hj hjl (by omega)
        ⟨parFids[j]'(by omega),
          liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) (hParRk j hj hjl) hL,
          v2FvarInLctx_mono hLe28 hPreCc.2.2.2.2.2.2.2.1 hLhR2 hIn, hLift8 _ (hParRk j hj hjl)⟩)
      hAl8 hSlot8 hPre8⟩⟩

end

#assert_std3 v2Miq_extra_stage3_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotS3
