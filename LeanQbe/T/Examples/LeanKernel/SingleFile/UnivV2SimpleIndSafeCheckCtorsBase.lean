/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecks1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtorsBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open UnivTcCicEnvWpBase (liveNameIn_to_lkNameMemAt lkNameMemAt_det_of_wf)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeCheckCtorsBase leaked arch imports: {arch.toList}"

public section

/-- Exact 9 extra cells/arrays read/written by `lk_v2_ind_check_ctors` beyond `v2IndPosExtraMem`. -/
@[expose] def v2CcExtraMem (st lparams origTy ctors resLvl recNm : BitVec 64)
    (isImp hasPrj hasLE : BitVec 32) (seenCtors : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
  cell64 (st + 112#64) resLvl ⋆ cell64 (st + 128#64) recNm ⋆
  cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
  cell (t := i32) (st + 156#64) hasLE ⋆ array64 (st + 1584#64) seenCtors ⋆ F

private def v2CcDomEq (A B : Mem 64 → Prop) : Prop :=
  ∀ (q : BitVec 64) (P : Mem 64 → Prop), (∀ mx, (A ⋆ P) mx → q ∈ mx) → ∀ mx, (B ⋆ P) mx → q ∈ mx

private theorem v2CcDomEq_refl (A : Mem 64 → Prop) : v2CcDomEq A A := fun _ _ h => h

private theorem v2CcDomEq_cell64 (a v1 v2 : BitVec 64) : v2CcDomEq (cell64 a v1) (cell64 a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2CcDomEq_cell32 (a : BitVec 64) (v1 v2 : BitVec 32) :
    v2CcDomEq (cell (t := i32) a v1) (cell (t := i32) a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell (t := i32) a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell32_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2CcDomEq_array64 {a : BitVec 64} {xs ys : List (BitVec 64)} (hl : xs.length =
  ys.length) :
    v2CcDomEq (array64 a xs) (array64 a ys) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (array64 a xs ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_array64_len hl hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2CcDomEq_sep {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : v2CcDomEq A1 A2) (hB : v2CcDomEq B1 B2) : v2CcDomEq (A1 ⋆ B1) (A2 ⋆ B2) := by
  intro q P h
  have h1 := hA q (B1 ⋆ P) (fun mx hmx => h mx (by fperm hmx))
  have h2 := hB q (A2 ⋆ P) (fun mx hmx => h1 mx (by fperm hmx))
  exact fun mx hmx => h2 mx (by fperm hmx)

private theorem v2_cc_outer_domEq {st rt pool envRaw stRaw lparams nparams indName origTy ctors
    indConst ngPfx nindices resLvl recNm : BitVec 64}
    {isImp hasPrj hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 : BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 seen1 seen2 : List (BitVec 64)} {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hs : seen1.length = seen2.length) :
    v2CcDomEq
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)))
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F))) := by
  have hCc : v2CcDomEq
      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)
      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F) := by
    unfold v2CcExtraMem
    refine v2CcDomEq_sep ?_ (v2CcDomEq_refl _)
    refine v2CcDomEq_sep ?_ (v2CcDomEq_array64 hs)
    exact v2CcDomEq_refl _
  have hPos : v2CcDomEq
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F)) := by
    unfold v2IndPosExtraMem sfNameGenMem
    refine v2CcDomEq_sep ?_ hCc
    refine v2CcDomEq_sep ?_ (v2CcDomEq_array64 hta)
    refine v2CcDomEq_sep ?_ (v2CcDomEq_refl _)
    refine v2CcDomEq_sep ?_ (v2CcDomEq_refl _)
    refine v2CcDomEq_sep ?_ (v2CcDomEq_sep (v2CcDomEq_refl _) (v2CcDomEq_cell64 _ _ _))
    exact v2CcDomEq_refl _
  unfold v2IndTcOuterMem sfLocalCtxMem
  refine v2CcDomEq_sep ?_ hPos
  refine v2CcDomEq_sep ?_ (v2CcDomEq_refl _)
  refine v2CcDomEq_sep ?_ (v2CcDomEq_sep (v2CcDomEq_sep (v2CcDomEq_cell64 _ _ _) (v2CcDomEq_cell64 _
    _ _)) (v2CcDomEq_refl _))
  refine v2CcDomEq_sep ?_ (v2CcDomEq_cell32 _ _ _)
  exact v2CcDomEq_refl _

theorem v2_cc_split_upd {ext : AllocMap}
    {st rt pool envRaw stRaw lparams nparams indName origTy ctors indConst ngPfx nindices
      resLvl recNm : BitVec 64} {isImp hasPrj hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 : BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 seen1 seen2 : List (BitVec 64)}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hs : seen1.length = seen2.length)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F))) := by
  intro q c hq
  rcases hSp q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right
    intro m hm
    exact v2_cc_outer_domEq hta hs q emp (fun mx hmx => hF mx (by rw [sep_emp] at hmx; exact hmx)) m
      (by rw [sep_emp]; exact hm)

/-- Exact WP spec of `lk_v2_ind_check_ctors(st)` (`26/32`, `0` leaks, `M = 0`, `fuel = 128`,
proving `seen_ctors[0..nctors)` live AND `nparams ≤ v2ForallArity c.type ≤ nparams + 64` for all
ctors!). -/
@[expose] def lkV2IndCheckCtorsSpec (rt pool : BitVec 64) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0 nindices
        resLvl recNm : BitVec 64)
      (isImp hasPrj hasLE tmpErr0 : BitVec 32)
      (params ta0 seen0 : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (envData0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag)
      (lps : List LkName) (indNm recNmV pfxNm : LkName) (origTyE indConstE : LkExpr)
      (uRes : LkLevel) (ctorList : List LkConstructor) (F : Mem 64 → Prop),
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      st + 192#64 ≠ 0#64 ∧ nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ ctorList.length ≤ 64 ∧
      params.length = 16 ∧ ta0.length = 32 ∧ seen0.length = 64 ∧
      ngIdx0.toNat + 2000000 ≤ 0xFFFFFFFF ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp Rkeep) lparams ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rkeep) indName ∧
      LiveExprIn H0 origTy origTyE ∧ HeapReach H0 (rcSupp Rkeep) origTy ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        ctorList ctors ∧ HeapReach H0 (rcSupp Rkeep) ctors ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rkeep) indConst ∧
      LiveLevelIn H0 resLvl uRes ∧ HeapReach H0 (rcSupp Rkeep) resLvl ∧
      LiveNameIn H0 recNm recNmV ∧ HeapReach H0 (rcSupp Rkeep) recNm ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
        ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
          HeapReach H0 (rcSupp Rkeep) (params[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 envData0 td0 lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) m ∧
      ∀ (rc : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' seen' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (envData' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
        ta'.length = 32 → seen'.length = 64 → ng'.toNat ≤ ngIdx0.toNat + 2000000 →
        LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF,
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
            (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mF →
              q ∈ mF) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c → q = stRaw ∨ q = envRaw ∨ (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          v2TcCacheBufs td' q = some c ∨
          (∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
              (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen' F)) mF →
                q ∈ mF)) →
        (rc = 0#32 →
          (∀ k (_hk : k < ctorList.length) (hkl : k < seen'.length),
            ∃ nm, LiveNameIn H' (seen'[k]'hkl) nm ∧ HeapReach H' (rcSupp Rkeep) (seen'[k]'hkl)) ∧
          (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
            v2ForallArity c.type ≤ nparams.toNat + 64)) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' envData' td' lctxNodes
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen' F)) m' →
        Q (rc, ()) m'

theorem v2_cc_tcPre_of_heapStep {st rt pool envRaw stRaw lh ln : BitVec 64} {e : BitVec 32}
    {H H' : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest rest' : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e H ext envData td lctxN rest F m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh) rest))))) H H')
    (hInv' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest'))))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H ext envData td F) m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln e H' ext envData td lctxN rest' F m' :=
  v2_ct_tcPre_of_heapStep hPre hle hInv' hm'

/-- `lk_level_is_geq` step over `v2IndTcPre`. -/
theorem v2_cc_level_is_geq_step {Γ : Env} {st rt pool envRaw stRaw lh ln u v : BitVec 64}
    {te : BitVec 32} {lu lv : LkLevel} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hu : LiveLevelIn H u lu)
    (huR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) u)
    (hv : LiveLevelIn H v lv)
    (hvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) v)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))))) H H' →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN rest F m' → Q (res,
        ()) m') :
    Γ "lk_level_is_geq" [i64, i64, i64, i64] [i32] (rt, pool, u, v, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hGeq
  have ⟨_, _, _, _, _, _, _, _, hInv, _, hFr, hm⟩ := hPre
  refine ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), lu, lv,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, hu, huR, hv, hvR, hm, fun res H' m' hle hInv' hres hm' =>
      hQ res H' m' hle hres (v2_ct_tcPre_of_heapStep hPre hle hInv' hm')⟩

/-- `lk_env_erase` step over `v2IndTcPre` (updating `H → H'` and `envData → envData'`, keeping `ext`
and `td`!). -/
theorem v2_cc_env_erase_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm : BitVec 64}
    {te : BitVec 32} {nmV : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hErase : Γ.Has "lk_env_erase" v2EnvEraseSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hNm : LiveNameIn H nm nmV)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest))) nm)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      envData'.es = envData.es →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData' td lctxN rest F m' → Q (rc,
        ()) m') :
    Γ "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, envRaw, nm, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hErase
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let RnonEnv := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)
  have hInvS : v2HeapInv H (bagAdd envData.bag RnonEnv) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
      bagAdd envData.bag RnonEnv := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv
  refine ⟨H, ext, RnonEnv, nmV, envData,
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F ⋆ td.mem (H, ext) stRaw rt pool envRaw,
    hEnv, hAr, hNm, hNmR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
    by unfold v2IndTcSliceMem at hm; fperm hm,
    fun rc H' envData' m' hle _ hesEq hEnv' hAr' hInv' _ hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData'.bag (bagAdd (v2BagOfOptPtr lh)
    rest))) := by
    have hEq : bagAdd envData'.bag RnonEnv = bagAdd td.bag (bagAdd envData'.bag (bagAdd
      (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv'
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, RnonEnv, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hLctx' := v2_ct_lctx_mono_bag hle (fun q => by simp only [RnonEnv, bagAdd]; omega) hLctx
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw envData' td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F) := by
    intro q c hq; rcases hSp q c hq with h | h | h | ⟨hne, rfl⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [← hesEq] at hne ⊢; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData' td
    F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData' td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H')) (by fperm hm')
    unfold v2IndTcSliceMem; fperm h1
  exact hQ rc H' envData' m' hle hesEq ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx',
    hInv'', hSp', hFr', hm''⟩

/-- `lk_v2_ind_check_positivity` step over `v2IndTcPre` + `v2IndPosExtraMem` + `v2CcExtraMem`. -/
theorem v2_cc_check_pos_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices t : BitVec 64}
    {te : BitVec 32} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {tE indConstE : LkExpr} {indNm pfxNm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaL : ta.length = 32) (hNgBud : ngIdx.toNat + 256 ≤ 0xFFFFFFFF)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F) m)
    (htE : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) t)
    (hIndC : LiveExprIn H indConst indConstE)
    (hIndCR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hParLive : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ pe, LiveExprIn H (params[k]'hkl) pe ∧
        HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
          ngPfx) rest)))) (params[k]'hkl))
    (hQ : ∀ (rc : BitVec 32) (te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat ≤ ngIdx.toNat + 256 →
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta' F) mF →
              q ∈ mF) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' envData td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta' F) m' →
      Q (rc, ()) m') :
    Γ "lk_v2_ind_check_positivity" [i64, i64] [i32] (st, t, ()) m Q (fun _ _ _ _ => False) := by
  apply hPos
  exact ⟨envRaw, stRaw, lh, ln, te, nparams, indName, indConst, ngPfx, ngIdx, nindices,
    params, ta, H, ext, envData, td, lctxN, rest, pfxNm, indNm, indConstE, tE, F,
    ⟨hNgNe, hNgBud, hnpLe, hniLe, hpL, htaL, hPfx, hIndNm, hIndNmR, hIndC, hIndCR, hParLive, hPre⟩,
    htE, htR, fun rc te' ng' ta' H' ext' td' m' ⟨hta', hng', hPres, hTc'⟩ =>
      hQ rc te' ng' ta' H' ext' td' m' hta' hng' hPres hTc'⟩

/-- `lk_env_add_const` step over `v2IndTcPre` (updating `H → H'`, `ext → ext'`, `envData →
envData'`,
preserving `td` and `v2ExtFramedSplit`!). -/
theorem v2_cc_env_add_const_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln ciPtr : BitVec 64} {te : BitVec 32} {ci : LkConstInfo}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hAdd : Γ.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hNotRec : ∀ rv, ci = .recInfo rv → False)
    (hci : LiveCInfoIn H ciPtr ci)
    (hciR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest))) ciPtr)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (envData' : LkDecodeEnvData) (m' :
      Mem 64),
      H ⊆_heap H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mF → q ∈ mF) →
        ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
        ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN rest F m' → Q (rc,
        ()) m') :
    Γ "lk_env_add_const" [i64, i64, i64, i64] [i32] (rt, pool, envRaw, ciPtr,
      ()) m Q (fun _ _ _ _ => False) := by
  apply hAdd
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let RnonEnv := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)
  have hInvS : v2HeapInv H (bagAdd envData.bag RnonEnv) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
      bagAdd envData.bag RnonEnv := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv
  refine ⟨H, ext, RnonEnv, ci, envData,
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F ⋆ td.mem (H, ext) stRaw rt pool envRaw,
    hrtNe, hEnv, hAr, fun rv h => absurd h (hNotRec rv), hci, hciR, hInvS,
    v2EnvExtSplit_of_framedSplit hSp,
    by unfold v2IndTcSliceMem at hm; fperm hm,
    fun rc H' ext' envData' m' hsub hExtKeep hExtNew hEnv' hAr' hInv' _ hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData'.bag (bagAdd (v2BagOfOptPtr lh)
    rest))) := by
    have hEq : bagAdd envData'.bag RnonEnv = bagAdd td.bag (bagAdd envData'.bag (bagAdd
      (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv'
  have hExtKeepOuter : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mF → q ∈ mF) →
      ext q = some c → ext' q = some c := fun q c hq => by
    rcases hq with rfl | rfl | hq
    · exact hExtKeep q c (Or.inr fun mX hmX => sep_mem_of_left
        (by fperm hmX : (td.mem (H, ext) q rt pool envRaw ⋆ _) mX) fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc =>
          region_mem_base (by decide) (cell_to_region (b := 8) hc))
    · exact hExtKeep q c (Or.inl rfl)
    · exact hExtKeep q c (Or.inr fun mX hmX => sep_mem_of_left hmX hq)
  have hTc' : sfSafeTcInv (H', ext') stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => False) hTc
      (lkDecodePreservesOn_of_heapLeOn (hsub.anti fun _ _ => trivial) fun _ _ h => False.elim h)
  have hLctx' := v2_ct_lctx_mono_bag (R := v2BagOfOptPtr lh) (hsub.anti fun _ _ =>
    trivial) (fun _ => Nat.le_refl _) hLctx
  have hSp' : v2ExtFramedSplit ext' 0#64 stRaw envRaw envData' td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F) :=
    v2_split_of_env_add hSp hExtNew
  have hFr' : LkExtFramed ext' (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext' envData' td
    F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext' envData' td F) m' := by
    have hKeepTd : ∀ q c, (∀ mT, td.mem (H, ext) stRaw rt pool envRaw mT → q ∈ mT) →
        ext q = some c → ext' q = some c := fun q c hq =>
      hExtKeep q c (Or.inr fun mX hmX => sep_mem_of_left (by fperm hmX : (td.mem (H,
        ext) stRaw rt pool envRaw ⋆ _) mX) hq)
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HA := H) (HB := H') (extA := ext) (extB :=
      ext') hKeepTd)
      (by fperm hm')
    unfold v2IndTcSliceMem; fperm h1
  exact hQ rc H' ext' envData' m' hsub hExtKeepOuter hExtNew
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp', hFr', hm''⟩

theorem v2_cc_extNew_of_tcPre {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m) :
    ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      v2TcCacheBufs td q = some c ∨
      (∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mF → q ∈ mF) := by
  intro q c hq
  rcases hTc.2.2.2.2.2.2.2.2.2.1 q c hq with h0 | h | h | h | h | h
  · exact absurd h0.1 (by decide)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem v2_cc_tcPre_of_baseStep {st rt pool envRaw stRaw lh ln : BitVec 64} {e : BitVec 32}
    {H H' : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {restIn restBase restOut : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e H ext envData td lctxN restIn F m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) restBase))))) H H')
    (hInv' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) restOut))))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H ext envData td F) m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln e H' ext envData td lctxN restOut F m' := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, _, hSp, _, _⟩ := hPre
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) restBase))
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
    hInv'.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
  have hAr' := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
    (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLctx' := v2_ct_lctx_mono_bag hle (fun q => by simp only [bagAdd]; omega) hLctx
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H' ext envData td
    F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv', hSp, hFr', hm''⟩

theorem v2_cc_cval_mk_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm lp ty : BitVec 64}
    {te : BitVec 32} {nmV : LkName} {lps : List LkName} {tyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCv : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hNmNe : nm ≠ 0#64) (hLpNe : lp ≠ 0#64) (hTyNe : ty ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr lp)
        (bagAdd (v2BagOfOptPtr ty) rest))) F m)
    (hNm : LiveNameIn H nm nmV) (hLp : LiveLpsIn H lp lps) (hTy : LiveExprIn H ty tyE)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkConstantVal.Realizes H' LkPersistMap.empty ⟨nmV, lps, tyE⟩ r) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_cval_mk" [i64, i64, i64, i64] [i64] (rt, nm, lp, ty, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hCv
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 Rbase nm) lp) ty) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr lp)
          (bagAdd (v2BagOfOptPtr ty) rest))))) = rcAdd1 (rcAdd1 (rcAdd1 Rbase nm) lp) ty := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hNmNe, ite_eq_right hLpNe, ite_eq_right hTyNe]
      simp only [bagSingle]; split <;> split <;> split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, nmV, lps, tyE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hNm, hLp, hTy, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hcv hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hcv (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_cc_ax_val_mk_step {Γ : Env} {st rt pool envRaw stRaw lh ln cvP : BitVec 64}
    {te isu : BitVec 32} {cv : LkConstantVal}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hAx : Γ.Has "lk_ax_val_mk" v2AxValMkSpec) (hCvNe : cvP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cvP) rest) F m)
    (hCv : LkConstantVal.Realizes H LkPersistMap.empty cv cvP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkAxiomVal.Realizes H' LkPersistMap.empty ⟨cv, isu != 0#32⟩ r) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_ax_val_mk" [i64, i64, i32] [i64] (rt, cvP, isu, ()) m Q (fun _ _ _ _ => False) := by
  apply hAx
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 Rbase cvP) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cvP) rest))) = rcAdd1 Rbase cvP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hCvNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, cv,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hCv, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hav hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hav (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_cc_cinfo_mk_ax_step {Γ : Env} {st rt pool envRaw stRaw lh ln avP : BitVec 64}
    {te : BitVec 32} {av : LkAxiomVal}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCi : Γ.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hAvNe : avP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr avP) rest) F m)
    (hAv : LkAxiomVal.Realizes H LkPersistMap.empty av avP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveCInfoIn H' r (.axInfo av)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_cinfo_mk_ax" [i64, i64] [i64] (rt, avP, ()) m Q (fun _ _ _ _ => False) := by
  apply hCi
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 Rbase avP) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr avP) rest))) = rcAdd1 Rbase avP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hAvNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, av,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hAv, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hci hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hci (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_cc_check_struct_step {Γ : Env} {st rt pool envRaw stRaw lh ln e : BitVec 64}
    {te : BitVec 32} {eE : LkExpr} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (heE : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) e)
    (hQ : ∀ (sr : BitVec 32) (m' : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m' →
      Q (sr, ()) m') :
    Γ "lk_expr_check_structural" [i64, i64] [i32] (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  apply hStruct
  have ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm⟩ := hPre
  exact ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), eE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, heE, heR, hFr, hm, fun sr m' hm' => hQ sr m' ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm'⟩⟩

theorem v2_cc_level_unary_step {Γ : Env} {fn : Sym}
    {st rt pool envRaw stRaw lh ln u : BitVec 64} {te : BitVec 32} {lu : LkLevel}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hFn : Γ.Has fn v2LevelUnaryPredSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hu : LiveLevelIn H u lu)
    (huR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) u)
    (hQ : ∀ (res : BitVec 32) (m' : Mem 64), (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m' →
      Q (res, ()) m') :
    Γ fn [i64, i64] [i32] (rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hFn
  have ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm⟩ := hPre
  exact ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), lu,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, hu, huR, hm, fun r m' hr hm' => hQ r m' hr ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr,
      hm'⟩⟩

theorem v2_cc_name_eq_step {Γ : Env} {st rt pool envRaw stRaw lh ln a b : BitVec 64}
    {te : BitVec 32} {na nb : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (ha : LiveNameIn H a na)
    (haR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) a)
    (hb : LiveNameIn H b nb)
    (hbR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) b)
    (hQ : Q (if na = nb then 1#32 else 0#32, ()) m) :
    Γ "lk_name_eq" [i64, i64, i64] [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  let Rfull := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]; exact hH,
      rfl, rfl, rfl, rfl⟩
  have hLhS := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hPairS := UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub hLh hSub.1 hSub.2.1
  have haS := liveNameIn_mono_on hLeP v2Step haR ha
  have hbS := liveNameIn_mono_on hLeP v2Step hbR hb
  have hWfS : LkHeapWf Hsub := by
    rcases hLhS with ⟨_, hsep⟩
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
    exact fun p o hp => ⟨(hwf p o hp).1, (hwf p o hp).2.1⟩
  apply hNEq; dsimp only [lkNameEqSpec]
  exact ⟨LiveNatIn Hsub, na, nb, hPairS, lkNameMemAt_det_of_wf hWfS,
    liveNameIn_to_lkNameMemAt hLhS haS, liveNameIn_to_lkNameMemAt hLhS hbS, by simpa using hQ⟩

theorem v2_cc_lctx_get_type_step {Γ : Env} {st rt pool envRaw stRaw lh ln fidP : BitVec 64}
    {te : BitVec 32} {fid : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hGetTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hFid : LiveNameIn H fidP fid)
    (hFidR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) fidP)
    (hMem : v2FvarInLctx H lctxN fid)
    (hQ : ∀ tyP tyE, LiveExprIn H tyP tyE →
      HeapReach H (rcSupp (v2BagOfOptPtr lh)) tyP → Q (tyP, ()) m) :
    Γ "lk_lctx_get_type" [i64, i64] [i64] (st + 168#64, fidP, ()) m Q (fun _ _ _ _ => False) := by
  let Rfull := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]; exact hH,
      rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hLhS := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hPairS := UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub hLh hSub.1 hSub.2.1
  have hFidS := liveNameIn_mono_on hLeP v2Step hFidR hFid
  have hLctxS := v2_ct_lctx_mono_bag hLeP (fun q => by simp only [Rfull, bagAdd]; omega)
    hPre.2.2.2.2.2.2.2.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
    simp only [rcSupp, Rfull, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hMemS := v2FvarInLctx_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hMem
  have hmLctx : (sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw)) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
  apply hGetTy
  refine v2_lctx_get_type_of_mem hPre.2.2.1 hLhS hPairS hLctxS hFidS hMemS hmLctx
    fun tyP tyE htyS htyReach => ?_
  have htyH : LiveExprIn H tyP tyE :=
    liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial htyS
  have htyR : HeapReach H (rcSupp (v2BagOfOptPtr lh)) tyP :=
    UnivMpzBoundLeBase.heapReach_mono_leOn_sub (fun _ _ _ _ => trivial) hLeBack
      (fun _ _ => trivial) _ htyReach
  exact hQ tyP tyE htyH htyR

theorem v2_cc_forall_arity_zero {rt t : BitVec 64} {H : LkHeapMap} {tE : LkExpr}
    {tagT : Nat} {m : Mem 64}
    (hLh : LkLiveHeapInv rt H m) (htL : LiveExprIn H t tE) (h7 : tagT ≠ 7)
    (hTagT : ∀ mx, LkLiveHeapInv rt H mx → ∀ Q X, Q (BitVec.ofNat 32 tagT, ()) mx →
      lkObjTagSpec (t, ()) mx Q X) (htagLe : tagT ≤ 11) :
    v2ForallArity tE = 0 := by
  cases tE with
  | forallE _ _ _ _ =>
    rcases htL with ⟨_, _, _, ⟨_, hns7, ⟨o, ho, ht7, _, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨F7, hm7⟩ := lkLiveHeapInv_obj_sep hLh ho
      have hspec := hTagT m hLh (fun (v, _) _ => v = BitVec.ofNat 32 tagT)
        (fun _ _ _ _ => False) rfl
      dsimp only [lkObjTagSpec] at hspec; rw [ite_eq_right (by rw [hns7]; decide)] at hspec
      rcases hspec with ⟨hdr2, _, hm2, heq2⟩
      have hhdr : hdr2 = o.hdr := by
        dsimp only [LkHeapObj.atPtr] at hm7
        have ha := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 t hdr2 ▸ h) hm2
        have hb := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 t o.hdr ▸ h)
          (by fperm hm7 : (LeanObjHdr.bytesRep.atPtr t o.hdr ⋆ _) m)
        have hw : hdr2.toWord = o.hdr.toWord :=
          Option.some.inj ((loadVal_cell64 (by fperm ha)).symm.trans (loadVal_cell64 (by fperm hb)))
        rw [← LeanObjHdr.fromWord_toWord hdr2, hw, LeanObjHdr.fromWord_toWord o.hdr]
      rw [hhdr] at heq2
      have htEq : tagT = 7 := by
        have h1 := congrArg BitVec.toNat heq2
        simp [BitVec.toNat_setWidth, ht7] at h1
        have htl : tagT < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt htl] at h1; exact h1.symm
      exact absurd htEq h7
    · cases hp
  | _ => rfl

theorem v2_cc_tcPre_upd {st rt pool envRaw stRaw lparams nparams indName origTy ctors
    indConst ngPfx nindices resLvl recNm : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {params : List (BitVec 64)} {lh1 lh2 ln1 ln2 ng1 ng2 : BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 seen1 seen2 : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN1 lctxN2 : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hta : ta1.length = ta2.length) (hs : seen1.length = seen2.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 e1 H ext envData td lctxN1 rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) m1)
    (hLctx2 : LiveLctxChainMemSafe H lctxN2 lh2)
    (hInv2 : v2HeapInv H (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh2) rest))))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext envData td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh2 ln2 e2 H ext envData td lctxN2 rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F)) m2 := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, _, _, hSp, _, _⟩ := hPre
  have hSp2 := v2_cc_split_upd (lh2 := lh2) (ln2 := ln2) (e2 := e2) (ng2 := ng2) hta hs hSp
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext envData td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp2 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx2, hInv2, hSp2, hFr2, hm2⟩

@[expose] def v2CcDefaultTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | _ :: ts => (default, v2CcDefaultTup ts)

@[expose] def v2CcSkipToCall (fn : Sym) : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, e =>
    match e with
    | .call (bs := bs) f _ k => if f == fn then e else v2CcSkipToCall fn n (k (v2CcDefaultTup bs))
    | .let_ (ts := ts) _ k => v2CcSkipToCall fn n (k (v2CcDefaultTup ts))
    | .load (t := t) _ k => v2CcSkipToCall fn n (k (default : Val t))
    | .store _ _ k => v2CcSkipToCall fn n k
    | .jnz _ _ fls => v2CcSkipToCall fn n fls
    | _ => e

@[expose] def v2CcOuterGroupExpr (st rt ctors : BitVec 64) : Expr Val Cont [i32] :=
  v2CcSkipToCall "lk_dec" 120 (lk_v2_ind_check_ctors_body Val Cont (st, ()) |> v2KLoad (t :=
    i64) rt)
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ctors


theorem v2_cc_pres_extKeep {st rt pool envRaw stRaw lh ln lparams nparams indName origTy
    ctors indConst ngPfx ngIdx0 nindices resLvl recNm lh2 ln2 ng2 : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 e2 : BitVec 32}
    {params ta0 seen0 ta2 seen2 : List (BitVec 64)}
    {H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {R : Bag} {F : Mem 64 → Prop}
    (hta0 : ta0.length = ta2.length) (hs0 : seen0.length = seen2.length)
    (hKeep01 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hPres : LkDecodePreservesReach (H1, ext1) (H2, ext2) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F)) mX →
          q ∈ mX)) :
    ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c :=
  fun q c hq ⟨hq0, hc16, hfit⟩ h0 => by
    have hK : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen2 F)) mX →
          q ∈ mX := by
      rcases hq with rfl | rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr fun mX hmX =>
          v2_cc_outer_domEq (lh1 := lh) (lh2 := lh2) (ln1 := ln) (ln2 := ln2)
            (e1 := tmpErr0) (e2 := e2) (ng1 := ngIdx0) (ng2 := ng2) hta0 hs0 q emp
            (fun mx hmx => hq mx (by rw [sep_emp] at hmx; exact hmx)) mX
            (by rw [sep_emp]; exact hmX)))
    exact (hPres.1.2 q c c hK ⟨hKeep01 q c hq ⟨hq0, hc16, hfit⟩ h0, hq0, Nat.le_refl c,
      hc16, hfit⟩).1

theorem v2_cc_frame_te {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m) :
    ∃ R, (cell (t := i32) (st + 164#64) te ⋆ R) m :=
  ⟨_, by have hm := h.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm⟩

theorem v2_cc_frame_np {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices : BitVec 64} {te : BitVec 32} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m) :
    ∃ R, (cell64 (st + 48#64) nparams ⋆ R) m :=
  ⟨_, by
    have hm := h.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm⟩

theorem v2_cc_frame_np_par {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices : BitVec 64} {te : BitVec 32} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m) :
    ∃ R, (cell64 (st + 48#64) nparams ⋆ array64 (st + 272#64) params ⋆ R) m :=
  ⟨_, by
    have hm := h.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm⟩

theorem v2_cc_frame_par {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices : BitVec 64} {te : BitVec 32} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m) :
    ∃ R, (array64 (st + 272#64) params ⋆ R) m :=
  ⟨_, by
    have hm := h.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm⟩

theorem v2_cc_frame_lctx {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m) :
    ∃ R, (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ R) m :=
  ⟨_, by
    have hm := h.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
    simp only [BitVec.add_assoc] at hm; fperm hm⟩

theorem v2_cc_frame_extra {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ng nindices resLvl recNm : BitVec 64} {isImp hasPrj hasLE te : BitVec 32}
    {params ta seen : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen F)) m) :
    (∃ R, (cell (t := i32) (st + 140#64) isImp ⋆ R) m) ∧
    (∃ R, (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) resLvl ⋆ R) m) ∧
    (∃ R, (cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
      cell64 (st + 112#64) resLvl ⋆ R) m) ∧
    (∃ R, (cell64 (st + 40#64) lparams ⋆ R) m) ∧
    (∃ R, (cell64 (st + 80#64) ctors ⋆ R) m) ∧
    (∃ R, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ R) m) ∧
    (∃ R, (cell64 (st + 8#64) pool ⋆ cell64 (st + 128#64) recNm ⋆ R) m) ∧
    (∃ R, (cell64 (st + 8#64) pool ⋆ array64 (st + 1584#64) seen ⋆ R) m) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩,
    ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩

end

#assert_std3 v2CcExtraMem
#assert_std3 v2_cc_split_upd
#assert_std3 lkV2IndCheckCtorsSpec
#assert_std3 v2_cc_tcPre_of_heapStep
#assert_std3 v2_cc_level_is_geq_step
#assert_std3 v2_cc_env_erase_step
#assert_std3 v2_cc_check_pos_step
#assert_std3 v2_cc_env_add_const_step
#assert_std3 v2_cc_extNew_of_tcPre
#assert_std3 v2_cc_tcPre_of_baseStep
#assert_std3 v2_cc_cval_mk_step
#assert_std3 v2_cc_ax_val_mk_step
#assert_std3 v2_cc_cinfo_mk_ax_step
#assert_std3 v2_cc_check_struct_step
#assert_std3 v2_cc_level_unary_step
#assert_std3 v2_cc_name_eq_step
#assert_std3 v2_cc_lctx_get_type_step
#assert_std3 v2_cc_forall_arity_zero
#assert_std3 v2_cc_tcPre_upd
#assert_std3 v2_cc_pres_extKeep
#assert_std3 v2_cc_frame_te
#assert_std3 v2_cc_frame_np
#assert_std3 v2_cc_frame_np_par
#assert_std3 v2_cc_frame_par
#assert_std3 v2_cc_frame_lctx
#assert_std3 v2_cc_frame_extra
#assert_std3 v2CcDefaultTup
#assert_std3 v2CcSkipToCall
#assert_std3 v2CcOuterGroupExpr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtorsBase
