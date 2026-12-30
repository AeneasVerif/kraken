/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 3b: Bounded Stage-1 Telescope Loop Walk
  (`SingleFile/UnivV2IndObsTcEngS1Loop`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Loop State & Heap-Monotonicity Helpers (`v2IndTcEng_s1_lift_keep`,
   `v2IndTcEng_s1_leOn_trans`, `v2IndTcEngS1LoopState`):**
   packages the bounded Stage-1 telescope-walk invariant over `lctxN`/`lctxNSav`, `Δ`, `par`,
   `cur`, and `v2IndTcPre`.
2. **Bounded Stage-1 Telescope Loop Walk (`s1w_loop_param`, `s1w_loop_idx`,
   `v2IndTcEng_s1_loop_walk`):**
   walks `v2IndCheckTypeLoop` (`k = nparams.toNat + 16 + 1 ≤ 33`) into
   `v2IndCheckTypeTail ... (v2IndSemS1DirectPost ...)` on real compiled
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, parameterized directly by
   `hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv` and
   `v2IndTcEngS1LoopState` using `v2IndSem_s1_mkLocalFor_direct`,
   `v2IndSem_s1_loop_open_whnf_direct`, and `v2IndSem_s1_checkTypeTail_direct` (`0` TC hyps!).
   Consumed by `SingleFile/UnivV2IndObsTcEngS1Walk` together with Shard 3's
   `v2IndTcEng_s1_tcCheck_of_engine` / `v2IndTcEngS1CheckReady` to discharge Stage-1
   `lk_v2_ind_check_type`.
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
    throwError "SingleFile.UnivV2IndObsTcEngS1Loop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (TcCastMeta lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2ObsLctxFvarOk v2Obs_lctxFvarOk_mono)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsS1CloseBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Private Loop State & Algebraic Helpers -/

public theorem v2IndTcEng_s1_lift_keep {H H' : LkHeapMap}
    {lparams indType indName origTy ctors ngPfx : BitVec 64} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H')
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) :
    LiveLpsIn H' lparams lps ∧
    LkInductiveType.Realizes H' LkPersistMap.empty lkIt indType ∧
    LiveNameIn H' indName lkIt.name ∧ LiveExprIn H' origTy lkIt.type ∧
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty)
      lkIt.ctors ctors ∧
    LiveNameIn H' ngPfx lkKernelFreshName ∧
    (HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) := by
  have hPfxNe : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx
  exact ⟨liveLpsIn_mono_on hLe (heapClosed_reach H _) hRk.1 hLps,
    v2Obs_indType_realizes_monoOn_s1 hLe (heapClosed_reach H _) hRk.2.1 hIndT,
    liveNameIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.1 hIndNm,
    liveExprIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.2.1 hOrig,
    v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe (heapClosed_reach H _) hq)
      hRk.2.2.2.2 hCtors,
    liveNameIn_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hPfxNe, bagSingle, ↓reduceIte]; omega))
      hPfx,
    ⟨heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       lparams hRk.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indType hRk.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indName hRk.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       origTy hRk.2.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       ctors hRk.2.2.2.2⟩⟩

private theorem s1w_lctx_lhR {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {R : Bag} (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, rcSupp (v2BagOfOptPtr lh) q → rcSupp R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by
      simp only [rcSupp, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]; omega))

public theorem v2IndTcEng_s1_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem s1w_foralls_snoc (xs : List VExpr) (d b : VExpr) :
    VExpr.foralls (xs ++ [d]) b = VExpr.foralls xs (.forallE d b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [VExpr.foralls, List.cons_append, List.foldr_cons]; exact congrArg _ ih

private theorem s1w_parCtx_toVCtx : ∀ (fs : List LkName) (ps : List VExpr),
    fs.length = ps.length →
    (⟨(fs.zip ps).reverse.map fun p => (some p.1, .vlam p.2)⟩ : VLCtx).toVCtx = ps.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | f :: fs, p :: ps, h => by
    have ih := s1w_parCtx_toVCtx fs ps (by simpa using h)
    have hApp : ∀ a b : List (Option LkName × VLocalDecl),
        vLCtxToVCtx (a ++ b) = vLCtxToVCtx a ++ vLCtxToVCtx b := fun a b => by
      induction a with
      | nil => rfl
      | cons e _ iha => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, iha]
    simpa [VLCtx.toVCtx, List.reverse_cons, hApp, vLCtxToVCtx] using ih

private theorem s1w_parCtx_lookupFVar : ∀ (fs : List LkName) (ps : List VExpr),
    fs.length = ps.length → fs.Nodup →
    ∀ k (_hk : k < fs.length),
      (⟨(fs.zip ps).reverse.map fun p => (some p.1, .vlam p.2)⟩ : VLCtx).lookupFVar (fs[k]'_hk) =
        some (.bvar (fs.length - 1 - k))
  | [], [], _, _, _, hk => nomatch hk
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | f :: fs, p :: ps, h, hnd, k, hk => by
    rw [List.nodup_cons] at hnd
    have hOut : ∀ (es : List (Option LkName × VLocalDecl)) (x : LkName) (d : VExpr),
        (∀ e ∈ es, match e.2 with | .vlam _ => True | .vlet _ _ => False) →
        (∀ e ∈ es, e.1 ≠ some x) →
        vLCtxLookupFVar (es ++ [(some x, .vlam d)]) x = some (.bvar es.length) := by
      intro es x d hlam hne; induction es with
      | nil => simp [vLCtxLookupFVar]
      | cons e rest ihe =>
        rcases e with ⟨nm?, ld⟩
        have hl0 := hlam (nm?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => cases hl0
        | vlam ty =>
          have ih' := ihe (fun z hz => hlam z (List.mem_cons_of_mem _ hz))
            (fun z hz => hne z (List.mem_cons_of_mem _ hz))
          cases nm? with
          | none => simp [vLCtxLookupFVar, ih', VExpr.liftN]
          | some g =>
            have hgx : (g == x) = false := beq_eq_false_iff_ne.mpr fun heq =>
              hne (some g, .vlam ty) List.mem_cons_self (by rw [heq])
            simp [vLCtxLookupFVar, hgx, ih', VExpr.liftN]
    have hSkip : ∀ (es : List (Option LkName × VLocalDecl)) (x : LkName) (d : VExpr) (v : VExpr),
        vLCtxLookupFVar es x = some v →
        vLCtxLookupFVar (es ++ [(some f, .vlam d)]) x = some v := by
      intro es x d v hlu; induction es generalizing v with
      | nil => simp [vLCtxLookupFVar] at hlu
      | cons e rest ihe =>
        rcases e with ⟨nm?, ld⟩
        cases nm? with
        | none =>
          cases ld with
          | vlam _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            cases hr : vLCtxLookupFVar rest x with
            | none => rw [hr] at hlu; cases hlu
            | some r => rw [hr] at hlu; rw [ihe r hr]; exact hlu
          | vlet _ _ => simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢; exact ihe v hlu
        | some g =>
          cases ld with
          | vlam _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            split at hlu <;> split
            · exact hlu
            · contradiction
            · contradiction
            · cases hr : vLCtxLookupFVar rest x with
              | none => rw [hr] at hlu; cases hlu
              | some r => rw [hr] at hlu; rw [ihe r hr]; exact hlu
          | vlet _ _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            split at hlu <;> split
            · exact hlu
            · contradiction
            · contradiction
            · exact ihe v hlu
    cases k with
    | zero =>
      simp only [VLCtx.lookupFVar, List.zip_cons_cons, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel,
        Nat.sub_zero]
      rw [hOut _ f p (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; trivial)
        (fun e he hEq => by
          rcases List.mem_map.mp he with ⟨⟨g, _⟩, hg, rfl⟩
          injection hEq with hgEq; subst hgEq
          exact hnd.1 (List.of_mem_zip (List.mem_reverse.mp hg)).1)]
      simp [List.length_zip, show ps.length = fs.length by simpa using h.symm]
    | succ k' =>
      have hk' : k' < fs.length := Nat.lt_of_succ_lt_succ hk
      have ih := s1w_parCtx_lookupFVar fs ps (by simpa using h) hnd.2 k' hk'
      simp only [VLCtx.lookupFVar, List.zip_cons_cons, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.getElem_cons_succ, List.length_cons]
      rw [show fs.length + 1 - 1 - (k' + 1) = fs.length - 1 - k' by omega]
      exact hSkip _ (fs[k']'hk') p (.bvar (fs.length - 1 - k')) ih

private theorem s1w_param_fvars_step {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {H H1 H5 : LkHeapMap} {lh lh1 pfv ngPfx rnm lvls i i1 : BitVec 64}
    {par lctxN lctxN1 : List (BitVec 64)} {edBag tdBag rest Rrest0 Rown1 : Bag}
    {fid : LkName} {domE : LkExpr} {domV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params : List VExpr} {Δ : VLCtx}
    (hiPar : i.toNat < par.length) (hi1Nat : i1.toNat = i.toNat + 1)
    (hParLen : i.toNat = params.length) (hPfLen : parFids.length = params.length)
    (hPdLen : parDomEs.length = params.length) (hLctxN1Eq : lctxN1 = lh1 :: lctxN)
    (hΔEq : Δ = ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩)
    (hSavLctx : LiveLctxChainMemSafe H lctxN lh) (a8 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hLe01 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd tdBag (bagAdd edBag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))))) H H1)
    (hLe15 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd edBag
      (bagAdd (v2BagOfOptPtr lh1) Rown1)))) H1 H5)
    (hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd edBag
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H H5)
    (hRown1Pfv : 0 < Rown1 pfv)
    (hFvL1 : LiveExprIn H1 pfv (.fvar fid)) (hFvMem1 : v2FvarInLctx H1 lctxN1 fid)
    (hTyDom1 : v2ObsLctxFvarTy H1 lctxN1 fid domE) (hTrDom : TrExprS env lkenv lps Δ domE domV)
    (hParFvars : ∀ j (_hj : j < i.toNat) (hjl : j < par.length)
      (hjf : j < parFids.length) (hjd : j < parDomEs.length) (hjp : j < params.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      v2ObsLctxFvarTy H lctxN (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
      TrExprS env lkenv lps
        ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        (parDomEs[j]'hjd) (params[j]'hjp)) :
    let par1 := par.set i.toNat pfv
    ∀ j (_hj : j < i1.toNat) (hjl : j < par1.length)
      (hjf : j < (parFids ++ [fid]).length) (hjd : j < (parDomEs ++ [domE]).length)
      (hjp : j < (params ++ [domV]).length),
      LiveExprIn H5 (par1[j]'hjl) (.fvar ((parFids ++ [fid])[j]'hjf)) ∧
      v2FvarInLctx H5 lctxN1 ((parFids ++ [fid])[j]'hjf) ∧
      v2ObsLctxFvarTy H5 lctxN1 ((parFids ++ [fid])[j]'hjf) ((parDomEs ++ [domE])[j]'hjd) ∧
      TrExprS env lkenv lps
        ⟨(((parFids ++ [fid]).take j).zip ((params ++ [domV]).take j)).reverse.map
          (fun p => (some p.1, .vlam p.2))⟩
        ((parDomEs ++ [domE])[j]'hjd) ((params ++ [domV])[j]'hjp) := by
  intro par1 j hj hjl hjf hjd hjp
  have hLh1R := s1w_lctx_lhR a8 (R := bagAdd edBag (bagAdd (v2BagOfOptPtr lh1) Rown1))
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  by_cases hje : j = i.toNat
  · subst hje
    have hEqP : par1[i.toNat]'hjl = pfv := List.getElem_set_self (by simp [hiPar])
    have hEqF : (parFids ++ [fid])[i.toNat]'hjf = fid := by
      rw [List.getElem_append_right (by omega)]; simp [hPfLen, hParLen]
    have hEqD : (parDomEs ++ [domE])[i.toNat]'hjd = domE := by
      rw [List.getElem_append_right (by omega)]; simp [hPdLen, hParLen]
    have hEqV : (params ++ [domV])[i.toNat]'hjp = domV := by
      rw [List.getElem_append_right (by omega)]; simp [hParLen]
    have hTkF : (parFids ++ [fid]).take i.toNat = parFids := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hTkV : (params ++ [domV]).take i.toNat = params := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hEqP, hEqF, hEqD, hEqV, hTkF, hTkV]
    have hFvR1' : HeapReach H1 (rcSupp (bagAdd edBag (bagAdd (v2BagOfOptPtr lh1) Rown1))) pfv :=
      TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)
    exact ⟨liveExprIn_mono_on hLe15 (heapClosed_reach H1 _) hFvR1' hFvL1,
      v2FvarInLctx_mono hLe15 a8 hLh1R hFvMem1,
      v2ObsLctxFvarTy_mono hLe15 a8 hLh1R hTyDom1, hΔEq ▸ hTrDom⟩
  · have hjLt : j < i.toNat := by omega
    have hjPar : j < par.length := by omega
    rw [List.getElem_set_ne (by omega) hjl, List.getElem_append_left (by omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    obtain ⟨hfv', hmem', hty', htr'⟩ := hParFvars j hjLt hjPar (by omega) (by omega) (by omega)
    have hNe' : par[j]'hjPar ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv').1
    have hR' : HeapReach H (rcSupp (bagAdd edBag
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (par[j]'hjPar) :=
      TwoZoneReach.root (by
        have hpos := v2Obs_bagOfArrPrefix_pos hjLt hjPar hNe'; simp only [rcSupp, bagAdd]; omega)
    have hLh0R := s1w_lctx_lhR hSavLctx
      (R := bagAdd tdBag (bagAdd edBag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))))
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    obtain ⟨p', dp', np', hIn', hc', he'⟩ := v2FvarInLctx_mono hLe01 hSavLctx hLh0R hmem'
    obtain ⟨p1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hp1, hcP1, hcD1, hi1', hf1',
      hu1', ht1'⟩ := v2ObsLctxFvarTy_mono hLe01 hSavLctx hLh0R hty'
    exact ⟨liveExprIn_mono_on hLe05R (heapClosed_reach H _) hR' hfv',
      v2FvarInLctx_mono hLe15 a8 hLh1R
        ⟨p', dp', np', by rw [hLctxN1Eq]; exact List.mem_cons_of_mem _ hIn', hc', he'⟩,
      v2ObsLctxFvarTy_mono hLe15 a8 hLh1R
        ⟨p1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1,
          by rw [hLctxN1Eq]; exact List.mem_cons_of_mem _ hp1, hcP1, hcD1, hi1', hf1', hu1', ht1'⟩,
      htr'⟩

@[expose] public def v2IndTcEngS1LoopState (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64)
    (lvls rnm : BitVec 64)
    (isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32)
    (ta seen0 added0 idx0 min0 : List (BitVec 64)) (envData : LkDecodeEnvData)
    (rest : Bag) (lps : List LkName) (lkIt : LkInductiveType)
    (F : Mem 64 → Prop) (k : Nat) (ngIdx lh ln cur i nidx sh : BitVec 64) (hs te : BitVec 32)
    (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
    (lctxN lctxNSav : List (BitVec 64)) (Δ : VLCtx) (curE : LkExpr) (curV : VExpr)
    (parFids : List LkName) (parDomEs : List LkExpr)
    (params indices : List VExpr) (m : Mem 64) : Prop :=
  (nparams.toNat - i.toNat) + (16 - nidx.toNat) + 1 ≤ k ∧
  ngIdx.toNat + 5000000 + (nparams.toNat - i.toNat) + (16 - nidx.toNat) ≤ 0xFFFFFFFF ∧
  i.toNat ≤ nparams.toNat ∧ nidx.toNat ≤ 16 ∧ par.length = 16 ∧
  i.toNat = params.length ∧ nidx.toNat = indices.length ∧
  parFids.length = params.length ∧ parDomEs.length = params.length ∧ parFids.Nodup ∧
  Δ.toVCtx = indices.reverse ++ params.reverse ∧
  (hs = 0#32 → lctxNSav = lctxN ∧ nidx = 0#64 ∧ indices = [] ∧
    Δ = ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩) ∧
  (i.toNat < nparams.toNat → hs = 0#32) ∧
  LiveExprIn H cur curE ∧ lkExprLC curE ∧ v2IndSemS1CurInv lkIt.type curE ∧
  TrExprS env lkenv lps Δ curE curV ∧ cur ≠ 0#64 ∧
  TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) curV) ∧
  (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
    let v := fun j => us.getD j 0
    ∃ A, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx curV A) ∧
  (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
    let v := fun j => us.getD j 0
    V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v []
      params ∧
    V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
      params.reverse indices) ∧
  LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh) ∧
  v2IndSemS1LctxInv lkIt.type H lctxN ∧ v2IndSemS1LctxInv lkIt.type H lctxNSav ∧
  (∀ p ∈ lctxNSav, p ∈ lctxN) ∧
  v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN ∧ v2ObsLctxNoDup H lctxN ∧
  v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxNSav ∧ v2ObsLctxNoDup H lctxNSav ∧
  (∀ j (_hj : j < i.toNat) (hjl : j < par.length) (hjf : j < parFids.length)
      (hjd : j < parDomEs.length) (hjp : j < params.length),
    LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
    v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
    v2ObsLctxFvarTy H lctxNSav (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
    TrExprS env lkenv lps
      ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
      (parDomEs[j]'hjd) (params[j]'hjp)) ∧
  LiveLpsIn H lparams lps ∧
  LkInductiveType.Realizes H LkPersistMap.empty lkIt indType ∧
  LiveNameIn H indName lkIt.name ∧ LiveExprIn H origTy lkIt.type ∧
  LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
    lkIt.ctors ctors ∧
  LiveNameIn H ngPfx lkKernelFreshName ∧
  LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
  LiveLevelsIn H lvls (lps.map LkLevel.param) ∧
  (let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
   HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
   HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
   HeapReach H (rcSupp Rk) ctors) ∧
  V2IndObsEnvTableAligned m envData lkenv ∧
  v2ObsEnvSlotsMatch H envData lkenv ∧ v2ObsEnvMetaMatch envData lkenv ∧
  v2ObsTdNgenFresh lkKernelFreshName H lctxN td ∧
  v2ObsLctxFvarOk H lctxN lh Δ ∧
  (let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
   v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
    (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
    (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
         cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
         cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
         cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
         cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
         v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
    m)

/-! ## 2. Direct Parameter & Index Branches of `v2IndCheckTypeLoop` -/

private theorem s1w_loop_param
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
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop}
    {k : Nat} {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
    {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {domV bdV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr} {m : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64) (hUlt : i.ult nparams = true)
    (hTrDom : TrExprS env lkenv lps Δ domE domV)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hPiDecomp : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      (∃ uA, uA.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx domV (.sort uA)) ∧
      (∃ uB, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        (domV :: Δ.toVCtx) bdV (.sort uB)))
    (hSt : v2IndTcEngS1LoopState budSub env lkenv rt pool st envRaw stRaw lparams nparams
      indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
      hasLE0 isRec0 ta seen0 added0 idx0 min0 envData rest lps lkIt F (k + 1)
      ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi)
      (.forallE domV bdV) parFids parDomEs params indices m)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav'
        Δ' curE' curV' parFids' parDomEs' params' indices' m'},
      v2IndTcEngS1LoopState budSub env lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData rest lps lkIt F k
        ngIdx' lh' ln' cur' i' nidx' sh' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' curV'
        parFids' parDomEs' params' indices' m' →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt))
        k cur' i' nidx' sh' sn' hs' m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
      if pfv = 0#64 then v2IndCheckTypeTail Γc st rt Q cur i nidx sh sn hs 15#32 m3
      else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4 =>
        v2Wr64 (st + 208#64) (i + 1#64) (fun m5 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ())
              (fun inst m7 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                  if inst = 0#64 then v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh sn hs 15#32 m8
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                    (fun cur' m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                        if cur' = 0#64 then
                          v2Rd32 (st + 164#64) (fun te' =>
                            v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh sn hs te') m10
                        else v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                          k cur' (i + 1#64) nidx sh sn hs m10) m9) m8) m7) m6) m5) m4) m3) m := by
  obtain ⟨hk, hngB, hiLe, _, hparL, hParLen, _, hPfLen, hPdLen, hPfNd, hCtxEq,
    hIdxZero, hParPhase, hCurLive, hCurLc, hCurInv, _, hCurNe, hCurV0, _, hTeleAll, hSavLctx,
    hCdN, _, _, hFrN, hNdN, _, _, hParFvars, hLps, hIndT, hIndNm, hOrig, hCtors, hPfx, hRnm,
    hLvls, hRkeepReach, hAl, hSlot, hMeta, hTdNg, hLctxOk, hPre⟩ := hSt
  let Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
  have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hUlt
  have hhs0 : hs = 0#32 := hParPhase hiLt
  obtain ⟨hSavEq, hNi0, hIdxNil, hΔEq⟩ := hIdxZero hhs0
  subst hhs0; subst lctxNSav; subst hNi0; subst hIdxNil
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hPre hSavLctx
  let Rrest0 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest)))
  have hPreMk : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)
      (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre
    have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))) =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rown))) := by
      funext q; simp only [Rrest0, Rown, bagAdd]; omega
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
    · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
        unfold v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
    · exact fun q c hq mx hmx => a11 q c hq mx (by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
    · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
      unfold v2IndPosExtraMem at a12; fperm a12
  have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag Rrest0))) cur :=
    TwoZoneReach.root (by
      simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
      omega)
  let fid := LkName.num lkKernelFreshName ngIdx.toNat
  obtain ⟨hDomNl, hDomLc, hDomNlit, hDomFd, hCurInvNext⟩ :=
    v2IndSem_s1_curInv_step (fid := fid) hCurInv
  refine v2Call1_mono (v2IndSem_s1_mkLocalFor_direct (A := domV) deps api hL2Sub ro hL1Le hB128
    hL1Wf hSemM hSemA hst192 (by omega) hPfx hCurLive hCurR0 hLctxOk hFrN hNdN hCdN hDomNl hDomLc
    hDomNlit hDomFd hTdNg hPreMk)
    fun pfv m3 ⟨H1, lh1, ln1, ngIdx1, lctxN1, hLe01, hNg1, hFr1, hNd1, hPre1, _, hfvNe⟩ => ?_
  by_cases hpfv0 : pfv = 0#64
  · rw [ite_eq_left hpfv0]
    have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
        (bagAdd (v2BagOfOptPtr cur) (if (0#32 : BitVec 32) ≠ 0#32 then
          bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (Flp ngIdx1 i par) m3 := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
      subst hpfv0
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur) (if (0#32 : BitVec 32) ≠ 0#32 then
            bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) := by
        funext q; simp only [Rrest0, Rown, bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
          ↓reduceIte, bagEmpty]; omega
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
      · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
          unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx; unfold v2IndTcOuterMem; fperm hmx)
      · exact fun q c hq mx hmx => a11 q c hq mx (by
          unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
          unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
      · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢; unfold Flp v2IndPosExtraMem; fperm a12
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64) hDec
      (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre1'
  · rw [ite_eq_right hpfv0]
    obtain ⟨_, hFvL1, hLctxN1Eq, hFvMem1, hTyDom1, hFreshDom, hFresh, hLctx1, hCd1, hTdNg1⟩ :=
      hfvNe hpfv0
    have hiPar : i.toNat < par.length := by omega
    obtain ⟨Rarr, hArr1, hArr2⟩ :=
      v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar pfv
    have hOffEq : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) := rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
    have hm3Wr1 : (cell64 (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ Rarr ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m3 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem at a12; rw [hArr1, ← hOffEq] at a12; fperm a12
    refine ⟨par[i.toNat]'hiPar, _, hm3Wr1, fun m4 hm4 => ?_⟩
    have hm4Wr2 : (cell64 (st + 208#64) i ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
         array64 (st + 272#64) (par.set i.toNat pfv) ⋆ array64 (st + 2096#64) ta ⋆
         cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
         cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆
         cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆ Frest)) m4 := by
      unfold v2CtExtraMem at hm4; rw [hArr2, ← hOffEq]; fperm hm4
    refine ⟨i, _, hm4Wr2, fun m5 hm5 => ?_⟩
    let par1 := par.set i.toNat pfv
    let i1 := i + 1#64
    have hi1Nat : i1.toNat = i.toNat + 1 := by
      dsimp only [i1]; rw [BitVec.toNat_add]; simp; omega
    let Rown1 := bagAdd (v2BagOfArrPrefix i1.toNat par1)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
    have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
        (bagAdd (v2BagOfOptPtr cur) Rown1) (Flp ngIdx1 i1 par1) m5 := by
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur) Rown1))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) := by
        funext q; simp only [Rown1, par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar,
          Rrest0, bagAdd]; omega
      have hSp5 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te (Flp ngIdx1 i1 par1)) :=
        v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) pfv
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ Rarr ⋆
              array64 (st + 2096#64) ta ⋆
              v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i1 Frest) mx
            (by unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx
                rw [hArr2, ← hOffEq] at hmx; fperm hmx) fun mA hmA =>
            v2Obs_cell64_dom_eq (st + 208#64) i i1
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
                cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
                array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
                cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆
                cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆ Frest) mA
              (by unfold v2CtExtraMem at hmA; rw [hArr1, ← hOffEq]; fperm hmA)
              fun mB hmB => h1 mB (by unfold v2IndTcOuterMem v2CtExtraMem; fperm hmB)
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, hSp5,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
          hSp5 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm5⟩
    have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
          ↓reduceIte]; omega)) hCurLive
    have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur) Rown1))))) pfv :=
      TwoZoneReach.root (by
        have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
          rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
          simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle, ↓reduceIte]; omega
        simp only [Rown1, rcSupp, bagAdd]; omega)
    refine v2IndSem_s1_loop_open_whnf_direct (decFv := false) deps api hL2Sub ro hL1Le hB128
      hGet hInst1 hDec hCurL1 hCurInv.1 hCurLc hCurNe hTrBd
      (fun us hlen hok => (hPiDecomp us hlen hok).2) hFvL1 hpfv0 hFvR1 hFresh hTdNg1 hPre5
      (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64)
        hDec (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) (by
          have hEq : bagAdd (v2BagOfOptPtr 0#64) (if (0#32 : BitVec 32) ≠ 0#32 then
              bagAdd (v2BagOfOptPtr sh) Rown1 else Rown1) = Rown1 := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false, ↓reduceIte,
              bagEmpty]; omega
          rw [hEq]; exact hP3))
      (fun te' H5 ext4 td4 m10 hteNe hP5 =>
        v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64) hDec hteNe
          (fun _ h0 => absurd h0 hteNe) (by
            have hEq : bagAdd (v2BagOfOptPtr 0#64) (if (0#32 : BitVec 32) ≠ 0#32 then
                bagAdd (v2BagOfOptPtr sh) Rown1 else Rown1) = Rown1 := by
              funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false, ↓reduceIte,
                bagEmpty]; omega
            rw [hEq]; exact hP5))
      (fun cur' te' H5 ext4 td4 m10 hc'Ne hLe15 hCur'L hCur'Lc _ hCur'Tr hCur'Ty hTdNg5
          hPre10 => ?_)
    have hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H H5 :=
      v2IndTcEng_s1_leOn_trans hLe01 hLe15
        (fun q => by simp only [Rrest0, bagAdd]; omega)
        (fun q => by simp only [par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar, bagAdd]
                     omega)
    have hLe05Rk : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
      hLe05R.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hAl10 : V2IndObsEnvTableAligned m10 envData lkenv := by
      obtain ⟨_, _, _, hEnv0, _, _, _, _, hInv0, _, _, hm0⟩ := hPre
      obtain ⟨_, _, _, _, _, _, _, _, hInv10, _, _, hm10⟩ := hPre10
      have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
        funext q; simp only [bagAdd]; omega
      exact v2Obs_envTableAligned_of_leOn hEnv0
        (hLe05R.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInv10)
        (by unfold v2IndTcSliceMem at hm0; fperm hm0)
        (by unfold v2IndTcSliceMem at hm10; fperm hm10) hAl
    have hLctx10 : v2ObsLctxFvarOk H5 lctxN1 lh1 (Δ.pushLam (some fid) domV) := by
      cases a8 with
      | nil =>
        exact v2Obs_lctxFvarOk_mono hLe15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
            ↓reduceIte, bagSingle]; omega)) hLctx1
      | cons _ hc _ _ =>
        exact v2Obs_lctxFvarOk_mono hLe15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) hLctx1
    have hLh1R := s1w_lctx_lhR a8 (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) Rown1))
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hWf5 : LkHeapWf H5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
    have hSlot10 := v2Obs_envSlotsMatch_mono (R := Rown) hPre.2.2.2.1 hWf5
      (hLe05R.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hSlot
    have hCd10 := v2IndSem_s1_lctxInv_mono hLe15 a8 hLh1R hCd1
    have hFr10 := v2ObsLctxFreshAt_mono hLe15 hWf5 a8 hLh1R (Nat.le_refl _) hFr1
    have hNd10 := v2ObsLctxNoDup_mono hLe15 hWf5 a8 hLh1R hNd1
    have hPfNd1 : (parFids ++ [fid]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hPfNd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy; rw [hy] at hxy; subst hxy
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hx
      exact hFreshDom _ _ (hParFvars j (by omega) (by omega) hj (by omega) (by omega)).2.2.1
        hjEq
    have hParFvars10 := s1w_param_fvars_step hiPar hi1Nat hParLen hPfLen hPdLen
      hLctxN1Eq hΔEq hSavLctx a8 hLe01 hLe15 hLe05R
      (by have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
            rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
            simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle, ↓reduceIte]; omega
          simp only [bagAdd]; omega)
      hFvL1 hFvMem1 hTyDom1 hTrDom hParFvars
    have hNg1B : ngIdx1.toNat + 5000000 + (nparams.toNat - i1.toNat) +
        (16 - (0#64 : BitVec 64).toNat) ≤ 0xFFFFFFFF := by
      rcases hNg1 with rfl | rfl
      · omega
      · have : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        omega
    have hTele10 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        let v := fun j => us.getD j 0
        V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v []
          (params ++ [domV]) ∧
        V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
          (params ++ [domV]).reverse [] := fun us hlen hok => by
      refine ⟨?_, trivial⟩
      have ⟨uA, hBuA, hTyA⟩ := (hPiDecomp us hlen hok).1
      rw [hCtxEq, List.reverse_nil, List.nil_append] at hTyA
      exact v2Obs_teleWFCastB_append (hTeleAll us hlen hok).1 hBuA
        (by simpa [List.append_nil] using hTyA)
    have hCurV0Next : TrExprS env lkenv lps .empty lkIt.type
        (VExpr.foralls ((params ++ [domV]) ++ []) bdV) := by
      rw [List.append_nil, s1w_foralls_snoc]; simpa only [List.append_nil] using hCurV0
    have hΔNext : Δ.pushLam (some fid) domV =
        ⟨((parFids ++ [fid]).zip (params ++ [domV])).reverse.map
          fun p => (some p.1, .vlam p.2)⟩ := by
      rw [hΔEq, List.zip_append (by omega), List.zip_cons_cons, List.zip_nil_right,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]; rfl
    obtain ⟨hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN, hRkN⟩ :=
      v2IndTcEng_s1_lift_keep hLe05Rk hLps hIndT hIndNm hOrig hCtors hPfx hRkeepReach
    exact ih (ngIdx' := ngIdx1) (lh' := lh1) (ln' := ln1) (cur' := cur')
      (i' := i1) (nidx' := 0#64) (sh' := sh) (sn' := sn) (hs' := 0#32) (te' := te')
      (par' := par1) (H' := H5) (ext' := ext4) (td' := td4) (lctxN' := lctxN1)
      (lctxNSav' := lctxN1) (Δ' := Δ.pushLam (some fid) domV)
      (curE' := bdE.instantiatePure 0 [.fvar fid] false) (curV' := bdV)
      (parFids' := parFids ++ [fid]) (parDomEs' := parDomEs ++ [domE])
      (params' := params ++ [domV]) (indices' := []) (m' := m10)
      ⟨by omega, hNg1B, by omega, by decide, by simp [par1, hparL],
       by simp [hi1Nat, hParLen], rfl, by simp [hPfLen], by simp [hPdLen], hPfNd1,
       by rw [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx]; change domV :: Δ.toVCtx = _; rw [hCtxEq]
          simp,
       fun _ => ⟨rfl, rfl, rfl, hΔNext⟩, fun _ => rfl, hCur'L, hCur'Lc, hCurInvNext, hCur'Tr,
       hc'Ne, hCurV0Next, hCur'Ty, hTele10,
       by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact hPre10.2.2.2.2.2.2.2.1,
       hCd10, hCd10, fun _ h => h, hFr10, hNd10, hFr10, hNd10, hParFvars10,
       hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN,
       liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnmNe, bagSingle, ↓reduceIte]
         omega)) hRnm,
       v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
         hLe05R (heapClosed_reach H _)
         (fun _ _ hS hl => liveLevelIn_mono_on hLe05R (heapClosed_reach H _) hS hl)
         (TwoZoneReach.root (by
           simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle, ↓reduceIte]
           omega)) hLvls,
       hRkN, hAl10, hSlot10, hMeta, hTdNg5, hLctx10,
       by dsimp only; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]; exact hPre10⟩

private theorem s1w_loop_idx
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
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop}
    {k : Nat} {ngIdx lh ln cur i nidx sh sh1 sn1 : BitVec 64} {hs hs1 te : BitVec 32}
    {par : List (BitVec 64)} {H Hs : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {domV bdV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr}
    {m ms : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hiEq : i = nparams) (hhs1 : hs1 ≠ 0#32)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hPiDecomp : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      (∃ uA, uA.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx domV (.sort uA)) ∧
      (∃ uB, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        (domV :: Δ.toVCtx) bdV (.sort uB)))
    (hSt : v2IndTcEngS1LoopState budSub env lkenv rt pool st envRaw stRaw lparams nparams
      indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
      hasLE0 isRec0 ta seen0 added0 idx0 min0 envData rest lps lkIt F (k + 1)
      ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi)
      (.forallE domV bdV) parFids parDomEs params indices m)
    (hLe0s : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H Hs)
    (hSavS : LiveLctxChainMemSafe Hs lctxNSav sh1)
    (hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
      ms)
    (hAlS : V2IndObsEnvTableAligned ms envData lkenv)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav'
        Δ' curE' curV' parFids' parDomEs' params' indices' m'},
      v2IndTcEngS1LoopState budSub env lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData rest lps lkIt F k
        ngIdx' lh' ln' cur' i' nidx' sh' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' curV'
        parFids' parDomEs' params' indices' m' →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt))
        k cur' i' nidx' sh' sn' hs' m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt
    (if ¬ (nidx.ult 16#64 = true) then
      v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 13#32 ms
     else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun lfv m4 =>
        if lfv = 0#64 then v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 15#32 m4
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
            (fun inst m6 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                  if inst = 0#64 then v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 15#32 m8
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                    (fun cur' m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                        if cur' = 0#64 then
                          v2Rd32 (st + 164#64) (fun te' =>
                            v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 te') m10
                        else v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                          k cur' i (nidx + 1#64) sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) ms) := by
  obtain ⟨hk, hngB, hiLe, _, hparL, hParLen, hIdxLen, hPfLen, hPdLen, hPfNd, hCtxEq, _, _,
    hCurLive, hCurLc, hCurInv, _, hCurNe, hCurV0, _, hTeleAll, hSavLctx, hCdN, hCdSav, hSavSub,
    hFrN, hNdN, hFrSav, hNdSav, hParFvars, hLps, hIndT, hIndNm, hOrig, hCtors, hPfx, hRnm, hLvls,
    hRkeepReach, _, hSlot, hMeta, hTdNg, hLctxOk, hPre⟩ := hSt
  let Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
  by_cases hni16 : ¬ (nidx.ult 16#64 = true)
  · rw [ite_eq_left hni16]
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
      (by simpa only [ite_eq_left hhs1] using hPreS)
  · rw [ite_eq_right hni16]
    have hniLt : nidx.toNat < 16 := by
      have h := Classical.not_not.mp hni16; simpa [BitVec.ult, decide_eq_true_eq] using h
    let RrestS := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) rest))))
    have hPreMk : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext envData td lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) RrestS)
        (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
           cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
           array64 (st + 2096#64) ta ⋆
           v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) ms := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPreS
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) RrestS))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown)))) := by
        funext q; simp only [RrestS, Rown, bagAdd]; omega
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
      · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
          unfold v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
      · exact fun q c hq mx hmx => a11 q c hq mx (by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
      · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢; unfold v2IndPosExtraMem at a12; fperm a12
    have hPfxS : LiveNameIn Hs ngPfx lkKernelFreshName :=
      liveNameIn_mono_on hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
        have hNe := v2_pos_liveName_ne_zero hPfx
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs]
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hNe, bagSingle, ↓reduceIte]; omega
        · rw [ite_eq_right hhs]
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hNe, bagSingle, ↓reduceIte]
          omega))
        hPfx
    have hCurS : LiveExprIn Hs cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)) hCurLive
    have hCurRS : HeapReach Hs (rcSupp (bagAdd td.bag (bagAdd envData.bag RrestS))) cur :=
      TwoZoneReach.root (by
        simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
          ↓reduceIte]; omega)
    have hLh0R : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))) lh :=
      s1w_lctx_lhR hPre.2.2.2.2.2.2.2.1 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hLctxS : v2ObsLctxFvarOk Hs lctxN lh Δ := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil =>
        exact v2Obs_lctxFvarOk_mono hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
            ↓reduceIte, bagSingle]; omega)) hLctxOk
      | cons _ hc _ _ =>
        exact v2Obs_lctxFvarOk_mono hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) hLctxOk
    have hWfS : LkHeapWf Hs := hPreS.2.2.2.2.2.2.2.2.1.1.1
    have hFrNS := v2ObsLctxFreshAt_mono hLe0s hWfS hPre.2.2.2.2.2.2.2.1 hLh0R (Nat.le_refl _) hFrN
    have hNdNS := v2ObsLctxNoDup_mono hLe0s hWfS hPre.2.2.2.2.2.2.2.1 hLh0R hNdN
    have hCdNS := v2IndSem_s1_lctxInv_mono hLe0s hPre.2.2.2.2.2.2.2.1 hLh0R hCdN
    have hTdNgS : v2ObsTdNgenFresh lkKernelFreshName Hs lctxN td :=
      v2ObsWire_tdNgenFresh_mono (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
        hPre.2.2.2.2.2.2.2.1
        (hLe0s.anti fun _ => heapReach_mono_roots fun q hq => by
          by_cases hhs : hs ≠ 0#32 <;>
            simp only [hhs, ↓reduceIte, rcSupp, bagAdd, Rown] at hq ⊢ <;> omega) hTdNg
    let fid := LkName.num lkKernelFreshName ngIdx.toNat
    obtain ⟨hDomNl, hDomLc, hDomNlit, hDomFd, hCurInvNext⟩ :=
      v2IndSem_s1_curInv_step (fid := fid) hCurInv
    refine v2Call1_mono (v2IndSem_s1_mkLocalFor_direct (A := domV) deps api hL2Sub ro hL1Le hB128
      hL1Wf hSemM hSemA hst192 (by omega) hPfxS hCurS hCurRS hLctxS hFrNS hNdNS hCdNS hDomNl hDomLc
      hDomNlit hDomFd hTdNgS hPreMk)
      fun lfv m4 ⟨H1, lh1, ln1, ngIdx1, lctxN1, hLeS1, hNg1, hFr1, hNd1, hPre1, _, hfvNe⟩ => ?_
    by_cases hlfv0 : lfv = 0#64
    · rw [ite_eq_left hlfv0]
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
          (bagAdd (v2BagOfOptPtr cur) (if hs1 ≠ 0#32 then
            bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
          (Flp ngIdx1 i par) m4 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
        subst hlfv0
        have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr cur) (if hs1 ≠ 0#32 then
              bagAdd (v2BagOfOptPtr sh1) Rown else Rown)))) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) RrestS)))) := by
          funext q; rw [ite_eq_left hhs1]
          simp only [RrestS, Rown, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
        · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
            unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx; unfold v2IndTcOuterMem; fperm hmx)
        · exact fun q c hq mx hmx => a11 q c hq mx (by
            unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
        · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢; unfold Flp v2IndPosExtraMem; fperm a12
      exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
        (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre1'
    · rw [ite_eq_right hlfv0]
      obtain ⟨_, hFvL1, hLctxN1Eq, _, _, _, hFresh, hLctx1, hCd1, hTdNg1⟩ := hfvNe hlfv0
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lfv)
            (bagAdd (v2BagOfOptPtr sh1) Rown))) (Flp ngIdx1 i par) m4 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
        have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lfv)
              (bagAdd (v2BagOfOptPtr sh1) Rown))))) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr ngPfx) RrestS)))) := by
          funext q; simp only [RrestS, Rown, bagAdd]; omega
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
        · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
            unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx; unfold v2IndTcOuterMem; fperm hmx)
        · exact fun q c hq mx hmx => a11 q c hq mx (by
            unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
        · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢; unfold Flp v2IndPosExtraMem; fperm a12
      have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
        liveExprIn_mono_on hLeS1 (heapClosed_reach Hs _) (TwoZoneReach.root (by
          simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
            ↓reduceIte]; omega)) hCurS
      have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr sh1) Rown))))))) lfv :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hlfv0, bagSingle, ↓reduceIte]
          omega)
      refine v2IndSem_s1_loop_open_whnf_direct (decFv := true) deps api hL2Sub ro hL1Le hB128
        hGet hInst1 hDec hCurL1 hCurInv.1 hCurLc hCurNe hTrBd
        (fun us hlen hok => (hPiDecomp us hlen hok).2) hFvL1 hlfv0 hFvR1 hFresh hTdNg1 hPre1'
        (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1)
          (nidx := nidx) hDec (by decide : (15#32 : BitVec 32) ≠ 0#32)
          (fun _ h0 => absurd h0 (by decide)) (by
            have hEq : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                bagAdd (v2BagOfOptPtr sh1) Rown else Rown) =
                bagAdd (v2BagOfOptPtr sh1) Rown := by
              funext q; rw [ite_eq_left hhs1]
              simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
            exact hEq.symm ▸ hP3))
        (fun te' H5 ext4 td4 m10 hteNe hP5 =>
          v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx)
            hDec hteNe (fun _ h0 => absurd h0 hteNe) (by
              have hEq : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                  bagAdd (v2BagOfOptPtr sh1) Rown else Rown) =
                  bagAdd (v2BagOfOptPtr sh1) Rown := by
                funext q; rw [ite_eq_left hhs1]
                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
              exact hEq.symm ▸ hP5))
        (fun cur' te' H5 ext4 td4 m10 hc'Ne hLe15 hCur'L hCur'Lc _ hCur'Tr hCur'Ty hTdNg5
            hPre10 => ?_)
      have hLeS5 := v2IndTcEng_s1_leOn_trans hLeS1 hLe15
        (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh1) Rown))
        (fun q => by simp only [RrestS, Rown, bagAdd]; omega)
        (fun q => by simp only [bagAdd]; omega)
      have hLe05R := v2IndTcEng_s1_leOn_trans hLe0s hLeS5
        (R3 := bagAdd envData.bag Rown)
        (fun q => by
          by_cases hhs : hs ≠ 0#32
          · simp only [bagAdd, Rown, ite_eq_left hhs]; omega
          · simp only [bagAdd, Rown, ite_eq_right hhs]; omega)
        (fun q => by simp only [Rown, bagAdd]; omega)
      have hLe05Rk : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
        hLe05R.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
      have hAl10 : V2IndObsEnvTableAligned m10 envData lkenv := by
        obtain ⟨_, _, _, hEnvS, _, _, _, _, hInvS, _, _, hmS⟩ := hPreS
        obtain ⟨_, _, _, _, _, _, _, _, hInv10, _, _, hm10⟩ := hPre10
        have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
          funext q; simp only [bagAdd]; omega
        exact v2Obs_envTableAligned_of_leOn hEnvS
          (hLeS5.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (hSw _ _ _ ▸ hInvS) (hSw _ _ _ ▸ hInv10)
          (by unfold v2IndTcSliceMem at hmS; fperm hmS)
          (by unfold v2IndTcSliceMem at hm10; fperm hm10) hAlS
      have hLctx10 : v2ObsLctxFvarOk H5 lctxN1 lh1 (Δ.pushLam (some fid) domV) := by
        cases hPre1'.2.2.2.2.2.2.2.1 with
        | nil =>
          exact v2Obs_lctxFvarOk_mono hLe15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
              ↓reduceIte, bagSingle]; omega)) hLctx1
        | cons _ hc _ _ =>
          exact v2Obs_lctxFvarOk_mono hLe15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
            omega)) hLctx1
      have hSav10 : LiveLctxChainMemSafe H5 lctxNSav sh1 := by
        cases hSavS with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hLeS5 (heapClosed_reach Hs _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
            omega)) (.cons hnin hc hent htl)
      have hNgLe1 : ngIdx.toNat ≤ ngIdx1.toNat := by
        rcases hNg1 with rfl | rfl
        · exact Nat.le_refl _
        · rw [BitVec.toNat_add]; simp; omega
      have hLh1R := s1w_lctx_lhR hPre1'.2.2.2.2.2.2.2.1
        (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hWf5 : LkHeapWf H5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
      have hSlot10 := v2Obs_envSlotsMatch_mono (R := Rown) hPre.2.2.2.1 hWf5 hLe05R hSlot
      have hCd10 := v2IndSem_s1_lctxInv_mono hLe15 hPre1'.2.2.2.2.2.2.2.1 hLh1R hCd1
      have hFr10 := v2ObsLctxFreshAt_mono hLe15 hWf5 hPre1'.2.2.2.2.2.2.2.1 hLh1R (Nat.le_refl _)
        hFr1
      have hNd10 := v2ObsLctxNoDup_mono hLe15 hWf5 hPre1'.2.2.2.2.2.2.2.1 hLh1R hNd1
      have hSavShR := s1w_lctx_lhR hSavS
        (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh1) Rown))
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hSav0R : (if hs ≠ 0#32 then sh else lh) ≠ 1#64 →
          HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
              else Rown)))))) (if hs ≠ 0#32 then sh else lh) :=
        s1w_lctx_lhR hSavLctx fun q hq => by
          by_cases hhs : hs ≠ 0#32
          · rw [ite_eq_left hhs] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
          · rw [ite_eq_right hhs] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hCdSav10 := v2IndSem_s1_lctxInv_mono hLeS5 hSavS hSavShR
        (v2IndSem_s1_lctxInv_mono hLe0s hSavLctx hSav0R hCdSav)
      have hFrSav10 := v2ObsLctxFreshAt_mono hLeS5 hWf5 hSavS hSavShR hNgLe1
        (v2ObsLctxFreshAt_mono hLe0s hWfS hSavLctx hSav0R (Nat.le_refl _) hFrSav)
      have hNdSav10 := v2ObsLctxNoDup_mono hLeS5 hWf5 hSavS hSavShR
        (v2ObsLctxNoDup_mono hLe0s hWfS hSavLctx hSav0R hNdSav)
      have hParFvars10 : ∀ j (_hj : j < i.toNat) (hjl : j < par.length)
          (hjf : j < parFids.length) (hjd : j < parDomEs.length) (hjp : j < params.length),
          LiveExprIn H5 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
          v2FvarInLctx H5 lctxNSav (parFids[j]'hjf) ∧
          v2ObsLctxFvarTy H5 lctxNSav (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
          TrExprS env lkenv lps
            ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[j]'hjd) (params[j]'hjp) := by
        intro j hj hjl hjf hjd hjp
        obtain ⟨hfv', hmem', hty', htr'⟩ := hParFvars j hj hjl hjf hjd hjp
        have hR' : HeapReach H (rcSupp (bagAdd envData.bag Rown)) (par[j]'hjl) :=
          TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl (v2Obs_liveExpr_ctor_s1 hfv').1
            simp only [Rown, rcSupp, bagAdd]; omega)
        exact ⟨liveExprIn_mono_on hLe05R (heapClosed_reach H _) hR' hfv',
          v2FvarInLctx_mono hLeS5 hSavS hSavShR (v2FvarInLctx_mono hLe0s hSavLctx hSav0R hmem'),
          v2ObsLctxFvarTy_mono hLeS5 hSavS hSavShR
            (v2ObsLctxFvarTy_mono hLe0s hSavLctx hSav0R hty'), htr'⟩
      have hni1Nat : (nidx + 1#64).toNat = nidx.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
      have hNg1B : ngIdx1.toNat + 5000000 + (nparams.toNat - i.toNat) +
          (16 - (nidx + 1#64).toNat) ≤ 0xFFFFFFFF := by
        rcases hNg1 with rfl | rfl
        · omega
        · have : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          omega
      have hTele10 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          let v := fun j => us.getD j 0
          V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
            [] params ∧
          V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
            params.reverse (indices ++ [domV]) := fun us hlen hok => by
        refine ⟨(hTeleAll us hlen hok).1, ?_⟩
        have ⟨uA, hBuA, hTyA⟩ := (hPiDecomp us hlen hok).1
        rw [hCtxEq] at hTyA
        exact v2Obs_teleWFCastB_append (hTeleAll us hlen hok).2 hBuA hTyA
      have hCurV0Next : TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ (indices ++ [domV])) bdV) := by
        rw [← List.append_assoc, s1w_foralls_snoc]; exact hCurV0
      obtain ⟨hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN, hRkN⟩ :=
        v2IndTcEng_s1_lift_keep hLe05Rk hLps hIndT hIndNm hOrig hCtors hPfx hRkeepReach
      exact ih (ngIdx' := ngIdx1) (lh' := lh1) (ln' := ln1) (cur' := cur')
        (i' := i) (nidx' := nidx + 1#64) (sh' := sh1) (sn' := sn1) (hs' := hs1) (te' := te')
        (par' := par) (H' := H5) (ext' := ext4) (td' := td4) (lctxN' := lctxN1)
        (lctxNSav' := lctxNSav) (Δ' := Δ.pushLam (some fid) domV)
        (curE' := bdE.instantiatePure 0 [.fvar fid] false) (curV' := bdV)
        (parFids' := parFids) (parDomEs' := parDomEs)
        (params' := params) (indices' := indices ++ [domV]) (m' := m10)
        ⟨by rw [hni1Nat]; omega, hNg1B, hiLe, by rw [hni1Nat]; omega, hparL, hParLen,
         by simp [hni1Nat, hIdxLen], hPfLen, hPdLen, hPfNd,
         by rw [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx]; change domV :: Δ.toVCtx = _; rw [hCtxEq]
            simp,
         fun h0 => absurd h0 hhs1, fun hlt => by have := congrArg BitVec.toNat hiEq; omega,
         hCur'L, hCur'Lc, hCurInvNext, hCur'Tr, hc'Ne, hCurV0Next, hCur'Ty, hTele10,
         by rwa [ite_eq_left hhs1], hCd10, hCdSav10,
         fun p hp => hLctxN1Eq ▸ List.mem_cons_of_mem _ (hSavSub p hp),
         hFr10, hNd10, hFrSav10, hNdSav10, hParFvars10,
         hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN,
         liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
           simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnmNe, bagSingle,
             ↓reduceIte]; omega)) hRnm,
         v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
           hLe05R (heapClosed_reach H _)
           (fun _ _ hS hl => liveLevelIn_mono_on hLe05R (heapClosed_reach H _) hS hl)
           (TwoZoneReach.root (by
             simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
               ↓reduceIte]; omega)) hLvls,
         hRkN, hAl10, hSlot10, hMeta, hTdNg5, hLctx10,
         by dsimp only; rw [ite_eq_left hhs1]; exact hPre10⟩

public theorem v2IndTcEng_s1_loop_walk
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
    (hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv)
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop}
    (hTag : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_obj_tag" lkObjTagSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hNZ : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hMetaSt0 : v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64) :
    ∀ (k : Nat) {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
      {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
      {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
      {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr} {m : Mem 64},
      v2IndTcEngS1LoopState budSub env lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData rest lps lkIt F k
        ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ curE curV
        parFids parDomEs params indices m →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt))
        k cur i nidx sh sn hs m := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSt; have := hSt.1; omega
  | succ k ih =>
    intro ngIdx lh ln cur i nidx sh sn hs te par H ext td lctxN lctxNSav
      Δ curE curV parFids parDomEs params indices m hSt
    have hSt_ := hSt
    obtain ⟨hk, hngB, hiLe, hniLe, hparL, hParLen, hIdxLen, hPfLen, hPdLen, hPfNd, hCtxEq,
      hIdxZero, _, hCurLive, _, hCurInv, hCurTr, hCurNe, hCurV0, hCurTy, hTeleAll,
      hSavLctx, _, hCdSav, hSavSub, _, _, hFrSav, hNdSav, hParFvars, hLps, hIndT, hIndNm, hOrig,
      hCtors, hPfx, hRnm, hLvls, hRkeepReach, hAl, hSlot, hMeta, hTdNg, _, hPre⟩ := hSt_
    let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
    let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
      cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
      v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    unfold v2IndCheckTypeLoop
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh hCurLive) fun tag m1 ⟨hm1Eq, hTag7⟩ => ?_
    cases hm1Eq
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨un, domE, bdE, bi, rfl⟩ := hTag7.mp ht7
      cases hCurTr with
      | forallE hTrDom hTrBd =>
        rename_i domV bdV
        have hPiDecomp : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
            let v := fun j => us.getD j 0
            (∃ uA, uA.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx domV (.sort uA)) ∧
            (∃ uB, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
              (domV :: Δ.toVCtx) bdV (.sort uB)) := fun us hlen hok => by
          obtain ⟨A, hA⟩ := hCurTy us hlen hok
          obtain ⟨h1, uB, _, h2⟩ := v2Obs_teleWFCastB_pi_step hmE hA
          exact ⟨h1, uB, h2⟩
        have hmNp : (cell64 (st + 48#64) nparams ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
             td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
             sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
             sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
             array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
             v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm
        refine ⟨nparams, _, hmNp, ?_⟩
        dsimp only
        by_cases hUlt : i.ult nparams = true
        · rw [ite_eq_left hUlt]
          exact s1w_loop_param deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hGet hInst1 hDec
            hst192 hnpLe hRnmNe hLvlsNe hUlt hTrDom hTrBd hPiDecomp hSt ih
        · rw [ite_eq_right hUlt]
          have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
            have : ¬ i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hUlt
            omega)
          by_cases hhs0 : hs = 0#32
          · rw [ite_eq_left hhs0]; subst hhs0
            obtain ⟨hSavEq, _, _, _⟩ := hIdxZero rfl; subst lctxNSav
            simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hPre hSavLctx
            obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0,
              hm0⟩ := hPre
            have hmSp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
                (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                 td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
                 cell64 (st + 184#64) pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 Flp ngIdx i par)) m := by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0
              unfold Flp; fperm hm0
            refine ⟨lh, _, by fperm hmSp, ⟨ln, _, by fperm hmSp, ?_⟩⟩
            dsimp only
            have hLhObj : LkLiveObjAtH H lh := by
              cases hLctxC0 with
              | nil => exact Or.inr (Or.inl (by decide))
              | cons _ hc _ _ =>
                rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
                · exact Or.inr (Or.inr ⟨o, ho⟩)
                · cases hp
            have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
                HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown))))) lh := by
              cases hLctxC0 with
              | nil => exact Or.inr (Or.inl (by decide))
              | cons _ hc _ _ =>
                exact Or.inr (Or.inr (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                    ↓reduceIte]; omega)))
            refine v2Call_mono (v2Obs_call0_of_has hInc
              (v2HeapInv_inc hInv0 hLhObj hLhReach hm0
                (fun ms hle0s hInvS hms => And.intro hle0s (And.intro hInvS hms))))
              fun _ ms ⟨hle0s, hInvS, hms⟩ => ?_
            have hle0sOn : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown))))))
                H (H.incAtN lh 1) := hle0s.anti fun _ _ => trivial
            have hLhNe : lh ≠ 0#64 := by
              cases hLctxC0 with
              | nil => decide
              | cons _ hc _ _ => exact hc.1
            have hInvS' : v2HeapInv (H.incAtN lh 1) (bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr lh) Rown))))) := by
              have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown)))) =
                  rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr cur) Rown)))) lh := by
                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hLhNe, bagSingle]
                split <;> omega
              exact hEq ▸ hInvS
            have hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te (H.incAtN lh 1) ext envData td
                lctxN (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown))
                (Flp ngIdx i par) ms :=
              v2Obs_tcPre_of_heapStep_s1
                ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩
                (hle0sOn.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hInvS' hms
            have hAlS : V2IndObsEnvTableAligned ms envData lkenv := by
              obtain ⟨_, _, _, _, _, _, _, _, hInvS1, _, _, hmS1⟩ := hPreS
              have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
                fun a b c => by funext q; simp only [bagAdd]; omega
              exact v2Obs_envTableAligned_of_leOn hEnv0
                (hle0sOn.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInvS1)
                (by unfold v2IndTcSliceMem at hm0; fperm hm0)
                (by unfold v2IndTcSliceMem at hmS1; fperm hmS1) hAl
            exact s1w_loop_idx deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hGet hInst1 hDec
              hst192 hRnmNe hLvlsNe hiEq (by decide : (1#32 : BitVec 32) ≠ 0#32) hTrBd hPiDecomp
              hSt (by simpa only [ne_eq, not_true_eq_false, ↓reduceIte] using hle0sOn)
              hPreS.2.2.2.2.2.2.2.1 hPreS hAlS ih
          · rw [ite_eq_right hhs0]
            exact s1w_loop_idx deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hGet hInst1 hDec
              hst192 hRnmNe hLvlsNe hiEq hhs0 hTrBd hPiDecomp hSt (LkHeapLeOn.refl _ H)
              (by rwa [ite_eq_left hhs0] at hSavLctx)
              (by simpa only [ite_eq_left hhs0] using hPre) hAl ih
    · rw [ite_eq_right ht7]
      have hSort : ∃ u0, curE = .sort u0 := by
        cases curE with
        | sort u0 => exact ⟨u0, rfl⟩
        | forallE un d b bi => exact False.elim (ht7 (hTag7.mpr ⟨un, d, b, bi, rfl⟩))
        | _ => cases hCurInv.1
      obtain ⟨u0, rfl⟩ := hSort
      let Δpar : VLCtx := ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩
      exact v2IndSem_s1_checkTypeTail_direct deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        hmE hGet hInc hDec hNZ hMkConst hLpsNd hPiSort hMetaSt0 hst192 hst2352 hst2480
        hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL (by omega) hFr1 hFr2 hHook
        hParLen hIdxLen (by omega) (s1w_parCtx_toVCtx parFids params hPfLen)
        (fun k hk hkf => by
          have h := s1w_parCtx_lookupFVar parFids params hPfLen hPfNd k hkf
          simpa only [Δpar, hPfLen, hParLen] using h)
        (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; trivial)
        hCurLive hCurTr hCurNe hCurV0 hCurTy hTeleAll hSavLctx hCdSav hSavSub
        (fun j hj hjl hjf =>
          let ⟨h1, h2, _, _⟩ := hParFvars j hj hjl hjf (by omega) (by omega); ⟨h1, h2⟩)
        ⟨parFids, parDomEs, hPfLen, hPdLen, hPfNd, fun j hj hjl hjf hjd =>
          let ⟨h1, _, h3, h4⟩ := hParFvars j (by omega) hjl hjf hjd hj; ⟨h1, h3, h4⟩⟩
        hFrSav hNdSav hLps hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe hLvls hLvlsNe
        hRkeepReach hAl hSlot hMeta hTdNg hPre


#assert_std3 v2IndTcEng_s1_lift_keep
#assert_std3 v2IndTcEng_s1_leOn_trans
#assert_std3 v2IndTcEngS1LoopState
#assert_std3 v2IndTcEng_s1_loop_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop
