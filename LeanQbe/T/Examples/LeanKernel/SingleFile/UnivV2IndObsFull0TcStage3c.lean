/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 3c: `0`-TC-Hyp Constructor Telescope Loop
  (`SingleFile/UnivV2IndObsFull0TcStage3c`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

- **`f0_ctorTele_walk` (`0` TC hyps!):**
  drives `v2IndCtorTeleLoop` directly on real compiled
  `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` by combining `f0_tele_param_step`,
  `f0_tele_field_step`, `f0_ctorAfterTele_ok`, and `f0_ctorAfterTele_err`, returning
  `V2IndObsCtorChecked` + `v2IndFull0TcS3CacheReady plan` + `td'.envVer = lkTcEnvVerTag envRaw
  ed.ver` + exact `ng'.toNat = (s3PlanFieldLoop ...).2`!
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
    throwError "SingleFile.UnivV2IndObsFull0TcStage3c leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3c

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsCalleesCloseSafe UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeRecArg (v2Obs_canon_has_exprEqv)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound v2Sort6Bound_instPure)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcPosHasOcc
open UnivV2IndObsFull0TcStage3a
open UnivV2IndObsFull0TcStage3b
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers for `f0_ctorTele_walk` -/

private theorem f0_leOn_c {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans
    (h12.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem f0_vExprForalls_snoc (xs : List VExpr) (A : VExpr) (body : VExpr) :
    VExpr.foralls (xs ++ [A]) body = VExpr.foralls xs (.forallE A body) := by
  rw [v2Obs_foralls_append]; rfl

public theorem f0_parSub_toVCtx {xs : List LkName} {ys : List VExpr} (hL : xs.length = ys.length) :
    (VLCtx.toVCtx ⟨((xs.zip ys).reverse).map (fun p => (some p.1, .vlam p.2))⟩) = ys.reverse := by
  have go : ∀ (a : List LkName) (b : List VExpr), a.length = b.length →
      vLCtxToVCtx (((a.zip b).reverse).map (fun p => (some p.1, .vlam p.2))) = b.reverse := by
    intro a; induction a with
    | nil => intro b h; cases b with | nil => rfl | cons _ _ => simp at h
    | cons x a iha =>
      intro b h; cases b with
      | nil => simp at h
      | cons y b =>
        have h' : a.length = b.length := by simpa using h
        have hApp : ∀ (l1 l2 : List (Option LkName × VLocalDecl)),
            vLCtxToVCtx (l1 ++ l2) = vLCtxToVCtx l1 ++ vLCtxToVCtx l2 := by
          intro l1; induction l1 with
          | nil => intro _; rfl
          | cons hd tl ih1 =>
            intro l2; cases hd with
            | mk nm ld => cases ld <;> simp [vLCtxToVCtx, ih1]
        simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_singleton,
          hApp, iha b h', vLCtxToVCtx]
  exact go xs ys hL

private theorem f0_parSub_pushLam {xs : List LkName} {ys : List VExpr} {k : Nat}
    (hkx : k < xs.length) (hky : k < ys.length) :
    (((xs.take (k + 1)).zip (ys.take (k + 1))).reverse).map
      (fun p => (some p.1, VLocalDecl.vlam p.2)) =
    (some (xs[k]'hkx), VLocalDecl.vlam (ys[k]'hky)) ::
      (((xs.take k).zip (ys.take k)).reverse).map
        (fun p => (some p.1, VLocalDecl.vlam p.2)) := by
  rw [List.take_succ_eq_append_getElem hkx, List.take_succ_eq_append_getElem hky,
    List.zip_append (by simp; omega)]
  simp

public theorem f0_parEntries_split {xs : List LkName} {ys : List VExpr} (hL : xs.length = ys.length)
    {k : Nat} :
    ((xs.zip ys).reverse).map (fun p => (some p.1, VLocalDecl.vlam p.2)) =
    (((xs.drop k).zip (ys.drop k)).reverse).map (fun p => (some p.1, VLocalDecl.vlam p.2)) ++
    (((xs.take k).zip (ys.take k)).reverse).map (fun p => (some p.1, VLocalDecl.vlam p.2)) := by
  have h1 : xs.zip ys = (xs.take k).zip (ys.take k) ++ (xs.drop k).zip (ys.drop k) := by
    rw [← List.zip_append (by simp [hL]), List.take_append_drop, List.take_append_drop]
  rw [h1, List.reverse_append, List.map_append]

private theorem f0_parSub_fresh {xs : List LkName} {ys : List VExpr} {k : Nat}
    (hnd : xs.Nodup) (hkx : k < xs.length) :
    vLCtxFreshFVar ⟨((xs.take k).zip (ys.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
      (xs[k]'hkx) := by
  intro entry hent hEq
  simp only [List.mem_map, List.mem_reverse] at hent
  obtain ⟨⟨f, A⟩, hmem, rfl⟩ := hent
  dsimp only at hEq; injection hEq with hfEq; subst hfEq
  have hmem1 : xs[k]'hkx ∈ xs.take k := (List.of_mem_zip hmem).1
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem1
  have hjk : j < k := by simp at hj; omega
  have hjx : j < xs.length := by omega
  rw [List.getElem_take] at hget
  exact (List.pairwise_iff_getElem.mp hnd) j k hjx hkx hjk hget

public theorem f0_parEntries_lookup {xs : List LkName} {ys : List VExpr}
    (hL : xs.length = ys.length) (hnd : xs.Nodup) :
    ∀ j (hj : j < xs.length),
      (⟨((xs.zip ys).reverse).map (fun p => (some p.1, .vlam p.2))⟩ : VLCtx).lookupFVar
        (xs[j]'hj) = some (.bvar (xs.length - 1 - j)) := by
  have go : ∀ (a : List LkName) (b : List VExpr), a.length = b.length → a.Nodup →
      ∀ j (hj : j < a.length),
        vLCtxLookupFVar (((a.zip b).reverse).map (fun p => (some p.1, .vlam p.2))) (a[j]'hj) =
          some (.bvar (a.length - 1 - j)) := by
    intro a b hL hnd j hj
    have hSplit := f0_parEntries_split (xs := a) (ys := b) hL (k := j + 1)
    have hApp : ∀ (l1 l2 : List (Option LkName × VLocalDecl)) (id : LkName) (e : VExpr),
        (∀ x ∈ l1, match x.2 with | .vlam _ => x.1 ≠ some id | .vlet _ _ => False) →
        vLCtxLookupFVar l2 id = some e →
        vLCtxLookupFVar (l1 ++ l2) id = some (e.liftN l1.length 0) := by
      intro l1; induction l1 with
      | nil => intro _ _ _ _ h; simpa [VExpr.liftN_zero] using h
      | cons hd tl ih =>
        intro l2 id e hall h2
        rcases hd with ⟨nm?, ld⟩
        have hhd := hall (nm?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => exact False.elim hhd
        | vlam B =>
          have htl := ih l2 id e (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h2
          cases nm? with
          | none =>
            simp only [List.cons_append, vLCtxLookupFVar, htl, Option.map_some, List.length_cons,
              VExpr.liftN_liftN_same]
          | some f =>
            have hne : (f == id) = false := beq_eq_false_iff_ne.mpr fun h => hhd (congrArg some h)
            simp only [List.cons_append, vLCtxLookupFVar, hne, Bool.false_eq_true, ↓reduceIte,
              htl, Option.map_some, List.length_cons, VExpr.liftN_liftN_same]
    rw [hSplit]
    have hPush := f0_parSub_pushLam (xs := a) (ys := b) (k := j) hj (by omega)
    have h2 : vLCtxLookupFVar ((((a.take (j + 1)).zip (b.take (j + 1))).reverse).map
        (fun p => (some p.1, .vlam p.2))) (a[j]'hj) = some (.bvar 0) := by
      have hSelf : (a[j]'hj == a[j]'hj) = true := beq_iff_eq.mpr rfl
      rw [hPush]; dsimp only [vLCtxLookupFVar]; rw [hSelf]; rfl
    have h1 := hApp ((((a.drop (j + 1)).zip (b.drop (j + 1))).reverse).map
        (fun p => (some p.1, VLocalDecl.vlam p.2))) _ (a[j]'hj) (.bvar 0) (fun x hx => by
      simp only [List.mem_map, List.mem_reverse] at hx
      obtain ⟨⟨f, A⟩, hmem, rfl⟩ := hx
      dsimp only; intro hEq; injection hEq with hfEq; subst hfEq
      have hm := (List.of_mem_zip hmem).1
      obtain ⟨m, hmL, hget⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_drop] at hget
      exact (List.pairwise_iff_getElem.mp hnd) j (j + 1 + m) hj (by simp at hmL; omega)
        (by omega) hget.symm) h2
    have hLenDrop : ((((a.drop (j + 1)).zip (b.drop (j + 1))).reverse).map
        (fun p => (some p.1, VLocalDecl.vlam p.2))).length = a.length - 1 - j := by
      simp [List.length_zip, hL]; omega
    rw [hLenDrop] at h1; simpa [VExpr.liftN] using h1
  exact go xs ys hL hnd

/-! ## 2. Base Case & Keep-Heap Lifter for `f0_ctorTele_walk` -/

private theorem f0_ctorTele_liftKeep {H H' : LkHeapMap} {ed : LkDecodeEnvData}
    {sh ngPfx indName ic rl cs c0P tlP nparams : BitVec 64} {rest : Bag}
    {par lctxNSav : List (BitVec 64)} {lps parFids : List LkName} {lkIt : LkInductiveType}
    {uRes : LkLevel}
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      rl)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H') :
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    LiveNameIn H' ngPfx lkKernelFreshName ∧ LiveNameIn H' indName lkIt.name ∧
    HeapReach H' (rcSupp Rkeep) indName ∧
    LiveExprIn H' ic (.const lkIt.name (lps.map LkLevel.param)) ∧
    HeapReach H' (rcSupp Rkeep) ic ∧ LiveLevelIn H' rl uRes ∧ HeapReach H' (rcSupp Rkeep) rl ∧
    LkTwoZoneCtor H' LkPersistMap.empty cs 1 [c0P, tlP] [] ∧ HeapReach H' (rcSupp Rkeep) cs ∧
    (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H' lctxNSav (parFids[j]'hjf) ∧ HeapReach H' (rcSupp Rkeep) (par[j]'hjl)) := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hLk : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
    hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hShRk : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh :=
    pl_lctx_lh_reach hSav fun q hq => by simp only [Rkeep, bagAdd]; omega
  exact ⟨liveNameIn_mono_on hLk (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx,
    liveNameIn_mono_on hLk (heapClosed_reach H _) hIndNmR hIndNm,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      indName hIndNmR,
    liveExprIn_mono_on hLk (heapClosed_reach H _) hIcR hIc,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      ic hIcR,
    liveLevelIn_mono_on hLk (heapClosed_reach H _) hRlR hRl,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      rl hRlR,
    lkTwoZoneCtor_monoOn hLk.to_lkHeapMonoOn hCsR hCs,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      cs hCsR,
    fun j hj hjl hjf =>
      ⟨liveExprIn_mono_on hLk (heapClosed_reach H _) (hParF j hj hjl hjf).2.2
         (hParF j hj hjl hjf).1,
       v2FvarInLctx_mono hLk hSav hShRk (hParF j hj hjl hjf).2.1,
       heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
         _ (hParF j hj hjl hjf).2.2⟩⟩

private theorem f0_ctorTele_zero
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx nindices rl rn
      cs c0P tlP cur i lh ln ngIdx : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {Δpar Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
    {fields : List VExpr} {sorts : List VLevel} {fldFids : List LkName}
    {ngTarget : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hKt : 0 = v2ForallArity curE) (hArity : i.toNat + v2ForallArity curE = v2ForallArity lkC.type)
    (hiBd : i.toNat ≤ nparams.toNat + 64) (htaL : ta.length = 32)
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur curE)
    (hGeCase :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      nparams.toNat ≤ i.toNat →
      fields.length = i.toNat - nparams.toNat ∧ sorts.length = fields.length ∧
      fldFids.length = fields.length ∧
      curE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) (s3PlanPeelParams parFids lkC.type) fldFids ∧
      (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
        (64 - fields.length) curE).2 = ngTarget ∧
      (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
        (64 - fields.length) curE).1, plan p.1 = some (.cdecl p.2)) ∧
      Δ.toVCtx = fields.reverse ++ params.reverse ∧
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j)))) ∧
      TrExprS envInd lkenvTmp lps Δ curE curV ∧
      TrExprS envInd lkenvTmp lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields curV)) ∧
      (isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false) ∧
      (∀ j < fields.length, isImpredB = false →
        (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
      (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
          v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          v Δ.toVCtx curV A))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSavOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxNSav sh Δpar)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H envRaw ed lctxN td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hOnOk : ∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat = ngTarget →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdecl H' lctxNSav →
      v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxNSav → v2ObsLctxNoDup H' lctxNSav →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' lctxNSav sh Δpar →
      v2ObsLctxMatchesPlan plan H' lctxNSav →
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H' envRaw ed lctxNSav td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP 0#32 m') :
    v2IndCtorTeleLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (v2IndCtorAfterTele (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
        fun rc2 => v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
      0 cur i m := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hTag := hL12.1.2.2.2.1; have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hEqvH := v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh0 hCurL
  have hTagNe7 : tag ≠ 7#32 := fun h7 => by
    obtain ⟨un, d, b, bi, rfl⟩ := hTagIff.mp h7; simp [v2ForallArity] at hKt; omega
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = tag ∧ mx = m) hTag hTagSpec)
    fun tg mx ⟨htgEq, hmx⟩ => ?_
  cases htgEq; cases hmx; refine ⟨hTagNe7, ?_⟩
  have hNotPi : ∀ un d b bi, curE ≠ .forallE un d b bi := fun _ _ _ _ h => by
    rw [h] at hKt; simp [v2ForallArity] at hKt; omega
  have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep))) sh :=
    pl_lctx_lh_reach hSav fun q hq => by simp only [Rkeep, bagAdd]; omega
  by_cases hge : nparams.toNat ≤ i.toNat
  · obtain ⟨hFL, hSL, _, _, hTgt, _, hCtxEq, hParLu, hCurTr, hFullTr, hNoRecF, hFieldU,
      hFieldsWF⟩ := hGeCase hge
    have hNgEq : ngIdx.toNat = ngTarget := by
      rw [← hTgt]; cases hfl : 64 - fields.length with
      | zero => rfl
      | succ _ =>
        cases hE : curE with
        | forallE un d b bi => exact False.elim (hNotPi un d b bi hE)
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
    refine f0_ctorAfterTele_ok hPosHelp hDec hEqvH hNonLit hProjNoOcc hNd hnpLe hniLe hParLen
      hIdxLen hparL htaL hFidsL hCurNe hCurL (by omega) hiBd hIsKArity (fun _ => hFL) hSL
      (fun _ => hCtxEq) hLctxOk.1.2.2.1 (fun _ => hParLu) hNoRecF hFieldU (fun _ => hFieldsWF)
      hCurTr (fun _ => hFullTr) hIndNm hIndNmR hIc hIcR
      (fun j hj hjl hjf => (hParF j hj hjl hjf).1)
      (fun j hj hjl => (hParF j hj hjl (by omega)).2.2) hSav hCs hCsR hPre hAl
      (fun rc2 ta' H' m' hrc2 hta' hLe' hPre' =>
        hOnErr rc2 ngIdx te ta' H' ext td m' hrc2 hta'
          (hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hPre')
      (fun vC ta' H' m' hta' hLe' hChk hPre' hAl' => ?_)
    have hLeE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H' :=
      hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hWf' := hPre'.2.2.2.2.2.2.2.2.1.1.1
    have hRdySav : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H
        envRaw ed lctxNSav td :=
      ⟨⟨hRdy.1.1, fun q hq => hRdy.1.2.1 q (hSub q hq), hRdy.1.2.2⟩, hRdy.2.1, hRdy.2.2⟩
    exact hOnOk vC ngIdx te ta' H' ext td m' hta' hNgEq hLeE hChk hAl'
      (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf' hLeE hSlot)
      (v2Obs_lctxAllCdecl_mono hLe' hSav hShR0 fun q hq => hCd q (hSub q hq))
      (v2ObsLctxFreshAt_mono hLe' hWf' hSav hShR0 (Nat.le_refl _) fun q hq => hFr q (hSub q hq))
      (v2ObsLctxNoDup_mono hLe' hWf' hSav hShR0
        fun q1 hq1 q2 hq2 => hNdL q1 (hSub q1 hq1) q2 (hSub q2 hq2))
      (pl_s3LctxOk_mono (R := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        hWf' (hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hSavOk)
      (fun id tyE hTy =>
        let ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, a1, a2, a3, a4, a5, a6⟩ :=
          pl_lctxFvarTy_back hSav hWf' hShR0 hLe' hTy
        hMatchP id tyE ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hSub q hq, a1, a2, a3, a4, a5,
          a6⟩)
      (v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
        (R1 := bagAdd (v2BagOfOptPtr ngPfx) rest) hPlanWf hPlanS7 hPre.2.2.2.2.1 hSav hWf' hLe'
        hRdySav)
      hVer hPre'
  · have hlt : i.ult nparams = true := by simp [BitVec.ult]; omega
    unfold v2IndCtorAfterTele; dsimp only; rw [ite_eq_left rfl]
    refine ⟨nparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only; rw [ite_eq_left hlt, ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)]
    exact f0_ctorAfterTele_err (i := i) hDec hGet (by decide) hSav hCs hCsR hPre
      fun H' m' hLe' hPre' =>
      hOnErr 13#32 ngIdx te ta H' ext td m' (by decide) htaL
        (hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hPre'

/-! ## 3. Field-Check Branch Helper for `f0_ctorTele_walk` -/

private theorem f0_ctorTele_field_ge_next {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps parFids fldFids : List LkName} {lkIt : LkInductiveType}
    {lkC : LkConstructor} {params fields : List VExpr} {sorts : List VLevel}
    {vd0 : VInductDecl} {resLvl uF uB : VLevel} {isRecB isImpredB hasProjsB hasLEB : Bool}
    {nparams i ngIdx ng' : BitVec 64} {Δ : VLCtx} {unE : LkName} {domE bdE : LkExpr}
    {biE : LkBinderInfo} {curV domV bdV : VExpr} {fl' ngTarget : Nat}
    {plan : SfFVarStore} {fidNew : LkName}
    (hUvarsEq : vd0.uvars = lps.length)
    (hResEq : vd0.level = resLvl) (hImpZero : isImpredB = true → resLvl.IsZero)
    (hFL : fields.length = i.toNat - nparams.toNat) (hSL : sorts.length = fields.length)
    (hFldFidsL : fldFids.length = fields.length)
    (hi1Nat : (i + 1#64).toNat = i.toNat + 1) (hGeNp : nparams.toNat ≤ i.toNat)
    (hflEq : 64 - fields.length = fl' + 1)
    (hCurFold : LkExpr.forallE unE domE bdE biE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
      match acc with
      | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
      | x => x) (s3PlanPeelParams parFids lkC.type) fldFids)
    (hFidEq : fidNew = LkName.num lkKernelFreshName
      (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2)
    (hng'Nat : ng'.toNat =
      (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2 + 1)
    (hTgtF : (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
      (64 - fields.length) (.forallE unE domE bdE biE)).2 = ngTarget)
    (hPlanF : ∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
      (64 - fields.length) (.forallE unE domE bdE biE)).1, plan p.1 = some (.cdecl p.2))
    (hCtxEq : Δ.toVCtx = fields.reverse ++ params.reverse)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j))))
    (hFrΔ' : vLCtxFreshFVar Δ fidNew) (hBdBv : bdE.structLooseBVarRange ≤ 1)
    (hCurVPi : curV = .forallE domV bdV)
    (hBdTr : TrExprS envInd lkenvTmp lps (Δ.pushLam none domV) bdE bdV)
    (hFullTr : TrExprS envInd lkenvTmp lps .empty lkC.type
      (VExpr.foralls params (VExpr.foralls fields curV)))
    (hNoRecF : isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hDomNoRec : isRecB = false → vd0.hasIndOcc domV = false)
    (hFieldU : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hUnivOk : isImpredB = false → uF.LE resLvl ∨
      (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hWfb0 : V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd
      (fun _ _ _ _ _ _ => False) (fun j => (List.replicate lps.length 1).getD j 0) 0
      params.reverse fields sorts)
    (hUFWf : uF.WF lps.length)
    (hUFLe8 : uF.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8)
    (hDomUF : HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort uF))
    (hIsPos : vd0.IsPosField fields.length domV)
    (hBdTy : HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun j => (List.replicate lps.length 1).getD j 0) (domV :: Δ.toVCtx) bdV (.sort uB)) :
    (fields ++ [domV]).length = (i + 1#64).toNat - nparams.toNat ∧
    (sorts ++ [uF]).length = (fields ++ [domV]).length ∧
    (fldFids ++ [fidNew]).length = (fields ++ [domV]).length ∧
    bdE.instantiatePure 0 [.fvar fidNew] false =
      List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) (s3PlanPeelParams parFids lkC.type) (fldFids ++ [fidNew]) ∧
    (s3PlanFieldLoop lkKernelFreshName lkIt.name ng'.toNat
      (64 - (fields ++ [domV]).length) (bdE.instantiatePure 0 [.fvar fidNew] false)).2 = ngTarget ∧
    (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ng'.toNat
      (64 - (fields ++ [domV]).length) (bdE.instantiatePure 0 [.fvar fidNew] false)).1,
      plan p.1 = some (.cdecl p.2)) ∧
    (Δ.pushLam (some fidNew) domV).toVCtx = (fields ++ [domV]).reverse ++ params.reverse ∧
    (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      (Δ.pushLam (some fidNew) domV).lookupFVar (parFids[j]'hjf) =
        some (.bvar ((fields ++ [domV]).length + (nparams.toNat - 1 - j)))) ∧
    TrExprS envInd lkenvTmp lps (Δ.pushLam (some fidNew) domV)
      (bdE.instantiatePure 0 [.fvar fidNew] false) bdV ∧
    TrExprS envInd lkenvTmp lps .empty lkC.type
      (VExpr.foralls params (VExpr.foralls (fields ++ [domV]) bdV)) ∧
    (isRecB = false → ∀ f ∈ fields ++ [domV], vd0.hasIndOcc f = false) ∧
    (∀ j < (fields ++ [domV]).length, isImpredB = false →
      ((sorts ++ [uF]).getD j .zero).LE resLvl ∨
        (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
        v 0 params.reverse (fields ++ [domV]) (sorts ++ [uF]) ∧
      ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
        v (Δ.pushLam (some fidNew) domV).toVCtx bdV A) := by
  let ng1Nat := (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2
  have hPlanTail : ∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name (ng1Nat + 1)
      (64 - (fields ++ [domV]).length) (bdE.instantiatePure 0 [.fvar fidNew] false)).1,
      plan p.1 = some (.cdecl p.2) := fun p hp => by
    have hFlEq' : 64 - (fields ++ [domV]).length = fl' := by simp; omega
    rw [hFlEq', hFidEq] at hp
    have h := hPlanF p; rw [hflEq] at h; dsimp only [s3PlanFieldLoop] at h
    exact h (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  have hTgtTail : (s3PlanFieldLoop lkKernelFreshName lkIt.name (ng1Nat + 1)
      (64 - (fields ++ [domV]).length) (bdE.instantiatePure 0 [.fvar fidNew] false)).2 =
      ngTarget := by
    have hFlEq' : 64 - (fields ++ [domV]).length = fl' := by simp; omega
    rw [hFlEq', hFidEq, ← hTgtF, hflEq]; rfl
  refine ⟨by simp; omega, by simp [hSL], by simp [hFldFidsL],
    by rw [List.foldl_append]; simp [← hCurFold],
    hng'Nat.symm ▸ hTgtTail, hng'Nat.symm ▸ hPlanTail,
    by simp only [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx]
       rw [← VLCtx.toVCtx, hCtxEq]; simp,
    fun j hj hjf => by
      have hlu := hParLu j hj hjf
      have hne := v2Obs_fresh_ne_of_lookup hFrΔ' hlu
      have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := domV) hne hlu
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1,
    trExprS_open_fvar hFrΔ' hBdBv hBdTr,
    by rw [f0_vExprForalls_snoc, ← hCurVPi]; exact hFullTr,
    fun hr f hf => by
      rcases List.mem_append.mp hf with h1 | h2
      · exact hNoRecF hr f h1
      · rcases List.mem_singleton.mp h2 with rfl; exact hDomNoRec hr,
    fun j hj himp => by
      by_cases hjOld : j < fields.length
      · simp only [List.getD, List.getElem?_append_left (by omega : j < sorts.length)]
        exact hFieldU j hjOld himp
      · have hjEq : j = fields.length := by simp at hj; omega
        subst hjEq; rw [← hSL]
        simp only [List.getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact hUnivOk himp,
    fun us _ hOkUs => by
      have hEq : us = List.replicate lps.length 1 := hOkUs; subst hEq
      have hLeOrZ : uF.LE vd0.level ∨ vd0.level.IsZero := by
        rw [hResEq]
        cases hImp : isImpredB
        · rcases hUnivOk hImp with hle | ⟨_, _, hz⟩
          · exact Or.inl hle
          · exact Or.inr hz
        · exact Or.inr (hImpZero hImp)
      refine ⟨v2Obs_ctorFieldsWFCastB_append hWfb0 (hUvarsEq.symm ▸ hUFWf) hLeOrZ hUFLe8
          (by rw [← hCtxEq, hUvarsEq]; exact hDomUF) (by simpa using hIsPos),
        .sort uB, by simpa [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx] using hBdTy⟩⟩

private theorem f0_ctorTele_field_branch
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx nindices rl rn
      cs c0P tlP cur i lh ln ngIdx domP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {uRes : LkLevel} {Δpar Δ : VLCtx} {unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {curV : VExpr} {fields : List VExpr} {sorts : List VLevel} {fldFids : List LkName}
    {kt ngTarget : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true) (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true) (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy → vd0.hasIndOcc projE = false)
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCtorMem : lkC ∈ lkIt.ctors)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hKt : kt + 1 = v2ForallArity (.forallE unE domE bdE biE))
    (hArity : i.toNat + v2ForallArity (.forallE unE domE bdE biE) = v2ForallArity lkC.type)
    (hiBd : i.toNat ≤ nparams.toNat + 64) (hGeNp : nparams.toNat ≤ i.toNat)
    (hngB : ngIdx.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hDomPEq : ∀ unP dp bp sc, LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, dp, bp] sc →
      dp = domP)
    (hDomL : LiveExprIn H domP domE) (hDomLc : lkExprLC domE)
    (hBdBv : bdE.structLooseBVarRange ≤ 1)
    (hNo' : tcNoLitProjMData domE = true ∧ tcNoLitProjMData bdE = true)
    (hNl' : v2ObsExprNoLet domE = true ∧ v2ObsExprNoLet bdE = true)
    (hS6' : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE ∧
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) bdE)
    (hNoRecDom : isRecB = false → ∀ d, v2Obs_inForallDom (.forallE unE domE bdE biE) d →
      v2Obs_lkExprHasOcc lkIt.name d = false)
    (hGeData :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      fields.length = i.toNat - nparams.toNat ∧ sorts.length = fields.length ∧
      fldFids.length = fields.length ∧
      LkExpr.forallE unE domE bdE biE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) (s3PlanPeelParams parFids lkC.type) fldFids ∧
      (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
        (64 - fields.length) (.forallE unE domE bdE biE)).2 = ngTarget ∧
      (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
        (64 - fields.length) (.forallE unE domE bdE biE)).1, plan p.1 = some (.cdecl p.2)) ∧
      Δ.toVCtx = fields.reverse ++ params.reverse ∧
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j)))) ∧
      TrExprS envInd lkenvTmp lps Δ (.forallE unE domE bdE biE) curV ∧
      TrExprS envInd lkenvTmp lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields curV)) ∧
      (isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false) ∧
      (∀ j < fields.length, isImpredB = false →
        (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
      (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
          v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          v Δ.toVCtx curV A))
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      rl)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSavOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxNSav sh Δpar)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN) (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hOnOk : ∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat = ngTarget →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdecl H' lctxNSav → v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxNSav →
      v2ObsLctxNoDup H' lctxNSav →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' lctxNSav sh Δpar →
      v2ObsLctxMatchesPlan plan H' lctxNSav →
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H' envRaw ed lctxNSav td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP 0#32 m')
    (ih : ∀ {cur i lh ln ngIdx : BitVec 64} {te : BitVec 32} {ta lctxN : List (BitVec 64)}
      {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData} {Δ : VLCtx} {curE : LkExpr}
      {curV : VExpr} {fields : List VExpr} {sorts : List VLevel} {fldFids : List LkName}
      {ngTarget : Nat} {m : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      kt = v2ForallArity curE → i.toNat + v2ForallArity curE = v2ForallArity lkC.type →
      i.toNat ≤ nparams.toNat + 64 → ta.length = 32 →
      ngIdx.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → lkExprLC curE → tcNoLitProjMData curE = true →
      v2ObsExprNoLet curE = true →
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) curE →
      (isRecB = false → ∀ d, v2Obs_inForallDom curE d → v2Obs_lkExprHasOcc lkIt.name d = false) →
      (i.toNat < nparams.toNat →
        lh = sh ∧ ln = sn ∧ lctxN = lctxNSav ∧ Δ = Δpar ∧ fields = [] ∧ sorts = [] ∧
        fldFids = [] ∧
        s3PlanPeelParams (parFids.drop i.toNat) curE = s3PlanPeelParams parFids lkC.type ∧
        (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
          (s3PlanPeelParams parFids lkC.type)).2 = ngTarget ∧
        (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
          (s3PlanPeelParams parFids lkC.type)).1, plan p.1 = some (.cdecl p.2)) ∧
        TrExprS envInd lkenvTmp lps
          ⟨((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩ curE curV ∧
        (∃ restV, curV = VExpr.foralls (params.drop i.toNat) restV) ∧
        TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls (params.take i.toNat) curV) ∧
        (∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          (fun j => (List.replicate lps.length 1).getD j 0)
          ((params.take i.toNat).reverse) curV A)) →
      (nparams.toNat ≤ i.toNat →
        fields.length = i.toNat - nparams.toNat ∧ sorts.length = fields.length ∧
        fldFids.length = fields.length ∧
        curE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
          match acc with
          | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
          | x => x) (s3PlanPeelParams parFids lkC.type) fldFids ∧
        (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
          (64 - fields.length) curE).2 = ngTarget ∧
        (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
          (64 - fields.length) curE).1, plan p.1 = some (.cdecl p.2)) ∧
        Δ.toVCtx = fields.reverse ++ params.reverse ∧
        (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
          Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j)))) ∧
        TrExprS envInd lkenvTmp lps Δ curE curV ∧
        TrExprS envInd lkenvTmp lps .empty lkC.type
          (VExpr.foralls params (VExpr.foralls fields curV)) ∧
        (isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false) ∧
        (∀ j < fields.length, isImpredB = false →
          (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
        (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          let v := fun j => us.getD j 0
          V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
            v 0 params.reverse fields sorts ∧
          ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
            v Δ.toVCtx curV A)) →
      LiveNameIn H ngPfx lkKernelFreshName → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp Rkeep) ic → LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [] → HeapReach H (rcSupp Rkeep) cs →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧ HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      LiveLctxChainMemSafe H lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN) →
      v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxNSav sh Δpar →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2ObsLctxAllCdecl H lctxN → v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN →
      v2ObsLctxNoDup H lctxN →
      v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ →
      v2ObsLctxMatchesPlan plan H lctxN →
      v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
        ed lctxN td → td.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      (∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        rc2 ≠ 0#32 → ta'.length = 32 →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H' →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext tlP rc2 m') →
      (∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ng'.toNat = ngTarget →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H' →
        V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
        V2IndObsEnvTableAligned m' ed lkenvTmp → v2ObsEnvSlotsMatch H' ed lkenvTmp →
        v2ObsLctxAllCdecl H' lctxNSav → v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxNSav →
        v2ObsLctxNoDup H' lctxNSav →
        v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H' lctxNSav sh Δpar →
        v2ObsLctxMatchesPlan plan H' lctxNSav →
        v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
          ed lctxNSav td' →
        td'.envVer = lkTcEnvVerTag envRaw ed.ver →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext tlP 0#32 m') →
      v2IndCtorTeleLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCtorAfterTele (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
          fun rc2 => v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        kt cur i m) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let onDone := v2IndCtorAfterTele Γc st rt sh sn
      fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    v2Rd64 (st + 48#64) (fun np2 m4 =>
      if ¬ ((i - np2).ult 64#64 = true) then onDone cur i 13#32 m4
      else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, domP, ()) (fun dty m5 =>
        if dty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m5
        else v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ()) (fun ds =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, dty, ()) fun _ m7 =>
            if ds = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m7
            else v2IndCtorFieldUniv Γc st rt ds
              (v2IndCtorAfterUniv Γc st rt cur i domP ds onDone
                (fun nxt => v2IndCtorTeleLoop Γc st rt onDone kt nxt (i + 1#64)))
              (fun rcE => onDone cur i rcE) m7) m5) m4) m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
  let envInd := vd0.addIndTypes env; let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hFL, hSL, hFldFidsL, hCurFold, hTgtF, hPlanF, hCtxEq, hParLu, hCurTr, hFullTr,
    hNoRecF, hFieldU, hFieldsWF⟩ := hGeData
  have ⟨domV, bdV, hCurVPi, hDomTr, hBdTr⟩ : ∃ domV bdV, curV = .forallE domV bdV ∧
      TrExprS envInd lkenvTmp lps Δ domE domV ∧
      TrExprS envInd lkenvTmp lps (Δ.pushLam none domV) bdE bdV := by
    cases hCurTr; exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  obtain ⟨hWfb0, A0, hTyPi⟩ := hFieldsWF us1 List.length_replicate rfl
  obtain ⟨⟨uD, huDLe, hDomTy⟩, ⟨uB, _, hBdTy⟩⟩ :=
    v2Obs_teleWFCastB_pi_step hEnv.2.2.1 (hCurVPi ▸ hTyPi)
  have hDomNoRec : isRecB = false → vd0.hasIndOcc domV = false := fun hr =>
    v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit (fun htr hno hpr => hProjNoOcc htr hno hpr)
      (v2Obs_lctxNoIndOcc_of_allLam hLctxOk.1.2.2.1) hDomTr (hNoRecDom hr domE (Or.inl rfl))
  by_cases hLt64 : fields.length < 64
  · obtain ⟨fl', hflEq⟩ := Nat.exists_eq_succ_of_ne_zero (show 64 - fields.length ≠ 0 by omega)
    have hPlanPos' : ∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat
        domE).1, plan p.1 = some (.cdecl p.2) := fun p hp => by
      have h := hPlanF p; rw [hflEq] at h; dsimp only [s3PlanFieldLoop] at h
      exact h (List.mem_append_left _ hp)
    have hPlanFld' : plan (.num lkKernelFreshName
        (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2) =
        some (.cdecl domE) := by
      have h := hPlanF (.num lkKernelFreshName
        (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2, domE)
      rw [hflEq] at h; dsimp only [s3PlanFieldLoop] at h
      exact h (List.mem_append_right _ List.mem_cons_self)
    have hPosWhnfD : v2IndFull0TcPosWhnfOk budInd envInd lkenvTmp lps parFids vd0 domE
        fields.length := hPosWhnfAll lkC hCtorMem fields.length fldFids unE domE bdE biE
      hFldFidsL hCurFold.symm
    refine f0_tele_field_step deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
      hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hst192 hnpLe hniLe hParLen hIdxLen hparL
      htaL hFidsL (by omega) hImpIff hPrjIff hLEIff hResTr hNonLit hProjNoOcc hCurNe
      hCurL hDomPEq hDomL hDomLc hNo'.1 hNl'.1 hS6'.1 hDomTr ⟨uD, huDLe, hDomTy⟩ hParLu hPfx
      hIndNm hIndNmR hIc hIcR hRl hRlR
      (fun j hj hjl hjf => ⟨(hParF j hj hjl hjf).1, (hParF j hj hjl hjf).2.2⟩)
      hSav hSub hAl hSlot hMeta hCd hFr hNdL hLctxOk hMatchP hRdy hPlanPos' hPlanFld'
      hPosWhnfD hPre
      (fun rcE curX lhX lnX ngX teX taX lctxNX HX extX tdX mX hrcE htaX hLe0X hPreX =>
        let ⟨_, _, _, _, _, _, _, hCsX, hCsRX, _⟩ :=
          f0_ctorTele_liftKeep hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hSav hParF hLe0X
        have hSavX : LiveLctxChainMemSafe HX lctxNSav sh := by
          cases hSav with
          | nil => exact .nil
          | cons hnin hc hent htl =>
            exact liveLctxChainMemSafe_mono_on hLe0X (heapClosed_reach H _) (TwoZoneReach.root
              (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1,
                    bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent htl)
        f0_ctorAfterTele_err hDec hGet hrcE hSavX hCsX hCsRX hPreX fun H' m' hLeX' hPre' =>
          hOnErr rcE ngX teX taX H' extX tdX m' hrcE htaX
            (f0_leOn_c hLe0X hLeX' (fun _ => Nat.le_refl _)
              (fun q => by simp only [bagAdd]; omega)) hPre')
      (fun uF lh' ln' ng' nxt te' ta' lctxN' H' ext' td' m' hta' hng'Nat hnxt0 hUFWf hUFLe8
        hDomUF hUnivOk hIsPos hLe0' hNxtL' hFrΔ' hSav' hSub' hAl' hSlot' hCd' hFr' hNd' hLctx'
        hMatchP' hRdy' hVer' hPre' => ?_)
    let ng1Nat := (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2
    let fidNew := LkName.num lkKernelFreshName ng1Nat
    have ⟨hPfx', hIndNm', hIndNmR', hIc', hIcR', hRl', hRlR', hCs', hCsR', hParF'⟩ :=
      f0_ctorTele_liftKeep hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hSav hParF hLe0'
    have hArity' : v2ForallArity (bdE.instantiatePure 0 [.fvar fidNew] false) = kt := by
      rw [v2Obs_forallArity_instantiate1_fvar]; simp [v2ForallArity] at hKt; omega
    have hng'B : ng'.toNat + (64 - ((i + 1#64).toNat - nparams.toNat)) * 257 ≤ 0xFFFFFFFF := by
      have hPosB := f0_s3PlanPosBinders_le lkKernelFreshName lkIt.name 256 ngIdx.toNat domE
      omega
    have hWf' := hPre'.2.2.2.2.2.2.2.2.1.1.1
    have hSavOk' := pl_s3LctxOk_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      hWf' (hLe0'.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hSavOk
    refine ih (cur := nxt) (i := i + 1#64) (lh := lh') (ln := ln') (ngIdx := ng') (te := te')
      (ta := ta') (lctxN := lctxN') (H := H') (ext := ext') (td := td')
      (Δ := Δ.pushLam (some fidNew) domV)
      (curE := bdE.instantiatePure 0 [.fvar fidNew] false) (curV := bdV)
      (fields := fields ++ [domV]) (sorts := sorts ++ [uF]) (fldFids := fldFids ++ [fidNew])
      (ngTarget := ngTarget) (m := m')
      hArity'.symm (by omega) (by omega) hta' hng'B hnxt0 hNxtL'
      (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
      (v2IndFull0Tc_noLit_instFvar fidNew bdE 0 hNo'.2)
      (v2IndFull0Tc_noLet_instFvar fidNew bdE 0 hNl'.2)
      (v2Sort6Bound_instPure [.fvar fidNew] false
        (fun _ hx => by simp at hx; subst hx; trivial) 0 hS6'.2)
      (fun hr =>
        v2Obs_inForallDom_instantiate1_fvar bdE 0 (fun d hd => hNoRecDom hr d (Or.inr hd)))
      (fun hlt1 => by omega)
      (fun _ => f0_ctorTele_field_ge_next rfl rfl hImpZero hFL hSL hFldFidsL hi1Nat hGeNp hflEq
        hCurFold rfl hng'Nat hTgtF hPlanF hCtxEq hParLu hFrΔ' hBdBv hCurVPi hBdTr hFullTr
        hNoRecF hDomNoRec hFieldU hUnivOk hWfb0 hUFWf hUFLe8 hDomUF hIsPos hBdTy)
      hPfx' hIndNm' hIndNmR' hIc' hIcR' hRl' hRlR' hCs' hCsR' hParF' hSav' hSub' hSavOk' hAl'
      hSlot' hCd' hFr' hNd' hLctx' hMatchP' hRdy' hVer' hPre'
      (fun rc2 ng'' te'' ta'' H'' ext'' td'' m'' hrc2 hta'' hLe'' hPre'' =>
        hOnErr rc2 ng'' te'' ta'' H'' ext'' td'' m'' hrc2 hta''
          (f0_leOn_c hLe0' hLe'' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hPre'')
      (fun vC ng'' te'' ta'' H'' ext'' td'' m'' hta'' hngT hLe'' hChk hAl'' hSl'' hCd'' hFr''
        hNd'' hSavOk'' hMp'' hRdy'' hVer'' hPre'' =>
        hOnOk vC ng'' te'' ta'' H'' ext'' td'' m'' hta'' hngT
          (f0_leOn_c hLe0' hLe'' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
          hChk hAl'' hSl'' hCd'' hFr'' hNd'' hSavOk'' hMp'' hRdy'' hVer'' hPre'')
  · refine ⟨nparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have hNotLt64 : ¬ ((i - nparams).ult 64#64 = true) := by
      have hSub : (i - nparams).toNat = i.toNat - nparams.toNat :=
        BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
      simp [BitVec.ult, hSub]; omega
    rw [ite_eq_left hNotLt64]
    exact f0_ctorAfterTele_err (i := i) (rc0 := 13#32) hDec hGet (by decide) hSav hCs hCsR hPre
      fun H' m' hLe' hPre' =>
        hOnErr 13#32 ngIdx te ta H' ext td m' (by decide) htaL
          (hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hPre'

/-! ## 4. Direct `0`-TC-Hyp Stage-3 Constructor Telescope Loop (`f0_ctorTele_walk`) -/

public theorem f0_ctorTele_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx nindices rl rn
      cs c0P tlP : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxNSav : List (BitVec 64)} {ed : LkDecodeEnvData} {rest : Bag}
    {uRes : LkLevel} {Δpar : VLCtx} {F : Mem 64 → Prop}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat)
    (hParFidsNd : parFids.Nodup)
    (hΔparEntries : Δpar.entries =
      ((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2)))
    (hΔparToV : Δpar.toVCtx = params.reverse)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCtorMem : lkC ∈ lkIt.ctors)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hParDomTr : ∀ (k : Nat) (hk : k < nparams.toNat) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'(by omega))) :
    ∀ (kt : Nat) {cur i lh ln ngIdx : BitVec 64} {te : BitVec 32}
      {ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
      {td : LkDecodeTcStateData} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
      {fields : List VExpr} {sorts : List VLevel} {fldFids : List LkName}
      {ngTarget : Nat} {m : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      kt = v2ForallArity curE → i.toNat + v2ForallArity curE = v2ForallArity lkC.type →
      i.toNat ≤ nparams.toNat + 64 → ta.length = 32 →
      ngIdx.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → lkExprLC curE → tcNoLitProjMData curE = true →
      v2ObsExprNoLet curE = true →
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) curE →
      (isRecB = false → ∀ d, v2Obs_inForallDom curE d → v2Obs_lkExprHasOcc lkIt.name d = false) →
      (i.toNat < nparams.toNat →
        lh = sh ∧ ln = sn ∧ lctxN = lctxNSav ∧ Δ = Δpar ∧ fields = [] ∧ sorts = [] ∧
        fldFids = [] ∧
        s3PlanPeelParams (parFids.drop i.toNat) curE = s3PlanPeelParams parFids lkC.type ∧
        (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
          (s3PlanPeelParams parFids lkC.type)).2 = ngTarget ∧
        (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
          (s3PlanPeelParams parFids lkC.type)).1, plan p.1 = some (.cdecl p.2)) ∧
        TrExprS envInd lkenvTmp lps
          ⟨((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩ curE curV ∧
        (∃ restV, curV = VExpr.foralls (params.drop i.toNat) restV) ∧
        TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls (params.take i.toNat) curV) ∧
        (∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          (fun j => (List.replicate lps.length 1).getD j 0)
          ((params.take i.toNat).reverse) curV A)) →
      (nparams.toNat ≤ i.toNat →
        fields.length = i.toNat - nparams.toNat ∧ sorts.length = fields.length ∧
        fldFids.length = fields.length ∧
        curE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
          match acc with
          | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
          | x => x) (s3PlanPeelParams parFids lkC.type) fldFids ∧
        (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
          (64 - fields.length) curE).2 = ngTarget ∧
        (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
          (64 - fields.length) curE).1, plan p.1 = some (.cdecl p.2)) ∧
        Δ.toVCtx = fields.reverse ++ params.reverse ∧
        (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
          Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j)))) ∧
        TrExprS envInd lkenvTmp lps Δ curE curV ∧
        TrExprS envInd lkenvTmp lps .empty lkC.type
          (VExpr.foralls params (VExpr.foralls fields curV)) ∧
        (isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false) ∧
        (∀ j < fields.length, isImpredB = false →
          (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
        (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          let v := fun j => us.getD j 0
          V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
            v 0 params.reverse fields sorts ∧
          ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
            v Δ.toVCtx curV A)) →
      LiveNameIn H ngPfx lkKernelFreshName → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp Rkeep) ic → LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [] → HeapReach H (rcSupp Rkeep) cs →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧ HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      LiveLctxChainMemSafe H lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN) →
      v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxNSav sh Δpar →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2ObsLctxAllCdecl H lctxN → v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN →
      v2ObsLctxNoDup H lctxN →
      v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ →
      v2ObsLctxMatchesPlan plan H lctxN →
      v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
        ed lctxN td → td.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      (∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        rc2 ≠ 0#32 → ta'.length = 32 →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H' →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext tlP rc2 m') →
      (∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ng'.toNat = ngTarget →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H' →
        V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
        V2IndObsEnvTableAligned m' ed lkenvTmp →
        v2ObsEnvSlotsMatch H' ed lkenvTmp → v2ObsLctxAllCdecl H' lctxNSav →
        v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxNSav → v2ObsLctxNoDup H' lctxNSav →
        v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H' lctxNSav sh Δpar →
        v2ObsLctxMatchesPlan plan H' lctxNSav →
        v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
          ed lctxNSav td' →
        td'.envVer = lkTcEnvVerTag envRaw ed.ver →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext tlP 0#32 m') →
      v2IndCtorTeleLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCtorAfterTele (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
          fun rc2 => v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        kt cur i m := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun j => us1.getD j 0
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hTag := hL12.1.2.2.2.1; have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  intro kt; induction kt with
  | zero =>
    intro cur i lh ln ngIdx te ta lctxN H ext td Δ curE curV fields sorts fldFids ngTarget m
    dsimp only
    intro hKt hArity hiBd htaL _ hCurNe hCurL _ _ _ _ _ _ hGeCase _ hIndNm hIndNmR hIc hIcR _ _
      hCs hCsR hParF hSav hSub hSavOk hAl hSlot hCd hFr hNdL hLctxOk hMatchP hRdy hVer hPre
      hOnErr hOnOk
    exact f0_ctorTele_zero deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA hPlanWf
      hPlanS7 hNd hnpLe hniLe hParLen hIdxLen hparL hFidsL hIsKArity hNonLit hProjNoOcc hKt hArity
      hiBd htaL hCurNe hCurL hGeCase hIndNm hIndNmR hIc hIcR hCs hCsR hParF hSav hSub hSavOk hAl
      hSlot hCd hFr hNdL hLctxOk hMatchP hRdy hVer hPre hOnErr hOnOk
  | succ kt ih =>
    intro cur i lh ln ngIdx te ta lctxN H ext td Δ curE curV fields sorts fldFids ngTarget m
    dsimp only
    intro hKt hArity hiBd htaL hngB hCurNe hCurL hCurLc hCurNo hCurNl hCurS6 hNoRecDom hLtCase
      hGeCase hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hParF hSav hSub hSavOk hAl hSlot
      hCd hFr hNdL hLctxOk hMatchP hRdy hVer hPre hOnErr hOnOk
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh0 hCurL
    have ⟨unE, domE, bdE, biE, hCurPi⟩ : ∃ unE domE bdE biE, curE = .forallE unE domE bdE biE := by
      cases curE with
      | forallE unE domE bdE biE => exact ⟨unE, domE, bdE, biE, rfl⟩
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [v2ForallArity] at hKt
    subst hCurPi
    have hTag7 : tag = 7#32 := hTagIff.mpr ⟨unE, domE, bdE, biE, rfl⟩
    unfold v2IndCtorTeleLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = 7#32 ∧ mx = m) hTag
      (hTag7 ▸ hTagSpec)) fun tg mx ⟨htgEq, hmx⟩ => ?_
    cases htgEq; cases hmx; rw [ite_eq_left rfl]
    have hCurL' := hCurL; obtain ⟨_, domP, bdP, hcCur, _, hDomL, _⟩ := hCurL'
    have ⟨_, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 1) (by simp) (by simp)
    unfold v2IndCtorTeleStep
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = domP ∧ mx = m) hGet
      (hGetDom (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
    cases hdEq; cases hmx
    refine ⟨nparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have hDomPEq : ∀ unP dp bp sc, LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, dp, bp] sc →
        dp = domP := fun unP dp bp sc hc => by
      obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc hcCur
      injection hOs with _ h1; injection h1 with hdp _
    have hDomLc : lkExprLC domE := by
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc
      exact hCurLc.1
    have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega
    have hNo' : tcNoLitProjMData domE = true ∧ tcNoLitProjMData bdE = true := by
      simpa [tcNoLitProjMData] using hCurNo
    have hNl' : v2ObsExprNoLet domE = true ∧ v2ObsExprNoLet bdE = true := by
      simpa [v2ObsExprNoLet] using hCurNl
    have hS6' : v2Sort6Bound lps v1 domE ∧ v2Sort6Bound lps v1 bdE := hCurS6
    have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    by_cases hltNp : i.ult nparams = true
    · -- Case A: Param peeling (`i < nparams`)
      rw [ite_eq_left hltNp]
      have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hltNp
      obtain ⟨hlh, hln, hlctx, hΔEq, rfl, rfl, rfl, hPeelEq, hTgtEq, hPlanSub, hSubTr,
        ⟨restV, hCurVEq⟩, hFullTrI, ⟨A0, hTyI⟩⟩ := hLtCase hiLt
      subst lh; subst ln; subst lctxN; subst Δ
      have hDropCons : params.drop i.toNat = (params[i.toNat]'(by omega)) ::
          params.drop (i.toNat + 1) := List.drop_eq_getElem_cons (by omega)
      rw [hDropCons] at hCurVEq
      have ⟨domV, bdV, hCurVPi, hDomTr, hBdTr⟩ :
          ∃ domV bdV, curV = .forallE domV bdV ∧
            TrExprS envInd lkenvTmp lps
              ⟨((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
                (fun p => (some p.1, .vlam p.2))⟩ domE domV ∧
            TrExprS envInd lkenvTmp lps
              ((⟨((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
                (fun p => (some p.1, .vlam p.2))⟩ : VLCtx).pushLam none domV) bdE bdV := by
        cases hSubTr; exact ⟨_, _, rfl, ‹_›, ‹_›⟩
      have hDomEqPar : domV = params[i.toNat]'(by omega) := by
        rw [hCurVPi] at hCurVEq; exact (VExpr.forallE.inj hCurVEq).1
      have hBdEqRest : bdV = VExpr.foralls (params.drop (i.toNat + 1)) restV := by
        rw [hCurVPi] at hCurVEq; exact (VExpr.forallE.inj hCurVEq).2
      have hSubToV : (VLCtx.toVCtx ⟨((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
          (fun p => (some p.1, .vlam p.2))⟩) = (params.take i.toNat).reverse :=
        f0_parSub_toVCtx (by simp [hFidsL, hParLen])
      have ⟨⟨uD, huDLe, hDomTy⟩, ⟨uB, _, hBdTy⟩⟩ :=
        v2Obs_teleWFCastB_pi_step hEnv.2.2.1 (hSubToV.symm ▸ (hCurVPi ▸ hTyI))
      have hSplPar : Δpar.entries =
          ((((parFids.drop i.toNat).zip (params.drop i.toNat)).reverse).map
            (fun p => (some p.1, VLocalDecl.vlam p.2))) ++
          (((parFids.take i.toNat).zip (params.take i.toNat)).reverse).map
            (fun p => (some p.1, VLocalDecl.vlam p.2)) := by
        rw [hΔparEntries]; exact f0_parEntries_split (by omega)
      refine f0_tele_param_step deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA hMonoSemAt
        hEnv hPlanWf hPlanS7 hPlanSent hiLt hnpLe hParLen hparL hFidsL hSplPar
        (fun e he => by
          simp only [List.mem_map] at he; obtain ⟨⟨f, A⟩, _, rfl⟩ := he; exact ⟨f, A, rfl⟩)
        hCurNe hCurL hDomPEq hDomL hDomLc hNo'.1 hNl'.1 hS6'.1 hDomTr
        ⟨uD, huDLe, hDomTy⟩ (hParF i.toNat hiLt (by omega) (by omega))
        (fun ptyE hTy => hDomEqPar.symm ▸ hParDomTr i.toNat hiLt (by omega) ptyE hTy)
        hAl hSlot hMeta hCd hFr hNdL hLctxOk hMatchP hRdy hPre
        (fun rcE curX teX HX extX tdX mX hrcE hLe0X hPreX =>
          let ⟨_, _, _, _, _, _, _, hCsX, hCsRX, _⟩ :=
            f0_ctorTele_liftKeep hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hSav hParF hLe0X
          have hSavX : LiveLctxChainMemSafe HX lctxNSav sh := by
            cases hSav with
            | nil => exact .nil
            | cons hnin hc hent htl =>
              exact liveLctxChainMemSafe_mono_on hLe0X (heapClosed_reach H _) (TwoZoneReach.root
                (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                      ↓reduceIte]; omega)) (.cons hnin hc hent htl)
          f0_ctorAfterTele_err (i := i) hDec hGet hrcE hSavX hCsX hCsRX hPreX
            fun H' m' hLeX' hPre' =>
              hOnErr rcE ngIdx teX ta H' extX tdX m' hrcE htaL
                (f0_leOn_c hLe0X hLeX' (fun _ => Nat.le_refl _)
                  (fun q => by simp only [bagAdd]; omega)) hPre')
        (fun nxt H' ext' td' m' hnxt0 hLe0' hNxtL' hAl' hSlot' hCd' hFr' hNd' hLctx' hMatchP'
          hRdy' hVer' hPre' => ?_)
      let fidI := parFids[i.toNat]'(by omega)
      have ⟨hPfx', hIndNm', hIndNmR', hIc', hIcR', hRl', hRlR', hCs', hCsR', hParF'⟩ :=
        f0_ctorTele_liftKeep hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hSav hParF hLe0'
      have hArity' : v2ForallArity (bdE.instantiatePure 0 [.fvar fidI] false) = kt := by
        rw [v2Obs_forallArity_instantiate1_fvar]; simp [v2ForallArity] at hKt; omega
      have hBdTrOpen : TrExprS envInd lkenvTmp lps
          ⟨((parFids.take (i.toNat + 1)).zip (params.take (i.toNat + 1))).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩
          (bdE.instantiatePure 0 [.fvar fidI] false) bdV := by
        have h1 := trExprS_open_fvar (f0_parSub_fresh hParFidsNd (by omega)) hBdBv hBdTr
        have hEq := f0_parSub_pushLam (xs := parFids) (ys := params) (k := i.toNat) (by omega)
          (by omega)
        simpa only [VLCtx.pushLam, hDomEqPar, ← hEq] using h1
      have hTakeNext : params.take (i.toNat + 1) =
          params.take i.toNat ++ [params[i.toNat]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hFullNext : TrExprS envInd lkenvTmp lps .empty lkC.type
          (VExpr.foralls (params.take (i.toNat + 1)) bdV) := by
        rw [hTakeNext, f0_vExprForalls_snoc, ← hDomEqPar, ← hCurVPi]; exact hFullTrI
      have hBdTyNext : HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
          lps.length v1 (params.take (i.toNat + 1)).reverse bdV (.sort uB) := by
        rw [hTakeNext, List.reverse_append, List.reverse_singleton, List.singleton_append,
          ← hDomEqPar, ← hSubToV]; exact hBdTy
      refine ih (cur := nxt) (i := i + 1#64) (lh := sh) (ln := sn) (ngIdx := ngIdx) (te := 0#32)
        (ta := ta) (lctxN := lctxNSav) (H := H') (ext := ext') (td := td') (Δ := Δpar)
        (curE := bdE.instantiatePure 0 [.fvar fidI] false) (curV := bdV) (fields := [])
        (sorts := []) (fldFids := []) (ngTarget := ngTarget) (m := m')
        hArity'.symm (by rw [hi1Nat, hArity']; simp only [v2ForallArity] at hArity hKt; omega)
        (by rw [hi1Nat]; omega) htaL
        (by
          have h0 : (i + 1#64).toNat - nparams.toNat = 0 := by rw [hi1Nat]; omega
          have h1 : i.toNat - nparams.toNat = 0 := by omega
          rw [h0]; rw [h1] at hngB; exact hngB)
        hnxt0 hNxtL'
        (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
        (v2IndFull0Tc_noLit_instFvar fidI bdE 0 hNo'.2)
        (v2IndFull0Tc_noLet_instFvar fidI bdE 0 hNl'.2)
        (v2Sort6Bound_instPure [.fvar fidI] false
          (fun _ hx => by simp at hx; subst hx; trivial) 0 hS6'.2)
        (fun hr =>
          v2Obs_inForallDom_instantiate1_fvar bdE 0 (fun d hd => hNoRecDom hr d (Or.inr hd)))
        (fun hlt1 => by
          have hPeel1 : s3PlanPeelParams (parFids.drop (i + 1#64).toNat)
              (bdE.instantiatePure 0 [.fvar fidI] false) = s3PlanPeelParams parFids lkC.type := by
            rw [hi1Nat, ← hPeelEq]
            have hD := List.drop_eq_getElem_cons (l := parFids) (i := i.toNat) (by omega)
            rw [hD]; rfl
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hPeel1, hTgtEq, hPlanSub,
            hi1Nat ▸ hBdTrOpen, ⟨restV, hi1Nat ▸ hBdEqRest⟩, hi1Nat ▸ hFullNext,
            ⟨.sort uB, hi1Nat ▸ hBdTyNext⟩⟩)
        (fun hge1 => by
          have hEqNp : i.toNat + 1 = nparams.toNat := by omega
          have hPeelDone : bdE.instantiatePure 0 [.fvar fidI] false =
              s3PlanPeelParams parFids lkC.type := by
            have h1 : s3PlanPeelParams (parFids.drop (i.toNat + 1))
                (bdE.instantiatePure 0 [.fvar fidI] false) = s3PlanPeelParams parFids lkC.type := by
              rw [← hPeelEq]
              have hD := List.drop_eq_getElem_cons (l := parFids) (i := i.toNat) (by omega)
              rw [hD]; rfl
            have hDropNil : parFids.drop (i.toNat + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hDropNil] at h1; exact h1
          have hΔEq' : (⟨((parFids.take (i.toNat + 1)).zip (params.take (i.toNat + 1))).reverse.map
              (fun p => (some p.1, .vlam p.2))⟩ : VLCtx) = Δpar := by
            cases Δpar; dsimp only at hΔparEntries ⊢; simp only [VLCtx.mk.injEq]
            rw [hΔparEntries, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          have hParTakeAll : params.take (i.toNat + 1) = params := List.take_of_length_le (by omega)
          exact ⟨by simp [hi1Nat]; omega, rfl, rfl, hPeelDone, hPeelDone.symm ▸ hTgtEq,
            hPeelDone.symm ▸ hPlanSub, by simpa using hΔparToV,
            fun j hj hjf => by
              have hlu := f0_parEntries_lookup (xs := parFids) (ys := params) (by omega) hParFidsNd
                j (by omega)
              have hΔ' : (⟨((parFids.zip params).reverse).map
                  (fun p => (some p.1, .vlam p.2))⟩ : VLCtx) = Δpar := by
                cases Δpar; simpa using hΔparEntries.symm
              rw [hΔ'] at hlu; simpa [hFidsL] using hlu,
            hΔEq' ▸ hBdTrOpen, by simpa [VExpr.foralls, hParTakeAll] using hFullNext,
            fun _ _ h => False.elim (List.not_mem_nil h), fun _ h => by simp at h,
            fun us _ hOkUs => by
              have hEq : us = List.replicate lps.length 1 := hOkUs; subst hEq
              exact ⟨trivial, .sort uB, by rw [hParTakeAll] at hBdTyNext; rwa [hΔparToV]⟩⟩)
        hPfx' hIndNm' hIndNmR' hIc' hIcR' hRl' hRlR' hCs' hCsR' hParF' hLctx'.1.1 (fun _ h => h)
        hLctx' hAl' hSlot' hCd' hFr' hNd' hLctx' hMatchP' hRdy' hVer' hPre'
        (fun rc2 ng' te' ta' H'' ext'' td'' m'' hrc2 hta' hLe'' hPre'' =>
          hOnErr rc2 ng' te' ta' H'' ext'' td'' m'' hrc2 hta'
            (f0_leOn_c hLe0' hLe'' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hPre'')
        (fun vC ng' te' ta' H'' ext'' td'' m'' hta' hngT hLe'' hChk hAl'' hSl'' hCd'' hFr'' hNd''
          hSavOk'' hMp'' hRdy'' hVer'' hPre'' =>
          hOnOk vC ng' te' ta' H'' ext'' td'' m'' hta' hngT
            (f0_leOn_c hLe0' hLe'' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
            hChk hAl'' hSl'' hCd'' hFr'' hNd'' hSavOk'' hMp'' hRdy'' hVer'' hPre'')
    · rw [ite_eq_right hltNp]
      exact f0_ctorTele_field_branch deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
        hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hst192 hnpLe hniLe hParLen hIdxLen hparL
        htaL hFidsL hImpIff hPrjIff hLEIff hResTr hImpZero hNonLit hProjNoOcc hMeta hCtorMem
        hPosWhnfAll hKt hArity hiBd (by simp [BitVec.ult] at hltNp; omega) hngB hCurNe hCurL
        hDomPEq hDomL hDomLc hBdBv hNo' hNl' hS6' hNoRecDom
        (hGeCase (by simp [BitVec.ult] at hltNp; omega)) hPfx hIndNm hIndNmR hIc hIcR hRl hRlR
        hCs hCsR hParF hSav hSub hSavOk hAl hSlot hCd hFr hNdL hLctxOk hMatchP hRdy hPre hOnErr
        hOnOk ih

#assert_std3 f0_parSub_toVCtx
#assert_std3 f0_parEntries_split
#assert_std3 f0_parEntries_lookup
#assert_std3 f0_ctorTele_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3c
