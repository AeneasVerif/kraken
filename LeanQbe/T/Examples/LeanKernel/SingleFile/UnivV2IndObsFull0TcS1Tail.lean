/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Bridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 11a: Pure-Data Stage-1 Tail & Open-WHNF Helpers
  (`SingleFile/UnivV2IndObsFull0TcS1Tail`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Pure-data Stage-1 support helpers used by `UnivV2IndObsFull0TcS1Walk`
(`f0_s1_pureParChain_of_canon`):
1. **Pure Heap & Parameter-Chain Helpers** (`sw_leOn_incAtN`, `sw_bagOfArrPrefix_pos`,
   `sw_parChain_mono`, `sw_parChain_sameMem`, `sw_parChain_push_exact`):
   heap-monotonicity, array-prefix positivity, same-memory transfer, and exact cons-push lemmas for
   `f0LiveParChainExact`.
2. **Stage-1 Tail & Open-WHNF Walkers** (`sw_checkTypeTail_ne`, `sw_tail_pure`,
   `sw_open_whnf_pure`):
   walks the Stage-1 check-type tail and open-WHNF/sort steps while tracking `f0S1PureParChain` and
   `v2IndTcEngNgenOk`.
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
    throwError "SingleFile.UnivV2IndObsFull0TcS1Tail leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Tail

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.FullCert
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.EngineWpState
open Spec Spec.Model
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
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngS1Loop (v2IndTcEng_s1_leOn_trans)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta (v2Sort6Bound)
open UnivV2SoundStepLeafCloseDet (sameMem_ctor_eq sameMem_name_det sameMem_expr_det
  sameMem_nat_det)
open UnivV2IndObsFull0TcPlan
open UnivTcDefEqDeltaWpBase (liveLevelsIn_mono_on)
open UnivV2IndObsFull0TcS1Bridge
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers: Heap Mono, Arr-Prefix Positivity, & Same-Memory Lift -/

public theorem sw_leOn_incAtN {S : BitVec 64 → Prop} {H : LkHeapMap} {px : BitVec 64} :
    LkHeapLeOn S H (H.incAtN px 1) := fun q o _ hq => by
  unfold LkHeapMap.incAtN
  cases hpx : H px with
  | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some op =>
    by_cases hqp : q = px
    · subst hqp; rw [hq] at hpx; cases hpx
      have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
          (lkIncRcN o.hdr 1).other = o.hdr.other ∧ (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
        by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
    · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp, hq], rfl, rfl, rfl, rfl⟩

public theorem sw_bagOfArrPrefix_pos :
    ∀ (n j : Nat) (xs : List (BitVec 64)) (_ : j < n) (hj : j < xs.length),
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

public theorem sw_parChain_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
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
      sw_parChain_mono hle (fun _ => TwoZoneReach.step hRp eN) htl⟩
  | _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, [], _, h | _, [], _ :: _, _, _, h
  | _, [], [], _ :: _, _, h => False.elim h

public theorem sw_parChain_sameMem {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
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
    | nil => cases fids <;> cases doms <;> first | exact ⟨rfl, hEx1⟩ | exact False.elim hEx1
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
          have ⟨_, hOs1, hScP⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcP1 hc2
          injection hOs1 with hdpE h1; injection h1 with hnpE _; subst hdpE hnpE
          have ⟨_, hOs1', _⟩ := sameMem_ctor_eq hRo1 hRo1 hm1 hm1 hc1 hcP1
          injection hOs1' with hdpE' h1'; injection h1' with hnpE' _; subst hdpE' hnpE'
          rcases hent2 with ⟨ip2, fp2, up2, tp2, idx2, un2, ty2, bi2, hcD2, hIdx2, hFp2, hUp2, hTp2⟩
            | ⟨_, _, _, _, _, _, _, _, _, hcD2, _, _, _, _, _⟩
          · have ⟨_, hOsD, hScD⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2
            injection hOsD with hipE h2; injection h2 with hfpE h3; injection h3 with hupE h4
            injection h4 with htpE _; subst hipE hfpE hupE htpE
            have hfEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hFp1 hFp2
            have huEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hUp1 hUp2
            have htEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 hTp1 hTp2
            have hiEq := sameMem_nat_det hRo1 hRo2 hm1 hm2 hIdx1 hIdx2
            subst hfEq huEq htEq hiEq
            have hbi : biA = bi2 := by
              have hsc := hScD rfl
              injection hsc with h1
              cases biA <;> cases bi2 <;> simp [LkBinderInfo.toU8] at h1 <;> rfl
            subst hbi
            have ⟨hTlEq, hTlEx⟩ := ih htl2 hRest1
            exact ⟨congrArg (p :: ·) hTlEq, rfl, dp1, np1, ipA, fpA, upA, tpA, idxA, unA, biA,
              hc2, hcD2, hIdx2, hFp2, hUp2, hTp2, hTlEx⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2).1 (by decide)

public theorem sw_parChain_push_exact {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {ngIdx lh0 lh1 : BitVec 64} {lctxN0 : List (BitVec 64)} {fids : List LkName}
    {doms : List LkExpr} {fid : LkName} {domE : LkExpr}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) (hWf1 : LkHeapWf H1)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN0 lh0)
    (hLctx1 : LiveLctxChainMemSafe H1 (lh1 :: lctxN0) lh1)
    (hLhR0 : lh0 ≠ 1#64 → HeapReach H0 S lh0)
    (hFr0 : v2ObsLctxFreshAt lkKernelFreshName ngIdx H0 lctxN0)
    (hFv1 : v2ObsLctxFvarTy H1 (lh1 :: lctxN0) fid domE)
    (hFidEq : fid = .num lkKernelFreshName ngIdx.toNat)
    (hEx0 : f0LiveParChainExact H0 lh0 lctxN0 fids doms) :
    f0LiveParChainExact H1 lh1 (lh1 :: lctxN0) (fid :: fids) (domE :: doms) := by
  subst hFidEq
  have hTl1 := sw_parChain_mono hle hLhR0 hEx0
  have hFr1 := v2ObsLctxFreshAt_mono hle hWf1 hLctx0 hLhR0 (Nat.le_refl _) hFr0
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hFv1
  rcases List.mem_cons.mp hq with rfl | htlM
  · cases hLctx1 with
    | @cons _ dp0 np0 _ _ _ hc0 _ htl0 =>
      have hDet : ∀ {a : BitVec 64} {t1 t2 os1 os2 sc1 sc2},
          LkTwoZoneCtor H1 LkPersistMap.empty a t1 os1 sc1 →
          LkTwoZoneCtor H1 LkPersistMap.empty a t2 os2 sc2 → os1 = os2 := fun ha hb => by
        rcases ha.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hb.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
          · cases h
        · cases h
      have hOs := hDet hcP hc0; injection hOs with _ h1; injection h1 with hnp _; subst hnp
      have hNpEq : np = lh0 := by
        cases hLctx0 with
        | nil => cases htl0; rfl
        | cons _ hcA _ _ =>
          cases htl0 with
          | cons _ hcB _ _ => rfl
      subst np
      exact ⟨rfl, dp, lh0, ip, fp, up, tp, idx, un, bi, hcP, hcD, hIdx, hFp, hUp, hTp, hTl1⟩
  · have hlt := hFr1 q htlM dp np _ (.num lkKernelFreshName ngIdx.toNat) hcP
      (Or.inl ⟨ip, fp, up, tp, idx, un, domE, bi, hcD, hIdx, hFp, hUp, hTp⟩) ngIdx.toNat rfl
    omega

/-! ## 2. Pure-Data Stage-1 Tail & Open-WHNF Walkers
  (`sw_checkTypeTail_ne`, `sw_tail_pure`, `sw_open_whnf_pure`) -/

public theorem sw_checkTypeTail_ne {Γc : Env} {st rt cur i nidx sh sn : BitVec 64}
    {hs rc0 : BitVec 32} {Q : Post [i32]} {m : Mem 64} (hrc : rc0 ≠ 0#32)
    (h : v2IndCheckTypeTail Γc st rt Q cur i nidx sh sn hs rc0 m) :
    (let afterRest := v2IndCheckTypeFinish Γc st rt nidx rc0 Q
     let afterDec : Mem 64 → Prop := fun m3 =>
       if hs ≠ 0#32 then
         v2Rd64 (st + 168#64) (fun oldH =>
           v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
             (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => afterRest)))) m3
       else afterRest m3
     if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m
     else afterDec m) := by
  unfold v2IndCheckTypeTail at h; dsimp only at h
  rwa [ite_eq_right hrc, ite_eq_right hrc] at h

private theorem sw_tail_finish {Γc : Env}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm ngIdx lh i nidx sh rlP lhF lnF : BitVec 64}
    {hs te1 nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxNSav : List (BitVec 64)}
    {H H5 : LkHeapMap} {ext1 : AllocMap} {ed : LkDecodeEnvData}
    {td td1 : LkDecodeTcStateData} {rest : Bag} {lps parFids : List LkName}
    {parDomEs : List LkExpr} {lkIt : LkInductiveType} {F : Mem 64 → Prop} {m10 : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hiEq : i = nparams) (hnpLe : nparams.toNat ≤ 16) (hparL : par.length = 16)
    (hFidsL : parFids.length = i.toNat) (hDomsL : parDomEs.length = i.toNat)
    (hFidsNd : parFids.Nodup) (hIndNmL : LiveNameIn H indName lkIt.name)
    (hLvlsL : LiveLevelsIn H lvls (lps.map LkLevel.param))
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hLvlsNe : lvls ≠ 0#64) (hNgEq1 : td1.ngPfx = td.ngPfx)
    (hParF : ∀ k (hk : k < parFids.length) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hk)))
    (hParRng : ∀ k (hk : k < parFids.length),
      ∃ n, parFids[k]'hk = .num lkKernelFreshName n ∧ n < ngIdx.toNat)
    (hDomProps : ∀ k (hk : k < parDomEs.length),
      lkExprLC (parDomEs[k]'hk) ∧ tcNoLitProjMData (parDomEs[k]'hk) = true ∧
      v2ObsExprNoLet (parDomEs[k]'hk) = true ∧
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) (parDomEs[k]'hk))
    (hSavLc : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hExact : f0LiveParChainExact H (if hs ≠ 0#32 then sh else lh) lctxNSav
      parFids.reverse parDomEs.reverse)
    (hTdNgOk : ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat)
    (hLhFeq : lhF = (if hs ≠ 0#32 then sh else lh))
    (hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhF)
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H5)
    (hLeNg05 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H5)
    (hPre5 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te1 H5 ext1 ed td1 lctxNSav
      (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rlP rnm nz i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m10) :
    v2IndCheckTypeFinish Γc st rt nidx 0#32
      (fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1) m10 := by
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  unfold v2IndCheckTypeFinish; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  have hPre5_ := hPre5
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, hSp5, _, hm5⟩ := hPre5_
  refine ⟨0#64, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5
                      fperm hm5, fun m11 hm11 => ?_⟩
  have hSp11 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te1
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx nidx par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) :=
    v2Obs_extSplit_dom_eq hSp5 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 216#64) 0#64 nidx
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆
          v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest) mx
        (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx) fun my hmy =>
        h0 my (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmy)
  have hPre11 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te1 H5 ext1 ed td1 lctxNSav
      (bagAdd (v2BagOfOptPtr rlP) Rown)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx nidx par ta
        (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m11 :=
    ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, hSp11,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
       hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm11⟩
  have hm11' := hPre11.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm11'
                         fperm hm11', ?_⟩
  dsimp only
  have hIndNm5 : LiveNameIn H5 indName lkIt.name :=
    liveNameIn_mono_on hLe05 (heapClosed_reach H _) (heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR) hIndNmL
  have hIndNmR5 : HeapReach H5 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
        (fun _ hq => TwoZoneReach.root hq) indName
        (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR))
  have hIndNmNe := v2_pos_liveName_ne_zero hIndNm5
  have hIndNmObj : LkLiveObjAtH H5 indName := by
    cases hNmE : lkIt.name with
    | anonymous => rw [hNmE] at hIndNm5; exact Or.inr (Or.inl (by rw [hIndNm5]; decide))
    | str _ _ | num _ _ =>
      rw [hNmE] at hIndNm5; obtain ⟨_, _, hc, _, _⟩ := hIndNm5
      rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre11 hIndNmObj (Or.inr (Or.inr hIndNmR5))
    fun m12 hLe56 hPre12 => ?_, fun _ _ h => h⟩
  let H6 := H5.incAtN indName 1
  have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lvls, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
                      at hm12; fperm hm12, ?_⟩
  dsimp only
  have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhF)
      Rown)))) H H6 :=
    v2IndTcEng_s1_leOn_trans hLe05 sw_leOn_incAtN
      (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
  have hLvls6 : LiveLevelsIn H6 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe06 (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
        ↓reduceIte]; omega)) hLvlsL
  have hLvlsObj : LkLiveObjAtH H6 lvls := by
    cases lps with
    | nil => exact Or.inr (Or.inl (by rw [hLvls6]; decide))
    | cons _ _ =>
      obtain ⟨_, _, hc, _, _⟩ := hLvls6
      rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
  have hLvlsR6 : HeapReach H6 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr rlP) Rown)))))) lvls := TwoZoneReach.root (by
    simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
      ↓reduceIte]; omega)
  refine ⟨_, v2_pos_inc_step hInc hLvlsNe hPre12 hLvlsObj (Or.inr (Or.inr hLvlsR6))
    fun m13 hLe67 hPre13 => ?_, fun _ _ h => h⟩
  let H7 := H6.incAtN lvls 1
  have hm13 := hPre13.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm13
                         fperm hm13,
    ⟨lvls, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
                 at hm13; fperm hm13, ?_⟩⟩
  dsimp only
  have hPre13' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr rlP) Rown)))
    (fun q => by simp only [bagAdd]; omega) hPre13
  have hLe07 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhF)
      Rown)))) H H7 :=
    v2IndTcEng_s1_leOn_trans hLe06 sw_leOn_incAtN
      (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
  have hIndNm7 : LiveNameIn H7 indName lkIt.name :=
    liveNameIn_mono_on hLe07 (heapClosed_reach H _) (heapReach_mono_roots
      (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR) hIndNmL
  have hLvls7 : LiveLevelsIn H7 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe07 (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
        ↓reduceIte]; omega)) hLvlsL
  refine ⟨_, UnivV2SimpleIndSafeRecBase.v2_rec_expr_mk_const_step hMkConst hIndNmNe hLvlsNe
    hPre13' hIndNm7 hLvls7 (fun u hu => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      simp [LkLevel.DepthBounded, LkLevel.structDepth])
    fun ic H8 m14 hLe78 _ hPre14 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hic0 : ic = 0#64
  · rw [ite_eq_left hic0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hic0]
    have hm14 := hPre14.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨0#64, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm14
                        fperm hm14, fun m15 hm15 _ envRawX stRawX npX lhX ngIdxX HX extX
      tdX lctxNX parX R_c R_t hNpX hCellsX hLhX hTcX hLcX hTdX hparXL => ?_⟩
    have hLh8 := lkTwoZoneExt_to_liveHeapInv (by fperm hm15)
      hPre14.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hC8 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 168#64) lhF ⋆ cell64 (st + 200#64) ngIdx ⋆
        cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par ⋆
        (cell64 (st + 104#64) ic ⋆ LkTwoZoneExtInv rt H8 LkPersistMap.empty ext1 ⋆
         cell64 st rt ⋆ cell (t := i32) (st + 164#64) te1 ⋆
         cell64 (st + 168#64 + 8#64) lnF ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
         cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
         cell64 (st + 4912#64 + 24#64) 128#64 ⋆
         cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
         cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nidx ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest ⋆
         td1.mem (H8, ext1) stRaw rt pool envRaw ⋆ ed.mem (H8, ext1) envRaw)) m15 := by
      unfold sfLocalCtxMem sfNameGenMem sfCtxMem at hm15
      rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by
        decide] at hm15; fperm hm15
    have hEq64 : ∀ {a v1 v2 : BitVec 64} {G1 G2 : Mem 64 → Prop},
        (cell64 a v1 ⋆ G1) m15 → (cell64 a v2 ⋆ G2) m15 → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have he1 : envRawX = envRaw := hEq64 (by fperm hCellsX) (by fperm hC8)
    have he2 : npX = nparams := Option.some.inj (hNpX.symm.trans (loadVal_cell64 (by fperm hC8)))
    have he3 : lhX = lhF := hEq64 (by fperm hCellsX) (by fperm hC8)
    have he4 : ngIdxX = ngIdx := hEq64 (by fperm hCellsX) (by fperm hC8)
    have he5 : stRawX = stRaw := hEq64 (by fperm hCellsX) (by fperm hC8)
    subst envRawX; subst npX; subst lhX; subst ngIdxX; subst stRawX
    have hParEq : parX = par := by
      have go : ∀ {a : BitVec 64} {xs ys : List (BitVec 64)} {G1 G2 : Mem 64 → Prop},
          xs.length = ys.length → (array64 a xs ⋆ G1) m15 → (array64 a ys ⋆ G2) m15 →
          xs = ys := by
        intro a xs; induction xs generalizing a with
        | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
        | cons x xs ih =>
          intro ys G1 G2 hl hx hy; cases ys with
          | nil => simp at hl
          | cons y ys =>
            unfold array64 at hx hy
            have hxy := hEq64 (by fperm hx) (by fperm hy); subst hxy
            exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
      exact go (by omega) (by fperm hCellsX) (by fperm hC8)
    subst parX
    have hLe08 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhF)
        Rown)))) H H8 :=
      v2IndTcEng_s1_leOn_trans hLe07 hLe78 (fun _ => Nat.le_refl _)
        (fun q => by simp only [bagAdd]; omega)
    have hLeNg08 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H8 :=
      v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans hLeNg05
        sw_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
        sw_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
        (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
          rw [← hNgEq1] at hq
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
        (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    have hTd8Mem : (td1.mem (H8, ext1) stRaw rt pool envRaw ⋆
        (ed.mem (H8, ext1) envRaw ⋆ cell64 (st + 104#64) ic ⋆
         LkTwoZoneExtInv rt H8 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
         cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
         sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
         cell64 (st + 216#64) nidx ⋆ array64 (st + 272#64) par ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m15 := by fperm hm15
    obtain ⟨hNgPfxEq, hNgIdxEq, _, _, _, _, _, _, _⟩ :=
      s1b_sameMem_td_eq hPre14.2.2.2.2.1 hTcX hTd8Mem hTdX
    obtain ⟨pfx0, hPfx0, hNg0⟩ := hTdNgOk
    have hPfx8 : LiveNameIn H8 td1.ngPfx pfx0 :=
      hNgEq1 ▸ liveNameIn_mono_on hLeNg08 (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    obtain ⟨pfxX, _, hPfxX⟩ := hTcX.2.2.1
    have hPfxEq := v2ObsWire_liveHeapInv_name_det hLh8 hLhX hPfx8 (hNgPfxEq ▸ hPfxX)
    have hLhR0 : lhF ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhF)
        Rown))) lhF :=
      pl_lctx_lh_reach (hLhFeq ▸ hSavLc) fun q hq => by simp only [bagAdd]; omega
    have hExact8 := sw_parChain_mono hLe08 hLhR0 (hLhFeq ▸ hExact)
    have ⟨hLcEq, hExactX⟩ :=
      sw_parChain_sameMem hLh8 hLhX hPre14.2.2.2.2.2.2.2.1 hLcX hExact8
    subst lctxNX
    have hLcLen : lctxNSav.length = parFids.length := by
      have goL : ∀ {a : BitVec 64} {ns : List (BitVec 64)} {fs : List LkName}
          {ds : List LkExpr}, f0LiveParChainExact H8 a ns fs ds → ns.length = fs.length := by
        intro a ns; induction ns generalizing a with
        | nil => intro fs ds h; cases fs <;> cases ds <;> first | rfl | exact False.elim h
        | cons p ps ih =>
          intro fs ds h; cases fs with
          | nil => exact False.elim h
          | cons f fs => cases ds with
            | nil => exact False.elim h
            | cons d ds =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htl⟩ := h
              exact congrArg Nat.succ (ih htl)
      simpa using goL hExact8
    obtain ⟨mObj8, _, hRo8, hmO8⟩ := s1b_liveHeap_ro hLh8
    obtain ⟨mObjX, _, hRoX, hmOX⟩ := s1b_liveHeap_ro hLhX
    have hiNpNat : i.toNat = nparams.toNat := congrArg BitVec.toNat hiEq
    refine ⟨⟨pfxX, hPfxX, hPfxEq ▸ hNgIdxEq ▸ pl_ngenOk_any_idx hNg0⟩,
      parFids, parDomEs, hLcLen, by omega, by omega, by omega, hFidsNd,
      fun k hk hkl fid hFvX => ?_, hParRng, hDomProps, hExactX⟩
    have hPar8 : LiveExprIn H8 (par[k]'hkl) (.fvar (parFids[k]'hk)) :=
      liveExprIn_mono_on hLe08 (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne : par[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 (hParF k hk hkl)).1
        have hp := sw_bagOfArrPrefix_pos i.toNat k par (by omega) hkl hne
        simp only [Rown, rcSupp, bagAdd]; omega)) (hParF k hk hkl)
    have hEqE := sameMem_expr_det hRoX hRo8 hmOX hmO8 hFvX hPar8
    injection hEqE

public theorem sw_tail_pure
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm ngIdx lh ln cur i nidx sh sn : BitVec 64}
    {hs te isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxN lctxNSav : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {lps parFids : List LkName} {parDomEs : List LkExpr} {lkIt : LkInductiveType}
    {u0 : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hNZ : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_mk_const" v2ExprMkConstSpec)
    (hnpLe : nparams.toNat ≤ 16) (hparL : par.length = 16)
    (hFidsL : parFids.length = i.toNat) (hDomsL : parDomEs.length = i.toNat)
    (hFidsNd : parFids.Nodup) (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.sort u0))
    (hIndNmL : LiveNameIn H indName lkIt.name)
    (hLvlsL : LiveLevelsIn H lvls (lps.map LkLevel.param))
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hLvlsNe : lvls ≠ 0#64) (_hRnmNe : rnm ≠ 0#64)
    (hParF : ∀ k (hk : k < parFids.length) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hk)))
    (hParRng : ∀ k (hk : k < parFids.length),
      ∃ n, parFids[k]'hk = .num lkKernelFreshName n ∧ n < ngIdx.toNat)
    (hDomProps : ∀ k (hk : k < parDomEs.length),
      lkExprLC (parDomEs[k]'hk) ∧ tcNoLitProjMData (parDomEs[k]'hk) = true ∧
      v2ObsExprNoLet (parDomEs[k]'hk) = true ∧
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) (parDomEs[k]'hk))
    (hSavLc : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hExact : f0LiveParChainExact H (if hs ≠ 0#32 then sh else lh) lctxNSav
      parFids.reverse parDomEs.reverse)
    (hSavEq : hs = 0#32 → lctxNSav = lctxN)
    (hTdNgOk : ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m) :
    v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1)
      cur i nidx sh sn hs 0#32 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Q : Post [i32] := fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Rbase := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCheckTypeTail; rw [ite_eq_left rfl]
  refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    ?_⟩
  dsimp only
  by_cases hiNp : i ≠ nparams
  · rw [ite_eq_left hiNp]
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre
  · rw [ite_eq_right hiNp]
    have hiEq : i = nparams := Classical.not_not.mp hiNp
    rw [ite_eq_left rfl]
    have hCurR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rbase)))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
    refine ⟨_, v2ObsWire_ensureSortEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128
      hPre hCurL hCurR (fun se te1 H1 ext1 td1 m2 hPost1 hNgEq1 hLeNg1 hse0 hseNe => ?_),
      fun _ _ h => h⟩
    dsimp only
    have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    by_cases hseZ : se = 0#64
    · rw [ite_eq_left hseZ]; subst hseZ
      have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
      exact sw_checkTypeTail_ne (hse0 rfl) (v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn)
        (nidx := nidx) hDec (hse0 rfl) (fun _ h0 => absurd h0 (hse0 rfl)) (by
          have hB : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cur) Rbase) =
              bagAdd (v2BagOfOptPtr cur) Rbase := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
          exact hB ▸ hPre1))
    · rw [ite_eq_right hseZ]
      obtain ⟨_, _, hSeL1⟩ := hseNe hseZ
      have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
        hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      obtain ⟨rlP, hcSe, hRlL1⟩ := hSeL1
      have hRlR1 : LiveLevelIn H1 rlP u0 := hRlL1.1
      have ⟨eRl, _, _, hGetRl⟩ := v2_ctor_obj_cell64 (rt := rt) hcSe (k := 0) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = rlP ∧ mx = m2) hGet
        (hGetRl (by decide) m2 hLh1 _ _ ⟨rfl, rfl⟩)) fun rl mx ⟨hrl, hmx⟩ => ?_
      cases hrl; cases hmx
      have hRlNe : rlP ≠ 0#64 := by
        clear hRlL1
        cases u0 with
        | zero => exact hRlR1 ▸ (by decide)
        | succ _ => obtain ⟨_, hc, _⟩ := hRlR1; exact hc.1
        | max _ _ | imax _ _ => obtain ⟨_, _, hc, _, _⟩ := hRlR1; exact hc.1
        | param _ => obtain ⟨_, hc, _⟩ := hRlR1; exact hc.1
        | mvar _ => obtain ⟨_, hc, _⟩ := hRlR1; exact hc.1
      have hRlObj : LkLiveObjAtH H1 rlP := by
        clear hRlL1
        cases u0 with
        | zero => exact Or.inr (Or.inl (by rw [hRlR1]; decide))
        | succ _ =>
          obtain ⟨_, hc, _⟩ := hRlR1
          rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
        | max _ _ | imax _ _ =>
          obtain ⟨_, _, hc, _, _⟩ := hRlR1
          rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
        | param _ | mvar _ =>
          obtain ⟨_, hc, _⟩ := hRlR1
          rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
      have hSeR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur) Rbase))))) se :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hseZ, bagSingle, ↓reduceIte]
          omega)
      refine ⟨_, v2_pos_inc_step hInc hRlNe hPre1 hRlObj (Or.inr (Or.inr (TwoZoneReach.step
        (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, Rown, rcSupp, bagAdd] at hq ⊢; omega) hSeR1)
        eRl))) fun m4 hLe12 hPre2 => ?_, fun _ _ h => h⟩
      let H2 := H1.incAtN rlP 1
      have hPre2' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr se)
        (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase)))
        (fun q => by simp only [Rbase, Rown, bagAdd]; omega) hPre2
      have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase))))) se) := by
        have hB : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase))))) se =
            bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr rlP)
                (bagAdd (v2BagOfOptPtr cur) Rbase))))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hseZ, bagSingle]
          split <;> omega
        exact hB ▸ hPre2'.2.2.2.2.2.2.2.2.1
      refine ⟨_, hDec (rt, se, ()) m4 _ _ (v2HeapInv_dec hPre2'.2.2.2.2.2.2.2.2.2.2.1 hInv2D
        hPre2'.2.2.2.2.2.2.2.2.2.2.2 fun _ H3 m5 hLe23 _ hInv3 hm3 => ?_), fun _ _ h => h⟩
      have hPre3 := v2Obs_tcPre_of_heapStep_s1 hPre2' (hLe23.anti fun _ => heapReach_mono_roots
        fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv3 hm3
      -- Write `rlP` to `st + 112#64`, check `lk_level_is_never_zero`, write `nz`, dec `cur`,
      -- restore `(sh, sn)` if `hs ≠ 0`, write `nidx`, `lk_expr_mk_const`, conclude!
      have hPre3_ := hPre3
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hSp3, _, hm3'⟩ := hPre3_
      refine ⟨0#64, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3'
          fperm hm3', fun m6 hm6 => ?_⟩
      have hSp6 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td1
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 i Frest))) :=
        v2Obs_extSplit_dom_eq hSp3 fun q mx hmx h0 =>
          v2Obs_cell64_dom_eq (st + 112#64) 0#64 rlP
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
              cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 96#64) lvls ⋆ cell64 (st + 128#64) rnm ⋆
              cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) i ⋆ Frest) mx
            (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
            fun my hmy => h0 my (by
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmy)
      have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase))
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 i Frest)) m6 :=
        ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hSp6,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp6 q c hq
           mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm6⟩
      have hRlL2 : LiveLevelIn H2 rlP u0 :=
        liveLevelIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.step hSeR1 eRl) hRlR1
      have hRlL3 : LiveLevelIn H3 rlP u0 :=
        liveLevelIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRlNe, bagSingle, ↓reduceIte]
          omega)) hRlL2
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun nz m7 =>
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 i Frest))) m7)
        hNZ (v2Obs_twoZoneExt_level_is_never_zero hPre6.2.2.2.2.2.2.2.2.2.2.2 hRlL3
          fun _ _ hm7 _ => hm7)) fun nz m7 hm7 => ?_
      have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase))
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 i Frest)) m7 :=
        ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hSp6, hPre6.2.2.2.2.2.2.2.2.2.2.1, hm7⟩
      by_cases hnz2 : nz = 2#32
      · rw [ite_eq_left hnz2]
        exact sw_checkTypeTail_ne (by decide : (15#32 : BitVec 32) ≠ 0#32)
          (v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := nidx) hDec
            (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
            (v2_pos_tcPre_rebag
              (R2 := bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then
                bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)
                else bagAdd (v2BagOfOptPtr rlP) Rown))
              (fun q => by dsimp only [Rbase]; split <;> (simp only [bagAdd]; omega)) hPre7))
      · rw [ite_eq_right hnz2]
        refine ⟨isNz0, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm7; fperm hm7,
          fun m8 hm8 => ?_⟩
        have hSp8 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td1
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) :=
          v2Obs_extSplit_dom_eq hSp6 fun q mx hmx h0 =>
            UnivV2IndObsFieldBridgeWhnf2a.v2Obs_fb2_cell32_dom_eq (st + 136#64) isNz0 nz
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
                sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
                array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
                cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) rlP ⋆ cell64 (st + 128#64) rnm ⋆
                cell64 (st + 208#64) i ⋆ Frest)
              (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
              fun my hmy => h0 my (by
                unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmy)
        have hPre8 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP) Rbase))
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m8 :=
          ⟨p1, p2, p3, p4, p5, p6, p7, p8,
           (by funext q; simp only [bagAdd]; omega :
             bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
               (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP) Rbase)))) =
             bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
               (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rbase))))) ▸ p9,
           hSp8, fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool)
             hSp8 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
           by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm8⟩
        -- Dec `cur`, optionally restore `(sh, sn)`, write `nidx`, build `ic`, conclude `Q`!
        dsimp only; rw [ite_eq_left hCurNe]
        have hInv8D : v2HeapInv H3 (rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlP) Rbase)))) cur) := by
          have hB : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr rlP) Rbase)))) cur =
              bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP) Rbase)))) := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle]
            split <;> omega
          exact hB ▸ hPre8.2.2.2.2.2.2.2.2.1
        refine ⟨_, hDec (rt, cur, ()) m8 _ _ (v2HeapInv_dec hPre8.2.2.2.2.2.2.2.2.2.2.1 hInv8D
          hPre8.2.2.2.2.2.2.2.2.2.2.2 fun _ H4 m9 hLe34 _ hInv4 hm9 => ?_), fun _ _ h => h⟩
        have hPre9 := v2Obs_tcPre_of_heapStep_s1 hPre8 (hLe34.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv4 hm9
        -- Optional `(sh, sn)` restore!
        have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rbase)))))) H1 H3 :=
          v2IndTcEng_s1_leOn_trans sw_leOn_incAtN
            (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rbase, Rown, rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
        have hLe14 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rbase)))))) H1 H4 :=
          v2IndTcEng_s1_leOn_trans hLe13 hLe34 (fun _ => Nat.le_refl _)
            (fun q => by dsimp only [Rbase, Rown]; split <;> (simp only [bagAdd]; omega))
        have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            Rbase)))) H H4 :=
          v2IndTcEng_s1_leOn_trans
            (hPost1.1.2.anti fun _ => heapReach_mono_roots fun q hq => by
              by_cases hhsC : hs ≠ 0#32 <;>
                simp only [Rbase, Rown, hhsC, ↓reduceIte, rcSupp, bagAdd] at hq ⊢ <;> omega)
            hLe14 (fun _ => Nat.le_refl _)
            (fun q => by by_cases hhsC : hs ≠ 0#32 <;>
              simp only [Rbase, Rown, hhsC, ↓reduceIte, bagAdd] <;> omega)
        have hLeNg04 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H4 :=
          v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans hLeNg1
            (hLe13.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [← hNgEq1] at hq
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
            (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
            (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [← hNgEq1] at hq
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
            (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs]
          have hPre9_ := hPre9
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, _, r9, hSp9, _, hm9'⟩ := hPre9_
          have hm9Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
              (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext1 ⋆
               td1.mem (H4, ext1) stRaw rt pool envRaw ⋆ ed.mem (H4, ext1) envRaw ⋆
               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
               cell64 (st + 184#64) pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                 (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) m9 := by
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm9'
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm9'; fperm hm9'
          refine ⟨lh, _, by fperm hm9Sp, ⟨lh, _, by fperm hm9Sp, fun m10a hm10a => ?_⟩⟩
          refine ⟨ln, _, by fperm hm10a, fun m10b hm10b => ?_⟩
          have hlhNe : lh ≠ 0#64 := by
            cases hPre9.2.2.2.2.2.2.2.1 with
            | nil => decide
            | cons _ hc _ _ => exact hc.1
          have hInv9D : v2HeapInv H4 (rcAdd1 (bagAdd td1.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh) := by
            have hB : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh =
                bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr rlP) Rbase))) := by
              funext q; dsimp only [Rbase]; rw [ite_eq_left hhs]
              simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hlhNe, bagSingle]
              split <;> omega
            exact hB ▸ r9
          let Fsh : Mem 64 → Prop :=
            cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
            cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)
          have hSp10 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td1
              (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te1
                (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                  (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) :=
            v2Obs_extSplit_dom_eq hSp9 fun q mx hmx h0 =>
              v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ Fsh) mx
                (by dsimp only [Fsh]; unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
                fun mA hmA =>
                v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ Fsh) mA
                  (by fperm hmA) fun mB hmB => h0 mB (by
                    dsimp only [Fsh] at hmB; unfold v2IndTcOuterMem sfLocalCtxMem
                    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
          have hFr10 : LkExtFramed ext1 (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te1 H4 ext1
              ed td1 (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) :=
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp10
              q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have hm10b' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext1 ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw sh sn te1 H4 ext1 ed td1
                (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                  (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest))) m10b := by
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm10b
          refine ⟨_, hDec (rt, lh, ()) m10b _ _ (v2HeapInv_dec hFr10 hInv9D hm10b'
            fun _ H5 m10c hLe45 _ hInv5 hm10c => ?_), fun _ _ h => h⟩
          have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
              Rown)))) H H5 :=
            v2IndTcEng_s1_leOn_trans (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [Rbase] at hq ⊢; rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢
              omega) hLe45 (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
          have hLc5 : LiveLctxChainMemSafe H5 lctxNSav sh := by
            rw [ite_eq_left hhs] at hSavLc
            cases hSavLc with
            | nil => exact .nil
            | cons hnin hc hent htl =>
              exact liveLctxChainMemSafe_mono_on hLe05 (heapClosed_reach H _) (TwoZoneReach.root
                (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                      ↓reduceIte]; omega)) (.cons hnin hc hent htl)
          have hPre5 : v2IndTcPre st rt pool envRaw stRaw sh sn te1 H5 ext1 ed td1 lctxNSav
              (bagAdd (v2BagOfOptPtr rlP) Rown)
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m10c :=
            ⟨r1, r2, r3,
             sfSafeEnvInv_preserve (KeepRaw := fun _ => True) r4
               (lkDecodePreservesOn_of_heapLeOn (hLe45.anti fun _ => heapReach_mono_roots
                 fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                 (fun _ _ _ h => h)) hInv5.1.1,
             sfSafeTcInv_preserve (KeepRaw := fun _ => True) r5
               (lkDecodePreservesOn_of_heapLeOn (hLe45.anti fun _ => heapReach_mono_roots
                 fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                 (fun _ _ _ h => h)),
             v2_pos_envRecArityOk_mono (R := bagEmpty) r4 r6 hInv5.1.1
               (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
                 simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega),
             r7, hLc5, hInv5, hSp10,
             fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool) hSp10
               q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
             sep_mono_r (fun mx hmx => by
               unfold v2IndTcSliceMem at hmx ⊢
               exact sep_mono (fun my hmy => sep_mono_r (fun _ =>
                 v2_pos_tc_mem_mono (HA := H4) (HB := H5)) hmy)
                 (sep_mono_r (fun _ => v2_pos_env_mem_mono (HA := H4) (HB := H5)) hmx)) hm10c⟩
          exact sw_tail_finish hInc hMkConst hiEq hnpLe hparL hFidsL hDomsL hFidsNd hIndNmL hLvlsL
            hIndNmR hLvlsNe hNgEq1 hParF hParRng hDomProps hSavLc hExact hTdNgOk
            (by rw [ite_eq_left hhs]) hLe05
            (v2IndTcEng_s1_leOn_trans hLeNg04 (hLe45.anti fun _ => heapReach_mono_roots fun q hq =>
              by rw [← hNgEq1] at hq
                 simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
              (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hPre5
        · rw [ite_eq_right hhs]
          have hhs0 : hs = 0#32 := Classical.not_not.mp hhs
          have hSavEq0 := hSavEq hhs0; subst lctxNSav
          have hPre9' : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H4 ext1 ed td1 lctxN
              (bagAdd (v2BagOfOptPtr rlP) Rown)
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m9 := by
            dsimp only [Rbase] at hPre9; rw [ite_eq_right hhs] at hPre9; exact hPre9
          exact sw_tail_finish hInc hMkConst hiEq hnpLe hparL hFidsL hDomsL hFidsNd hIndNmL hLvlsL
            hIndNmR hLvlsNe hNgEq1 hParF hParRng hDomProps hSavLc hExact hTdNgOk
            (by rw [ite_eq_right hhs])
            (by dsimp only [Rbase] at hLe04; rwa [ite_eq_right hhs] at hLe04) hLeNg04 hPre9'

public theorem sw_open_whnf_pure
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {decFv : Bool} {rt pool st envRaw stRaw lh ln cur fv : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rrest : Bag} {un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {fid : LkName} {Fext : Mem 64 → Prop} {m : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hCurNe : cur ≠ 0#64) (hFvNe : fv ≠ 0#64)
    (hCurL : LiveExprIn H cur (.forallE un domE bdE bi)) (hFvL : LiveExprIn H fv (.fvar fid))
    (hPiS : v2ObsIsPiSort (.forallE un domE bdE bi) = true)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))))))
      fv)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))
      Fext m)
    {kInstErr : BitVec 32 → Mem 64 → Prop}
    {kWhnfErr : BitVec 32 → Mem 64 → Prop}
    {kWhnfOk : BitVec 64 → Mem 64 → Prop}
    (hOnInstErr : ∀ H3 m8,
      v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed td lctxN Rrest Fext m8 →
      kInstErr 15#32 m8)
    (hOnWhnfErr : ∀ te' H5 ext4 td4 m10, te' ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 ed td4 lctxN Rrest Fext m10 →
      kWhnfErr te' m10)
    (hOnOk : ∀ cur' te' H5 ext4 td4 m10, cur' ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rrest)))) H H5 →
      td4.ngPfx = td.ngPfx →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H5 →
      LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 ed td4 lctxN
        (bagAdd (v2BagOfOptPtr cur') Rrest) Fext m10 →
      kWhnfOk cur' m10) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let afterDec : BitVec 64 → Mem 64 → Prop := fun inst m8 =>
      if inst = 0#64 then kInstErr 15#32 m8
      else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
          if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kWhnfErr te') m10
          else kWhnfOk cur' m10) m9) m8
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, fv, ()) (fun inst m6 =>
        if decFv then
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, fv, ()) (fun _ m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 => afterDec inst m8) m7) m6
        else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 => afterDec inst m8) m6)
        m5) m := by
  let R0 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))))
  have hPre_ := hPre
  obtain ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, hInv0, _, hFr0, hm0⟩ := hPre_
  have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
  obtain ⟨unP, domP, bdP, hcCur, _, _, hBdL⟩ := hCurL
  have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 2) (by simp) (by simp)
  have hCurR0 : HeapReach H (rcSupp R0) cur := TwoZoneReach.root (by
    simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
    omega)
  have hBdR0 : HeapReach H (rcSupp R0) bdP := TwoZoneReach.step hCurR0 eBd
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = bdP ∧ mx = m) hGet
    (hGetBd (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun bd mx ⟨hbd, hmx⟩ => ?_
  cases hbd; cases hmx
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun inst m6 => ∃ H1,
      LkHeapLeOn (HeapReach H (rcSupp R0)) H H1 ∧
      v2HeapInv H1 (if inst = 0#64 then R0 else rcAdd1 R0 inst) ∧
      (inst ≠ 0#64 → LiveExprIn H1 inst (bdE.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext ed td Fext) m6)
    hInst1 ⟨H, ext, R0, bdE, .fvar fid, _, hInv0, hFr0, hBdL, hBdR0, hFvL, hFvR, hm0,
      fun inst H1 m6 hSub hInv1 hIL hm6 => ⟨H1, hSub.anti fun _ _ => trivial, hInv1, hIL,
        sep_mono_r (fun mx hmx => by
          unfold v2IndTcSliceMem at hmx ⊢
          exact sep_mono (fun my hmy => sep_mono_r (fun _ =>
            v2_pos_tc_mem_mono (HA := H) (HB := H1)) hmy)
            (sep_mono_r (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1)) hmx)) hm6⟩⟩)
    fun inst m6 ⟨H1, hLe01, hInv1, hInstL, hm6⟩ => ?_
  have hInstPiS : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true :=
    v2Obs_isPiSort_instPure hPiS
  have hAfterDecs : ∀ (H3 : LkHeapMap) (m8 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rrest))))) H H3 →
      v2HeapInv H3 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) →
      (inst ≠ 0#64 → LiveExprIn H3 inst (bdE.instantiatePure 0 [.fvar fid] false)) →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H3 ext ed td Fext) m8 →
      (if inst = 0#64 then kInstErr 15#32 m8
       else v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
         "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
           v2Call (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
             "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
               if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kWhnfErr te') m10
               else kWhnfOk cur' m10) m9) m8) := by
    intro H3 m8 hLe03 hInv3 hInst3 hm8
    have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed td lctxN
        (bagAdd (v2BagOfOptPtr inst) Rrest) Fext m8 :=
      v2Obs_tcPre_of_heapStep_s1 hPre
        (hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv3 hm8
    by_cases hi0 : inst = 0#64
    · rw [ite_eq_left hi0]; subst hi0
      exact hOnInstErr H3 m8 (by
        have hB : bagAdd (v2BagOfOptPtr 0#64) Rrest = Rrest := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hB ▸ hPre3)
    · rw [ite_eq_right hi0]
      have hInstR : HeapReach H3 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) inst := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle, ↓reduceIte]; omega)
      refine ⟨_, v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre3
        (hInst3 hi0) hInstPiS hInstR
        (fun cur' te' H4 ext4 td4 m9 hPost4 hNgEq4 hLeNg4 hcur0 hcurNe => ?_), fun _ _ h => h⟩
      dsimp only
      have hPre4 := v2Obs_tcPost_to_tcPre hrtNe hCtxNe hLctxNe hPost4
      have hInv4D : v2HeapInv H4 (rcAdd1 (bagAdd td4.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst) := by
        have hB : rcAdd1 (bagAdd td4.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst =
            bagAdd td4.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle]
          split <;> omega
        exact hB ▸ hPre4.2.2.2.2.2.2.2.2.1
      refine ⟨_, hDec (rt, inst, ()) m9 _ _ (v2HeapInv_dec hPre4.2.2.2.2.2.2.2.2.2.2.1 hInv4D
        hPre4.2.2.2.2.2.2.2.2.2.2.2 fun _ H5 m10 hLe45 _ hInv5 hm10 => ?_), fun _ _ h => h⟩
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 ed td4 lctxN
          (bagAdd (v2BagOfOptPtr cur') Rrest) Fext m10 :=
        v2Obs_tcPre_of_heapStep_s1 hPre4 (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv5 hm10
      by_cases hc0 : cur' = 0#64
      · rw [ite_eq_left hc0]; subst hc0
        have hm10' := hPre5.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨te', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm10'; fperm hm10',
          hOnWhnfErr te' H5 ext4 td4 m10 (hcur0 rfl) (by
            have hB : bagAdd (v2BagOfOptPtr 0#64) Rrest = Rrest := by
              funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
            exact hB ▸ hPre5)⟩
      · rw [ite_eq_right hc0]
        obtain ⟨_, _, hCur'L4⟩ := hcurNe hc0
        have hCur'L5 : LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) :=
          liveExprIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc0, bagSingle, ↓reduceIte]
            omega)) hCur'L4
        have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            Rrest)))) H H5 :=
          v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans hLe03 hPost4.1.2
            (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)) hLe45
            (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLeNg05 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H5 :=
          v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans
            (hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
            hLeNg4 (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
            (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [← hNgEq4] at hq
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
            (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
        exact hOnOk cur' te' H5 ext4 td4 m10 hc0 hLe05 hNgEq4 hLeNg05 hCur'L5 hPre5
  cases decFv
  · simp only [Bool.false_eq_true, ↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1D : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hB : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0; simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr,
            bagEmpty]; rw [ite_eq_right hCurNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]; simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd,
            v2BagOfOptPtr]; rw [ite_eq_right hi0, ite_eq_right hCurNe]; simp only [bagSingle]
          by_cases hqc : q = cur <;> by_cases hqi : q = inst <;>
            simp only [hqc, hqi, ↓reduceIte] <;> omega
      exact hB ▸ hInv1
    refine ⟨_, hDec (rt, cur, ()) m6 _ _ (v2HeapInv_dec hFr0 hInv1D hm6
      fun _ H3 m8 hLe13 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    exact hAfterDecs H3 m8
      (v2IndTcEng_s1_leOn_trans hLe01 hLe13
        (fun q => by simp only [R0, Bool.false_eq_true, ↓reduceIte, bagAdd]; omega)
        (fun q => by simp only [bagAdd]; omega)) hInv3
      (fun hne => liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        (hInstL hne)) hm8
  · simp only [↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1F : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv) := by
      have hB : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0; simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr, bagEmpty]
          rw [ite_eq_right hFvNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]; simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hi0, ite_eq_right hFvNe]; simp only [bagSingle]
          by_cases hqf : q = fv <;> by_cases hqi : q = inst <;>
            simp only [hqf, hqi, ↓reduceIte] <;> omega
      exact hB ▸ hInv1
    refine ⟨_, hDec (rt, fv, ()) m6 _ _ (v2HeapInv_dec hFr0 hInv1F hm6
      fun _ H2 m7 hLe12 _ hInv2 hm7 => ?_), fun _ _ h => h⟩
    have hInv2C : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hB : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle]
        split <;> omega
      exact hB ▸ hInv2
    refine ⟨_, hDec (rt, cur, ()) m7 _ _ (v2HeapInv_dec hFr0 hInv2C hm7
      fun _ H3 m8 hLe23 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H3 :=
      v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans hLe01 hLe12
        (fun q => by simp only [R0, ↓reduceIte, bagAdd]; omega)
        (fun q => by simp only [bagAdd]; omega)) hLe23
        (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
    exact hAfterDecs H3 m8 hLe03 hInv3
      (fun hne => liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        (liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)) (hInstL hne))) hm8

#assert_std3 sw_leOn_incAtN
#assert_std3 sw_bagOfArrPrefix_pos
#assert_std3 sw_parChain_mono
#assert_std3 sw_parChain_sameMem
#assert_std3 sw_parChain_push_exact
#assert_std3 sw_checkTypeTail_ne
#assert_std3 sw_tail_pure
#assert_std3 sw_open_whnf_pure

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Tail
