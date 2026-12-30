/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Semantic Discharge — Shard 1: Concrete `v2IndSemTdCicOk`, `6/6` `v2ObsWireS3TdOkProps`,
  & Pure Stage-3 Meta-Discharges (`SingleFile/UnivV2IndObsSemCloseTdOk`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Concrete Stage-3 Semantic 6-Cache Invariant (`v2IndSemTdCicOk`) & `0`-Hyp `6/6` Discharge
   of `v2ObsWireS3TdOkProps` (`v2IndSem_s3TdOkProps`):**
   - `v2IndSemHasFVar`, `v2IndSemExprFVarFreshAt`, & `v2IndSemFVarLt`: every `.fvar (.num pfxNm k)`
     in `e` (resp. binder `fid`) satisfies `k < ng.toNat`.
   - `v2IndSemDeltaMatches`: `Δ` is `.vlam`-only, `FVarsNodup`, `CtxWfCastB`, and transitively
     agrees with `lctxN` on EVERY binder `(some fid, .vlam A)` satisfying
     `v2IndSemFVarLt pfxNm ngIdx.toNat fid` (i.e. all binders except future `pfxNm`-fvars
     `≥ ngIdx`) — implied unconditionally by `v2ObsWireLctxOk`, blocking proof-irrelevance /
     mismatched-ancestor counterexamples, and simultaneously supporting BOTH fresh-fvar push
     (Law 4: `lctxN ↦ lh2 :: lctxN, ngIdx ↦ ngIdx + 1`) AND suffix restoration
     (Law 5: `extL ++ lctxSav ↦ lctxSav`)!
   - `v2IndSemTdCicOk`: exact semantic 6-cache invariant (`c0`..`c4`, `s0`, leaving `s1`
     `defeq_failure` unconstrained), enforcing both outer `(pfxNm, ngIdx)` freshness on keys and
     values AND internal TypeChecker `(td.ngPfx, td.ngIdx)` freshness (`lkExprFVarsGenFresh`) on
     all active `c0`/`c1`/`c2`/`c4`/`s0` entries and non-`kE.eqv vE` `c3` entries, with
     `TcInferPreCastB` + top-boundary `Sort 7 : Sort 8` support on `c0`/`c1` (`vExprLevelEquiv`
     Clause A + bounded Clause B) and syntactic `kE.eqv vE = true` fast-path on `c3` for
     `v2ObsWhnfTdPres` (Law 3).
   - `v2IndSem_s3TdOkProps`: unconditionally proves ALL `6/6` structural invariants of
     `v2ObsWireS3TdOkProps` (`0` hypotheses!).
2. **Pure Stage-3 Semantic Meta-Discharges (`0` TC assumptions):**
   - `v2IndSemNotLitName` & `v2IndSem_nonLit_of_bool`: decidable 7-way literal-name exclusion.
   - `v2IndSemLeadForallDomsEqv` & `v2IndSem_ctorParamAlign_of_eqv`: discharges
     `V2IndObsCtorParamAlign` for BOTH `params = []` (`Nat`, `Bool`, `Empty`, `False`, `True`,
     `Unit`) AND arbitrary polymorphic/parametric inductives (`Option.{u}`, `List.{u}`, `Box.{u}`,
     `Prod.{u,v}`, `Sum.{u,v}`)!
   - `v2IndSem_fieldSorts_le8_of_nonZero`: discharges Stage-3 `hF8` (`u.eval + 1 ≤ 8`) from
     `¬ resLvl.IsZero ∧ resLvl.eval + 1 ≤ 8` + `v2Stage3CheckOkCastB`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsSemCloseTdOk leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (VLCtx.FVarsNodup)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open UnivTcWhnfDeepWpBase (rcSupp liveExprIn_ne_zero)
open UnivTcFullCicBase (TcInferPreCastB lkExprLC lkStripMData)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (vExprLevelEquiv lkExprFVarsGenFresh)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeState (v2BagOfOptPtr)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_ctor_eq sameMem_name_det sameMem_expr_det)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeWhnf2 (v2ObsWhnfTdPres)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_bagOfMapSlots_pos)
open UnivV2IndObsStage13SemProps
open UnivV2IndObsWireBase UnivV2IndObsWirePos
open scoped LeanQbe.T.FC

/-! ## 1. Expression FVar Occurrence & Freshness Predicates -/

public section

/-- Membership of a free variable `fid` anywhere in an `LkExpr`. -/
@[expose] def v2IndSemHasFVar (fid : LkName) : LkExpr → Prop
  | .fvar nm => nm = fid
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => False
  | .app f a => v2IndSemHasFVar fid f ∨ v2IndSemHasFVar fid a
  | .lam _ d b _ | .forallE _ d b _ => v2IndSemHasFVar fid d ∨ v2IndSemHasFVar fid b
  | .letE _ t v b _ => v2IndSemHasFVar fid t ∨ v2IndSemHasFVar fid v ∨ v2IndSemHasFVar fid b
  | .mdata _ e | .proj _ _ e => v2IndSemHasFVar fid e

/-- Every free variable of the form `.num pfxNm k` occurring in `e` satisfies `k < ng.toNat`. -/
@[expose] def v2IndSemExprFVarFreshAt (pfxNm : LkName) (ng : BitVec 64) (e : LkExpr) : Prop :=
  ∀ k : Nat, v2IndSemHasFVar (.num pfxNm k) e → k < ng.toNat

theorem v2IndSem_exprFVarFreshAt_mono {pfxNm : LkName} {ng1 ng2 : BitVec 64} {e : LkExpr}
    (hle : ng1.toNat ≤ ng2.toNat) (h : v2IndSemExprFVarFreshAt pfxNm ng1 e) :
    v2IndSemExprFVarFreshAt pfxNm ng2 e :=
  fun k hk => Nat.lt_of_lt_of_le (h k hk) hle

theorem v2IndSem_exprFVarFreshAt_of_noFVar {pfxNm : LkName} {ng : BitVec 64} :
    ∀ {e : LkExpr}, e.structHasFVar = false → v2IndSemExprFVarFreshAt pfxNm ng e := by
  intro e; induction e with
  | fvar _ => intro h; simp [LkExpr.structHasFVar] at h
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _ _ h; exact False.elim h
  | app f a ihf iha =>
    intro h k hk
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    exact hk.elim (ihf h.1 k) (iha h.2 k)
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro h k hk
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    exact hk.elim (ihd h.1 k) (ihb h.2 k)
  | letE _ t v b _ iht ihv ihb =>
    intro h k hk
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    rcases hk with ht | hv | hb
    · exact iht h.1.1 k ht
    · exact ihv h.1.2 k hv
    · exact ihb h.2 k hb
  | mdata _ e ih | proj _ _ e ih =>
    intro h k hk; exact ih h k hk

/-- A free-variable name `fid` is below the current `pfxNm` name-generator counter `bound`
(vacuously true for every non-`.num pfxNm _` fvar name). -/
@[expose] def v2IndSemFVarLt (pfxNm : LkName) (bound : Nat) (fid : LkName) : Prop :=
  ∀ k : Nat, fid = .num pfxNm k → k < bound

/-- `Δ` is `.vlam`-only, `FVarsNodup`, `CtxWfCastB`, and EVERY binder `(some fid, .vlam A) :: tl`
in `Δ` satisfying `v2IndSemFVarLt pfxNm ngIdx.toNat fid` (i.e. not a future `pfxNm`-fvar
`≥ ngIdx`) is backed by `v2ObsLctxFvarTy H lctxN fid tyE ∧ TrExprS envInd lkenvTmp lps ⟨tl⟩ tyE A`.
Transitive over all `lctxN` binder chains (blocking proof-irrelevance / mismatched-ancestor
counterexamples), implied unconditionally by `v2ObsWireLctxOk`, and simultaneously supporting BOTH
fresh push (Law 4: `lctxN ↦ lh2 :: lctxN, ngIdx ↦ ngIdx + 1`) AND suffix restoration
(Law 5: `extL ++ lctxSav ↦ lctxSav`)! -/
@[expose] def v2IndSemDeltaMatches (InBound : Nat → Prop) (budInd : VBudget)
    (envInd : Spec.VEnv) (lkenvTmp : LkEnv) (lps : List LkName) (okInd : List Nat → Prop)
    (pfxNm : LkName) (ngIdx : BitVec 64) (H : LkHeapMap) (lctxN : List (BitVec 64))
    (Δ : VLCtx) : Prop :=
  VLCtx.FVarsNodup Δ.entries ∧
  (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
  (∀ us, us.length = lps.length → okInd us →
    CtxWfCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun i => us.getD i 0) Δ.toVCtx) ∧
  (∀ pfx fid A tl, Δ.entries = pfx ++ (some fid, .vlam A) :: tl →
    v2IndSemFVarLt pfxNm ngIdx.toNat fid →
    ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧ TrExprS envInd lkenvTmp lps ⟨tl⟩ tyE A)

theorem v2IndSem_deltaMatches_of_wireLctxOk {InBound : Nat → Prop} {budInd : VBudget}
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {H : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {Δ : VLCtx}
    (hOk : v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ) :
    v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ :=
  ⟨hOk.2.1, hOk.2.2.1, hOk.2.2.2.2, fun pfx fid A tl hSpl _ => hOk.2.2.2.1 pfx fid A tl hSpl⟩

end

/-! ## 2. Private Heap & Same-Memory Transfer Helpers -/

private theorem td_lctx_mem_reach {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ {ns : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H ns lh → (lh ≠ 1#64 → HeapReach H S lh) →
      ∀ p ∈ ns, HeapReach H S p
  | [], _, .nil, _, _, hp => nomatch hp
  | p :: _, _, .cons _ hc _ hrest, hR, q, hq => by
    have hRp : HeapReach H S p := hR fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hRp
    · have hEdge := (v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)).1
      exact td_lctx_mem_reach hrest (fun _ => TwoZoneReach.step hRp hEdge) q htl

private theorem td_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)} {R : Bag}
    (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, 0 < v2BagOfOptPtr lh q → 0 < R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLc with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    refine TwoZoneReach.root (hSub lh ?_)
    simp only [v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]; omega

private theorem td_ctor_det {H : LkHeapMap} {p : BitVec 64} {t1 t2 : Nat}
    {os1 os2 : List (BitVec 64)} {s1 s2 : List UInt8}
    (h1 : LkTwoZoneCtor H LkPersistMap.empty p t1 os1 s1)
    (h2 : LkTwoZoneCtor H LkPersistMap.empty p t2 os2 s2) : t1 = t2 ∧ os1 = os2 := by
  rcases h1.2.2 with ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, h, _⟩
  · rcases h2.2.2 with ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, h, _⟩
    · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; exact ⟨ht1.symm.trans ht2, rfl⟩
    · cases h
  · cases h

private theorem td_lctxFvarTy_back_on {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {lctxN : List (BitVec 64)} {lh : BitVec 64} {fid : LkName} {tyE : LkExpr}
    (hWf2 : LkHeapWf H2) (hLc1 : LiveLctxChainMemSafe H1 lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H1 S lh)
    (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hTy2 : v2ObsLctxFvarTy H2 lctxN fid tyE) :
    v2ObsLctxFvarTy H1 lctxN fid tyE := by
  obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hpMem, hcP2, hcD2, hi2, hf2, hu2, ht2⟩ := hTy2
  have hNode1 : ∃ dp1 np1 fid1,
      LkTwoZoneCtor H1 LkPersistMap.empty p 0 [dp1, np1] (scalarToBytes i64 fid1.hash) ∧
      LiveLctxEntryMemSafe H1 dp1 fid1 := by
    have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64}, LiveLctxChainMemSafe H1 ns q → p ∈ ns →
        ∃ dp1 np1 fid1,
          LkTwoZoneCtor H1 LkPersistMap.empty p 0 [dp1, np1] (scalarToBytes i64 fid1.hash) ∧
          LiveLctxEntryMemSafe H1 dp1 fid1 := by
      intro ns; induction ns with
      | nil => intro _ _ h; cases h
      | cons nd tl ih =>
        intro q hch hm; cases hch with
        | cons _ hc hent hrest =>
          rcases List.mem_cons.mp hm with rfl | htl
          · exact ⟨_, _, _, hc, hent⟩
          · exact ih hrest htl
    exact go hLc1 hpMem
  obtain ⟨dp1, np1, fid1, hcP1, hent1⟩ := hNode1
  have hRp := td_lctx_mem_reach hLc1 hLhR p hpMem
  have hdpEq : dp1 = dp := by
    have hOs := (td_ctor_det (lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hRp hcP1) hcP2).2
    injection hOs
  subst hdpEq
  have hRdp : HeapReach H1 S dp1 :=
    TwoZoneReach.step hRp (v2_ctor_obj_cell64 (rt := 0#64) hcP1 (k := 0) (by simp) (by simp)).1
  rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hcD1, _⟩
  · have hOsD := (td_ctor_det (lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hRdp hcD1) hcD2).2
    injection hOsD with hip h1; injection h1 with hfp h2
    injection h2 with hup h3; injection h3 with htp _
    subst hip hfp hup htp
    have hRfp : HeapReach H1 S fp1 :=
      TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 1) (by simp) (by simp)).1
    have hRtp : HeapReach H1 S tp1 :=
      TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 3) (by simp) (by simp)).1
    have hFidEq := liveNameIn_func hWf2
      (liveNameIn_mono_on hLe (heapClosed_reach H1 _) hRfp hf1) hf2
    have hTyEq := liveExprIn_func hWf2 (liveExprIn_mono_on hLe (heapClosed_reach H1 _) hRtp ht1) ht2
    subst hFidEq hTyEq
    exact ⟨p, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hpMem, hcP1, hcD1, hi1, hf1, hu1, ht1⟩
  · exact absurd (td_ctor_det (lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hRdp hcD1) hcD2).1
      (by decide)

private theorem td_lctxFvarTy_push_back {pfxNm : LkName} {ngIdx lh lh2 : BitVec 64}
    {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {lctxN lctxN2 : List (BitVec 64)}
    {domE tyE : LkExpr} {fid : LkName}
    (hLc1 : LiveLctxChainMemSafe H1 lctxN lh) (hWf2 : LkHeapWf H2)
    (hLhR : lh ≠ 1#64 → HeapReach H1 S lh)
    (hFr1 : v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN)
    (hPush : lctxN2 = lh2 :: lctxN)
    (hFvNew : v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE)
    (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hNe : fid ≠ .num pfxNm ngIdx.toNat)
    (hTy2 : v2ObsLctxFvarTy H2 lctxN2 fid tyE) :
    v2ObsLctxFvarTy H1 lctxN fid tyE := by
  subst hPush
  obtain ⟨q, dpN, npN, ipN, fpN, upN, tpN, idxN, unN, biN, hqMem, hcPN, hcDN, hiN, hfN, huN, htN⟩ :=
    hFvNew
  have hqHead : q = lh2 := by
    rcases List.mem_cons.mp hqMem with rfl | hqTl
    · rfl
    · exfalso
      have hOld := td_lctxFvarTy_back_on hWf2 hLc1 hLhR hLe
        ⟨q, dpN, npN, ipN, fpN, upN, tpN, idxN, unN, biN, hqTl, hcPN, hcDN, hiN, hfN, huN, htN⟩
      obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', hcP', hcD', hi', hf', hu',
        ht'⟩ := hOld
      have hlt := hFr1 q' hq' dp' np' _ (.num pfxNm ngIdx.toNat) hcP'
        (Or.inl ⟨ip', fp', up', tp', idx', un', domE, bi', hcD', hi', hf', hu', ht'⟩)
        ngIdx.toNat rfl
      omega
  subst hqHead
  obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hpMem, hcP, hcD, hi, hf, hu, ht⟩ := hTy2
  rcases List.mem_cons.mp hpMem with rfl | hpTl
  · exfalso
    have hOsP := (td_ctor_det hcP hcPN).2; injection hOsP with hdpEq _; subst hdpEq
    have hOsD := (td_ctor_det hcD hcDN).2
    injection hOsD with _ h1; injection h1 with hfpEq _; subst hfpEq
    exact hNe (liveNameIn_func hWf2 hf hfN)
  · exact td_lctxFvarTy_back_on hWf2 hLc1 hLhR hLe
      ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hpTl, hcP, hcD, hi, hf, hu, ht⟩

private theorem td_deltaMatches_heap_back {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm : LkName} {ng1 ng2 : BitVec 64} {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {lctxN : List (BitVec 64)} {lh : BitVec 64} {Δ : VLCtx}
    (hWf2 : LkHeapWf H2) (hLc1 : LiveLctxChainMemSafe H1 lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H1 S lh)
    (hng : ng1.toNat ≤ ng2.toNat)
    (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hM2 : v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ng2 H2 lctxN Δ) :
    v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ng1 H1 lctxN Δ :=
  ⟨hM2.1, hM2.2.1, hM2.2.2.1, fun pfx fid A tl hSpl hLt =>
    let ⟨tyE, hTy2, hTr⟩ :=
      hM2.2.2.2 pfx fid A tl hSpl (fun k hk => Nat.lt_of_lt_of_le (hLt k hk) hng)
    ⟨tyE, td_lctxFvarTy_back_on hWf2 hLc1 hLhR hLe hTy2, hTr⟩⟩

private theorem td_deltaMatches_push_back {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm : LkName} {ngIdx lh lh2 : BitVec 64} {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {lctxN lctxN2 : List (BitVec 64)} {domE : LkExpr} {Δ : VLCtx}
    (hLc1 : LiveLctxChainMemSafe H1 lctxN lh) (hWf2 : LkHeapWf H2)
    (hLhR : lh ≠ 1#64 → HeapReach H1 S lh)
    (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hFr1 : v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN)
    (hPush : lctxN2 = lh2 :: lctxN)
    (hFvNew : v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE)
    (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hM2 : v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm (ngIdx + 1#64) H2
      lctxN2 Δ) :
    v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H1 lctxN Δ :=
  have hNgLe : ngIdx.toNat ≤ (ngIdx + 1#64).toNat := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  ⟨hM2.1, hM2.2.1, hM2.2.2.1, fun pfx fid A tl hSpl hLt =>
    let ⟨tyE, hTy2, hTr⟩ :=
      hM2.2.2.2 pfx fid A tl hSpl (fun k hk => Nat.lt_of_lt_of_le (hLt k hk) hNgLe)
    have hNe : fid ≠ .num pfxNm ngIdx.toNat := fun heq => Nat.lt_irrefl _ (hLt ngIdx.toNat heq)
    ⟨tyE, td_lctxFvarTy_push_back hLc1 hWf2 hLhR hFr1 hPush hFvNew hLe hNe hTy2, hTr⟩⟩

private theorem td_deltaMatches_suffix {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm : LkName} {ngIdx : BitVec 64} {H : LkHeapMap} {extL lctxSav : List (BitVec 64)}
    {Δ : VLCtx}
    (hM : v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxSav Δ) :
    v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H
      (extL ++ lctxSav) Δ :=
  ⟨hM.1, hM.2.1, hM.2.2.1, fun pfx fid A tl hSpl hLt =>
    let ⟨tyE, ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hi, hf, hu, ht⟩, hTr⟩ :=
      hM.2.2.2 pfx fid A tl hSpl hLt
    ⟨tyE, ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, List.mem_append_right extL hp,
      hcP, hcD, hi, hf, hu, ht⟩, hTr⟩⟩

private theorem td_liveHeapInv_split_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨_, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ :=
    lkLiveHeapInvCoreAt_split_mObj (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem td_sameMem_lctxFvarTy_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {fid : LkName} {tyE : LkExpr} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hTy2 : v2ObsLctxFvarTy H2 lctxN2 fid tyE) :
    v2ObsLctxFvarTy H1 lctxN1 fid tyE := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := td_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := td_liveHeapInv_split_ro hLh2
  have hGo : ∀ {q : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 q → LiveLctxChainMemSafe H2 ns2 q →
      v2ObsLctxFvarTy H2 ns2 fid tyE → v2ObsLctxFvarTy H1 ns1 fid tyE := by
    intro q ns1 ns2 h1
    induction h1 generalizing ns2 with
    | nil =>
      intro h2 hTy
      cases h2 with
      | nil => obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := hTy; cases hp
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 hent1 hrest1 ih =>
      intro h2 hTy
      cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 _ hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _
        subst hdp hnp
        obtain ⟨r, dpR, npR, ipR, fpR, upR, tpR, idxR, unR, biR, hrMem, hcPR, hcDR, hiR, hfR,
          huR, htR⟩ := hTy
        rcases List.mem_cons.mp hrMem with rfl | hrTl
        · obtain ⟨_, hOsR, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hcPR
          injection hOsR with hdpR _; subst hdpR
          rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
            ⟨_, _, _, _, _, _, _, _, _, hcD1, _⟩
          · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcDR
            injection hOsD with hip d1; injection d1 with hfp d2
            injection d2 with hup d3; injection d3 with htp _
            subst hip hfp hup htp
            have hFidEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hf1 hfR
            have hTyEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 ht1 htR
            subst hFidEq hTyEq
            exact ⟨r, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, List.mem_cons_self,
              hc1, hcD1, hi1, hf1, hu1, ht1⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcDR).1 (by decide)
        · obtain ⟨r', dp', np', ip', fp', up', tp', idx', un', bi', hr', h1', h2', h3', h4', h5',
            h6'⟩ := ih hrest2 ⟨r, dpR, npR, ipR, fpR, upR, tpR, idxR, unR, biR, hrTl, hcPR, hcDR,
              hiR, hfR, huR, htR⟩
          exact ⟨r', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem _ hr',
            h1', h2', h3', h4', h5', h6'⟩
  exact hGo hLc1 hLc2 hTy2

private theorem td_cell64_eq {a v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ F1) m) (h2 : (cell64 a v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem td_cell32_eq {a : BitVec 64} {v1 v2 : BitVec 32} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i32) a v1 ⋆ F1) m) (h2 : (cell (t := i32) a v2 ⋆ F2) m) :
    v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem td_exprMap_slots_eq {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {mp : BitVec 64}
    {d1 d2 : LkDecodeExprMapData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hM1 : sfSafeExprMapInv (H1, ext1) d1) (hM2 : sfSafeExprMapInv (H2, ext2) d2)
    (hm1 : (d1.mem (H1, ext1) mp ⋆ R1) m) (hm2 : (d2.mem (H2, ext2) mp ⋆ R2) m) :
    d1.slots = d2.slots := by
  have unpack : ∀ {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprMapData} {R : Mem 64 → Prop},
      sfSafeExprMapInv (H, ext) d → (d.mem (H, ext) mp ⋆ R) m →
      d.slots.length = d.cap.toNat ∧
      ∃ RF, (cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆
        (if d.es = 0#64 then emp else lkExprMapSlotsMem d.es d.slots) ⋆ RF) m := by
    intro H ext d R hM hm
    obtain ⟨mD, mR, hu, hd, hDm, hRm⟩ := sep_iff.mp hm
    unfold LkDecodeExprMapData.mem at hDm
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hDm
      have h0 := hM.1 hes
      refine ⟨by rw [h0.1, h0.2.2.1]; rfl, cell64 (mp + 16#64) d.len ⋆ R, ?_⟩
      rw [ite_eq_left hes, sep_emp, hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2, hRm⟩
      unfold lkExprMapMem at t; fperm t
    · rw [ite_eq_right hes, (hM.2 hes).2.2.2.2.2.1] at hDm
      refine ⟨(hM.2 hes).2.2.2.2.2.2.1,
        cell64 (mp + 16#64) d.len ⋆
        UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d.es (d.cap.toNat * 24)
          (Slab.allocCap (d.cap.toNat * 24)) ⋆ R, ?_⟩
      rw [ite_eq_right hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2.2, hRm⟩
      unfold lkExprMapMem at t; fperm t
  obtain ⟨hL1, RF1, hA1⟩ := unpack hM1 hm1
  obtain ⟨hL2, RF2, hA2⟩ := unpack hM2 hm2
  have hesEq : d1.es = d2.es := td_cell64_eq (by fperm hA1) (by fperm hA2)
  have hcapEq : d1.cap = d2.cap := td_cell64_eq (by fperm hA1) (by fperm hA2)
  by_cases hes : d1.es = 0#64
  · rw [(hM1.1 hes).2.2.1, (hM2.1 (hesEq.symm.trans hes)).2.2.1]
  · rw [ite_eq_right hes] at hA1; rw [ite_eq_right (hesEq ▸ hes), ← hesEq] at hA2
    have go : ∀ {base : BitVec 64} {s1 s2 : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
        s1.length = s2.length → (lkExprMapSlotsMem base s1 ⋆ Q1) m →
        (lkExprMapSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 Q1 Q2 hl ha hb; cases s2 with
        | nil => simp at hl
        | cons b bs =>
          simp only [lkExprMapSlotsMem] at ha hb
          rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
          dsimp only [LkExprMapSlot.atPtr] at ha hb
          have e0 := td_cell64_eq (a := base) (by fperm ha) (by fperm hb)
          have e1 := td_cell64_eq (a := base + 8#64) (by fperm ha) (by fperm hb)
          have e2 := td_cell32_eq (a := base + 16#64) (by fperm ha) (by fperm hb)
          have e3 := td_cell32_eq (a := base + 20#64) (by fperm ha) (by fperm hb)
          subst e0 e1 e2 e3
          exact congrArg _ (ih (Nat.succ.inj hl) (by fperm ha) (by fperm hb))
    exact go (by rw [hL1, hL2, hcapEq]) (by fperm hA1) (by fperm hA2)

private theorem td_exprPset_slots_eq {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {mp : BitVec 64}
    {d1 d2 : LkDecodeExprPsetData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hP1 : sfSafeExprPsetInv (H1, ext1) d1) (hP2 : sfSafeExprPsetInv (H2, ext2) d2)
    (hm1 : (d1.mem (H1, ext1) mp ⋆ R1) m) (hm2 : (d2.mem (H2, ext2) mp ⋆ R2) m) :
    d1.slots = d2.slots := by
  have unpack : ∀ {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprPsetData} {R : Mem 64 → Prop},
      sfSafeExprPsetInv (H, ext) d → (d.mem (H, ext) mp ⋆ R) m →
      d.slots.length = d.cap.toNat ∧
      ∃ RF, (cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆
        (if d.es = 0#64 then emp else lkExprPsetSlotsMem d.es d.slots) ⋆ RF) m := by
    intro H ext d R hP hm
    obtain ⟨mD, mR, hu, hd, hDm, hRm⟩ := sep_iff.mp hm
    unfold LkDecodeExprPsetData.mem at hDm
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hDm
      have h0 := hP.1 hes
      refine ⟨by rw [h0.1, h0.2.2.1]; rfl, cell64 (mp + 16#64) d.len ⋆ R, ?_⟩
      rw [ite_eq_left hes, sep_emp, hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2, hRm⟩
      unfold lkExprPsetMem at t; fperm t
    · rw [ite_eq_right hes, (hP.2 hes).2.2.2.2.2.1] at hDm
      refine ⟨(hP.2 hes).2.2.2.2.2.2.1,
        cell64 (mp + 16#64) d.len ⋆
        UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d.es (d.cap.toNat * 32)
          (Slab.allocCap (d.cap.toNat * 32)) ⋆ R, ?_⟩
      rw [ite_eq_right hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2.2, hRm⟩
      unfold lkExprPsetMem at t; fperm t
  obtain ⟨hL1, RF1, hA1⟩ := unpack hP1 hm1
  obtain ⟨hL2, RF2, hA2⟩ := unpack hP2 hm2
  have hesEq : d1.es = d2.es := td_cell64_eq (by fperm hA1) (by fperm hA2)
  have hcapEq : d1.cap = d2.cap := td_cell64_eq (by fperm hA1) (by fperm hA2)
  by_cases hes : d1.es = 0#64
  · rw [(hP1.1 hes).2.2.1, (hP2.1 (hesEq.symm.trans hes)).2.2.1]
  · rw [ite_eq_right hes] at hA1; rw [ite_eq_right (hesEq ▸ hes), ← hesEq] at hA2
    have go : ∀ {base : BitVec 64} {s1 s2 : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
        s1.length = s2.length → (lkExprPsetSlotsMem base s1 ⋆ Q1) m →
        (lkExprPsetSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 Q1 Q2 hl ha hb; cases s2 with
        | nil => simp at hl
        | cons b bs =>
          simp only [lkExprPsetSlotsMem] at ha hb
          rcases a with ⟨a0, a1, a2, a3, a4⟩; rcases b with ⟨b0, b1, b2, b3, b4⟩
          dsimp only [LkExprPsetSlot.atPtr] at ha hb
          have e0 := td_cell64_eq (a := base) (by fperm ha) (by fperm hb)
          have e1 := td_cell64_eq (a := base + 8#64) (by fperm ha) (by fperm hb)
          have e2 := td_cell32_eq (a := base + 16#64) (by fperm ha) (by fperm hb)
          have e3 := td_cell32_eq (a := base + 20#64) (by fperm ha) (by fperm hb)
          have e4 := td_cell64_eq (a := base + 24#64) (by fperm ha) (by fperm hb)
          subst e0 e1 e2 e3 e4
          exact congrArg _ (ih (Nat.succ.inj hl) (by fperm ha) (by fperm hb))
    exact go (by rw [hL1, hL2, hcapEq]) (by fperm hA1) (by fperm hA2)

private theorem td_mem_all6_slots_eq {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {td1 td2 : LkDecodeTcStateData}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R2) m) :
    td1.c0.slots = td2.c0.slots ∧ td1.c1.slots = td2.c1.slots ∧
    td1.c2.slots = td2.c2.slots ∧ td1.c3.slots = td2.c3.slots ∧
    td1.c4.slots = td2.c4.slots ∧ td1.s0.slots = td2.s0.slots := by
  have hUnp : ∀ {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData} {R : Mem 64 → Prop},
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ R) m →
      (∃ Q, (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ Q) m) ∧
      (∃ Q, (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ Q) m) ∧
      (∃ Q, (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ Q) m) ∧
      (∃ Q, (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ Q) m) ∧
      (∃ Q, (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ Q) m) ∧
      (∃ Q, (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ Q) m) := by
    intro H ext td R h
    unfold LkDecodeTcStateData.mem at h
    refine ⟨⟨_, by fperm h⟩, ⟨_, by fperm h⟩, ⟨_, by fperm h⟩,
      ⟨_, by fperm h⟩, ⟨_, by fperm h⟩, ⟨_, by fperm h⟩⟩
  obtain ⟨⟨_, a0⟩, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩⟩ := hUnp hTd1
  obtain ⟨⟨_, b0⟩, ⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩, ⟨_, b4⟩, ⟨_, b5⟩⟩ := hUnp hTd2
  exact ⟨td_exprMap_slots_eq hTc1.2.2.2.1 hTc2.2.2.2.1 a0 b0,
    td_exprMap_slots_eq hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 a1 b1,
    td_exprMap_slots_eq hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 a2 b2,
    td_exprMap_slots_eq hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 a3 b3,
    td_exprMap_slots_eq hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 a4 b4,
    td_exprPset_slots_eq hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1 a5 b5⟩

private theorem td_mem_ng_eq {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {td1 td2 : LkDecodeTcStateData}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R2) m) :
    td1.ngPfx = td2.ngPfx ∧ td1.ngIdx = td2.ngIdx := by
  unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hTd1 hTd2
  exact ⟨td_cell64_eq (a := stRaw + 24#64) (by fperm hTd1) (by fperm hTd2),
    td_cell64_eq (a := stRaw + 24#64 + 8#64) (by fperm hTd1) (by fperm hTd2)⟩

private theorem td_ngPfx_back_on {H1 H2 : LkHeapMap} {ext1 : AllocMap} {stRaw envRaw : BitVec 64}
    {td1 : LkDecodeTcStateData} {S : BitVec 64 → Prop} {tdPfxNm : LkName}
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td1) (hWf2 : LkHeapWf H2)
    (hSub : S td1.ngPfx) (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hNm2 : LiveNameIn H2 td1.ngPfx tdPfxNm) :
    LiveNameIn H1 td1.ngPfx tdPfxNm := by
  obtain ⟨nm1, _, hNm1⟩ := hTc.2.2.1
  have hEq := liveNameIn_func hWf2
    (liveNameIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root hSub) hNm1) hNm2
  exact hEq ▸ hNm1

private theorem td_ngPfx_back_sameMem {rt stRaw envRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {tdPfxNm : LkName} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hNm2 : LiveNameIn H2 td1.ngPfx tdPfxNm) :
    LiveNameIn H1 td1.ngPfx tdPfxNm := by
  obtain ⟨nm1, _, hNm1⟩ := hTc1.2.2.1
  obtain ⟨mObj1, _, hRo1, hm1⟩ := td_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := td_liveHeapInv_split_ro hLh2
  have hEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hNm1 hNm2
  exact hEq ▸ hNm1

private theorem td_mapSlot_back_on {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {d : LkDecodeExprMapData} {S : BitVec 64 → Prop} {s : LkExprMapSlot} {kE vE : LkExpr}
    (hInv1 : sfSafeExprMapInv (H1, ext1) d) (hWf2 : LkHeapWf H2)
    (hSub : ∀ q, 0 < d.bag q → S q) (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hs : s ∈ d.slots) (hst : s.st = 1#32)
    (hk2 : LiveExprIn H2 s.key kE) (hv2 : LiveExprIn H2 s.val vE) :
    LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := by
  by_cases hes : d.es = 0#64
  · rw [(hInv1.1 hes).2.2.1] at hs; cases hs
  · obtain ⟨⟨k0, hk1⟩, ⟨v0, hv1⟩⟩ := (hInv1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hpos := v2Obs_fb2_bagOfMapSlots_pos hs hst
    have hEk := liveExprIn_func hWf2
      (liveExprIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root (hSub _ hpos.1)) hk1) hk2
    have hEv := liveExprIn_func hWf2
      (liveExprIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root (hSub _ hpos.2)) hv1) hv2
    exact ⟨hEk ▸ hk1, hEv ▸ hv1⟩

private theorem td_psetSlot_pos {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hs : s ∈ ss) (hst : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    simp only [List.mem_cons] at hs; dsimp only [bagOfExprPsetSlots]
    rcases hs with rfl | htl
    · rw [ite_eq_left hst]; simp only [bagAdd, bagSingle, ↓reduceIte]; omega
    · have hih := ih htl
      by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]; simp only [bagAdd]; omega
      · rw [ite_eq_right hx]; exact hih

private theorem td_psetSlot_back_on {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {d : LkDecodeExprPsetData} {S : BitVec 64 → Prop} {s : LkExprPsetSlot} {aE bE : LkExpr}
    (hInv1 : sfSafeExprPsetInv (H1, ext1) d) (hWf2 : LkHeapWf H2)
    (hSub : ∀ q, 0 < d.bag q → S q) (hLe : LkHeapLeOn (HeapReach H1 S) H1 H2)
    (hs : s ∈ d.slots) (hst : s.st = 1#64)
    (ha2 : LiveExprIn H2 s.a aE) (hb2 : LiveExprIn H2 s.b bE) :
    LiveExprIn H1 s.a aE ∧ LiveExprIn H1 s.b bE := by
  by_cases hes : d.es = 0#64
  · rw [(hInv1.1 hes).2.2.1] at hs; cases hs
  · obtain ⟨⟨a0, ha1⟩, ⟨b0, hb1⟩⟩ := (hInv1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hpos := td_psetSlot_pos hs hst
    have hEa := liveExprIn_func hWf2
      (liveExprIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root (hSub _ hpos.1)) ha1) ha2
    have hEb := liveExprIn_func hWf2
      (liveExprIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root (hSub _ hpos.2)) hb1) hb2
    exact ⟨hEa ▸ ha1, hEb ▸ hb1⟩

private theorem td_mapSlot_back_sameMem {rt : BitVec 64} {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {d : LkDecodeExprMapData} {s : LkExprMapSlot} {kE vE : LkExpr} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hInv1 : sfSafeExprMapInv (H1, ext1) d) (hs : s ∈ d.slots) (hst : s.st = 1#32)
    (hk2 : LiveExprIn H2 s.key kE) (hv2 : LiveExprIn H2 s.val vE) :
    LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := by
  by_cases hes : d.es = 0#64
  · rw [(hInv1.1 hes).2.2.1] at hs; cases hs
  · obtain ⟨⟨k0, hk1⟩, ⟨v0, hv1⟩⟩ := (hInv1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    obtain ⟨mObj1, _, hRo1, hm1⟩ := td_liveHeapInv_split_ro hLh1
    obtain ⟨mObj2, _, hRo2, hm2⟩ := td_liveHeapInv_split_ro hLh2
    have hEk := sameMem_expr_det hRo1 hRo2 hm1 hm2 hk1 hk2
    have hEv := sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2
    exact ⟨hEk ▸ hk1, hEv ▸ hv1⟩

private theorem td_psetSlot_back_sameMem {rt : BitVec 64} {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {d : LkDecodeExprPsetData} {s : LkExprPsetSlot} {aE bE : LkExpr} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hInv1 : sfSafeExprPsetInv (H1, ext1) d) (hs : s ∈ d.slots) (hst : s.st = 1#64)
    (ha2 : LiveExprIn H2 s.a aE) (hb2 : LiveExprIn H2 s.b bE) :
    LiveExprIn H1 s.a aE ∧ LiveExprIn H1 s.b bE := by
  by_cases hes : d.es = 0#64
  · rw [(hInv1.1 hes).2.2.1] at hs; cases hs
  · obtain ⟨⟨a0, ha1⟩, ⟨b0, hb1⟩⟩ := (hInv1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    obtain ⟨mObj1, _, hRo1, hm1⟩ := td_liveHeapInv_split_ro hLh1
    obtain ⟨mObj2, _, hRo2, hm2⟩ := td_liveHeapInv_split_ro hLh2
    have hEa := sameMem_expr_det hRo1 hRo2 hm1 hm2 ha1 ha2
    have hEb := sameMem_expr_det hRo1 hRo2 hm1 hm2 hb1 hb2
    exact ⟨hEa ▸ ha1, hEb ▸ hb1⟩

/-! ## 3. Concrete Stage-3 Semantic 6-Cache Invariant (`v2IndSemTdCicOk`) & `6/6` Discharge -/

public section

/-- **Concrete Stage-3 Semantic 6-Cache Soundness Invariant (`v2IndSemTdCicOk`):**
exact semantic validity of the `6` caches `c0`..`c4`, `s0` (leaving `s1` `defeq_failure`
unconstrained) in `LkDecodeTcStateData` for Stage 3's temporary environment
`(budInd, envInd, lkenvTmp, lps, okInd)`, with outer `(pfxNm, ngIdx)` freshness on keys and
values, internal TypeChecker `(td.ngPfx, td.ngIdx)` freshness (`lkExprFVarsGenFresh`) preventing
poisoned cache collisions with `lk_lctx_mk_cdecl_fresh`, transitive `v2IndSemDeltaMatches`, and
top-boundary `Sort 7 : Sort 8` support on `c0` / `c1`! -/
@[expose] def v2IndSemTdCicOk (InBound : Nat → Prop) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) (okInd : List Nat → Prop)
    (pfxNm : LkName) (ngIdx : BitVec 64) (H : LkHeapMap) (_ed : LkDecodeEnvData)
    (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  (∀ s ∈ td.c0.slots, s.st = 1#32 → ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
    v2IndSemExprFVarFreshAt pfxNm ngIdx kE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx vE ∧
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat kE ∧
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat vE) ∧
    v2ObsExprNoLet vE = true ∧ lkExprLC vE ∧
    (∀ uE, lkStripMData kE = .sort uE → vE = .sort (.succ uE)) ∧
    ∀ Δ e', v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
      TrExprS envInd lkenvTmp lps Δ kE e' →
      (∀ us, us.length = lps.length → okInd us →
        TcInferPreCastB InBound budInd envInd oc lkenvTmp lps (fun i => us.getD i 0) Δ false kE) →
      ∃ r', TrExprS envInd lkenvTmp lps Δ vE r' ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' r' ∧
          ∃ u, InBound (u.eval v) ∧
            HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx r' (.sort u)) ∧
  (∀ s ∈ td.c1.slots, s.st = 1#32 → ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
    v2IndSemExprFVarFreshAt pfxNm ngIdx kE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx vE ∧
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat kE ∧
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat vE) ∧
    v2ObsExprNoLet vE = true ∧ lkExprLC vE ∧
    (∀ uE, lkStripMData kE = .sort uE → vE = .sort (.succ uE)) ∧
    ∀ Δ e', v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
      TrExprS envInd lkenvTmp lps Δ kE e' →
      ((∀ us, us.length = lps.length → okInd us →
          ∃ T, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
            Δ.toVCtx e' T) →
        ∃ r', TrExprS envInd lkenvTmp lps Δ vE r' ∧
          ∀ us, us.length = lps.length → okInd us →
            let v := fun i => us.getD i 0
            ∃ r2, vExprLevelEquiv r' r2 ∧
              HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' r2) ∧
      ((∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          TcInferPreCastB InBound budInd envInd oc lkenvTmp lps v Δ true kE ∧
          ∃ T u0, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' T ∧
            InBound (u0.eval v) ∧
            HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx T (.sort u0)) →
        ∃ r', TrExprS envInd lkenvTmp lps Δ vE r' ∧
          ∀ us, us.length = lps.length → okInd us →
            let v := fun i => us.getD i 0
            HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' r' ∧
            ∃ u, InBound (u.eval v) ∧
              HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx r' (.sort u))) ∧
  (∀ s ∈ td.c2.slots, s.st = 1#32 → ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
    v2IndSemExprFVarFreshAt pfxNm ngIdx kE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx vE ∧
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat kE ∧
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat vE) ∧
    v2ObsExprNoLet vE = true ∧ lkExprLC vE ∧
    ∀ Δ e', v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
      TrExprS envInd lkenvTmp lps Δ kE e' →
      (∀ us, us.length = lps.length → okInd us →
        ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
          Δ.toVCtx e' A) →
      ∃ v', TrExprS envInd lkenvTmp lps Δ vE v' ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' A →
            IsDefEqCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' v' A) ∧
  (∀ s ∈ td.c3.slots, s.st = 1#32 → ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
    kE.eqv vE = true ∨
    (v2IndSemExprFVarFreshAt pfxNm ngIdx kE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx vE ∧
      (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
        lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat kE ∧
        lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat vE) ∧
      v2ObsExprNoLet vE = true ∧ lkExprLC vE ∧
      ∀ Δ e', v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
        TrExprS envInd lkenvTmp lps Δ kE e' →
        (∀ us, us.length = lps.length → okInd us →
          ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
            Δ.toVCtx e' A) →
        ∃ v', TrExprS envInd lkenvTmp lps Δ vE v' ∧
          ∀ us, us.length = lps.length → okInd us →
            let v := fun i => us.getD i 0
            ∀ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' A →
              IsDefEqCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' v' A)) ∧
  (∀ s ∈ td.c4.slots, s.st = 1#32 → ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
    v2IndSemExprFVarFreshAt pfxNm ngIdx kE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx vE ∧
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat kE ∧
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat vE) ∧
    v2ObsExprNoLet vE = true ∧ lkExprLC vE ∧
    ∀ Δ e', v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
      TrExprS envInd lkenvTmp lps Δ kE e' →
      (∀ us, us.length = lps.length → okInd us →
        ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
          Δ.toVCtx e' A) →
      ∃ v', TrExprS envInd lkenvTmp lps Δ vE v' ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' A →
            IsDefEqCastB InBound budInd envInd oc lps.length v Δ.toVCtx e' v' A) ∧
  (∀ s ∈ td.s0.slots, s.st = 1#64 → ∀ aE bE, LiveExprIn H s.a aE → LiveExprIn H s.b bE →
    v2IndSemExprFVarFreshAt pfxNm ngIdx aE ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx bE ∧
    (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm →
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat aE ∧
      lkExprFVarsGenFresh tdPfxNm td.ngIdx.toNat bE) ∧
    ∀ Δ a' b',
      v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H lctxN Δ →
      TrExprS envInd lkenvTmp lps Δ aE a' → TrExprS envInd lkenvTmp lps Δ bE b' →
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        (∀ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx a' A →
          HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx b' A →
          IsDefEqCastB InBound budInd envInd oc lps.length v Δ.toVCtx a' b' A) ∧
        (∀ w u, InBound (w.eval v) →
          HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx a' (.sort w) →
          HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx b' (.sort u) →
          IsDefEqCastB InBound budInd envInd oc lps.length v Δ.toVCtx a' b' (.sort w)))

end

private theorem td_law2 {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm ng1 ng2 H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 R1}
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td1) (hLc : LiveLctxChainMemSafe H1 lctxN lh)
    (hWf2 : LkHeapWf H2) (hng : ng1.toNat ≤ ng2.toNat)
    (hLe : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2)
    (hC : v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ng1 H1 ed1 lctxN td1) :
    v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ng2 H2 ed1 lctxN td1 := by
  have hLhR := td_lh_reach hLc (R := bagAdd td1.bag (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1)))
    (fun q hq => by simp only [bagAdd]; omega)
  have hM : ∀ {d : LkDecodeExprMapData}, (∀ q, 0 < d.bag q → 0 < td1.bag q) →
      sfSafeExprMapInv (H1, ext1) d → ∀ s ∈ d.slots, s.st = 1#32 → ∀ kE vE,
      LiveExprIn H2 s.key kE → LiveExprIn H2 s.val vE →
      LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := fun hSub hInv s hs hst kE vE hk hv =>
    td_mapSlot_back_on hInv hWf2
      (fun q hq => by have := hSub q hq; simp only [rcSupp, bagAdd]; omega) hLe hs hst hk hv
  have hNgBack : ∀ tdPfxNm, LiveNameIn H2 td1.ngPfx tdPfxNm → LiveNameIn H1 td1.ngPfx tdPfxNm :=
    fun _ hNm2 => td_ngPfx_back_on hTc hWf2 (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega) hLe hNm2
  have hBack := fun {Δ} => td_deltaMatches_heap_back (InBound := InBound) (budInd := budInd)
    (envInd := envInd) (lkenvTmp := lkenvTmp) (lps := lps) (okInd := okInd) (pfxNm := pfxNm)
    (Δ := Δ) hWf2 hLc hLhR hng hLe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hng hfrK, v2IndSem_exprFVarFreshAt_mono hng hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, hsort,
      fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hng hfrK, v2IndSem_exprFVarFreshAt_mono hng hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, hsort,
      fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hng hfrK, v2IndSem_exprFVarFreshAt_mono hng hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.2.1 s hs hst kE vE hk hv
    exact (hC.2.2.2.1 s hs hst kE vE hk1 hv1).imp id fun ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ =>
      ⟨v2IndSem_exprFVarFreshAt_mono hng hfrK, v2IndSem_exprFVarFreshAt_mono hng hfrV,
       fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hng hfrK, v2IndSem_exprFVarFreshAt_mono hng hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst aE bE ha hb
    obtain ⟨ha1, hb1⟩ := td_psetSlot_back_on hTc.2.2.2.2.2.2.2.2.1 hWf2
      (fun q hq => by unfold LkDecodeTcStateData.bag rcSupp bagAdd; omega) hLe hs hst ha hb
    obtain ⟨hfrA, hfrB, htdFr, hsem⟩ := hC.2.2.2.2.2 s hs hst aE bE ha1 hb1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hng hfrA, v2IndSem_exprFVarFreshAt_mono hng hfrB,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), fun Δ a' b' hm => hsem Δ a' b' (hBack hm)⟩

private theorem td_law3 {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 td2 eE R1}
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td1) (hLc : LiveLctxChainMemSafe H1 lctxN lh)
    (hWf2 : LkHeapWf H2)
    (hLeEd : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1))))
      H1 H2)
    (hPres : v2ObsWhnfTdPres eE H1 H2 td1 td2)
    (hC : v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H1 ed1 lctxN td1) :
    v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H2 ed1 lctxN td2 := by
  obtain ⟨hc0, hc1, hc2, hc4, hs0, _, hPfxEq, hIdxEq, hLeNon3, hc3⟩ := hPres
  have hNgBack : ∀ tdPfxNm, LiveNameIn H2 td2.ngPfx tdPfxNm → LiveNameIn H1 td1.ngPfx tdPfxNm :=
    fun _ hNm2 => td_ngPfx_back_on hTc hWf2 (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)
      hLeNon3 (hPfxEq ▸ hNm2)
  have hLhR := td_lh_reach hLc (R := bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1))
    (fun q hq => by simp only [bagAdd]; omega)
  have hBack := fun {Δ} => td_deltaMatches_heap_back (InBound := InBound) (budInd := budInd)
    (envInd := envInd) (lkenvTmp := lkenvTmp) (lps := lps) (okInd := okInd) (pfxNm := pfxNm)
    (ng1 := ngIdx) (ng2 := ngIdx) (Δ := Δ) hWf2 hLc hLhR (Nat.le_refl ngIdx.toNat) hLeEd
  have hM : ∀ {d : LkDecodeExprMapData},
      (∀ q, 0 < d.bag q → 0 < { td1 with c3 := LkDecodeExprMapData.empty }.bag q) →
      sfSafeExprMapInv (H1, ext1) d → ∀ s ∈ d.slots, s.st = 1#32 → ∀ kE vE,
      LiveExprIn H2 s.key kE → LiveExprIn H2 s.val vE →
      LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := fun hSub hInv s hs hst kE vE hk hv =>
    td_mapSlot_back_on hInv hWf2 (fun q hq => hSub q hq) hLeNon3 hs hst hk hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hst kE vE hk hv; rw [hc0] at hs
    obtain ⟨hk1, hv1⟩ := hM
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; dsimp only; omega)
      hTc.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.1 s hs hst kE vE hk1 hv1
    exact ⟨hfrK, hfrV, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
      hnl, hlc, hsort, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [hc1] at hs
    obtain ⟨hk1, hv1⟩ := hM
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; dsimp only; omega)
      hTc.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.2.1 s hs hst kE vE hk1 hv1
    exact ⟨hfrK, hfrV, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
      hnl, hlc, hsort, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [hc2] at hs
    obtain ⟨hk1, hv1⟩ := hM
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; dsimp only; omega)
      hTc.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨hfrK, hfrV, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
      hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst kE vE hk hv
    rcases hc3 s hs hst with ⟨s0, hs0M, hst0, hkey, hval, hLeS⟩ | ⟨kE', vE', hk', hv', heqv, _⟩
    · by_cases hes3 : td1.c3.es = 0#64
      · rw [(hTc.2.2.2.2.2.2.1.1 hes3).2.2.1] at hs0M; cases hs0M
      · obtain ⟨⟨k0, hk1⟩, ⟨v0, hv1⟩⟩ :=
          (hTc.2.2.2.2.2.2.1.2 hes3).2.2.2.2.2.2.2.2.2.2 s0 hs0M hst0
        have hkNe : s0.key ≠ 0#64 := liveExprIn_ne_zero hk1
        have hvNe : s0.val ≠ 0#64 := liveExprIn_ne_zero hv1
        have hEk := liveExprIn_func hWf2
          (liveExprIn_mono_on hLeS (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hkNe, bagSingle, ↓reduceIte]
            omega)) hk1) (hkey ▸ hk)
        have hEv := liveExprIn_func hWf2
          (liveExprIn_mono_on hLeS (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hvNe, bagSingle, ↓reduceIte]
            omega)) hv1) (hval ▸ hv)
        exact (hC.2.2.2.1 s0 hs0M hst0 kE vE (hEk ▸ hk1) (hEv ▸ hv1)).imp id
          fun ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ =>
            ⟨hfrK, hfrV, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
             hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
    · have hEk := liveExprIn_func hWf2 hk' hk; have hEv := liveExprIn_func hWf2 hv' hv
      exact Or.inl (hEk ▸ hEv ▸ heqv)
  · intro s hs hst kE vE hk hv; rw [hc4] at hs
    obtain ⟨hk1, hv1⟩ := hM
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; dsimp only; omega)
      hTc.2.2.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨hfrK, hfrV, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
      hnl, hlc, fun Δ e' hm => hsem Δ e' (hBack hm)⟩
  · intro s hs hst aE bE ha hb; rw [hs0] at hs
    obtain ⟨ha1, hb1⟩ := td_psetSlot_back_on hTc.2.2.2.2.2.2.2.2.1 hWf2
      (fun q hq => by unfold LkDecodeTcStateData.bag rcSupp bagAdd; dsimp only; omega)
      hLeNon3 hs hst ha hb
    obtain ⟨hfrA, hfrB, htdFr, hsem⟩ := hC.2.2.2.2.2 s hs hst aE bE ha1 hb1
    exact ⟨hfrA, hfrB, fun nm hNm2 => hIdxEq.symm ▸ htdFr nm (hNgBack nm hNm2),
      fun Δ a' b' hm => hsem Δ a' b' (hBack hm)⟩

private theorem td_law4 {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lh2 lctxN lctxN2 ed1 td1 domE R1}
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td1) (hLc1 : LiveLctxChainMemSafe H1 lctxN lh)
    (hWf2 : LkHeapWf H2) (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hFr1 : v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN) (hPush : lctxN2 = lh2 :: lctxN)
    (hFvNew : v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE)
    (hLe : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2)
    (hC : v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H1 ed1 lctxN td1) :
    v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm (ngIdx + 1#64) H2 ed1 lctxN2
      td1 := by
  have hNgLe : ngIdx.toNat ≤ (ngIdx + 1#64).toNat := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hNgBack : ∀ tdPfxNm, LiveNameIn H2 td1.ngPfx tdPfxNm → LiveNameIn H1 td1.ngPfx tdPfxNm :=
    fun _ hNm2 => td_ngPfx_back_on hTc hWf2 (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega) hLe hNm2
  have hLhR := td_lh_reach hLc1
    (R := bagAdd td1.bag (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1)))
    (fun q hq => by simp only [bagAdd]; omega)
  have hM : ∀ {d : LkDecodeExprMapData}, (∀ q, 0 < d.bag q → 0 < td1.bag q) →
      sfSafeExprMapInv (H1, ext1) d → ∀ s ∈ d.slots, s.st = 1#32 → ∀ kE vE,
      LiveExprIn H2 s.key kE → LiveExprIn H2 s.val vE →
      LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := fun hSub hInv s hs hst kE vE hk hv =>
    td_mapSlot_back_on hInv hWf2
      (fun q hq => by have := hSub q hq; simp only [rcSupp, bagAdd]; omega) hLe hs hst hk hv
  have hPBack := fun {Δ} =>
    td_deltaMatches_push_back (InBound := InBound) (budInd := budInd) (envInd := envInd)
      (lkenvTmp := lkenvTmp) (lps := lps) (okInd := okInd) (Δ := Δ)
      hLc1 hWf2 hLhR hNgLt hFr1 hPush hFvNew hLe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrK, v2IndSem_exprFVarFreshAt_mono hNgLe hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, hsort,
      fun Δ e' hm => hsem Δ e' (hPBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsort, hsem⟩ := hC.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrK, v2IndSem_exprFVarFreshAt_mono hNgLe hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, hsort,
      fun Δ e' hm => hsem Δ e' (hPBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrK, v2IndSem_exprFVarFreshAt_mono hNgLe hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hPBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.2.1 s hs hst kE vE hk hv
    exact (hC.2.2.2.1 s hs hst kE vE hk1 hv1).imp id fun ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ =>
      ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrK, v2IndSem_exprFVarFreshAt_mono hNgLe hfrV,
       fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hPBack hm)⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨hk1, hv1⟩ := hM (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hTc.2.2.2.2.2.2.2.1 s hs hst kE vE hk hv
    obtain ⟨hfrK, hfrV, htdFr, hnl, hlc, hsem⟩ := hC.2.2.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrK, v2IndSem_exprFVarFreshAt_mono hNgLe hfrV,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), hnl, hlc, fun Δ e' hm => hsem Δ e' (hPBack hm)⟩
  · intro s hs hst aE bE ha hb
    obtain ⟨ha1, hb1⟩ := td_psetSlot_back_on hTc.2.2.2.2.2.2.2.2.1 hWf2
      (fun q hq => by unfold LkDecodeTcStateData.bag rcSupp bagAdd; omega) hLe hs hst ha hb
    obtain ⟨hfrA, hfrB, htdFr, hsem⟩ := hC.2.2.2.2.2 s hs hst aE bE ha1 hb1
    exact ⟨v2IndSem_exprFVarFreshAt_mono hNgLe hfrA, v2IndSem_exprFVarFreshAt_mono hNgLe hfrB,
      fun nm hNm2 => htdFr nm (hNgBack nm hNm2), fun Δ a' b' hm => hsem Δ a' b' (hPBack hm)⟩

private theorem td_law6 {rt pool : BitVec 64} {InBound budInd envInd lkenvTmp lps okInd}
    {pfxNm ngIdx H1 H2 ext1 ext2 envRaw stRaw lh lctxN1 lctxN2 ed1 ed2 td1 td2 R3 R4 m}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m)
    (hC : v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H1 ed1 lctxN1 td1) :
    v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H2 ed2 lctxN2 td2 := by
  obtain ⟨hEq0, hEq1, hEq2, hEq3, hEq4, hEqS⟩ := td_mem_all6_slots_eq hTc1 hTc2 hTd1 hTd2
  obtain ⟨hPfxEq, hIdxEq⟩ := td_mem_ng_eq hTd1 hTd2
  have hNgBack : ∀ tdPfxNm, LiveNameIn H2 td2.ngPfx tdPfxNm → LiveNameIn H1 td1.ngPfx tdPfxNm :=
    fun _ hNm2 => td_ngPfx_back_sameMem hLh1 hLh2 hTc1 (hPfxEq ▸ hNm2)
  have hMBack : ∀ {Δ},
      v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H2 lctxN2 Δ →
      v2IndSemDeltaMatches InBound budInd envInd lkenvTmp lps okInd pfxNm ngIdx H1 lctxN1 Δ :=
    fun hM2 => ⟨hM2.1, hM2.2.1, hM2.2.2.1, fun pfx fid A tl hSpl hLt =>
      let ⟨tyE, hTy2, hTr⟩ := hM2.2.2.2 pfx fid A tl hSpl hLt
      ⟨tyE, td_sameMem_lctxFvarTy_transfer hLh1 hLh2 hLc1 hLc2 hTy2, hTr⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hst kE vE hk hv; rw [← hEq0] at hs
    obtain ⟨hk1, hv1⟩ := td_mapSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.1 hs hst hk hv
    obtain ⟨a, b, c, d, e, f, g⟩ := hC.1 s hs hst kE vE hk1 hv1
    exact ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2), d, e, f,
      fun Δ e' hm => g Δ e' (hMBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [← hEq1] at hs
    obtain ⟨hk1, hv1⟩ := td_mapSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.2.1 hs hst hk hv
    obtain ⟨a, b, c, d, e, f, g⟩ := hC.2.1 s hs hst kE vE hk1 hv1
    exact ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2), d, e, f,
      fun Δ e' hm => g Δ e' (hMBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [← hEq2] at hs
    obtain ⟨hk1, hv1⟩ := td_mapSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.2.2.1 hs hst hk hv
    obtain ⟨a, b, c, d, e, f⟩ := hC.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2), d, e,
      fun Δ e' hm => f Δ e' (hMBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [← hEq3] at hs
    obtain ⟨hk1, hv1⟩ := td_mapSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.2.2.2.1 hs hst hk hv
    exact (hC.2.2.2.1 s hs hst kE vE hk1 hv1).imp id fun ⟨a, b, c, d, e, f⟩ =>
      ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2), d, e,
       fun Δ e' hm => f Δ e' (hMBack hm)⟩
  · intro s hs hst kE vE hk hv; rw [← hEq4] at hs
    obtain ⟨hk1, hv1⟩ := td_mapSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.2.2.2.2.1 hs hst hk hv
    obtain ⟨a, b, c, d, e, f⟩ := hC.2.2.2.2.1 s hs hst kE vE hk1 hv1
    exact ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2), d, e,
      fun Δ e' hm => f Δ e' (hMBack hm)⟩
  · intro s hs hst aE bE ha hb; rw [← hEqS] at hs
    obtain ⟨ha1, hb1⟩ := td_psetSlot_back_sameMem hLh1 hLh2 hTc1.2.2.2.2.2.2.2.2.1 hs hst ha hb
    obtain ⟨a, b, c, d⟩ := hC.2.2.2.2.2 s hs hst aE bE ha1 hb1
    exact ⟨a, b, fun nm hNm2 => hIdxEq ▸ c nm (hNgBack nm hNm2),
      fun Δ a' b' hm => d Δ a' b' (hMBack hm)⟩

public section

/-- **`0`-Hypothesis `6/6` Discharge of `v2ObsWireS3TdOkProps` (`v2IndSem_s3TdOkProps`):**
constructively proves ALL `6` structural laws of `v2ObsWireS3TdOkProps` (cleared caches,
heap+`ngIdx` mono, WHNF-inert `v2ObsWhnfTdPres`, fresh `cdecl` push, `lctx` suffix restoration,
and same-memory transfer) for `v2IndSemTdCicOk` with ZERO external hypotheses! -/
theorem v2IndSem_s3TdOkProps (rt pool : BitVec 64) (InBound : Nat → Prop) (budInd : VBudget)
    (envInd : Spec.VEnv) (lkenvTmp : LkEnv) (lps : List LkName) (okInd : List Nat → Prop) :
    v2ObsWireS3TdOkProps rt pool
      (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd) := by
  refine ⟨?_, fun hTc hLc hWf2 hng hLe hC => td_law2 hTc hLc hWf2 hng hLe hC,
    fun hTc hLc hWf2 hLeEd _ hPres hC => td_law3 hTc hLc hWf2 hLeEd hPres hC,
    fun hTc hLc1 _ hWf2 hNgLt hFr1 _ hPush hFvNew hLe hC =>
      td_law4 hTc hLc1 hWf2 hNgLt hFr1 hPush hFvNew hLe hC,
    ?_, fun hLh1 hLh2 _ _ hTc1 hTc2 hLc1 hLc2 _ _ hTd1 hTd2 hC =>
      td_law6 hLh1 hLh2 hTc1 hTc2 hLc1 hLc2 hTd1 hTd2 hC⟩
  · intro _ _ _ _ _ _ hc0 hc1 hc2 hc3 hc4 hs0 _
    exact ⟨fun s hs hst => absurd ((hc0 s hs).symm.trans hst) (by decide),
      fun s hs hst => absurd ((hc1 s hs).symm.trans hst) (by decide),
      fun s hs hst => absurd ((hc2 s hs).symm.trans hst) (by decide),
      fun s hs hst => absurd ((hc3 s hs).symm.trans hst) (by decide),
      fun s hs hst => absurd ((hc4 s hs).symm.trans hst) (by decide),
      fun s hs hst => absurd ((hs0 s hs).symm.trans hst) (by decide)⟩
  · intro _ _ _ _ _ _ _ hC
    exact ⟨fun s hs hst kE vE hk hv =>
        let ⟨a, b, c, d, e, f, g⟩ := hC.1 s hs hst kE vE hk hv
        ⟨a, b, c, d, e, f, fun Δ e' hm => g Δ e' (td_deltaMatches_suffix hm)⟩,
      fun s hs hst kE vE hk hv =>
        let ⟨a, b, c, d, e, f, g⟩ := hC.2.1 s hs hst kE vE hk hv
        ⟨a, b, c, d, e, f, fun Δ e' hm => g Δ e' (td_deltaMatches_suffix hm)⟩,
      fun s hs hst kE vE hk hv =>
        let ⟨a, b, c, d, e, f⟩ := hC.2.2.1 s hs hst kE vE hk hv
        ⟨a, b, c, d, e, fun Δ e' hm => f Δ e' (td_deltaMatches_suffix hm)⟩,
      fun s hs hst kE vE hk hv =>
        (hC.2.2.2.1 s hs hst kE vE hk hv).imp id fun ⟨a, b, c, d, e, f⟩ =>
          ⟨a, b, c, d, e, fun Δ e' hm => f Δ e' (td_deltaMatches_suffix hm)⟩,
      fun s hs hst kE vE hk hv =>
        let ⟨a, b, c, d, e, f⟩ := hC.2.2.2.2.1 s hs hst kE vE hk hv
        ⟨a, b, c, d, e, fun Δ e' hm => f Δ e' (td_deltaMatches_suffix hm)⟩,
      fun s hs hst aE bE ha hb =>
        let ⟨a, b, c, d⟩ := hC.2.2.2.2.2 s hs hst aE bE ha hb
        ⟨a, b, c, fun Δ a' b' hm => d Δ a' b' (td_deltaMatches_suffix hm)⟩⟩

/-! ## 4. Pure Stage-3 Semantic Meta-Discharges (`0` TC Assumptions) -/

/-- Decidable exclusion of all `7` prelude literal-constructor names. -/
@[expose] def v2IndSemNotLitName (nm : LkName) : Bool :=
  let v := lkNameToVName nm
  (v != vNameNatZero) && (v != vNameNatSucc) && (v != vNameChar) &&
  (v != vNameListNil) && (v != vNameListCons) && (v != vNameCharOfNat) &&
  (v != vNameStringOfList)

theorem v2IndSem_nonLit_of_bool {nm : LkName} (h : v2IndSemNotLitName nm = true) :
    lkNameToVName nm ≠ vNameNatZero ∧ lkNameToVName nm ≠ vNameNatSucc ∧
    lkNameToVName nm ≠ vNameChar ∧ lkNameToVName nm ≠ vNameListNil ∧
    lkNameToVName nm ≠ vNameListCons ∧ lkNameToVName nm ≠ vNameCharOfNat ∧
    lkNameToVName nm ≠ vNameStringOfList := by
  unfold v2IndSemNotLitName at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Decidable syntactic check that the leading `n` `∀`-domains of `t1` and `t2` are `LkExpr.eqv`
(e.g. every constructor of `Option.{u}`, `List.{u}`, `Box.{u}`, `Prod.{u,v}`, `Sum.{u,v}` repeats
the leading parameter telescope of `lkIt.type`!). -/
@[expose] def v2IndSemLeadForallDomsEqv : Nat → LkExpr → LkExpr → Bool
  | 0, _, _ => true
  | n + 1, .forallE _ d1 b1 _, .forallE _ d2 b2 _ =>
      d1.eqv d2 && v2IndSemLeadForallDomsEqv n b1 b2
  | _ + 1, _, _ => false

private theorem td_trExprS_foralls_of_leadEqv {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} (hNo : v2Obs_noStructProj lkenv) :
    ∀ (ps : List VExpr) {Δ : VLCtx} {e1 e2 : LkExpr} {r1 t2 : VExpr},
      v2IndSemLeadForallDomsEqv ps.length e1 e2 = true →
      TrExprS env lkenv lps Δ e1 (VExpr.foralls ps r1) →
      TrExprS env lkenv lps Δ e2 t2 →
      ∃ r2, t2 = VExpr.foralls ps r2
  | [], _, _, _, _, t2, _, _, _ => ⟨t2, rfl⟩
  | P :: ps, Δ, e1, e2, r1, t2, hEqv, hTr1, hTr2 => by
    cases e1 with
    | forallE un1 d1 b1 bi1 =>
      cases e2 with
      | forallE un2 d2 b2 bi2 =>
        simp only [List.length_cons, v2IndSemLeadForallDomsEqv, Bool.and_eq_true] at hEqv
        cases hTr1 with
        | forallE hD1 hB1 =>
          cases hTr2 with
          | forallE hD2 hB2 =>
            have hD1' : TrExprS env lkenv lps Δ d2 P := v2Obs_eqv_trExprS hEqv.1 hD1
            have hPEq : P = _ := v2Obs_trExprS_det_of_noStructProj hNo hD1' hD2
            subst hPEq
            obtain ⟨r2, hr2⟩ := td_trExprS_foralls_of_leadEqv hNo ps hEqv.2 hB1 hB2
            exact ⟨r2, by simp [VExpr.foralls, hr2]⟩
      | _ => simp [List.length_cons, v2IndSemLeadForallDomsEqv] at hEqv
    | _ => simp [List.length_cons, v2IndSemLeadForallDomsEqv] at hEqv

private theorem td_trExprS_addIndTypes_lift {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool} (hNo : v2Obs_noStructProj lkenv) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    ∀ {Δ e v}, v2ObsExprNoLet e = true → TrExprS env lkenv lps Δ e v →
      TrExprS envInd lkenvTmp lps Δ e v := by
  intro vIt0 vd0 envInd lkenvTmp Δ e v hNl h
  induction h with
  | bvar h1 => exact .bvar h1
  | fvar h1 => exact .fvar h1
  | sort h1 => exact .sort h1
  | const h1 => exact .const h1
  | lit => exact .lit
  | app _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .app (ih1 hNl.1) (ih2 hNl.2)
  | lam _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .lam (ih1 hNl.1) (ih2 hNl.2)
  | forallE _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .forallE (ih1 hNl.1) (ih2 hNl.2)
  | letE _ _ _ _ _ _ _ _ => cases hNl
  | mdata _ ih => exact .mdata (ih hNl)
  | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNo hp)

/-- **General Parameter Alignment Discharge (`v2IndSem_ctorParamAlign_of_eqv`):**
discharges `V2IndObsCtorParamAlign` for BOTH `0`-parameter inductives (`Nat`, `Bool`, `Empty`,
`False`, `True`, `Unit`) AND arbitrary parametric/polymorphic inductives (`Option.{u}`, `List.{u}`,
`Box.{u}`, `Prod.{u,v}`, `Sum.{u,v}`) whenever each constructor's leading `params.length`
`∀`-domains match `lkIt.type`'s leading `params.length` `∀`-domains! -/
theorem v2IndSem_ctorParamAlign_of_eqv {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    (hNo : v2Obs_noStructProj lkenv) (hNl : v2ObsExprNoLet lkIt.type = true)
    (hItTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hEqv : ∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) :
    V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB := by
  intro c hc t0V hTrC
  have hNoTmp := v2Obs_noStructProj_setConst_ax (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hNo
  have hItTmp := td_trExprS_addIndTypes_lift (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (isKB := isKB) (hasLEB := hasLEB) hNo hNl hItTr
  rw [v2Obs_foralls_append] at hItTmp
  exact td_trExprS_foralls_of_leadEqv hNoTmp params (hEqv c hc) hItTmp hTrC

private theorem td_fieldSorts_mem_le {InBound : Nat → Prop} {bud : VBudget} {vd : VInductDecl}
    {envInd : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud vd envInd oc v fi Γ fs us →
      ∀ u ∈ us, u.LE vd.level ∨ vd.level.IsZero
  | _, _, [], [], _, _, hu => nomatch hu
  | _, _, [], _ :: _, h, _, _ => False.elim h
  | _, _, _ :: _, [], h, _, _ => False.elim h
  | _, _, _ :: _, _ :: _, ⟨_, hle, _, _, _, hrest⟩, u, hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ hle) (td_fieldSorts_mem_le hrest u)

/-- **Stage-3 Field-Sort Bound Discharge (`v2IndSem_fieldSorts_le8_of_nonZero`):**
discharges `∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval v + 1 ≤ 8` directly from
`v2Stage3CheckOkCastB` + `resLvl.eval v + 1 ≤ 8` whenever `¬ resLvl.IsZero`! -/
theorem v2IndSem_fieldSorts_le8_of_nonZero {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop} {isRecB isImpredB' isKB hasProjsB' hasLEB : Bool}
    (hRes8 : ∀ us, us.length = lps.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (h3 : v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
      lkIt params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB)
    (hNonZ : ¬ resLvl.IsZero) :
    ∀ us, us.length = lps.length → okInd us →
      ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8 := by
  intro us hlen hok c hc u hu
  have hLeOrZ := td_fieldSorts_mem_le (h3.2.2.2.2.2.2.2.2.2.1 us hlen hok c hc).1 u hu
  have hR := hRes8 us hlen hok
  rcases hLeOrZ with hle | hz
  · have hEv : u.eval (fun i => us.getD i 0) ≤ resLvl.eval (fun i => us.getD i 0) :=
      hle (fun i => us.getD i 0)
    omega
  · exact False.elim (hNonZ hz)

end

#assert_std3 v2IndSemHasFVar
#assert_std3 v2IndSemExprFVarFreshAt
#assert_std3 v2IndSem_exprFVarFreshAt_mono
#assert_std3 v2IndSem_exprFVarFreshAt_of_noFVar
#assert_std3 v2IndSemFVarLt
#assert_std3 v2IndSemDeltaMatches
#assert_std3 v2IndSem_deltaMatches_of_wireLctxOk
#assert_std3 v2IndSemTdCicOk
#assert_std3 v2IndSem_s3TdOkProps
#assert_std3 v2IndSemNotLitName
#assert_std3 v2IndSem_nonLit_of_bool
#assert_std3 v2IndSemLeadForallDomsEqv
#assert_std3 v2IndSem_ctorParamAlign_of_eqv
#assert_std3 v2IndSem_fieldSorts_le8_of_nonZero

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk
