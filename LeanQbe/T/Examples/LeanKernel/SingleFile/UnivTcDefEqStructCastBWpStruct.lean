/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Structural `DefEq` WPs — Part 3 (`UnivTcDefEqStructCastBWpStruct`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-D Worker `SF-D5a` direct 19-rule
`IsDefEqCastB` realizations for Field `8` (`try_eta_struct`) of `SF-C2`'s
`UnivTcFullCicCic3.TcLowerDefEqInvH` (polymorphic `Frame : Type`, heap-indexed `BorrowStepH` /
`FreshOwnedH` / `FreshOwnedBagH` / `ConsumingStepListH` / `LkLctxScopeExtH`, symmetric
`TcDefEqPairCastB`, `TcCastMeta`, ZERO static `den_2c` freeze!):

- **`tryEtaStruct_castB_realizes`**: full 19-rule `IsDefEqCastB` realization handling top-boundary
  `Sort 8` on `t` cleanly via `hInferSort` + symmetric `TcDefEqPairCastB` + `hm.sort_inv` +
  `inBound_wf`, requiring the `lkPiArity` clause ONLY on strictly under-applied `hasEta = true`
  constructors!
- **`tryEtaStruct_castB_verbatim_saturated`**: verbatim `TcLowerDefEqInvH.try_eta_struct_realizes`
  on ALL saturated constructors (ZERO `lkPiArity` strengthening)!
- **`tryEtaStruct_castB_verbatim_noEta`**: 100% verbatim `TcLowerDefEqInvH.try_eta_struct_realizes`
  on any `lkenv` without `hasEta = true` inductives!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpStruct

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono SameAppHeadH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructCastBWpStruct leaked arch imports: {arch.toList}"

local macro "ecallU" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

private theorem lkStripMData_foldl_app_const_ne_sort {nm : LkName} {ls : List LkLevel}
    {args : List LkExpr} {uE : LkLevel} :
    lkStripMData (args.foldl LkExpr.app (LkExpr.const nm ls)) ≠ LkExpr.sort uE := by
  rcases list_snoc_cases args with rfl | ⟨init, x, rfl, _⟩
  · intro h; cases h
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkStripMData]; intro h; cases h

private theorem liveCtorValIn_liveObjAtH_s {H : LkHeapMap} {p : BitVec 64} {cv : LkConstructorVal}
    (h : LiveCtorValIn H p cv) : LkLiveObjAtH H p := by
  rcases cv with ⟨cval, ind, cidx, np, nf, iu⟩
  rcases h with ⟨_, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

private theorem liveCtorValIn_mono_on_s {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64} {cv : LkConstructorVal}
    (hS : S p) (h : LiveCtorValIn H p cv) : LiveCtorValIn H' p cv := by
  rcases cv with ⟨cval, ind, cidx, np, nf, iu⟩
  rcases h with ⟨cp, ip, cip, npp, nfp, hc, r1, r2, r3, r4, r5⟩
  have hch : ∀ q ∈ [cp, ip, cip, npp, nfp], S q :=
    fun q hq => hcl p q hS (Or.inl ⟨0, [cp, ip, cip, npp, nfp], [if iu then 1 else 0], hc, hq⟩)
  exact ⟨cp, ip, cip, npp, nfp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveCValIn_mono_on hm hcl (hch cp (by simp)) r1,
    liveNameIn_mono_on hm hcl (hch ip (by simp)) r2,
    liveNatIn_mono_on hm (hch cip (by simp)) r3,
    liveNatIn_mono_on hm (hch npp (by simp)) r4,
    liveNatIn_mono_on hm (hch nfp (by simp)) r5⟩

private theorem liveNatIn_small_transport {H H' : LkHeapMap} {bx : BitVec 64} {n : Nat}
    (hn : n < 2 ^ 63) (h : LiveNatIn H bx n) : LiveNatIn H' bx n := by
  have hmax : lkMaxSmallNat = 2 ^ 63 - 1 := rfl
  rcases h with (⟨hs, heq⟩ | ⟨_, _, _, _, hbig, _⟩) | ⟨_, _, _, hbig, _⟩
  · exact Or.inl (Or.inl ⟨hs, heq⟩)
  · omega
  · omega

private theorem reach_of_root_mono_s {H H' : LkHeapMap} {S : BitVec 64 → Prop} {r q : BitVec 64}
    (hclS : HeapClosed H S) (hSr : S r) (hle : LkHeapLeOn S H H')
    (hrq : HeapReach H (fun p => p = r) q) : HeapReach H' (fun p => p = r) q := by
  induction hrq with
  | root h => exact TwoZoneReach.root h
  | @step p0 _ hr hch ih =>
    have hSp : S p0 := by
      clear ih hch
      induction hr with
      | root h => rw [h]; exact hSr
      | step _ hch' ih' => exact hclS _ _ ih' hch'
    exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hle hSp hch)

private theorem reach_to_closed_s {H : LkHeapMap} {S : BitVec 64 → Prop} {r q : BitVec 64}
    (hcl : HeapClosed H S) (hSr : S r) (hrq : HeapReach H (fun p => p = r) q) : S q := by
  induction hrq with
  | root h => rw [h]; exact hSr
  | step _ hch ih => exact hcl _ _ ih hch

/-! ## 1. Field 8 (`tryEtaStruct_castB_realizes` & Verbatim Wrappers) -/

private theorem tryEtaStruct_post_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H1 Hsave Hc : LkHeapMap} {S1 : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ ΔC : VLCtx}
    {lps : List LkName} {sh sn cur indNm nparams rawTt sTyC ownT ownS : BitVec 64}
    {ctorNmN : LkName} {cvV : LkConstructorVal} {ls : List LkLevel}
    {tTyE sTyCE ownTE ownSE : LkExpr} {allArgs : List LkExpr}
    {t' s' A ownT' ownS' sTy' : VExpr} {m' : Mem 64} {Q : Post tExpB}
    (hfp1 : LiveFootprint H1 S1) (hS1ind : S1 indNm) (hindNm : LiveNameIn H1 indNm cvV.induct)
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (hfindS : lkenv.find? ctorNmN = some (.ctorInfo cvV))
    (hIndEta : ∃ iv, lkenv.find? cvV.induct = some (.inductInfo iv) ∧ iv.hasEta = true)
    (hnpEq : nparams.toNat = cvV.numParams)
    (hClean : ∀ Hx curX sTy0 oT oS Δ0 (sTy0E : LkExpr) (oTs oSs : Bool) (res : Tup Val tExpB) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) →
      LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      LiveExprIn Hx sTy0 sTy0E → LiveExprIn Hx rawTt tTyE →
      (oSs = true → oS = 1#64) → (oTs = true → oT = 1#64) →
      (oSs = false → ∃ eS, LiveExprIn Hx oS eS) →
      (oTs = false → ∃ eT, LiveExprIn Hx oT eT) →
      FreshOwnedBagH H1 Hx S1
        ((if oSs then [] else [oS]) ++ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt]) →
      invH Hx Fr Δ0 lps k m0 →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTy0 oT oS Q res m0)
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hc)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hcurSh : HeapReach Hc (fun p => p = cur) sh)
    (hbagC : FreshOwnedBagH H1 Hc S1 [ownS, ownT, cur, sTyC, rawTt])
    (hm' : invH Hc Fr ΔC lps k m')
    (hdSTyC : LiveExprIn Hc sTyC sTyCE) (hdRawTt : LiveExprIn Hc rawTt tTyE)
    (hdOT : LiveExprIn Hc ownT ownTE) (hlcOT : lkExprLC ownTE)
    (htrOT : TrExprS env lkenv lps ΔC ownTE ownT')
    (hdOS : LiveExprIn Hc ownS ownSE) (hlcOS : lkExprLC ownSE)
    (htrOS : TrExprS env lkenv lps ΔC ownSE ownS')
    (hOSApp : ownSE = allArgs.foldl .app (.const ctorNmN ls))
    (hAllLen : allArgs.length = cvV.numParams + cvV.numFields)
    (hOTT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx ownT' sTy')
    (hOST : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx ownS' sTy')
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx ownT' ownS' sTy' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) :
    leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTyC ownT ownS Q m' := by
  let Ssave := HeapReach Hsave (fun p => S1 p ∨ p = sh)
  dsimp only [leanTcEtaStructPost]
  refine fCollectAppArgsCastB hext hl hm' hdOS
    (fun m1' hm1' => by
      rw [ite_eq_left rfl]
      have hfp1C := liveFootprint_mono_on hfp1 hbagC.1
      let Sc := HeapReach Hc (fun p => S1 p ∨ ∃ y ∈ [cur, ownS, ownT, sTyC, rawTt], p = y)
      have hfpSc : LiveFootprint Hc Sc :=
        liveFootprint_reach (hl.inv_noDangling hm1') fun p hp =>
          hp.elim (hfp1C.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htrCur
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hdOS
              · rcases List.mem_cons.mp h2 with h | h3
                · rw [h]; exact liveExprIn_liveObjAtH hdOT
                · rcases List.mem_cons.mp h3 with h | h4
                  · rw [h]; exact liveExprIn_liveObjAtH hdSTyC
                  · rw [List.mem_singleton.mp h4]; exact liveExprIn_liveObjAtH hdRawTt
      have hScCur : Sc cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
      refine fFailCastB hext hl hm1' hfpSc (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m2' hbr12 hm2' => ?_
      ecallU hext hl.u64VecFree_ok H2 Fr Fr ΔC lps k 0#64 [] m2' _ (u64VecFrameF_nil fops Fr) hm2'
        fun m3' hm3' =>
          have hbag2 :=
            freshOwnedBagH_comp_borrow (fun p hp => TwoZoneReach.root (Or.inl hp))
            (fun y hy => by
              rcases List.mem_cons.mp hy with h | h1
              · rw [h]; exact TwoZoneReach.root
                  (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
              · rcases List.mem_cons.mp h1 with h | h2
                · rw [h]; exact TwoZoneReach.root (Or.inr ⟨ownT,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)
                · rcases List.mem_cons.mp h2 with h | h3
                  · rw [h]; exact hScCur
                  · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)), rfl⟩)) hbagC hbr12
          hClean H2 cur sTyC ownT ownS ΔC sTyCE false false (false, false, ec, ()) m3' hpush
            (heapLeOn_save_of_cur (S2 := Sc) hfpSave hleSave hcurSh
              (fun _ hp => TwoZoneReach.root (Or.inl hp))
              hScCur hfpSc.1 hbr12.1)
            (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr12.1)
            (heapReach_root_mono hfpSc.1 hScCur hbr12.1 hcurSh)
            (liveExprIn_mono_on hbr12.1 hfpSc.1
              (TwoZoneReach.root (Or.inr ⟨sTyC, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdSTyC)
            (liveExprIn_mono_on hbr12.1 hfpSc.1
              (TwoZoneReach.root (Or.inr ⟨rawTt, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                rfl⟩)) hdRawTt)
            (fun h => by cases h) (fun h => by cases h)
            (fun _ => ⟨ownSE, liveExprIn_mono_on hbr12.1 hfpSc.1
              (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              hdOS⟩)
            (fun _ => ⟨ownTE, liveExprIn_mono_on hbr12.1 hfpSc.1
              (TwoZoneReach.root (Or.inr ⟨ownT,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hdOT⟩)
            hbag2 hm3' fun hc => by cases hc)
    fun sData sSz sHd sHdE argEs sPtrs Fr1 m1' hsHd0 hOSApp2 hnoAppH _ hsSzLen hsPtrsLen hfitS
      hsPtrsDen hclOS hufS hm1' => ?_
  rw [ite_eq_right hsHd0]
  have hnoC : ∀ x y, LkExpr.const ctorNmN ls ≠ .app x y := fun _ _ h => by cases h
  obtain ⟨_, hArgEq⟩ := foldl_app_unique hnoC hnoAppH (hOSApp.symm.trans hOSApp2)
  subst hArgEq
  let params := allArgs.take cvV.numParams
  let fields := allArgs.drop cvV.numParams
  have hSplit : allArgs = params ++ fields := (List.take_append_drop cvV.numParams allArgs).symm
  have hPLen : params.length = cvV.numParams := by simp [params]; omega
  have hFLen : fields.length = cvV.numFields := by simp [fields]; omega
  have hOSAppS : ownSE = (params ++ fields).foldl .app (.const ctorNmN ls) := by
    rw [← hSplit]; exact hOSApp
  obtain ⟨_, hlcAll⟩ := lkExprLC_foldl_app (hOSApp ▸ hlcOS)
  obtain ⟨sFn', argVs, hVLen, hAppsEq, _, htrArgs⟩ := trExprS_foldl_app_inv (hOSApp ▸ htrOS)
  obtain ⟨_, hArgTypes⟩ := apps_hasTypeCastB_inv hm.toTcCastMeta (hAppsEq ▸ hOST)
  have hCleanP : ∀ Hx res m'',
      LkHeapLeOn Ssave Hsave Hx → LctxHeadTrack invH tc Hx ΔC lps cur →
      HeapReach Hx (fun p => p = cur) sh →
      FreshOwnedBagH H1 Hx S1 [ownS, ownT, cur, sTyC, rawTt] →
      LiveExprIn Hx sTyC sTyCE → LiveExprIn Hx rawTt tTyE →
      LiveExprIn Hx ownS ownSE → LiveExprIn Hx ownT ownTE →
      invH Hx Fr1 ΔC lps k m'' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (leanTcEtaStructClean Γc rt tc sh sn rawTt sTyC ownT ownS Q res) m'' :=
    fun Hx res m'' hleX htrX hcsX hbagX hstX hrtX hosX hotX hm'' hres => by
      ecallU hext hl.u64VecFree_ok Hx Fr Fr1 ΔC lps k sData sPtrs m'' _ hufS hm'' fun m2'' hm2'' =>
        hClean Hx cur sTyC ownT ownS ΔC sTyCE false false res m2'' hpush hleX htrX hcsX hstX hrtX
          (fun h => by cases h) (fun h => by cases h)
          (fun _ => ⟨ownSE, hosX⟩) (fun _ => ⟨ownTE, hotX⟩) hbagX hm2'' hres
  have hfloop : ∀ (rem : Nat) (Hx : LkHeapMap) (i : BitVec 64) (mF : Mem 64)
      (_ : nparams.toNat ≤ i.toNat) (hi : i.toNat + rem = sSz.toNat),
      LkHeapLeOn Ssave Hsave Hx → LctxHeadTrack invH tc Hx ΔC lps cur →
      HeapReach Hx (fun p => p = cur) sh →
      FreshOwnedBagH H1 Hx S1 [ownS, ownT, cur, sTyC, rawTt] →
      LiveExprIn Hx sTyC sTyCE → LiveExprIn Hx rawTt tTyE →
      LiveExprIn Hx ownS ownSE → LiveExprIn Hx ownT ownTE →
      (∀ (j : Nat) (hj : j < allArgs.length), LiveExprIn Hx (sPtrs[j]'(by omega)) allArgs[j]) →
      (∀ (Sx : BitVec 64 → Prop), HeapClosed Hx Sx → Sx ownS →
        ∀ (j : Nat) (hj : j < allArgs.length), Sx (sPtrs[j]'(by omega))) →
      invH Hx Fr1 ΔC lps k mF →
      (∀ (j : Nat) (hj : j < i.toNat - nparams.toNat),
        ∃ pr' f' Tj, TrExprS env lkenv lps ΔC (.proj cvV.induct j ownTE) pr' ∧
          TrExprS env lkenv lps ΔC (fields[j]'(by omega)) f' ∧
          IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx pr' f' Tj) →
      leanTcEtaStructFieldLoop Γc rt tc indNm nparams sData sSz ownT
        (fun res => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
          (leanTcEtaStructClean Γc rt tc sh sn rawTt sTyC ownT ownS Q res))
        (rem + 1) i mF := by
    intro rem; induction rem with
    | zero =>
      intro Hx i mF hle hi hleX htrX hcsX hbagX hstX hrtX hosX hotX _ _ hmF hDone
      dsimp only [leanTcEtaStructFieldLoop]
      have hge : i.ult sSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      refine hCleanP Hx (true, true, 0#32, ()) mF hleX htrX hcsX hbagX hstX hrtX hosX hotX hmF
        fun _ _ => kBack ?_
      exact hm.struct_eta_defeq hfindS rfl hIndEta htrOT htrOS hOSAppS hPLen hFLen hOTT hOST
        fun j hj => hDone j (by omega)
    | succ rem' ih =>
      intro Hx i mF hle hi hleX htrX hcsX hbagX hstX hrtX hosX hotX hspX hclX hmF hDone
      dsimp only [leanTcEtaStructFieldLoop]
      have hlt : i.ult sSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hlt]
      have hjNat : (i - nparams).toNat = i.toNat - nparams.toNat := by
        rw [BitVec.toNat_sub]; omega
      have hjLt : i.toNat - nparams.toNat < fields.length := by omega
      have hfp1X := liveFootprint_mono_on hfp1 hbagX.1
      let Sx := HeapReach Hx (fun p => S1 p ∨ ∃ y ∈ [cur, ownS, ownT, sTyC, rawTt], p = y)
      have hfpSx : LiveFootprint Hx Sx :=
        liveFootprint_reach (hl.inv_noDangling hmF) fun p hp =>
          hp.elim (hfp1X.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htrX
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hosX
              · rcases List.mem_cons.mp h2 with h | h3
                · rw [h]; exact liveExprIn_liveObjAtH hotX
                · rcases List.mem_cons.mp h3 with h | h4
                  · rw [h]; exact liveExprIn_liveObjAtH hstX
                  · rw [List.mem_singleton.mp h4]; exact liveExprIn_liveObjAtH hrtX
      have hS1Sx : ∀ p, S1 p → Sx p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSxCur : Sx cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
      have hOwnSx : ∀ y ∈ [ownS, ownT, cur, sTyC, rawTt], Sx y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact TwoZoneReach.root
            (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact TwoZoneReach.root (Or.inr ⟨ownT,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)
          · rcases List.mem_cons.mp h2 with h | h3
            · rw [h]; exact hSxCur
            · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)), rfl⟩)
      have hindNmX := liveNameIn_mono_on hbagX.1 hfp1.1 hS1ind hindNm
      ecallU hext hl.inc_ok Hx Sx Fr1 ΔC lps k indNm mF _ hmF hfpSx
        (liveNameIn_liveObjAtH_c hindNmX) fun H2 mF1 hbrX2 hfrInd hmF1 => ?_
      have hbag2 := freshOwnedBagH_push_fresh hS1Sx hOwnSx hbagX hfrInd
      have hfpSx2 := liveFootprint_mono_on hfpSx hbrX2.1
      ecallU hext hl.box_ok H2 Fr1 ΔC lps k (i - nparams) mF1 _ hmF1 (by omega)
        fun bx mF2 hmF2 hbx hbxSc => ?_
      have hot2 := liveExprIn_mono_on hbrX2.1 hfpSx.1
        (TwoZoneReach.root (Or.inr ⟨ownT,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hotX
      ecallU hext hl.inc_ok H2 Sx Fr1 ΔC lps k ownT mF2 _ hmF2 hfpSx2 (liveExprIn_liveObjAtH hot2)
        fun H3 mF3 hbr23 hfrOT hmF3 => ?_
      have hbag3 := freshOwnedBagH_push_fresh hS1Sx (fun y hy => by
        rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact hS1Sx indNm hS1ind
        · exact hOwnSx y hy1) hbag2 hfrOT
      have hbrX3 := borrowStepH_trans hbrX2 hbr23
      have hfpSx3 := liveFootprint_mono_on hfpSx hbrX3.1
      have hbag3' : FreshOwnedBagH H1 H3 S1 ([indNm, ownT] ++ [ownS, ownT, cur, sTyC, rawTt]) :=
        freshOwnedBagH_perm (List.Perm.swap _ _ _) hbag3
      have hindNm3 := liveNameIn_mono_on hbrX3.1 hfpSx.1 (hS1Sx indNm hS1ind) hindNmX
      have hbx3 : LiveNatIn H3 bx (i - nparams).toNat :=
        liveNatIn_small_transport (by omega) hbx
      have hot3 := liveExprIn_mono_on hbr23.1 hfpSx2.1
        (TwoZoneReach.root (Or.inr ⟨ownT,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hot2
      have hSafeProj : LkHandlesSafe H3 Sx [indNm, ownT] :=
        freshOwnedBagH_to_handlesSafe (consumed := [indNm, ownT])
          (rest := [ownS, ownT, cur, sTyC, rawTt]) (rest' := [cur, ownS, ownT, sTyC, rawTt])
          hfp1 (hl.inv_noDangling hmF3)
          (fun x => by simp [List.count_cons]; omega)
          (fun y hy => hfpSx3.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
          (heapReach_eq_of_leOn hfpSx hbrX3.1 (fun _ => Iff.rfl)) hbag3'
      ecallU hext hl.mkProj_ok H3 Sx Fr1 ΔC lps k indNm bx ownT cvV.induct (i - nparams).toNat
        ownTE mF3 _ hmF3 hfpSx3 hindNm3 hbx3 hbxSc hot3 hSafeProj
        fun prRaw H4 mF4 hcons4 hmF4 hpr => ?_
      have ⟨hbag4Drop, hbag4Ok⟩ := freshOwnedBagH_consuming hS1Sx hOwnSx hbag3' hcons4
      have hleX4 : LkHeapLeOn Sx Hx H4 := LkHeapLeOn.trans hbrX3.1 hcons4.1
      have hfpSx4 := liveFootprint_mono_on hfpSx hleX4
      refine fAdoptExprCastB hext hl hmF4 hfpSx4
        (fun ec H5 mE hbr45 hmE => by
          have hleX5 := LkHeapLeOn.trans hleX4 hbr45.1
          exact hCleanP H5 (false, false, ec, ()) mE
            (heapLeOn_save_of_cur hfpSave hleX hcsX hS1Sx hSxCur hfpSx.1 hleX5)
            (lctxHeadTrack_mono_on htrX hfpSx.1 hSxCur hleX5)
            (heapReach_root_mono hfpSx.1 hSxCur hleX5 hcsX)
            (freshOwnedBagH_comp_borrow hS1Sx hOwnSx hbag4Drop hbr45)
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root (Or.inr ⟨sTyC,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hstX)
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))), rfl⟩)) hrtX)
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root
              (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hosX)
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root (Or.inr ⟨ownT,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hotX)
            hmE fun hc => by cases hc)
        fun hpr0 => ?_
      have hdenPr := hpr hpr0; have hbag4 := hbag4Ok hpr0
      refine fRd64FromU64VecCastB hl hufS hmF4 (by omega) (by omega) ?_
      obtain ⟨pr', Tj, htrPr, hPrT⟩ := hm.struct_eta_proj_typed hfindS rfl hIndEta htrOT htrOS
        hOSAppS hPLen hFLen hOTT hOST (i.toNat - nparams.toNat) hjLt
      have hiAll : i.toNat < allArgs.length := by omega
      obtain ⟨fv, hfv, htrArgI⟩ := htrArgs i.toNat hiAll
      obtain ⟨_, _, _, hArgIT⟩ := hArgTypes i.toNat (by omega)
      have hfvEq : fv = argVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hfv; exact (Option.some.inj hfv).symm
      subst hfvEq
      have hlcPr : lkExprLC (.proj cvV.induct (i - nparams).toNat ownTE) := hlcOT
      have hFieldEq : allArgs[i.toNat] = fields[i.toNat - nparams.toNat]'hjLt := by
        simp only [fields, List.getElem_drop]; congr 1; omega
      let S4 := HeapReach H4 (fun p => Sx p ∨ p = prRaw)
      have hfpS4 : LiveFootprint H4 S4 :=
        liveFootprint_reach (hl.inv_noDangling hmF4) fun p hp =>
          hp.elim (hfpSx4.2 p) (· ▸ liveExprIn_liveObjAtH hdenPr)
      have hSxS4 : ∀ p, Sx p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hS1S4 : ∀ p, S1 p → S4 p := fun p hp => hSxS4 p (hS1Sx p hp)
      have hOwnS4 : ∀ y ∈ prRaw :: [ownS, ownT, cur, sTyC, rawTt], S4 y := fun y hy => by
        rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact TwoZoneReach.root (Or.inr rfl)
        · exact hSxS4 y (hOwnSx y hy1)
      have hSxArg : Sx (sPtrs[i.toNat]'(by omega)) :=
        hclX Sx hfpSx.1 (TwoZoneReach.root
          (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) i.toNat hiAll
      have hArgDen4 : LiveExprIn H4 (sPtrs[i.toNat]'(by omega)) allArgs[i.toNat] :=
        liveExprIn_mono_on hleX4 hfpSx.1 hSxArg (hspX i.toNat hiAll)
      refine cCall_intro (hDefEq hmF4 hfpS4 (TwoZoneReach.root (Or.inr rfl)) (hSxS4 _ hSxArg)
        hdenPr hArgDen4 hlcPr (hlcAll _ (List.getElem_mem hiAll)) (hm.cohSub _) (hm.cohSub _)
        (by rwa [hjNat]) htrArgI (tcDefEqPairCastB_of_typed hPrT hArgIT)
        fun okF eqF errF H5 mF5 hbr45 hmF5 hEqF => ?_)
      have hbag5 := freshOwnedBagH_comp_borrow hS1S4 hOwnS4 hbag4 hbr45
      have hfpS5 := liveFootprint_mono_on hfpS4 hbr45.1
      have hlive5 : ∀ y ∈ [ownS, ownT, cur, sTyC, rawTt], LkLiveObjAtH H5 y :=
        fun y hy => hfpS5.2 y (hSxS4 y (hOwnSx y hy))
      have hleX5 : LkHeapLeOn Sx Hx H5 := LkHeapLeOn.trans hleX4 (LkHeapLeOn.anti hSxS4 hbr45.1)
      have hleSave5 := heapLeOn_save_of_cur hfpSave hleX hcsX hS1Sx hSxCur hfpSx.1 hleX5
      have htr5 := lctxHeadTrack_mono_on htrX hfpSx.1 hSxCur hleX5
      have hcs5 := heapReach_root_mono hfpSx.1 hSxCur hleX5 hcsX
      have hdropPr : ∀ (cont : Mem 64 → Prop),
          (∀ H6 mF6, LkHeapLeOn Ssave Hsave H6 → LctxHeadTrack invH tc H6 ΔC lps cur →
            HeapReach H6 (fun p => p = cur) sh →
            FreshOwnedBagH H1 H6 S1 [ownS, ownT, cur, sTyC, rawTt] →
            LiveExprIn H6 sTyC sTyCE → LiveExprIn H6 rawTt tTyE →
            LiveExprIn H6 ownS ownSE → LiveExprIn H6 ownT ownTE →
            (∀ (j : Nat) (hj : j < allArgs.length),
              LiveExprIn H6 (sPtrs[j]'(by omega)) allArgs[j]) →
            (∀ (S6 : BitVec 64 → Prop), HeapClosed H6 S6 → S6 ownS →
              ∀ (j : Nat) (hj : j < allArgs.length), S6 (sPtrs[j]'(by omega))) →
            invH H6 Fr1 ΔC lps k mF6 → cont mF6) →
          cDec Γc rt prRaw cont mF5 := fun cont hk =>
        fDecBagHeadCastB hext hl hfp1 hbag5 hlive5 hmF5 fun H6 mF6 hle56 hbag6 hmF6 => by
          have hCurIn5 : HeapReach H5 (fun p => S1 p ∨ ∃ y ∈ [ownS, ownT, cur, sTyC, rawTt], p = y)
              cur := TwoZoneReach.root (Or.inr ⟨cur,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)
          have hleSave6 := heapLeOn_save_of_cur
            (S2 := HeapReach H5 (fun p => S1 p ∨ ∃ y ∈ [ownS, ownT, cur, sTyC, rawTt], p = y))
            hfpSave hleSave5 hcs5
            (fun _ hp => TwoZoneReach.root (Or.inl hp)) hCurIn5 (heapClosed_reach H5 _) hle56
          have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _) hCurIn5 hle56
          have hcs6 := heapReach_root_mono (heapClosed_reach H5 _) hCurIn5 hle56 hcs5
          have hst6 := liveExprIn_of_reach_mem hle56
            (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root (Or.inr ⟨sTyC,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hstX)
          have hrt6 := liveExprIn_of_reach_mem hle56
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (liveExprIn_mono_on hleX5 hfpSx.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))), rfl⟩)) hrtX)
          have hos6 := liveExprIn_of_reach_mem hle56 List.mem_cons_self
            (liveExprIn_mono_on hleX5 hfpSx.1
              (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              hosX)
          have hot6 := liveExprIn_of_reach_mem hle56 (List.mem_cons_of_mem _ List.mem_cons_self)
            (liveExprIn_mono_on hleX5 hfpSx.1
              (TwoZoneReach.root (Or.inr ⟨ownT,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hotX)
          have hcl6 : ∀ (S6 : BitVec 64 → Prop), HeapClosed H6 S6 → S6 ownS →
              ∀ (j : Nat) (hj : j < allArgs.length), S6 (sPtrs[j]'(by omega)) :=
            fun S6 hclS6 hS6o j hj => by
              have hreachX : HeapReach Hx (fun p => p = ownS) (sPtrs[j]'(by omega)) :=
                hclX (HeapReach Hx (fun p => p = ownS)) (heapClosed_reach Hx _)
                  (TwoZoneReach.root rfl) j hj
              have hreach5 := reach_of_root_mono_s hfpSx.1
                (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
                hleX5 hreachX
              have hreach6 := reach_of_root_mono_s (heapClosed_reach H5 _)
                (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_self, rfl⟩)) hle56 hreach5
              exact reach_to_closed_s hclS6 hS6o hreach6
          have hsp6 : ∀ (j : Nat) (hj : j < allArgs.length),
              LiveExprIn H6 (sPtrs[j]'(by omega)) allArgs[j] := fun j hj => by
            have hSxj := hclX Sx hfpSx.1
              (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              j hj
            have hd5 := liveExprIn_mono_on hleX5 hfpSx.1 hSxj (hspX j hj)
            have hreachX := hclX (HeapReach Hx (fun p => p = ownS)) (heapClosed_reach Hx _)
              (TwoZoneReach.root rfl) j hj
            have hreach5 := reach_of_root_mono_s hfpSx.1
              (TwoZoneReach.root (Or.inr ⟨ownS, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              hleX5 hreachX
            have hR5 : HeapReach H5 (fun p => S1 p ∨ ∃ y ∈ [ownS, ownT, cur, sTyC, rawTt],
                p = y) (sPtrs[j]'(by omega)) :=
              heapReach_mono_root
                (fun p hp => by rw [hp]; exact Or.inr ⟨ownS, List.mem_cons_self, rfl⟩) hreach5
            exact liveExprIn_mono_on hle56 (heapClosed_reach H5 _) hR5 hd5
          exact hk H6 mF6 hleSave6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 hsp6 hcl6 hmF6
      dsimp only; cases okF
      · simp only [↓reduceIte]
        exact hdropPr _ fun H6 mF6 hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 _ _ hmF6 =>
          hCleanP H6 (false, false, errF, ()) mF6 hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 hmF6
            fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases eqF
      · simp only [↓reduceIte]
        exact hdropPr _ fun H6 mF6 hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 _ _ hmF6 =>
          hCleanP H6 (true, false, 0#32, ()) mF6 hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 hmF6
            fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine hdropPr _ fun H6 mF6 hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6 hsp6 hcl6 hmF6 => ?_
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih H6 (i + 1#64) mF6 (by omega) (by omega) hle6 htr6 hcs6 hbag6 hst6 hrt6 hos6 hot6
        hsp6 hcl6 hmF6 fun j hj => by
          by_cases hltj : j < i.toNat - nparams.toNat
          · exact hDone j hltj
          · have hjeq : j = i.toNat - nparams.toNat := by omega
            subst hjeq
            exact ⟨pr', argVs[i.toNat]'(by omega), Tj, htrPr, hFieldEq ▸ htrArgI, hEqF rfl rfl⟩
  exact ⟨cvV.numFields + 1, hfloop cvV.numFields Hc nparams m1' (Nat.le_refl _) (by omega)
    hleSave htrCur hcurSh hbagC hdSTyC hdRawTt hdOS hdOT hsPtrsDen
    (fun Sx hcl hSo => (hclOS Sx hcl hSo).2) hm1' fun _ hj => by omega⟩

private theorem tryEtaStruct_piBase_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H1 Hsave Hc : LkHeapMap} {S1 : BitVec 64 → Prop} {Fr FrC : Frame} {k : Nat} {Δ ΔC : VLCtx}
    {lps : List LkName} {sh sn cur indNm nparams rawTt t s sTy fd fs fc : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName}
    {ctorNmN : LkName} {cvV : LkConstructorVal} {ls : List LkLevel}
    {tE sE tTyE sTyE : LkExpr} {sArgs : List LkExpr} {t' s' A sTy' : VExpr}
    {mP : Mem 64} {Q : Post tExpB}
    (hfp1 : LiveFootprint H1 S1) (hS1t : S1 t) (hS1s : S1 s)
    (hdT1 : LiveExprIn H1 t tE) (hdS1 : LiveExprIn H1 s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE) (hsEq : sE = sArgs.foldl .app (.const ctorNmN ls))
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (har : lkPiArity sTyE = 0)
    (hof : objVecFrameF fops Fr fd fc ptrs FrC) (hfs : fs.toNat = ptrs.length)
    (hlen : ptrs.length = fids.length)
    (hdenF : ∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hc ptrs[j] (.fvar (fids[j]'(by omega))))
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hc)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hcurSh : HeapReach Hc (fun p => p = cur) sh)
    (hbagC : FreshOwnedBagH H1 Hc S1 (ptrs ++ [t, s, cur, sTy, rawTt]))
    (hmP : invH Hc FrC ΔC lps k mP)
    (hdST : LiveExprIn Hc sTy sTyE) (hdRawTt : LiveExprIn Hc rawTt tTyE)
    (htrTC : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app tE)
      (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)))
    (htrSC : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app sE)
      (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)))
    (hTT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy')
    (hST : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy')
    (hsum : sArgs.length + fids.length = cvV.numParams + cvV.numFields)
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
        (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0))
        (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hClean : ∀ Hx curX sTy0 oT oS Δ0 (sTy0E : LkExpr) (oTs oSs : Bool) (res : Tup Val tExpB) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) →
      LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      LiveExprIn Hx sTy0 sTy0E → LiveExprIn Hx rawTt tTyE →
      (oSs = true → oS = 1#64) → (oTs = true → oT = 1#64) →
      (oSs = false → ∃ eS, LiveExprIn Hx oS eS) →
      (oTs = false → ∃ eT, LiveExprIn Hx oT eT) →
      FreshOwnedBagH H1 Hx S1
        ((if oSs then [] else [oS]) ++ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt]) →
      invH Hx Fr Δ0 lps k m0 →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTy0 oT oS Q res m0)
    (hPost : ∀ Hx curX sTyC ownT ownS Δ0 (sTyCE ownTE ownSE : LkExpr) (allArgs : List LkExpr)
        (ownT' ownS' sTy0' : VExpr) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) →
      LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      FreshOwnedBagH H1 Hx S1 [ownS, ownT, curX, sTyC, rawTt] →
      invH Hx Fr Δ0 lps k m0 →
      LiveExprIn Hx sTyC sTyCE → LiveExprIn Hx rawTt tTyE →
      LiveExprIn Hx ownT ownTE → lkExprLC ownTE → TrExprS env lkenv lps Δ0 ownTE ownT' →
      LiveExprIn Hx ownS ownSE → lkExprLC ownSE → TrExprS env lkenv lps Δ0 ownSE ownS' →
      ownSE = allArgs.foldl .app (.const ctorNmN ls) →
      allArgs.length = cvV.numParams + cvV.numFields →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx ownT' sTy0' →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx ownS' sTy0' →
      (IsDefEqCastB InBound bud env oc lps.length v Δ0.toVCtx ownT' ownS' sTy0' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTyC ownT ownS Q m0) :
    leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q 1 sTy fd fs fc mP := by
  have hfp1C := liveFootprint_mono_on hfp1 hbagC.1
  have hptrsLive : ∀ p ∈ ptrs, LkLiveObjAtH Hc p := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp; exact liveExprIn_liveObjAtH (hdenF j hj)
  let Sc := HeapReach Hc (fun p => S1 p ∨ ∃ y ∈ cur :: (ptrs ++ [sTy, rawTt]), p = y)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
      hp.elim (hfp1C.2 p) fun ⟨y, hy, hpy⟩ => by
        rw [hpy]; rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact lctxHeadTrack_live htrCur
        · rcases List.mem_append.mp hy1 with h1 | h2
          · exact hptrsLive y h1
          · rcases List.mem_cons.mp h2 with hyEq | h3
            · rw [hyEq]; exact liveExprIn_liveObjAtH hdST
            · rw [List.mem_singleton.mp h3]; exact liveExprIn_liveObjAtH hdRawTt
  have hS1Sc : ∀ p, S1 p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
  dsimp only [leanTcEtaStructPiLoop]
  ecallU hext hl.tag_expr_ok Hc FrC ΔC lps k sTy sTyE mP _ hmP hdST fun m1' hm1' => ?_; dsimp only
  have hnotPi : ¬ (lkExprCtorTag sTyE = 7#32) := by
    cases sTyE <;> simp [lkExprCtorTag, lkPiArity] at har ⊢
  rw [ite_eq_right hnotPi]
  have hlenM : ptrs.length = (fids.map LkExpr.fvar).length := by simp [hlen]
  have hdenM : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn Hc ptrs[j] ((fids.map LkExpr.fvar)[j]'(by omega)) := fun j hj => by
    simpa only [List.getElem_map] using hdenF j hj
  have hdTC := liveExprIn_mono_on hbagC.1 hfp1.1 hS1t hdT1
  have hbagT : FreshOwnedBagH H1 Hc S1 ([t] ++ (ptrs ++ [s, cur, sTy, rawTt])) :=
    freshOwnedBagH_perm (by simp) hbagC
  have hOwnScT : ∀ y ∈ ptrs ++ [s, cur, sTy, rawTt], Sc y := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩)
    · rcases List.mem_cons.mp h2 with hyEq | h3
      · rw [hyEq]; exact hS1Sc s hS1s
      · rcases List.mem_cons.mp h3 with hyEq | h4
        · rw [hyEq]; exact hScCur
        · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _
            (List.mem_append_right _ h4), rfl⟩)
  have hSafeT : LkHandlesSafe Hc Sc [t] :=
    freshOwnedBagH_to_handlesSafe (consumed := [t]) (rest := ptrs ++ [s, cur, sTy, rawTt])
      (rest' := cur :: (ptrs ++ [sTy, rawTt])) hfp1 (hl.inv_noDangling hm1')
      (fun x => by simp [List.count_append, List.count_cons]; omega)
      (fun y hy => hfpSc.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
      (fun _ => Iff.rfl) hbagT
  ecallU hext hl.mkAppSlice_ok Hc Sc Fr FrC ΔC lps k t tE fd fc fs ptrs (fids.map LkExpr.fvar)
    m1' _ hof hm1' hfpSc hdTC hfs hlenM hdenM hSafeT fun ntRaw H2 m2' hcons2 hm2' hnt => ?_
  have ⟨hbag2Drop, hbag2Ok⟩ := freshOwnedBagH_consuming hS1Sc hOwnScT hbagT hcons2
  have hfpSc2 := liveFootprint_mono_on hfpSc hcons2.1
  refine fAdoptExprCastB hext hl hm2' hfpSc2
    (fun ec H3 mE hbr23 hmE => by
      have hleC3 := LkHeapLeOn.trans hcons2.1 hbr23.1
      have hfpSc3 := liveFootprint_mono_on hfpSc hleC3
      have hbag3 := freshOwnedBagH_comp_borrow hS1Sc hOwnScT hbag2Drop hbr23
      have hleSave3 := heapLeOn_save_of_cur hfpSave hleSave hcurSh hS1Sc hScCur hfpSc.1 hleC3
      have htr3 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleC3
      have hcs3 := heapReach_root_mono hfpSc.1 hScCur hleC3 hcurSh
      have hdST3 := liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST
      have hdRawTt3 := liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
        List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt
      have hfp13 := liveFootprint_mono_on hfp1 hbag3.1
      let Sfree1 := HeapReach H3 (fun p => S1 p ∨ ∃ y ∈ [cur, sTy, rawTt], p = y)
      have hfpFree1 : LiveFootprint H3 Sfree1 :=
        liveFootprint_reach (hl.inv_noDangling hmE) fun p hp =>
          hp.elim (hfp13.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htr3
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hdST3
              · rw [List.mem_singleton.mp h2]; exact liveExprIn_liveObjAtH hdRawTt3
      have hSafePtrs1 : LkHandlesSafe H3 Sfree1 ptrs :=
        freshOwnedBagH_to_handlesSafe (consumed := ptrs) (rest := [s, cur, sTy, rawTt])
          (rest' := [cur, sTy, rawTt]) hfp1 (hl.inv_noDangling hmE)
          (fun x => by simp [List.count_cons])
          (fun y hy => hfpFree1.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
          (fun _ => Iff.rfl) hbag3
      ecallU hext hl.objVecFree_ok H3 Sfree1 Fr FrC ΔC lps k fd fc fs ptrs mE _ hof hfs hfpFree1
        (fun j hj => hfpSc3.2 _ (TwoZoneReach.root (Or.inr ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hj)), rfl⟩)))
        hSafePtrs1 hmE fun H4 mE1 hcons4 hmE1 => ?_
      have hFree1Cur : Sfree1 cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
      have hbag4 := (freshOwnedBagH_consuming
        (fun p hp => TwoZoneReach.root (Or.inl hp))
        (fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inl hS1s)
          · exact TwoZoneReach.root (Or.inr ⟨y, h1, rfl⟩)) hbag3 hcons4).1
      exact hClean H4 cur sTy 1#64 s ΔC sTyE true false (false, false, ec, ()) mE1 hpush
        (heapLeOn_save_of_cur (S2 := Sfree1) hfpSave hleSave3 hcs3
          (fun _ hp => TwoZoneReach.root (Or.inl hp))
          hFree1Cur hfpFree1.1 hcons4.1)
        (lctxHeadTrack_mono_on htr3 hfpFree1.1 hFree1Cur hcons4.1)
        (heapReach_root_mono hfpFree1.1 hFree1Cur hcons4.1 hcs3)
        (liveExprIn_of_reach_mem hcons4.1 (List.mem_cons_of_mem _ List.mem_cons_self) hdST3)
        (liveExprIn_of_reach_mem hcons4.1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdRawTt3)
        (fun h => by cases h) (fun _ => rfl)
        (fun _ => ⟨sE, liveExprIn_mono_on hbag4.1 hfp1.1 hS1s hdS1⟩) (fun h => by cases h)
        hbag4 hmE1 fun hc => by cases hc)
    fun hnt0 => ?_
  have hdenNt := hnt hnt0; have hbag2 := hbag2Ok hnt0
  ecallU hext hl.dec_scalar_ok H2 FrC ΔC lps k m2' _ hm2' fun _ m3' hm3' => ?_
  let S2 := HeapReach H2 (fun p => Sc p ∨ p = ntRaw)
  have hfpS2 : LiveFootprint H2 S2 :=
    liveFootprint_reach (hl.inv_noDangling hm3') fun p hp =>
      hp.elim (hfpSc2.2 p) (· ▸ liveExprIn_liveObjAtH hdenNt)
  have hScS2 : ∀ p, Sc p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1S2 : ∀ p, S1 p → S2 p := fun p hp => hScS2 p (hS1Sc p hp)
  have hbagS : FreshOwnedBagH H1 H2 S1 ([s] ++ (ptrs ++ [ntRaw, cur, sTy, rawTt])) :=
    freshOwnedBagH_perm (by
      have h1 : (ntRaw :: (ptrs ++ [s, cur, sTy, rawTt])).Perm
          (s :: ntRaw :: (ptrs ++ [cur, sTy, rawTt])) := by
        have hA : (ptrs ++ [s, cur, sTy, rawTt]).Perm (s :: (ptrs ++ [cur, sTy, rawTt])) := by simp
        exact (List.Perm.cons ntRaw hA).trans (List.Perm.swap _ _ _)
      have h2 : (ntRaw :: (ptrs ++ [cur, sTy, rawTt])).Perm (ptrs ++ [ntRaw, cur, sTy, rawTt]) := by
        simpa [List.append_assoc] using
          (List.perm_middle (l₁ := ptrs) (a := ntRaw) (l₂ := [cur, sTy, rawTt])).symm
      exact h1.trans (.cons s h2)) hbag2
  have hOwnS2 : ∀ y ∈ ptrs ++ [ntRaw, cur, sTy, rawTt], S2 y := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact hScS2 y (TwoZoneReach.root (Or.inr ⟨y,
        List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩))
    · rcases List.mem_cons.mp h2 with hyEq | h3
      · rw [hyEq]; exact TwoZoneReach.root (Or.inr rfl)
      · rcases List.mem_cons.mp h3 with hyEq | h4
        · rw [hyEq]; exact hScS2 cur hScCur
        · exact hScS2 y (TwoZoneReach.root (Or.inr ⟨y,
            List.mem_cons_of_mem _ (List.mem_append_right _ h4), rfl⟩))
  have hdS2 := liveExprIn_mono_on hbag2.1 hfp1.1 hS1s hdS1
  have hdenM2 : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn H2 ptrs[j] ((fids.map LkExpr.fvar)[j]'(by omega)) := fun j hj =>
    liveExprIn_mono_on hcons2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hj)), rfl⟩)) (hdenM j hj)
  have hSafeS : LkHandlesSafe H2 S2 [s] := by
    have hEqSc2 := heapReach_eq_of_leOn hfpSc hcons2.1 (fun _ => Iff.rfl)
    have hEqS2 : ∀ p, S2 p ↔ HeapReach H2
        (fun q => S1 q ∨ ∃ y ∈ ntRaw :: cur :: (ptrs ++ [sTy, rawTt]), q = y) p := fun p => by
      refine (heapReach_union_eq (H := H2) (B := fun q => q = ntRaw) hEqSc2 p).trans ?_
      have hR : (fun q => (S1 q ∨ ∃ y ∈ cur :: (ptrs ++ [sTy, rawTt]), q = y) ∨ q = ntRaw) =
          (fun q => S1 q ∨ ∃ y ∈ ntRaw :: cur :: (ptrs ++ [sTy, rawTt]), q = y) :=
        funext fun q => propext
          ⟨fun h => h.elim (fun h1 => h1.elim Or.inl fun ⟨y, hy, hq⟩ =>
              Or.inr ⟨y, List.mem_cons_of_mem _ hy, hq⟩)
            fun hq => Or.inr ⟨ntRaw, List.mem_cons_self, hq⟩,
           fun h => h.elim (fun hS => Or.inl (Or.inl hS)) fun ⟨y, hy, hq⟩ =>
             (List.mem_cons.mp hy).elim (fun h1 => Or.inr (hq.trans h1))
               fun h2 => Or.inl (Or.inr ⟨y, h2, hq⟩)⟩
      rw [hR]
    exact freshOwnedBagH_to_handlesSafe (consumed := [s])
      (rest := ptrs ++ [ntRaw, cur, sTy, rawTt]) (rest' := ntRaw :: cur :: (ptrs ++ [sTy, rawTt]))
      hfp1 (hl.inv_noDangling hm3')
      (fun x => by simp [List.count_append, List.count_cons]; omega)
      (fun y hy => hfpS2.2 y (by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hScS2 y (TwoZoneReach.root (Or.inr ⟨y, hy1, rfl⟩))))
      hEqS2 hbagS
  ecallU hext hl.mkAppSlice_ok H2 S2 Fr FrC ΔC lps k s sE fd fc fs ptrs (fids.map LkExpr.fvar)
    m3' _ hof hm3' hfpS2 hdS2 hfs hlenM hdenM2 hSafeS fun nsRaw H3 m4' hcons3 hm4' hns => ?_
  have ⟨hbag3Drop, hbag3Ok⟩ := freshOwnedBagH_consuming hS1S2 hOwnS2 hbagS hcons3
  have hfpS3 := liveFootprint_mono_on hfpS2 hcons3.1
  have hleC3 : LkHeapLeOn Sc Hc H3 := LkHeapLeOn.trans hcons2.1 (LkHeapLeOn.anti hScS2 hcons3.1)
  refine fAdoptExprCastB hext hl hm4' hfpS3
    (fun ec H4 mE hbr34 hmE => by
      have hbr24 := LkHeapLeOn.trans hcons3.1 hbr34.1
      have hfpS4 := liveFootprint_mono_on hfpS2 hbr24
      have hbag4 := freshOwnedBagH_comp_borrow hS1S2 hOwnS2 hbag3Drop hbr34
      have hleC4 := LkHeapLeOn.trans hcons2.1 (LkHeapLeOn.anti hScS2 hbr24)
      have hleSave4 := heapLeOn_save_of_cur hfpSave hleSave hcurSh hS1Sc hScCur hfpSc.1 hleC4
      have htr4 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleC4
      have hcs4 := heapReach_root_mono hfpSc.1 hScCur hleC4 hcurSh
      have hdenNt4 := liveExprIn_mono_on hbr24 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdenNt
      have hdST4 := liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST
      have hdRawTt4 := liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
        List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt
      have hfp14 := liveFootprint_mono_on hfp1 hbag4.1
      let Sfree2 := HeapReach H4 (fun p => S1 p ∨ ∃ y ∈ [cur, ntRaw, sTy, rawTt], p = y)
      have hfpFree2 : LiveFootprint H4 Sfree2 :=
        liveFootprint_reach (hl.inv_noDangling hmE) fun p hp =>
          hp.elim (hfp14.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htr4
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hdenNt4
              · rcases List.mem_cons.mp h2 with h | h3
                · rw [h]; exact liveExprIn_liveObjAtH hdST4
                · rw [List.mem_singleton.mp h3]; exact liveExprIn_liveObjAtH hdRawTt4
      have hSafePtrs2 : LkHandlesSafe H4 Sfree2 ptrs :=
        freshOwnedBagH_to_handlesSafe (consumed := ptrs) (rest := [ntRaw, cur, sTy, rawTt])
          (rest' := [cur, ntRaw, sTy, rawTt]) hfp1 (hl.inv_noDangling hmE)
          (fun x => by simp [List.count_cons]; omega)
          (fun y hy => hfpFree2.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
          (fun _ => Iff.rfl) hbag4
      ecallU hext hl.objVecFree_ok H4 Sfree2 Fr FrC ΔC lps k fd fc fs ptrs mE _ hof hfs hfpFree2
        (fun j hj => hfpS4.2 _ (hOwnS2 _ (List.mem_append_left _ (List.getElem_mem hj))))
        hSafePtrs2 hmE fun H5 mE1 hcons5 hmE1 => ?_
      have hFree2Cur : Sfree2 cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
      have hbag5 := (freshOwnedBagH_consuming
        (fun p hp => TwoZoneReach.root (Or.inl hp))
        (fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root
              (Or.inr ⟨ntRaw, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
          · rcases List.mem_cons.mp h1 with h | h2
            · rw [h]; exact hFree2Cur
            · exact TwoZoneReach.root (Or.inr ⟨y,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2), rfl⟩))
        hbag4 hcons5).1
      exact hClean H5 cur sTy ntRaw 1#64 ΔC sTyE false true (false, false, ec, ()) mE1 hpush
        (heapLeOn_save_of_cur (S2 := Sfree2) hfpSave hleSave4 hcs4
          (fun _ hp => TwoZoneReach.root (Or.inl hp))
          hFree2Cur hfpFree2.1 hcons5.1)
        (lctxHeadTrack_mono_on htr4 hfpFree2.1 hFree2Cur hcons5.1)
        (heapReach_root_mono hfpFree2.1 hFree2Cur hcons5.1 hcs4)
        (liveExprIn_of_reach_mem hcons5.1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdST4)
        (liveExprIn_of_reach_mem hcons5.1 (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdRawTt4)
        (fun _ => rfl) (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨_, liveExprIn_of_reach_mem hcons5.1
          (List.mem_cons_of_mem _ List.mem_cons_self) hdenNt4⟩)
        hbag5 hmE1 fun hc => by cases hc)
    fun hns0 => ?_
  have hdenNs := hns hns0; have hbag3 := hbag3Ok hns0
  ecallU hext hl.dec_scalar_ok H3 FrC ΔC lps k m4' _ hm4' fun _ m5' hm5' => ?_
  have hleSave3 := heapLeOn_save_of_cur hfpSave hleSave hcurSh hS1Sc hScCur hfpSc.1 hleC3
  have htr3 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleC3
  have hcs3 := heapReach_root_mono hfpSc.1 hScCur hleC3 hcurSh
  have hdenNt3 := liveExprIn_mono_on hcons3.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdenNt
  have hdST3 := liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST
  have hdRawTt3 := liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    rfl⟩)) hdRawTt
  have hfp13 := liveFootprint_mono_on hfp1 hbag3.1
  let Sfree3 := HeapReach H3 (fun p => S1 p ∨ ∃ y ∈ [cur, nsRaw, ntRaw, sTy, rawTt], p = y)
  have hfpFree3 : LiveFootprint H3 Sfree3 :=
    liveFootprint_reach (hl.inv_noDangling hm5') fun p hp =>
      hp.elim (hfp13.2 p) fun ⟨y, hy, hpy⟩ => by
        rw [hpy]; rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact lctxHeadTrack_live htr3
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact liveExprIn_liveObjAtH hdenNs
          · rcases List.mem_cons.mp h2 with h | h3
            · rw [h]; exact liveExprIn_liveObjAtH hdenNt3
            · rcases List.mem_cons.mp h3 with h | h4
              · rw [h]; exact liveExprIn_liveObjAtH hdST3
              · rw [List.mem_singleton.mp h4]; exact liveExprIn_liveObjAtH hdRawTt3
  have hbag3P : FreshOwnedBagH H1 H3 S1 (ptrs ++ [nsRaw, ntRaw, cur, sTy, rawTt]) :=
    freshOwnedBagH_perm (by
      simpa [List.append_assoc] using
        (List.perm_middle (l₁ := ptrs) (a := nsRaw) (l₂ := [ntRaw, cur, sTy, rawTt])).symm) hbag3
  have hSafePtrs3 : LkHandlesSafe H3 Sfree3 ptrs :=
    freshOwnedBagH_to_handlesSafe (consumed := ptrs) (rest := [nsRaw, ntRaw, cur, sTy, rawTt])
      (rest' := [cur, nsRaw, ntRaw, sTy, rawTt]) hfp1 (hl.inv_noDangling hm5')
      (fun x => by simp [List.count_cons]; omega)
      (fun y hy => hfpFree3.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
      (fun _ => Iff.rfl) hbag3P
  ecallU hext hl.objVecFree_ok H3 Sfree3 Fr FrC ΔC lps k fd fc fs ptrs m5' _ hof hfs hfpFree3
    (fun j hj => hfpS3.2 _ (hOwnS2 _ (List.mem_append_left _ (List.getElem_mem hj))))
    hSafePtrs3 hm5' fun H4 m6' hcons4 hm6' => ?_
  have hFree3Cur : Sfree3 cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
  have hbag4 := (freshOwnedBagH_consuming
    (fun p hp => TwoZoneReach.root (Or.inl hp))
    (fun y hy => by
      rcases List.mem_cons.mp hy with hyEq | hy1
      · rw [hyEq]; exact TwoZoneReach.root
          (Or.inr ⟨nsRaw, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      · rcases List.mem_cons.mp hy1 with hyEq | hy2
        · rw [hyEq]; exact TwoZoneReach.root (Or.inr ⟨ntRaw,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)
        · rcases List.mem_cons.mp hy2 with hyEq | hy3
          · rw [hyEq]; exact hFree3Cur
          · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy3)), rfl⟩))
    hbag3P hcons4).1
  have hnsApp : (fids.map LkExpr.fvar).foldl .app sE =
      (sArgs ++ fids.map LkExpr.fvar).foldl .app (.const ctorNmN ls) := by
    rw [hsEq, List.foldl_append]
  exact hPost H4 cur sTy ntRaw nsRaw ΔC sTyE _ _ (sArgs ++ fids.map LkExpr.fvar) _ _ sTy' m6' hpush
    (heapLeOn_save_of_cur (S2 := Sfree3) hfpSave hleSave3 hcs3
      (fun _ hp => TwoZoneReach.root (Or.inl hp))
      hFree3Cur hfpFree3.1 hcons4.1)
    (lctxHeadTrack_mono_on htr3 hfpFree3.1 hFree3Cur hcons4.1)
    (heapReach_root_mono hfpFree3.1 hFree3Cur hcons4.1 hcs3)
    hbag4 hm6'
    (liveExprIn_of_reach_mem hcons4.1 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdST3)
    (liveExprIn_of_reach_mem hcons4.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hdRawTt3)
    (liveExprIn_of_reach_mem hcons4.1
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdenNt3)
    (lkExprLC_foldl_fvars_c hlcT fids) htrTC
    (liveExprIn_of_reach_mem hcons4.1 (List.mem_cons_of_mem _ List.mem_cons_self) hdenNs)
    (lkExprLC_foldl_fvars_c hlcS fids) htrSC hnsApp (by simp; omega) hTT hST kBack

private theorem lctxSaveStep_reach_s {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {Hsave H H' : LkHeapMap} {S1 : BitVec 64 → Prop}
    {Δ : VLCtx} {lps : List LkName} {sh cur : BitVec 64} {ys : List (BitVec 64)}
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H)
    (htr : LctxHeadTrack invH tc H Δ lps cur) (hcs : HeapReach H (fun p => p = cur) sh)
    (hmem : cur ∈ ys)
    (hle : LkHeapLeOn (HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y)) H H') :
    LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H' ∧
    LctxHeadTrack invH tc H' Δ lps cur ∧ HeapReach H' (fun p => p = cur) sh :=
  let hIn : HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y) cur :=
    TwoZoneReach.root (Or.inr ⟨cur, hmem, rfl⟩)
  ⟨heapLeOn_save_of_cur (S2 := HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y))
      hfpSave hleSave hcs (fun _ hp => TwoZoneReach.root (Or.inl hp)) hIn
      (heapClosed_reach H _) hle,
   lctxHeadTrack_mono_on htr (heapClosed_reach H _) hIn hle,
   heapReach_root_mono (heapClosed_reach H _) hIn hle hcs⟩

private theorem tryEtaStruct_piStep_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H1 Hsave Hc : LkHeapMap} {S1 : BitVec 64 → Prop} {Fr FrC : Frame} {k rem' : Nat}
    {Δ ΔC : VLCtx} {lps : List LkName} {sh sn cur indNm nparams rawTt t s sTy fd fs fc : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {cvV : LkConstructorVal}
    {tE sE tTyE sTyE : LkExpr} {sArgs : List LkExpr} {t' s' A sTy' : VExpr} {wC : VLevel}
    {mP : Mem 64} {Q : Post tExpB}
    (hfp1 : LiveFootprint H1 S1) (hS1t : S1 t) (hS1s : S1 s)
    (hdT1 : LiveExprIn H1 t tE) (hdS1 : LiveExprIn H1 s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (har : lkPiArity sTyE = rem' + 1)
    (hof : objVecFrameF fops Fr fd fc ptrs FrC) (hfs : fs.toNat = ptrs.length)
    (hlen : ptrs.length = fids.length)
    (hdenF : ∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hc ptrs[j] (.fvar (fids[j]'(by omega))))
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hc)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hcurSh : HeapReach Hc (fun p => p = cur) sh)
    (hbagC : FreshOwnedBagH H1 Hc S1 (ptrs ++ [t, s, cur, sTy, rawTt]))
    (hmP : invH Hc FrC ΔC lps k mP)
    (hdST : LiveExprIn Hc sTy sTyE) (hdRawTt : LiveExprIn Hc rawTt tTyE)
    (hlcST : lkExprLC sTyE) (htrST : TrExprS env lkenv lps ΔC sTyE sTy')
    (hSTSort : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sTy' (.sort wC))
    (htrTC : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app tE)
      (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)))
    (htrSC : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app sE)
      (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)))
    (hTT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy')
    (hST : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy')
    (hsum : sArgs.length + fids.length + (rem' + 1) = cvV.numParams + cvV.numFields)
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
        (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0))
        (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hClean : ∀ Hx curX sTy0 oT oS Δ0 (sTy0E : LkExpr) (oTs oSs : Bool) (res : Tup Val tExpB) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) →
      LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      LiveExprIn Hx sTy0 sTy0E → LiveExprIn Hx rawTt tTyE →
      (oSs = true → oS = 1#64) → (oTs = true → oT = 1#64) →
      (oSs = false → ∃ eS, LiveExprIn Hx oS eS) →
      (oTs = false → ∃ eT, LiveExprIn Hx oT eT) →
      FreshOwnedBagH H1 Hx S1
        ((if oSs then [] else [oS]) ++ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt]) →
      invH Hx Fr Δ0 lps k m0 →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTy0 oT oS Q res m0)
    (ih : ∀ (Hn : LkHeapMap) (curN sTy fd fs fc : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (FrN : Frame) (ΔN : VLCtx)
        (sTyE : LkExpr) (sTy' : VExpr) (wN : VLevel) (mN : Mem 64),
      lkPiArity sTyE = rem' →
      objVecFrameF fops Fr fd fc ptrs FrN → fs.toNat = ptrs.length →
      ∀ (hlen : ptrs.length = fids.length),
      (∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hn ptrs[j] (.fvar (fids[j]'(by omega)))) →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔN) →
      LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave Hn →
      LctxHeadTrack invH tc Hn ΔN lps curN →
      HeapReach Hn (fun p => p = curN) sh →
      FreshOwnedBagH H1 Hn S1 (ptrs ++ [t, s, curN, sTy, rawTt]) →
      invH Hn FrN ΔN lps k mN → LiveExprIn Hn sTy sTyE → LiveExprIn Hn rawTt tTyE →
      lkExprLC sTyE → TrExprS env lkenv lps ΔN sTyE sTy' →
      HasTypeCastB InBound bud env oc lps.length v ΔN.toVCtx sTy' (.sort wN) →
      TrExprS env lkenv lps ΔN ((fids.map LkExpr.fvar).foldl .app tE)
        (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
      TrExprS env lkenv lps ΔN ((fids.map LkExpr.fvar).foldl .app sE)
        (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
      HasTypeCastB InBound bud env oc lps.length v ΔN.toVCtx
        (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
      HasTypeCastB InBound bud env oc lps.length v ΔN.toVCtx
        (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
      sArgs.length + fids.length + rem' = cvV.numParams + cvV.numFields →
      (IsDefEqCastB InBound bud env oc lps.length v ΔN.toVCtx
          (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0))
          (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q (rem' + 1)
        sTy fd fs fc mN) :
    leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q (rem' + 2)
      sTy fd fs fc mP := by
  let Ssave := HeapReach Hsave (fun p => S1 p ∨ p = sh)
  have hfp1C := liveFootprint_mono_on hfp1 hbagC.1
  have hptrsLive : ∀ p ∈ ptrs, LkLiveObjAtH Hc p := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp; exact liveExprIn_liveObjAtH (hdenF j hj)
  let Sc := HeapReach Hc (fun p => S1 p ∨ ∃ y ∈ cur :: (ptrs ++ [sTy, rawTt]), p = y)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
      hp.elim (hfp1C.2 p) fun ⟨y, hy, hpy⟩ => by
        rw [hpy]; rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact lctxHeadTrack_live htrCur
        · rcases List.mem_append.mp hy1 with h1 | h2
          · exact hptrsLive y h1
          · rcases List.mem_cons.mp h2 with hyEq | h3
            · rw [hyEq]; exact liveExprIn_liveObjAtH hdST
            · rw [List.mem_singleton.mp h3]; exact liveExprIn_liveObjAtH hdRawTt
  have hS1Sc : ∀ p, S1 p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
  have hOwnSc : ∀ y ∈ ptrs ++ [t, s, cur, sTy, rawTt], Sc y := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩)
    · rcases List.mem_cons.mp h2 with hyEq | h3
      · rw [hyEq]; exact hS1Sc t hS1t
      · rcases List.mem_cons.mp h3 with hyEq | h4
        · rw [hyEq]; exact hS1Sc s hS1s
        · rcases List.mem_cons.mp h4 with hyEq | h5
          · rw [hyEq]; exact hScCur
          · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _
              (List.mem_append_right _ h5), rfl⟩)
  dsimp only [leanTcEtaStructPiLoop]
  have hsPi : ∃ bnE bdE bbE biE, sTyE = .forallE bnE bdE bbE biE := by
    cases sTyE <;> simp [lkPiArity] at har; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPi
  have harB : lkPiArity bbE = rem' := by dsimp [lkPiArity] at har; omega
  ecallU hext hl.tag_expr_ok Hc FrC ΔC lps k sTy _ mP _ hmP hdST fun m1' hm1' => ?_
  dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
  cases htrST with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
  obtain ⟨uD, hBuD, hDomT⟩ := hm.metaCast.pi_inv hSTSort
  obtain ⟨wCod, _, hCodT⟩ := hm.metaCast.pi_inv_cod hSTSort
  obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
    dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcST; exact hlcST)
  have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
  have hfreeErr : ∀ Hx curX FrX ΔX dX sX cX (xs : List (BitVec 64)) ec mX,
      objVecFrameF fops Fr dX cX xs FrX → sX.toNat = xs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔX) →
      LkHeapLeOn Ssave Hsave Hx →
      LctxHeadTrack invH tc Hx ΔX lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      FreshOwnedBagH H1 Hx S1 (xs ++ [t, s, curX, sTy, rawTt]) →
      (∀ p ∈ xs, LkLiveObjAtH Hx p) →
      LiveExprIn Hx sTy (.forallE bnE bdE bbE biE) → LiveExprIn Hx rawTt tTyE →
      invH Hx FrX ΔX lps k mX →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, dX, sX, ())
        (leanTcEtaStructClean Γc rt tc sh sn rawTt sTy t s Q (false, false, ec, ())) mX :=
    fun Hx curX FrX ΔX dX sX cX xs ec mX hofX hsX hpushX hleX htrX hcsX hbagX hxsL hstX hrtX
        hmX => by
      have hfp1X := liveFootprint_mono_on hfp1 hbagX.1
      let Sx := HeapReach Hx (fun p => S1 p ∨ ∃ y ∈ [curX, sTy, rawTt], p = y)
      have hfpSx : LiveFootprint Hx Sx :=
        liveFootprint_reach (hl.inv_noDangling hmX) fun p hp =>
          hp.elim (hfp1X.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htrX
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hstX
              · rw [List.mem_singleton.mp h2]; exact liveExprIn_liveObjAtH hrtX
      have hSafeXs : LkHandlesSafe Hx Sx xs :=
        freshOwnedBagH_to_handlesSafe (consumed := xs) (rest := [t, s, curX, sTy, rawTt])
          (rest' := [curX, sTy, rawTt]) hfp1 (hl.inv_noDangling hmX)
          (fun x => by simp [List.count_cons]; omega)
          (fun y hy => hfpSx.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
          (fun _ => Iff.rfl) hbagX
      ecallU hext hl.objVecFree_ok Hx Sx Fr FrX ΔX lps k dX cX sX xs mX _ hofX hsX hfpSx
        (fun j hj => hxsL _ (List.getElem_mem hj)) hSafeXs hmX fun H2 mE1 hcons2 hmE1 => ?_
      have hSxCurX : Sx curX := TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)
      have hbag2 :=
        (freshOwnedBagH_consuming (fun p hp => TwoZoneReach.root (Or.inl hp))
        (fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inl hS1t)
          · rcases List.mem_cons.mp h1 with h | h2
            · rw [h]; exact TwoZoneReach.root (Or.inl hS1s)
            · exact TwoZoneReach.root (Or.inr ⟨y, h2, rfl⟩)) hbagX hcons2).1
      have hbag2' : FreshOwnedBagH H1 H2 S1 [s, t, curX, sTy, rawTt] :=
        freshOwnedBagH_perm (List.Perm.swap _ _ _) hbag2
      exact hClean H2 curX sTy t s ΔX _ false false (false, false, ec, ()) mE1 hpushX
        (heapLeOn_save_of_cur (S2 := Sx) hfpSave hleX hcsX
          (fun _ hp => TwoZoneReach.root (Or.inl hp))
          hSxCurX hfpSx.1 hcons2.1)
        (lctxHeadTrack_mono_on htrX hfpSx.1 hSxCurX hcons2.1)
        (heapReach_root_mono hfpSx.1 hSxCurX hcons2.1 hcsX)
        (liveExprIn_of_reach_mem hcons2.1 (List.mem_cons_of_mem _ List.mem_cons_self) hstX)
        (liveExprIn_of_reach_mem hcons2.1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hrtX)
        (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨sE, liveExprIn_mono_on hbag2'.1 hfp1.1 hS1s hdS1⟩)
        (fun _ => ⟨tE, liveExprIn_mono_on hbag2'.1 hfp1.1 hS1t hdT1⟩)
        hbag2' hmE1 fun hc => by cases hc
  ecallU hext hl.ctorGet_ok Hc FrC ΔC lps k sTy _ 0#32 m1' _ hm1' hdST (Or.inl rfl)
    fun bn m2' hm2' _ _ _ _ _ _ hbn _ _ _ _ => ?_
  ecallU hext hl.ctorGet_ok Hc FrC ΔC lps k sTy _ 1#32 m2' _ hm2' hdST (Or.inr (Or.inl rfl))
    fun bd m3' hm3' _ _ _ _ _ _ _ hbd _ _ _ => ?_
  ecallU hext hl.binderInfo_ok Hc FrC ΔC lps k sTy _ m3' _ hm3' hdST trivial
    fun bi m4' hm4' _ _ => ?_
  ecallU hext hl.mkCdeclFresh_ok Hc Sc FrC ΔC lps k cur bn bnE bd bi bdE domV uD m4' _ hm4'
    (lctxHeadTrack_cell hl hm4' htrCur) hfpSc hScCur
    (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hBuD hDomT
    fun xRaw H2 m5' hbrC2 hfv => ?_
  have hfpSc2 := liveFootprint_mono_on hfpSc hbrC2.1
  rcases hfv with ⟨rfl, hm5'⟩ | ⟨hx0, hfrX, cur', Rcur', fid, hcellCur', hliveCur', hreachCur',
      hfreshCur', hExtCur', hfresh, hdenX, hm5'⟩
  · refine fAdoptExprCastB hext hl hm5' hfpSc2
      (fun ec H3 mE hbr23 hmE => by
        have hbrC3 := borrowStepH_trans hbrC2 hbr23
        have hfpSc3 := liveFootprint_mono_on hfpSc hbrC3.1
        exact hfreeErr H3 cur FrC ΔC fd fs fc ptrs ec mE hof hfs hpush
          (heapLeOn_save_of_cur hfpSave hleSave hcurSh hS1Sc hScCur hfpSc.1 hbrC3.1)
          (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC3.1)
          (heapReach_root_mono hfpSc.1 hScCur hbrC3.1 hcurSh)
          (freshOwnedBagH_comp_borrow hS1Sc hOwnSc hbagC hbrC3)
          (fun p hp => hfpSc3.2 p (TwoZoneReach.root (Or.inr ⟨p,
            List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩)))
          (liveExprIn_mono_on hbrC3.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
          (liveExprIn_mono_on hbrC3.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt) hmE)
      fun hc => absurd rfl hc
  · let ΔNext := ΔC.pushLam (some fid) domV
    have hpushN : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔNext :=
      let ⟨lf, ld, hp⟩ := hpush; ⟨lf ++ [fid], ld ++ [domV], .snoc hp hfresh⟩
    have hbag2 : FreshOwnedBagH H1 H2 S1 (xRaw :: (ptrs ++ [t, s, cur', sTy, rawTt])) := by
      simpa [List.append_assoc] using
        freshOwnedBagH_push_lctx_mid (l1 := ptrs ++ [t, s]) (l2 := [sTy, rawTt]) hS1Sc
          (fun y hy => hOwnSc y (by simpa [List.append_assoc] using hy))
          (by simpa [List.append_assoc] using hbagC) hfrX hfreshCur' hExtCur'
    have htr2 := lctxHeadTrack_init hm5' hcellCur' hliveCur'
    have hcs2 : HeapReach H2 (fun p => p = cur') sh :=
      heapReach_root_trans hreachCur' (heapReach_root_mono hfpSc.1 hScCur hbrC2.1 hcurSh)
    have hleSave2 := heapLeOn_save_of_cur hfpSave hleSave hcurSh hS1Sc hScCur hfpSc.1 hbrC2.1
    dsimp only [mAdoptExpr]; rw [ite_eq_right hx0]
    have hlive2 : ∀ y ∈ ptrs ++ [t, s, cur', sTy, rawTt], LkLiveObjAtH H2 y := fun y hy => by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hfpSc2.2 y (TwoZoneReach.root (Or.inr ⟨y,
          List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩))
      · rcases List.mem_cons.mp h2 with hyEq | h3
        · rw [hyEq]; exact hfpSc2.2 t (hS1Sc t hS1t)
        · rcases List.mem_cons.mp h3 with hyEq | h4
          · rw [hyEq]; exact hfpSc2.2 s (hS1Sc s hS1s)
          · rcases List.mem_cons.mp h4 with hyEq | h5
            · rw [hyEq]; exact hliveCur'
            · exact hfpSc2.2 y (TwoZoneReach.root (Or.inr ⟨y,
                List.mem_cons_of_mem _ (List.mem_append_right _ h5), rfl⟩))
    refine fObjVecPushCastB hext hl hfp1 hof hfs hbag2 hlive2 hm5'
      (fun fd' fs' fc' Fr' H3 mP' hof' hfs' hle23 hbag3 hmP' => by
        rw [ite_eq_left rfl]
        have hfp12 := liveFootprint_mono_on hfp1 hbag2.1
        have hfp13 := liveFootprint_mono_on hfp1 hbag3.1
        have hlive3 : ∀ y ∈ ptrs ++ [t, s, cur', sTy, rawTt], LkLiveObjAtH H3 y :=
          fun y hy => liveObj_of_reach_mem hfp12 (hl.inv_noDangling hm5') hlive2 hle23 hy
        let S3 := HeapReach H3 (fun p => S1 p ∨ ∃ y ∈ ptrs ++ [t, s, cur', sTy, rawTt], p = y)
        have hfpS3 : LiveFootprint H3 S3 :=
          liveFootprint_reach (hl.inv_noDangling hmP') fun p hp =>
            hp.elim (hfp13.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hlive3 y hy
        have hCur2Mem : cur' ∈ ptrs ++ [t, s, cur', sTy, rawTt] :=
          List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨hleSave3, htr3, hcs3⟩ :=
          lctxSaveStep_reach_s hfpSave hleSave2 htr2 hcs2 hCur2Mem hle23
        refine fFailCastB hext hl hmP' hfpS3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H4 mP1 hbr34 hmP1 => ?_
        have hbag4 := freshOwnedBagH_comp_borrow (fun _ h => TwoZoneReach.root (Or.inl h))
          (fun y hy => TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hbag3 hbr34
        have hfpS4 := liveFootprint_mono_on hfpS3 hbr34.1
        obtain ⟨hleSave4, htr4, hcs4⟩ :=
          lctxSaveStep_reach_s hfpSave hleSave3 htr3 hcs3 hCur2Mem hbr34.1
        have hst3 := liveExprIn_of_reach_mem hle23
          (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (liveExprIn_mono_on hbrC2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
        have hrt3 := liveExprIn_of_reach_mem hle23
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          (liveExprIn_mono_on hbrC2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt)
        exact hfreeErr H4 cur' Fr' ΔNext fd' fs' fc' ptrs ec mP1 hof' hfs' hpushN hleSave4 htr4 hcs4
          hbag4
          (fun p hp => hfpS4.2 p (TwoZoneReach.root (Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩)))
          (liveExprIn_mono_on hbr34.1 hfpS3.1 (TwoZoneReach.root (Or.inr ⟨sTy,
            List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl⟩)) hst3)
          (liveExprIn_mono_on hbr34.1 hfpS3.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), rfl⟩)) hrt3)
          hmP1)
      fun fd' fs' fc' Fr' mP' hof' hfs' hmP' => ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    have hdST2 := liveExprIn_mono_on hbrC2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST
    ecallU hext hl.ctorGet_ok H2 Fr' ΔNext lps k sTy _ 2#32 mP' _ hmP' hdST2
      (Or.inr (Or.inr rfl)) fun bb mP1 hmP1 _ _ _ _ _ _ _ _ hbb _ _ => ?_
    have hfitP := objVecFrameF_fit hof'
    have hfsSub : (fs' - 1#64).toNat = ptrs.length := by
      rw [BitVec.toNat_sub, hfs', show (1#64 : BitVec 64).toNat = 1 from rfl]
      have : ptrs.length + 1 < 2 ^ 64 := by simp at hfitP; omega
      omega
    refine fRd64FromObjVecCastB hl hof' hmP1 (by simp [hfsSub]) hfitP ?_
    have hlastX : (ptrs ++ [xRaw])[(fs' - 1#64).toNat]'(by simp [hfsSub]) = xRaw := by simp [hfsSub]
    rw [hlastX]
    let S2 := HeapReach H2 (fun p => Sc p ∨ p = xRaw ∨ p = cur')
    have hfpS2 : LiveFootprint H2 S2 :=
      liveFootprint_reach (hl.inv_noDangling hmP1) fun p hp =>
        hp.elim (hfpSc2.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdenX) (· ▸ hliveCur')
    have hScS2 : ∀ p, Sc p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hS1S2 : ∀ p, S1 p → S2 p := fun p hp => hScS2 p (hS1Sc p hp)
    have hS2Cur' : S2 cur' := TwoZoneReach.root (Or.inr (Or.inr rfl))
    have hbag2P : FreshOwnedBagH H1 H2 S1 ((ptrs ++ [xRaw]) ++ [t, s, cur', sTy, rawTt]) :=
      freshOwnedBagH_perm (by
        simpa [List.append_assoc] using
          (List.perm_middle (l₁ := ptrs) (a := xRaw) (l₂ := [t, s, cur', sTy, rawTt])).symm) hbag2
    have hOwnS2 : ∀ y ∈ (ptrs ++ [xRaw]) ++ [t, s, cur', sTy, rawTt], S2 y := fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (h1 | h2) | h3
      · exact hScS2 y (hOwnSc y (List.mem_append_left _ h1))
      · rw [List.mem_singleton.mp h2]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
      · rcases List.mem_cons.mp h3 with hyEq | h4
        · rw [hyEq]; exact hS1S2 t hS1t
        · rcases List.mem_cons.mp h4 with hyEq | h5
          · rw [hyEq]; exact hS1S2 s hS1s
          · rcases List.mem_cons.mp h5 with hyEq | h6
            · rw [hyEq]; exact hS2Cur'
            · exact hScS2 y (TwoZoneReach.root (Or.inr ⟨y,
                List.mem_cons_of_mem _ (List.mem_append_right _ h6), rfl⟩))
    ecallU hext hl.inst1_ok H2 S2 Fr' ΔNext lps k bb xRaw bbE (.fvar fid) mP1 _ hmP1 hfpS2
      (hbb rfl _ _ _ _ rfl) hdenX fun nxtRaw H3 mP2 hbr23 hmP2 hnxt => ?_
    have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
    have hleC3 : LkHeapLeOn Sc Hc H3 := LkHeapLeOn.trans hbrC2.1 (LkHeapLeOn.anti hScS2 hbr23.1)
    refine fAdoptExprCastB hext hl hmP2 hfpS3
      (fun ec H4 mE hbr34 hmE => by
        have hbr24 := borrowStepH_trans hbr23 hbr34
        have hleC4 := LkHeapLeOn.trans hbrC2.1 (LkHeapLeOn.anti hScS2 hbr24.1)
        have hfpS4 := liveFootprint_mono_on hfpS2 hbr24.1
        exact hfreeErr H4 cur' Fr' ΔNext fd' fs' fc' (ptrs ++ [xRaw]) ec mE hof' (by simp [hfs'])
          hpushN
          (heapLeOn_save_of_cur hfpSave hleSave2 hcs2 hS1S2 hS2Cur' hfpS2.1 hbr24.1)
          (lctxHeadTrack_mono_on htr2 hfpS2.1 hS2Cur' hbr24.1)
          (heapReach_root_mono hfpS2.1 hS2Cur' hbr24.1 hcs2)
          (freshOwnedBagH_comp_borrow hS1S2 hOwnS2 hbag2P hbr24)
          (fun p hp => hfpS4.2 p (hOwnS2 p (List.mem_append_left _ hp)))
          (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨sTy,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
          (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt) hmE)
      fun hnxt0 => ?_
    obtain ⟨hfrNxt, hdenNxt⟩ := hnxt hnxt0
    have hbag3 := freshOwnedBagH_push_fresh hS1S2 hOwnS2 hbag2P hfrNxt
    have hleSave3 := heapLeOn_save_of_cur hfpSave hleSave2 hcs2 hS1S2 hS2Cur' hfpS2.1 hbr23.1
    have htr3 := lctxHeadTrack_mono_on htr2 hfpS2.1 hS2Cur' hbr23.1
    have hcs3 := heapReach_root_mono hfpS2.1 hS2Cur' hbr23.1 hcs2
    have hbag3' :
        FreshOwnedBagH H1 H3 S1 (sTy :: ((ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw, rawTt])) :=
      freshOwnedBagH_perm (by
        have hA : (nxtRaw :: ((ptrs ++ [xRaw]) ++ [t, s, cur', sTy, rawTt])).Perm
            ((ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw, sTy, rawTt]) := by
          simpa [List.append_assoc] using (List.perm_middle
            (l₁ := (ptrs ++ [xRaw]) ++ [t, s, cur']) (a := nxtRaw) (l₂ := [sTy, rawTt])).symm
        have hB : (sTy :: ((ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw, rawTt])).Perm
            ((ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw, sTy, rawTt]) := by
          simpa [List.append_assoc] using (List.perm_middle
            (l₁ := (ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw]) (a := sTy) (l₂ := [rawTt])).symm
        exact hA.trans hB.symm) hbag3
    have hlive3 : ∀ y ∈ (ptrs ++ [xRaw]) ++ [t, s, cur', nxtRaw, rawTt], LkLiveObjAtH H3 y :=
      fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact hfpS3.2 y (hOwnS2 y (List.mem_append_left _ h1))
        · rcases List.mem_cons.mp h2 with hyEq | h3
          · rw [hyEq]; exact hfpS3.2 t (hS1S2 t hS1t)
          · rcases List.mem_cons.mp h3 with hyEq | h4
            · rw [hyEq]; exact hfpS3.2 s (hS1S2 s hS1s)
            · rcases List.mem_cons.mp h4 with hyEq | h5
              · rw [hyEq]; exact hfpS3.2 cur' hS2Cur'
              · rcases List.mem_cons.mp h5 with hyEq | h6
                · rw [hyEq]; exact liveExprIn_liveObjAtH hdenNxt
                · rw [List.mem_singleton.mp h6]
                  exact hfpS3.2 rawTt (hScS2 rawTt (TwoZoneReach.root (Or.inr ⟨rawTt,
                    List.mem_cons_of_mem _ (List.mem_append_right _
                      (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)))
    refine fDecBagHeadCastB hext hl hfp1 hbag3' hlive3 hmP2 fun H4 mP3 hle34 hbag4 hmP3 => ?_
    obtain ⟨hleSave4, htr4, hcs4⟩ := lctxSaveStep_reach_s hfpSave hleSave3 htr3 hcs3
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hle34
    have hdenNxt4 := liveExprIn_of_reach_mem hle34
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))) hdenNxt
    have hrt4 := liveExprIn_of_reach_mem hle34
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨rawTt,
        List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hdRawTt)
    have hlen' : (ptrs ++ [xRaw]).length = (fids ++ [fid]).length := by simp [hlen]
    have hdenF4 : ∀ (j : Nat) (hj : j < (ptrs ++ [xRaw]).length),
        LiveExprIn H4 (ptrs ++ [xRaw])[j] (.fvar ((fids ++ [fid])[j]'(by omega))) := by
      intro j hj
      have hle : j < ptrs.length ∨ j = ptrs.length := by simp at hj; omega
      rcases hle with hlt' | rfl
      · rw [List.getElem_append_left hlt', List.getElem_append_left (by omega)]
        exact liveExprIn_of_reach_mem hle34
          (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hlt')))
          (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hlt')), rfl⟩))
            (hdenF j hlt'))
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have h2 : (fids ++ [fid])[ptrs.length]'(by omega) = fid := by
          simp only [hlen, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        rw [h2]
        exact liveExprIn_of_reach_mem hle34
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
          (liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdenX)
    have hfl1 : (fids ++ [fid]).length = fids.length + 1 := by simp
    have htrTN : TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app tE)
        (VExpr.apps (t'.liftN (fids ++ [fid]).length 0)
          (VExpr.bvars (fids ++ [fid]).length 0)) := by
      rw [hfl1, ← vExpr_apps_bvars_step t' fids.length]
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact .app (trExprS_pushLam_of_lc hm.metaCast.closed (lkExprLC_foldl_fvars_c hlcT fids)
        (fun _ h => Option.some.inj h ▸ hfresh) htrTC)
        (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
    have htrSN : TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app sE)
        (VExpr.apps (s'.liftN (fids ++ [fid]).length 0)
          (VExpr.bvars (fids ++ [fid]).length 0)) := by
      rw [hfl1, ← vExpr_apps_bvars_step s' fids.length]
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact .app (trExprS_pushLam_of_lc hm.metaCast.closed (lkExprLC_foldl_fvars_c hlcS fids)
        (fun _ h => Option.some.inj h ▸ hfresh) htrSC)
        (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
    exact ih H4 cur' nxtRaw fd' fs' fc' (ptrs ++ [xRaw]) (fids ++ [fid]) Fr' ΔNext
      (bbE.instantiatePure 0 [.fvar fid] false) codV wCod mP3
      (by rw [lkPiArity_open_fvar]; exact harB) hof' (by simp [hfs']) hlen' hdenF4 hpushN hleSave4
      htr4 hcs4 hbag4 hmP3 hdenNxt4 hrt4 (Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb))
      (trExprS_open_fvar hfresh hbvBb htrBb) hCodT htrTN htrSN
      (by rw [hfl1, ← vExpr_apps_bvars_step t' fids.length]
          exact vExpr_app_bvar0_hasTypeCastB hm.metaCast.closed hm.curIdx_lt hTT)
      (by rw [hfl1, ← vExpr_apps_bvars_step s' fids.length]
          exact vExpr_app_bvar0_hasTypeCastB hm.metaCast.closed hm.curIdx_lt hST)
      (by simp; omega) fun heqN => by
        rw [hfl1, ← vExpr_apps_bvars_step t' fids.length,
          ← vExpr_apps_bvars_step s' fids.length] at heqN
        exact kBack (vExpr_eta_symm_step_castB hBuD hTT hST hDomT heqN)

private theorem tryEtaStruct_afterRawTt_castB {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {Pinf : LkExpr → LkExpr → Prop}
    {H H1 H2 : LkHeapMap} {S S1 : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ : VLCtx}
    {lps : List LkName} {t s cv indNm rawTt : BitVec 64}
    {ctorNmN : LkName} {cvV : LkConstructorVal} {ls : List LkLevel}
    {tE sE tTyE : LkExpr} {sArgs : List LkExpr} {t' s' A Ts tTy' : VExpr}
    {m9 : Mem 64} {Q : Post tExpB}
    (hSt : S t) (hSs : S s)
    (hfp1' : LiveFootprint H1 S1) (hSS1 : ∀ p, S p → S1 p) (hS1ind : S1 indNm) (hS1cv : S1 cv)
    (hbrH1 : BorrowStepH S H H1) (hindNm1 : LiveNameIn H1 indNm cvV.induct)
    (hsdCv1 : LiveCtorValIn H1 cv cvV)
    (hdT1 : LiveExprIn H1 t tE) (hdS1 : LiveExprIn H1 s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE) (hsEq : sE = sArgs.foldl .app (.const ctorNmN ls))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hfindS : lkenv.find? ctorNmN = some (.ctorInfo cvV))
    (hIndEta : ∃ iv, lkenv.find? cvV.induct = some (.inductInfo iv) ∧ iv.hasEta = true)
    (hnoSortS : ∀ uE, lkStripMData sE ≠ .sort uE)
    (hsTs : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts)
    (hcastBack : ∀ sTy0',
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' sTy0' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hUnder : ∀ ctorNm cv ls (args : List LkExpr) rE, sE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
      args.length < cv.numParams + cv.numFields →
      Pinf sE rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r ∧
          ∀ rE, LiveExprIn H1 r rE → Pinf xE rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m')
    (hbr12 : BorrowStepH S1 H1 H2) (hfrTt : FreshOwnedH H1 H2 S1 rawTt)
    (hm9 : invH H2 Fr Δ lps k m9) (hdTTy : LiveExprIn H2 rawTt tTyE) (hlcTTy : lkExprLC tTyE)
    (htrTTy : TrExprS env lkenv lps Δ tTyE tTy')
    (hpairTy : ∀ sTy0' us0, InBound (us0.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sTy0' (.sort us0) →
      TcTypedOrSortCastB InBound bud env oc lps v Δ tTyE tTy')
    (hconvT : ∀ sTy0' us0, InBound (us0.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tTy' sTy0' (.sort us0) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' sTy0') :
    cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawSt =>
      mAdoptTcRes Γc rt tc rawSt
        (fun ec => cDec Γc rt rawTt (fun m' => Q (false, false, ec, ()) m'))
        (fun sTy0 => cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, rawTt, sTy0, ())
          (fun (ok, eq, err, ()) m5 =>
            if ok = false then
              cDec Γc rt sTy0 (cDec Γc rt rawTt (fun m' => Q (false, false, err, ()) m')) m5
            else if eq = false then
              cDec Γc rt sTy0 (cDec Γc rt rawTt (fun m' => Q (true, false, 0#32, ()) m')) m5
            else mScopedLctxEnter Γc tc (fun sh sn =>
              cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cv, ()) (fun npRaw =>
              cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npRaw, ()) (fun nparams =>
              cCall1 Γc "lk_ctor_val_nfields" t1 i64 (cv, ()) (fun nfRaw =>
              cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (nfRaw, ()) (fun nfields =>
              cInc Γc t (cInc Γc s (
              cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (s, ()) (fun nArgs m6 =>
                if nArgs.ult (nparams + nfields) = true then
                  ∃ n : Nat, leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q
                    n sTy0 0#64 0#64 0#64 m6
                else leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTy0 t s Q m6))))))))
          m5))) m9 := by
  have hbag2 := freshOwnedBagH_of_fresh hfrTt
  have hfp2 := liveFootprint_mono_on hfp1' hbr12.1
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = rawTt)
  have hfpS2 : LiveFootprint H2 S2 :=
    liveFootprint_reach (hl.inv_noDangling hm9) fun p hp =>
      hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdTTy)
  have hS1S2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hdS2 := liveExprIn_mono_on hbr12.1 hfp1'.1 (hSS1 s hSs) hdS1
  refine cCall_intro (hInfer hm9 hfpS2 (hS1S2 s (hSS1 s hSs)) hdS2 hlcS
    ⟨(fun hc => by cases hc), fun _ => ⟨⟨s', Ts, htrS, hsTs⟩, fun uE _ h => absurd h (hnoSortS uE)⟩⟩
    fun rawSt H3 m10 hbr23 hm10 hinfS => ?_)
  refine fAdoptTcResCastB hext hl hfpS2 hbr23 hm10 (fun h0 => (hinfS h0).1)
    (fun ec H' m11 hbr2' hm11 => by
      have hbag' := freshOwnedBagH_comp_borrow hS1S2
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
        hbag2 hbr2'
      exact fDecBagHeadCastB hext hl hfp1' hbag' (fun _ h => by cases h) hm11
        fun H'' m12 _ hbag'' hm12 =>
          hQ false false ec H'' m12 (borrowStepH_trans hbrH1
            (borrowStepH_anti hSS1 (freshOwnedBagH_to_borrow hbag''))) hm12 fun hc => by cases hc)
    fun hst0 => ?_
  obtain ⟨hfrSt, ⟨sTy0E, s0', sTy0', us0, hdSTy0, hlcSTy0, hcohSTy0, _, htrS0, htrSTy0, hs0T,
    hBus0, hsTy0Sort⟩, hPinfS⟩ := hinfS hst0
  have hbag3 : FreshOwnedBagH H1 H3 S1 [rawSt, rawTt] :=
    freshOwnedBagH_push_fresh hS1S2
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
      hbag2 hfrSt
  have hsSTy0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' sTy0' :=
    IsDefEqCastB.refl_r (hm.tr_defeq_same htrS0 htrS hs0T)
  obtain ⟨hArgsLe, hSumBound⟩ :=
    hm.hasEta_ctor_arity_bound hfindS hIndEta (hsEq ▸ htrS) hsSTy0
  have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
  have hdTTy3 := liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdTTy
  let S3 := HeapReach H3 (fun p => S2 p ∨ p = rawSt)
  have hfpS3' : LiveFootprint H3 S3 :=
    liveFootprint_reach (hl.inv_noDangling hm10) fun p hp =>
      hp.elim (hfpS3.2 p) (· ▸ liveExprIn_liveObjAtH hdSTy0)
  have hS2S3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1S3 : ∀ p, S1 p → S3 p := fun p hp => hS2S3 p (hS1S2 p hp)
  have hOwnS3 : ∀ x ∈ [rawSt, rawTt], S3 x := fun x hx => by
    rcases List.mem_cons.mp hx with h | h1
    · rw [h]; exact TwoZoneReach.root (Or.inr rfl)
    · rw [List.mem_singleton.mp h1]; exact hS2S3 rawTt (TwoZoneReach.root (Or.inr rfl))
  have hpairTS : TcDefEqPairCastB InBound bud env oc lps v Δ tTyE sTy0E tTy' sTy0' (.sort us0) :=
    Or.inr ⟨hsTy0Sort, hpairTy sTy0' us0 hBus0 hsTy0Sort⟩
  refine cCall_intro (hDefEq hm10 hfpS3' (hS2S3 rawTt (TwoZoneReach.root (Or.inr rfl)))
    (TwoZoneReach.root (Or.inr rfl)) hdTTy3 hdSTy0 hlcTTy hlcSTy0 (hm.cohSub _) hcohSTy0
    htrTTy htrSTy0 hpairTS fun okT eqT errT H4 m11 hbr34 hm11 hTyEq => ?_)
  have hbag4 := freshOwnedBagH_comp_borrow hS1S3 hOwnS3 hbag3 hbr34
  have hfpS4 := liveFootprint_mono_on hfpS3' hbr34.1
  have hdrop2 : ∀ res, (res.1 = true → res.2.1 = true → False) →
      cDec Γc rt rawSt (cDec Γc rt rawTt (fun m' => Q res m')) m11 := fun ⟨ok, eq, err, ⟨⟩⟩ hf =>
    fDecBagHeadCastB hext hl hfp1' hbag4
      (fun y hy => by
        rw [List.mem_singleton.mp hy]
        exact hfpS4.2 rawTt (hS2S3 rawTt (TwoZoneReach.root (Or.inr rfl))))
      hm11 fun H5 m12 _ hbag5 hm12 =>
      fDecBagHeadCastB hext hl hfp1' hbag5 (fun _ h => by cases h) hm12 fun H6 m13 _ hbag6 hm13 =>
        hQ ok eq err H6 m13 (borrowStepH_trans hbrH1
          (borrowStepH_anti hSS1 (freshOwnedBagH_to_borrow hbag6))) hm13
          fun h1 h2 => False.elim (hf h1 h2)
  dsimp only; cases okT
  · simp only [↓reduceIte]; exact hdrop2 (false, false, errT, ()) fun hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]; cases eqT
  · simp only [↓reduceIte]; exact hdrop2 (true, false, 0#32, ()) fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  have htSTy0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' sTy0' :=
    hconvT sTy0' us0 hBus0 (hTyEq rfl rfl)
  obtain ⟨sh, sn, Rl, hml, hshLive, hrest1, hrest2⟩ := hl.inv_lctx_save H4 Fr Δ lps k m11 hm11
  refine ⟨sh, sn, Rl, hml, ?_⟩
  have hfp4 := liveFootprint_mono_on hfp1' hbag4.1
  let Ssave := HeapReach H4 (fun p => S1 p ∨ p = sh)
  have hfpSave : LiveFootprint H4 Ssave :=
    liveFootprint_reach (hl.inv_noDangling hm11) fun p hp => hp.elim (hfp4.2 p) (· ▸ hshLive)
  have hS1Save : ∀ p, S1 p → Ssave p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSshSave : Ssave sh := TwoZoneReach.root (Or.inr rfl)
  have hdSTy04 := liveExprIn_mono_on hbr34.1 hfpS3'.1 (TwoZoneReach.root (Or.inr rfl)) hdSTy0
  have hdTTy4 := liveExprIn_mono_on hbr34.1 hfpS3'.1
    (hS2S3 rawTt (TwoZoneReach.root (Or.inr rfl))) hdTTy3
  let S4 := HeapReach H4 (fun p => Ssave p ∨ p = rawSt ∨ p = rawTt)
  have hfpS4' : LiveFootprint H4 S4 :=
    liveFootprint_reach (hl.inv_noDangling hm11) fun p hp =>
      hp.elim (hfpSave.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdSTy04)
        (· ▸ liveExprIn_liveObjAtH hdTTy4)
  have hSaveS4 : ∀ p, Ssave p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1S4 : ∀ p, S1 p → S4 p := fun p hp => hSaveS4 p (hS1Save p hp)
  ecallU hext hl.inc_ok H4 S4 Fr Δ lps k sh m11 _ hm11 hfpS4' hshLive
    fun H5 m12 hbr45 hfrSh hm12 => ?_
  have hbag5 := freshOwnedBagH_push_fresh hS1S4 (fun x hx => by
    rcases List.mem_cons.mp hx with h | h1
    · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · rw [List.mem_singleton.mp h1]; exact TwoZoneReach.root (Or.inr (Or.inr rfl))) hbag4 hfrSh
  have hsdCv5 := liveCtorValIn_mono_on_s hbag5.1 hfp1'.1 hS1cv hsdCv1
  ecallU hext hl.ctorNparams_ok H5 Fr Δ lps k cv cvV m12 _ hm12 hsdCv5 fun npRaw m13 hm13 hnp => ?_
  ecallU hext hl.natToU64Sat_ok H5 Fr Δ lps k npRaw cvV.numParams m13 _ hm13 hnp
    fun nparams m14 hm14 hnpNat => ?_
  ecallU hext hl.ctorNfields_ok H5 Fr Δ lps k cv cvV m14 _ hm14 hsdCv5 fun nfRaw m15 hm15 hnf => ?_
  ecallU hext hl.natToU64Sat_ok H5 Fr Δ lps k nfRaw cvV.numFields m15 _ hm15 hnf
    fun nfields m16 hm16 hnfNat => ?_
  have hnpEq : nparams.toNat = cvV.numParams := by omega
  have hnfEq : nfields.toNat = cvV.numFields := by omega
  have hfpS5 := liveFootprint_mono_on hfpS4' hbr45.1
  have hOwnS5 : ∀ x ∈ [sh, rawSt, rawTt], S4 x := fun x hx => by
    rcases List.mem_cons.mp hx with h | h1
    · rw [h]; exact hSaveS4 sh hSshSave
    · rcases List.mem_cons.mp h1 with h | h2
      · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
      · rw [List.mem_singleton.mp h2]; exact TwoZoneReach.root (Or.inr (Or.inr rfl))
  ecallU hext hl.inc_ok H5 S4 Fr Δ lps k t m16 _ hm16 hfpS5 (hfpS5.2 t (hS1S4 t (hSS1 t hSt)))
    fun H6 m17 hbr56 hfrT hm17 => ?_
  have hbag6 := freshOwnedBagH_push_fresh hS1S4 hOwnS5 hbag5 hfrT
  have hfpS6 := liveFootprint_mono_on hfpS5 hbr56.1
  ecallU hext hl.inc_ok H6 S4 Fr Δ lps k s m17 _ hm17 hfpS6 (hfpS6.2 s (hS1S4 s (hSS1 s hSs)))
    fun H7 m18 hbr67 hfrS hm18 => ?_
  have hbag7 : FreshOwnedBagH H1 H7 S1 [s, t, sh, rawSt, rawTt] :=
    freshOwnedBagH_push_fresh hS1S4 (fun x hx => by
      rcases List.mem_cons.mp hx with h | h1
      · rw [h]; exact hS1S4 t (hSS1 t hSt)
      · exact hOwnS5 x h1) hbag6 hfrS
  have hle47 : LkHeapLeOn S4 H4 H7 :=
    LkHeapLeOn.trans hbr45.1 (LkHeapLeOn.trans hbr56.1 hbr67.1)
  have hleSave7 : LkHeapLeOn Ssave H4 H7 := LkHeapLeOn.anti hSaveS4 hle47
  have hdS7 := liveExprIn_mono_on hbag7.1 hfp1'.1 (hSS1 s hSs) hdS1
  have hdT7 := liveExprIn_mono_on hbag7.1 hfp1'.1 (hSS1 t hSt) hdT1
  have hdSTy07 :=
    liveExprIn_mono_on hle47 hfpS4'.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdSTy04
  have hdTTy7 := liveExprIn_mono_on hle47 hfpS4'.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdTTy4
  ecallU hext hl.getAppNumArgs_ok H7 Fr Δ lps k s sE m18 _ hm18 hdS7
    fun nArgs m19 hm19 ⟨fnE2, args2, hsEq2, hnoApp2, hnArgsLen, _⟩ => ?_; dsimp only
  have hArgsEq : sArgs = args2 := by
    have hnoC : ∀ x y, LkExpr.const ctorNmN ls ≠ .app x y := fun _ _ h => by cases h
    exact (foldl_app_unique hnoC hnoApp2 (hsEq.symm.trans hsEq2)).2
  have hsumNat : (nparams + nfields).toNat = cvV.numParams + cvV.numFields := by
    rw [BitVec.toNat_add, hnpEq, hnfEq, Nat.mod_eq_of_lt hSumBound]
  have hClean : ∀ Hx curX sTy0 oT oS Δ0 (sTy0E : LkExpr) (oTs oSs : Bool) (res : Tup Val tExpB) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) →
      LkHeapLeOn Ssave H4 Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX →
      HeapReach Hx (fun p => p = curX) sh →
      LiveExprIn Hx sTy0 sTy0E → LiveExprIn Hx rawTt tTyE →
      (oSs = true → oS = 1#64) → (oTs = true → oT = 1#64) →
      (oSs = false → ∃ eS, LiveExprIn Hx oS eS) →
      (oTs = false → ∃ eT, LiveExprIn Hx oT eT) →
      FreshOwnedBagH H1 Hx S1
        ((if oSs then [] else [oS]) ++ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt]) →
      invH Hx Fr Δ0 lps k m0 →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTy0 oT oS Q res m0 := by
    intro Hx curX sTy0 oT oS Δ0 sTy0E oTs oSs ⟨ok, eq, err, ⟨⟩⟩ m0 _ hleX htrX hcsX hstX hrtX
      hoSs hoTs hdenS hdenT hbagX hm0 hres
    dsimp only [leanTcEtaStructClean]
    have hliveTailX : ∀ y ∈ [curX, sTy0, rawTt], LkLiveObjAtH Hx y := fun y hy => by
      rcases List.mem_cons.mp hy with h | h1
      · rw [h]; exact lctxHeadTrack_live htrX
      · rcases List.mem_cons.mp h1 with h | h2
        · rw [h]; exact liveExprIn_liveObjAtH hstX
        · rw [List.mem_singleton.mp h2]; exact liveExprIn_liveObjAtH hrtX
    have hAfterOS : ∀ Hy m1', LkHeapLeOn Ssave H4 Hy → LctxHeadTrack invH tc Hy Δ0 lps curX →
        HeapReach Hy (fun p => p = curX) sh →
        LiveExprIn Hy sTy0 sTy0E →
        LiveExprIn Hy rawTt tTyE → (oTs = false → ∃ eT, LiveExprIn Hy oT eT) →
        FreshOwnedBagH H1 Hy S1 ((if oTs then [] else [oT]) ++ [curX, sTy0, rawTt]) →
        invH Hy Fr Δ0 lps k m1' →
        cDec Γc rt oT (mScopedLctxExit Γc rt tc sh sn
          (cDec Γc rt sTy0 (cDec Γc rt rawTt (fun m'' => Q (ok, eq, err, ()) m'')))) m1' := by
      intro Hy m1' hleY htrY hcsY hstY hrtY hdenTY hbagY hm1'
      have hAfterOT : ∀ Hz m2', LkHeapLeOn Ssave H4 Hz → LctxHeadTrack invH tc Hz Δ0 lps curX →
          LiveExprIn Hz sTy0 sTy0E →
          LiveExprIn Hz rawTt tTyE → FreshOwnedBagH H1 Hz S1 [curX, sTy0, rawTt] →
          invH Hz Fr Δ0 lps k m2' →
          mScopedLctxExit Γc rt tc sh sn
            (cDec Γc rt sTy0 (cDec Γc rt rawTt (fun m'' => Q (ok, eq, err, ()) m''))) m2' := by
        intro Hz m2' hleZ htrZ hstZ hrtZ hbagZ hm2'
        refine fScopedLctxExitBagCastB hext hl hfp1' hfpSave hSshSave hleZ htrZ hbagZ
          (fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact liveExprIn_liveObjAtH hstZ
            · rw [List.mem_singleton.mp h1]; exact liveExprIn_liveObjAtH hrtZ)
          hm2' hrest2 fun Hw m3' hleZW hbagW hm3' => ?_
        have hrtW := liveExprIn_of_reach_mem hleZW (List.mem_cons_of_mem _ List.mem_cons_self) hrtZ
        refine fDecBagHeadCastB hext hl hfp1' hbagW
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact liveExprIn_liveObjAtH hrtW)
          hm3' fun Hu m4' _ hbagU hm4' =>
          fDecBagHeadCastB hext hl hfp1' hbagU (fun _ h => by cases h) hm4'
            fun Hv m5' _ hbagV hm5' =>
              hQ ok eq err Hv m5' (borrowStepH_trans hbrH1
                (borrowStepH_anti hSS1 (freshOwnedBagH_to_borrow hbagV))) hm5' hres
      cases oTs
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hbagY
        refine fDecBagHeadCastB hext hl hfp1' hbagY
          (fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact lctxHeadTrack_live htrY
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact liveExprIn_liveObjAtH hstY
              · rw [List.mem_singleton.mp h2]; exact liveExprIn_liveObjAtH hrtY)
          hm1' fun Hz m2' hleYZ hbagZ hm2' =>
          hAfterOT Hz m2'
            (heapLeOn_save_of_cur hfpSave hleY hcsY (fun _ hp => TwoZoneReach.root (Or.inl hp))
              (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩))
              (heapClosed_reach Hy _) hleYZ)
            (lctxHeadTrack_mono_on htrY (heapClosed_reach Hy _)
              (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)) hleYZ)
            (liveExprIn_of_reach_mem hleYZ (List.mem_cons_of_mem _ List.mem_cons_self) hstY)
            (liveExprIn_of_reach_mem hleYZ
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hrtY) hbagZ hm2'
      · simp only [↓reduceIte, List.nil_append] at hbagY
        rw [hoTs rfl]
        ecallU hext hl.dec_scalar_ok Hy Fr Δ0 lps k m1' _ hm1' fun _ m2' hm2' =>
          hAfterOT Hy m2' hleY htrY hstY hrtY hbagY hm2'
    cases oSs
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hbagX
      have hliveRest : ∀ y ∈ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt], LkLiveObjAtH Hx y :=
        fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · cases hbt : oTs
            · rw [hbt] at h1; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h1
              rw [h1]; exact let ⟨_, hd⟩ := hdenT hbt; liveExprIn_liveObjAtH hd
            · rw [hbt] at h1; simp at h1
          · exact hliveTailX y h2
      refine fDecBagHeadCastB hext hl hfp1' hbagX hliveRest hm0 fun Hy m1' hleXY hbagY hm1' =>
        have hCurXIn := TwoZoneReach.root (H := Hx) (P := LkPersistMap.empty)
          (R := fun p => S1 p ∨ ∃ y ∈ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt], p = y)
          (Or.inr ⟨curX, List.mem_append_right _ List.mem_cons_self, rfl⟩)
        hAfterOS Hy m1'
          (heapLeOn_save_of_cur
            (S2 := HeapReach Hx
              (fun p => S1 p ∨ ∃ y ∈ (if oTs then [] else [oT]) ++ [curX, sTy0, rawTt], p = y))
            hfpSave hleX hcsX (fun _ hp => TwoZoneReach.root (Or.inl hp))
            hCurXIn (heapClosed_reach Hx _) hleXY)
          (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _) hCurXIn hleXY)
          (heapReach_root_mono (heapClosed_reach Hx _) hCurXIn hleXY hcsX)
          (liveExprIn_of_reach_mem hleXY
            (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hstX)
          (liveExprIn_of_reach_mem hleXY (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hrtX)
          (fun hbt => let ⟨eT, hd⟩ := hdenT hbt
            ⟨eT, liveExprIn_of_reach_mem hleXY
              (List.mem_append_left _ (by rw [hbt]; simp)) hd⟩) hbagY hm1'
    · simp only [↓reduceIte, List.nil_append] at hbagX
      rw [hoSs rfl]
      ecallU hext hl.dec_scalar_ok Hx Fr Δ0 lps k m0 _ hm0 fun _ m1' hm1' =>
        hAfterOS Hx m1' hleX htrX hcsX hstX hrtX hdenT hbagX hm1'
  have hPost : ∀ Hx curX sTyC ownT ownS Δ0 (sTyCE ownTE ownSE : LkExpr) (allArgs : List LkExpr)
      (ownT' ownS' sTy0' : VExpr) m0,
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ0) → LkHeapLeOn Ssave H4 Hx →
      LctxHeadTrack invH tc Hx Δ0 lps curX → HeapReach Hx (fun p => p = curX) sh →
      FreshOwnedBagH H1 Hx S1 [ownS, ownT, curX, sTyC, rawTt] → invH Hx Fr Δ0 lps k m0 →
      LiveExprIn Hx sTyC sTyCE → LiveExprIn Hx rawTt tTyE →
      LiveExprIn Hx ownT ownTE → lkExprLC ownTE → TrExprS env lkenv lps Δ0 ownTE ownT' →
      LiveExprIn Hx ownS ownSE → lkExprLC ownSE → TrExprS env lkenv lps Δ0 ownSE ownS' →
      ownSE = allArgs.foldl .app (.const ctorNmN ls) →
      allArgs.length = cvV.numParams + cvV.numFields →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx ownT' sTy0' →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx ownS' sTy0' →
      (IsDefEqCastB InBound bud env oc lps.length v Δ0.toVCtx ownT' ownS' sTy0' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTyC ownT ownS Q m0 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      tryEtaStruct_post_castB hm hl hext hfp1' hS1ind hindNm1 hfpSave hfindS hIndEta hnpEq hClean
        hDefEq
  have htrSh7 : LctxHeadTrack invH tc H7 Δ lps sh :=
    lctxHeadTrack_mono_on
      (lctxHeadTrack_init hm11 (fperm% hml : (cell64 (tc + 8#64) sh ⋆ _) m11) hshLive)
      hfpSave.1 hSshSave hleSave7
  by_cases hneed : nArgs.ult (nparams + nfields) = true
  · rw [ite_eq_left hneed]
    have hltUnder : sArgs.length < cvV.numParams + cvV.numFields := by
      simp only [BitVec.ult, decide_eq_true_eq] at hneed; rw [hArgsEq]; omega
    have hArity0 : sArgs.length + lkPiArity sTy0E = cvV.numParams + cvV.numFields :=
      hUnder ctorNmN cvV ls sArgs sTy0E hsEq hfindS hIndEta hltUnder (hPinfS sTy0E hdSTy0)
    have hploop : ∀ (rem : Nat) (Hx : LkHeapMap) (curX sTy fd fs fc : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (FrC : Frame) (ΔC : VLCtx)
        (sTyE : LkExpr) (sTy' : VExpr) (wC : VLevel) (mP : Mem 64),
        lkPiArity sTyE = rem →
        objVecFrameF fops Fr fd fc ptrs FrC → fs.toNat = ptrs.length →
        ∀ (hlen : ptrs.length = fids.length),
        (∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hx ptrs[j] (.fvar (fids[j]'(by omega)))) →
        (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) → LkHeapLeOn Ssave H4 Hx →
        LctxHeadTrack invH tc Hx ΔC lps curX → HeapReach Hx (fun p => p = curX) sh →
        FreshOwnedBagH H1 Hx S1 (ptrs ++ [t, s, curX, sTy, rawTt]) →
        invH Hx FrC ΔC lps k mP → LiveExprIn Hx sTy sTyE → LiveExprIn Hx rawTt tTyE →
        lkExprLC sTyE → TrExprS env lkenv lps ΔC sTyE sTy' →
        HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sTy' (.sort wC) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app tE)
          (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app sE)
          (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
        HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
          (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
        HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
          (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
        sArgs.length + fids.length + rem = cvV.numParams + cvV.numFields →
        (IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
            (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0))
            (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
        leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q (rem + 1)
          sTy fd fs fc mP := by
      intro rem; induction rem with
      | zero =>
        intro Hx curX sTy fd fs fc ptrs fids FrC ΔC sTyE sTy' _ mP har hof hfs hlen hdenF hpush
          hleX htrX hcsX hbagX hmP hdST hrtX _ _ _ htrTC htrSC hTT hST hsum kBack
        exact tryEtaStruct_piBase_castB hl hext hfp1' (hSS1 t hSt) (hSS1 s hSs) hdT1 hdS1 hlcT
          hlcS hsEq hfpSave har hof hfs hlen hdenF hpush hleX htrX hcsX hbagX hmP hdST hrtX htrTC
          htrSC hTT hST (by omega) kBack hClean hPost
      | succ rem' ih =>
        intro Hx curX sTy fd fs fc ptrs fids FrC ΔC sTyE sTy' wC mP har hof hfs hlen hdenF hpush
          hleX htrX hcsX hbagX hmP hdST hrtX hlcST htrST hSTSort htrTC htrSC hTT hST hsum kBack
        exact tryEtaStruct_piStep_castB hm hl hext hfp1' (hSS1 t hSt) (hSS1 s hSs) hdT1 hdS1 hlcT
          hlcS hfpSave har hof hfs hlen hdenF hpush hleX htrX hcsX hbagX hmP hdST hrtX hlcST htrST
          hSTSort htrTC htrSC hTT hST hsum kBack hClean ih
    have hbag7' : FreshOwnedBagH H1 H7 S1 ([] ++ [t, s, sh, rawSt, rawTt]) :=
      freshOwnedBagH_perm (List.Perm.swap _ _ _) hbag7
    exact ⟨lkPiArity sTy0E + 1, hploop (lkPiArity sTy0E) H7 sh rawSt 0#64 0#64 0#64 [] [] Fr Δ
      sTy0E sTy0' us0 m19 rfl (objVecFrameF_nil fops Fr) rfl rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) ⟨[], [], .nil⟩ hleSave7 htrSh7
      (TwoZoneReach.root rfl) hbag7' hm19 hdSTy07
      hdTTy7 hlcSTy0 htrSTy0 hsTy0Sort
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrT)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrS)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htSTy0)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using hsSTy0)
      (by simp [hArity0]) fun heq0 =>
        hcastBack sTy0' (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using heq0)⟩
  · rw [ite_eq_right hneed]
    have hge : (nparams + nfields).toNat ≤ nArgs.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hneed; omega
    have hsLenEq : sArgs.length = cvV.numParams + cvV.numFields := by
      rw [hArgsEq] at hArgsLe ⊢; omega
    exact hPost H7 sh rawSt t s Δ sTy0E tE sE sArgs t' s' sTy0' m19 ⟨[], [], .nil⟩ hleSave7 htrSh7
      (TwoZoneReach.root rfl) hbag7
      hm19 hdSTy07 hdTTy7 hdT7 hlcT htrT hdS7 hlcS htrS hsEq hsLenEq htSTy0 hsSTy0
      (hcastBack sTy0')

private theorem tryEtaStruct_core_aux_castB {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {Pinf : LkExpr → LkExpr → Prop}
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hUnder : ∀ ctorNm cv ls (args : List LkExpr) rE, sE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
      args.length < cv.numParams + cv.numFields →
      Pinf sE rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r ∧
          ∀ rE, LiveExprIn H1 r rE → Pinf xE rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hInferSort : ∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcTryEtaStructCoreSpec]
  ecallU hext hl.getAppFn_ok H Fr Δ lps k s sE m _ hinv hdS
    fun sf m1 hm1 ⟨sfE, sArgs, hsEq, hnoAppS, hdSf⟩ => ?_
  ecallU hext hl.tag_expr_ok H Fr Δ lps k sf sfE m1 _ hm1 hdSf fun m2 hm2 => ?_; dsimp only
  by_cases hsft : lkExprCtorTag sfE ≠ 4#32
  · rw [ite_eq_left hsft]
    exact hQ true false 0#32 H m2 (borrowStepH_refl S H) hm2 fun _ hc => by cases hc
  rw [ite_eq_right hsft]
  have hsConst : ∃ ctorNmN ls, sfE = .const ctorNmN ls := by
    cases sfE <;> simp [lkExprCtorTag] at hsft; exact ⟨_, _, rfl⟩
  obtain ⟨ctorNmN, ls, rfl⟩ := hsConst
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs H Fr Δ lps k m2 hm2
  refine ⟨st, Rst, hst, ?_⟩
  ecallU hext hl.ctorGet_ok H Fr Δ lps k sf (.const ctorNmN ls) 0#32 m2 _ hm2 hdSf (Or.inl rfl)
    fun sfNm m3 hm3 _ _ _ _ _ _ _ _ _ hsfNm _ => ?_
  have hsfNm0 := hsfNm rfl _ _ rfl
  let Ssf := HeapReach H (fun p => S p ∨ p = sfNm)
  have hfpSsf : LiveFootprint H Ssf :=
    liveFootprint_reach (hl.inv_noDangling hm3) fun p hp =>
      hp.elim (hS.2 p) (· ▸ liveNameIn_liveObjAtH_c hsfNm0)
  have hSSsf : ∀ p, S p → Ssf p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  refine fTcFindCinfoCastB hext hl hm3 hfpSsf hsfNm0 henv0 fun sfInfo H01 m4 hbr01 hm4 hsfInfo => ?_
  have hfpSsf1 := liveFootprint_mono_on hfpSsf hbr01.1
  by_cases hci0 : sfInfo = 0#64
  · rw [ite_eq_left hci0]
    exact fFailCastB hext hl hm4 hfpSsf1 (hfpSsf1.2 s (hSSsf s hSs)) (Or.inl rfl)
      (hfpSsf1.2 sfNm (TwoZoneReach.root (Or.inr rfl)))
      fun ec H02 m5 hbr12 hm5 =>
        hQ false false ec H02 m5 (borrowStepH_anti hSSsf (borrowStepH_trans hbr01 hbr12)) hm5
          fun hc => by cases hc
  rw [ite_eq_right hci0]
  have hbr01S : BorrowStepH S H H01 := borrowStepH_anti hSSsf hbr01
  obtain ⟨cvalS, hfindS, hsdS⟩ := hsfInfo hci0
  ecallU hext hl.cinfoIsCtor_ok H01 Fr Δ lps k sfInfo cvalS m4 _ hm4 hsdS
    fun isC m5 hm5 hisC => ?_; dsimp only
  by_cases hc0 : isC = 0#32
  · rw [ite_eq_left hc0]; exact hQ true false 0#32 H01 m5 hbr01S hm5 fun _ hc => by cases hc
  rw [ite_eq_right hc0]
  obtain ⟨cvV, rfl⟩ := hisC.mp hc0
  ecallU hext hl.cinfoVal_ok H01 Fr Δ lps k sfInfo (.ctorInfo cvV) m5 _ hm5 hsdS
    fun cv m6 hm6 _ hcv _ => ?_
  have hsdCv := hcv cvV rfl
  ecallU hext hl.ctorInduct_ok H01 Fr Δ lps k cv cvV m6 _ hm6 hsdCv fun indNm m7 hm7 hindNm0 => ?_
  have hfp01 := liveFootprint_mono_on hS hbr01S.1
  let S1 := HeapReach H01 (fun p => S p ∨ p = indNm ∨ p = cv)
  have hfp1 : LiveFootprint H01 S1 :=
    liveFootprint_reach (hl.inv_noDangling hm7) fun p hp =>
      hp.elim (hfp01.2 p) fun h => h.elim (· ▸ liveNameIn_liveObjAtH_c hindNm0)
        (· ▸ liveCtorValIn_liveObjAtH_s hsdCv)
  have hSS1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1ind : S1 indNm := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hS1cv : S1 cv := TwoZoneReach.root (Or.inr (Or.inr rfl))
  refine fTcHasEtaCastB hext hl hm7 hfp1 hS1ind hindNm0 henv0
    (fun ec H2 m8 hbr12 hm8 =>
      hQ false false ec H2 m8 (borrowStepH_trans hbr01S (borrowStepH_anti hSS1 hbr12)) hm8
        fun hc => by cases hc)
    fun hasE H1 m8 hbr01' hm8 hhasE => ?_
  have hbrH1 : BorrowStepH S H H1 := borrowStepH_trans hbr01S (borrowStepH_anti hSS1 hbr01')
  cases hasE
  · simp only [↓reduceIte]; exact hQ true false 0#32 H1 m8 hbrH1 hm8 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hIndEta := hhasE rfl
  have hfp1' := liveFootprint_mono_on hfp1 hbr01'.1
  have hindNm1 := liveNameIn_mono_on hbr01'.1 hfp1.1 hS1ind hindNm0
  have hsdCv1 := liveCtorValIn_mono_on_s hbr01'.1 hfp1.1 hS1cv hsdCv
  have hdT1 := liveExprIn_mono_on hbrH1.1 hS.1 hSt hdT
  have hdS1 := liveExprIn_mono_on hbrH1.1 hS.1 hSs hdS
  have hnoSortS : ∀ uE, lkStripMData sE ≠ .sort uE :=
    fun uE => hsEq ▸ lkStripMData_foldl_app_const_ne_sort
  have hsTyped : ∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts := by
    rcases tcDefEqPairCastB_cases hm.toTcCastMeta (tcDefEqPairCastB_symm hpair) with
      ⟨Ts, hsT, _, _⟩ | ⟨uE, _, hsS, _⟩
    · exact ⟨Ts, hsT⟩
    · exact False.elim (foldl_app_const_ne_sort (hsEq.symm.trans hsS))
  obtain ⟨Ts, hsTs⟩ := hsTyped
  have hcastBack : ∀ sTy0',
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' sTy0' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A := fun _ heq0 => by
    rcases hpair with ⟨htA, _⟩ | ⟨hsA, _⟩
    · exact hm.metaCast.defeq_cast heq0 htA
    · exact .symm (hm.metaCast.defeq_cast (.symm heq0) hsA)
  by_cases hmt : ∃ uE u', lkStripMData tE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
  · obtain ⟨uE, u', hstrip, hlvl⟩ := hmt
    obtain ⟨u'', hlvl'', htEqS⟩ := trExprS_stripMData_sort hstrip htrT
    rw [hlvl] at hlvl''; injection hlvl'' with huEq; subst huEq
    refine cCall_intro (hInferSort hm8 hfp1' (hSS1 t hSt) hdT1 hstrip hlvl
      fun rawTt H2 m9 hbr12 hm9 hinfT => ?_)
    refine fAdoptTcResCastB hext hl hfp1' hbr12 hm9 (fun h0 => (hinfT h0).1)
      (fun ec H' m10 hbr1' hm10 =>
        hQ false false ec H' m10 (borrowStepH_trans hbrH1 (borrowStepH_anti hSS1 hbr1')) hm10
          fun hc => by cases hc)
      fun htt0 => ?_
    obtain ⟨hfrTt, hdTTy⟩ := hinfT htt0
    have hlvlSucc : lkLevelToVLevel lps (.succ uE) = some (.succ u') := by
      simp [lkLevelToVLevel, hlvl]
    exact tryEtaStruct_afterRawTt_castB hm hl hext hSt hSs hfp1' hSS1 hS1ind hS1cv hbrH1
      hindNm1 hsdCv1 hdT1 hdS1 hlcT hlcS hsEq htrT htrS hfindS hIndEta hnoSortS hsTs hcastBack
      hUnder hInfer hDefEq hQ hbr12 hfrTt hm9 hdTTy rfl (.sort hlvlSucc)
      (fun _ _ _ _ => Or.inr ⟨.succ uE, .succ u', rfl, rfl, hlvlSucc⟩)
      (fun sTy0' us0 hBus0 hTyEq => by
        have hBu2 : InBound ((VLevel.succ u').eval v + 1) := hm.sort_inv (IsDefEqCastB.refl_l hTyEq)
        have hBu1 : InBound (u'.eval v + 1) :=
          hm.inBound_wf.2.2 (by dsimp [VLevel.eval]; omega) hBu2
        have htTTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' (.sort (.succ u')) :=
          htEqS ▸ HasTypeCastB.sort (lkLevelToVLevel_wf hlvl) hBu1
        exact .defeq hBus0 hTyEq htTTy)
  · have htTyped : ∃ Tt, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' Tt := by
      rcases tcDefEqPairCastB_cases hm.toTcCastMeta hpair with
        ⟨Tt, htT, _, _⟩ | ⟨uE, u', rfl, _, hlvl, _⟩
      · exact ⟨Tt, htT⟩
      · exact False.elim (hmt ⟨uE, u', rfl, hlvl⟩)
    obtain ⟨Tt, htT⟩ := htTyped
    refine cCall_intro (hInfer hm8 hfp1' (hSS1 t hSt) hdT1 hlcT
      ⟨(fun hc => by cases hc), fun _ => ⟨⟨t', Tt, htrT, htT⟩,
        fun uE u' h1 h2 => absurd ⟨uE, u', h1, h2⟩ hmt⟩⟩
      fun rawTt H2 m9 hbr12 hm9 hinfT => ?_)
    refine fAdoptTcResCastB hext hl hfp1' hbr12 hm9 (fun h0 => (hinfT h0).1)
      (fun ec H' m10 hbr1' hm10 =>
        hQ false false ec H' m10 (borrowStepH_trans hbrH1 (borrowStepH_anti hSS1 hbr1')) hm10
          fun hc => by cases hc)
      fun htt0 => ?_
    obtain ⟨hfrTt,
        ⟨tTyE, t0', tTy', ut0, hdTTy, hlcTTy, _, _, htrT0, htrTTy, ht0T, _, htTySort⟩, _⟩ :=
      hinfT htt0
    have htTTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' tTy' :=
      IsDefEqCastB.refl_r (hm.tr_defeq_same htrT0 htrT ht0T)
    exact tryEtaStruct_afterRawTt_castB hm hl hext hSt hSs hfp1' hSS1 hS1ind hS1cv hbrH1
      hindNm1 hsdCv1 hdT1 hdS1 hlcT hlcS hsEq htrT htrS hfindS hIndEta hnoSortS hsTs hcastBack
      hUnder hInfer hDefEq hQ hbr12 hfrTt hm9 hdTTy hlcTTy htrTTy
      (fun _ _ _ _ => Or.inl ⟨.sort ut0, htTySort⟩)
      (fun _ _ hBus0 hTyEq => .defeq hBus0 hTyEq htTTy)

public section

/-- **Field 8 (`tryEtaStruct_castB_realizes`):** full 19-rule `IsDefEqCastB` realization of
`leanTcTryEtaStructCoreSpec` handling top-boundary `Sort 8` on `t` via `hInferSort` + symmetric
`TcDefEqPairCastB` + `hm.sort_inv` + `inBound_wf`, requiring the `lkPiArity` clause ONLY on
strictly under-applied `hasEta = true` structure constructors! -/
theorem tryEtaStruct_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r ∧
          (∀ ctorNm cv ls (args : List LkExpr), xE = args.foldl .app (.const ctorNm ls) →
            lkenv.find? ctorNm = some (.ctorInfo cv) →
            (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
            args.length < cv.numParams + cv.numFields →
            ∀ rE, LiveExprIn H1 r rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)) →
        Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hInferSort : ∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaStruct_core_aux_castB
    (Pinf := fun xE rE => ∀ ctorNm cv ls (args : List LkExpr),
      xE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
      args.length < cv.numParams + cv.numFields →
      args.length + lkPiArity rE = cv.numParams + cv.numFields)
    hm hl hext henv0 hinv hS hSt hSs hdT hdS hlcT hlcS htrT htrS hpair
    (fun ctorNm cv ls args _ hEq hcv heta hlt hP => hP ctorNm cv ls args hEq hcv heta hlt)
    (fun hm' hfp' hSx hd' hlc' hpre hcont => hInfer hm' hfp' hSx hd' hlc' hpre
      fun r H1 m'' hbr' hm'' h => hcont r H1 m'' hbr' hm'' fun hr0 =>
        let ⟨hfr, hpost, hpi⟩ := h hr0
        ⟨hfr, hpost, fun rE hr ctorNm cv ls args h1 h2 h3 h4 =>
          hpi ctorNm cv ls args h1 h2 h3 h4 rE hr⟩)
    hInferSort hDefEq hQ

/-- **Field 8 Verbatim on Saturated Constructors (`tryEtaStruct_castB_verbatim_saturated`):**
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.try_eta_struct_realizes` (ZERO
`lkPiArity` strengthening!) whenever `s` is saturated! -/
theorem tryEtaStruct_castB_verbatim_saturated {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hsat : ∀ ctorNm cv ls (args : List LkExpr), sE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) → cv.numParams + cv.numFields ≤ args.length)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hInferSort : ∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaStruct_core_aux_castB (Pinf := fun _ _ => True) hm hl hext henv0 hinv hS hSt hSs hdT hdS
    hlcT hlcS htrT htrS hpair
    (fun ctorNm cv ls args _ hEq hcv _ hlt _ =>
      False.elim (by have := hsat ctorNm cv ls args hEq hcv; omega))
    (fun hm' hfp' hSx hd' hlc' hpre hcont => hInfer hm' hfp' hSx hd' hlc' hpre
      fun r H1 m'' hbr' hm'' h => hcont r H1 m'' hbr' hm'' fun hr0 =>
        let ⟨hfr, hpost⟩ := h hr0; ⟨hfr, hpost, fun _ _ => trivial⟩)
    hInferSort hDefEq hQ

/-- **Field 8 Verbatim on Any `noEta` Environment (`tryEtaStruct_castB_verbatim_noEta`):**
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.try_eta_struct_realizes` (ZERO
`lkPiArity` strengthening, ALL constructors!) on any `lkenv` without `hasEta = true` inductives! -/
theorem tryEtaStruct_castB_verbatim_noEta {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hInferSort : ∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaStruct_core_aux_castB (Pinf := fun _ _ => True) hm hl hext henv0 hinv hS hSt hSs hdT hdS
    hlcT hlcS htrT htrS hpair
    (fun _ _ _ _ _ _ _ ⟨iv, hfind, heta⟩ _ _ => by rw [hnoEta _ _ hfind] at heta; cases heta)
    (fun hm' hfp' hSx hd' hlc' hpre hcont => hInfer hm' hfp' hSx hd' hlc' hpre
      fun r H1 m'' hbr' hm'' h => hcont r H1 m'' hbr' hm'' fun hr0 =>
        let ⟨hfr, hpost⟩ := h hr0; ⟨hfr, hpost, fun _ _ => trivial⟩)
    hInferSort hDefEq hQ

end

/-! ## 2. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 tryEtaStruct_castB_realizes
#assert_std3 tryEtaStruct_castB_verbatim_saturated
#assert_std3 tryEtaStruct_castB_verbatim_noEta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpStruct
