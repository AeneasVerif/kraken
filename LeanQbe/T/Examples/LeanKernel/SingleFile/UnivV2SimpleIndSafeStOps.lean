/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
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

/-!
# Option-B `SimpleInductV2` State Ops & App/Positivity Helpers (`18..21/32`)
(`SingleFile/UnivV2SimpleIndSafeStOps`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) memory-safety verification for:
- `lk_v2_ind_mk_local_for` (`18/32`);
- `lk_v2_ind_add_const` (`19/32`);
- `lk_v2_ind_destroy` (`20/32`, full rollback `lk_env_erase` loop + `0`-leak `4952` B teardown +
  exact `region p 4952 ↔ LkSimpleIndSt` bridges!);
- `lk_v2_ind_is_valid_app` (`21/32`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeStOps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeStOps leaked arch imports: {arch.toList}"

public section

/-! ## 1. `LkSimpleIndSt` Owned Root Bag & `4952`-Byte Region Bridges -/

/-- Exact combined owned root-handle bag stored inside `LkSimpleIndSt` (for `0`-leak teardown). -/
@[expose] def v2IndStBag (minors indices params : List (BitVec 64))
    (nMin nIdxInit nPInit mC mMaj recNm elimLvl resLvl indConst levels lh ngPfx : BitVec 64) :
    Bag :=
  bagAdd (v2BagOfArrPrefix nMin.toNat minors)
    (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
      (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
        (bagAdd (v2BagOfOptPtr mC)
          (bagAdd (v2BagOfOptPtr mMaj)
            (bagAdd (v2BagOfOptPtr recNm)
              (bagAdd (v2BagOfOptPtr elimLvl)
                (bagAdd (v2BagOfOptPtr resLvl)
                  (bagAdd (v2BagOfOptPtr indConst)
                    (bagAdd (v2BagOfOptPtr levels)
                      (bagAdd (v2BagOfOptPtr lh) (v2BagOfOptPtr ngPfx)))))))))))

private theorem v2_cell64_to_two_i32 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) :
    ∃ v0 v1 : BitVec 32, (cell (t := i32) a v0 ⋆ cell (t := i32) (a + 4#64) v1 ⋆ R) m := by
  have hr8 : (region a 8 ⋆ R) m :=
    sep_mono (P := cell64 a v) (P' := region a 8) (fun _ => cell64_to_region8) hm
  rw [region_split_at (a := 4) (b := 8) (by decide) (by decide)] at hr8
  obtain ⟨m1, m2, hu1, hd1, hr1, hm2⟩ := sep_iff.mp (by fperm hr8 :
    (region a 4 ⋆ (region (a + 4#64) 4 ⋆ R)) m)
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 4) hr1
  have h1 : (region (a + 4#64) 4 ⋆ (cell (t := i32) a v0 ⋆ R)) m := by
    have t := sep_iff.mpr ⟨m1, m2, hu1, hd1, hv0, hm2⟩; fperm t
  obtain ⟨m3, m4, hu2, hd2, hr2, hm4⟩ := sep_iff.mp h1
  obtain ⟨v1, hv1⟩ := region_to_cell_bits (b := 4) hr2
  have h2 := sep_iff.mpr ⟨m3, m4, hu2, hd2, hv1, hm4⟩
  exact ⟨v0, v1, by fperm h2⟩

private theorem v2_two_i32_to_region8 {a : BitVec 64} {v0 v1 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a v0 ⋆ cell (t := i32) (a + 4#64) v1 ⋆ R) m) :
    (region a 8 ⋆ R) m := by
  have h1 := sep_mono (P := cell (t := i32) a v0) (P' := region a 4)
    (fun _ h => cell_to_region h)
    (by fperm hm : (cell (t := i32) a v0 ⋆ (cell (t := i32) (a + 4#64) v1 ⋆ R)) m)
  have h2 := sep_mono (P := cell (t := i32) (a + 4#64) v1) (P' := region (a + 4#64) 4)
    (fun _ h => cell_to_region h)
    (by fperm h1 : (cell (t := i32) (a + 4#64) v1 ⋆ (region a 4 ⋆ R)) m)
  have h3 : ((region a 4 ⋆ region (a + 4#64) 4) ⋆ R) m := by fperm h2
  rw [region_merge_eq (n := 8) (by decide) (by decide)] at h3
  exact h3

private theorem v2_arr64_merge {p : BitVec 64} {n1 n2 : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length = n2) (hfit : n1 + 8 * n2 ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ array64 (p + BitVec.ofNat 64 n1) xs ⋆ R) m) :
    (region p (n1 + 8 * n2) ⋆ R) m := by
  have h1 := sep_mono (P := array64 (p + BitVec.ofNat 64 n1) xs)
    (P' := region (p + BitVec.ofNat 64 n1) (8 * n2))
    (fun _ h => by have := array64_to_region (by omega) h; rwa [hlen] at this)
    (by fperm hm : (array64 (p + BitVec.ofNat 64 n1) xs ⋆ (region p n1 ⋆ R)) m)
  have h2 : ((region p n1 ⋆ region (p + BitVec.ofNat 64 n1) (8 * n2)) ⋆ R) m := by fperm h1
  rw [region_merge_eq (n := n1 + 8 * n2) (by omega) (by omega)] at h2
  exact h2

/-- Fold a complete `LkSimpleIndSt` (`v2IndStHdrMem ⋆ v2IndStCtxMem ⋆ v2IndStArrsMem`) back into
a single contiguous `region p 4952` for `c0_mheap_free`! -/
theorem v2_indSt_to_region4952 {p : BitVec 64}
    {rt pool env tcSt hooks lparams nparams indType indName origTy ctors nctors levels indConst
      resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {lh ln lp ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)}
    {ctxSt ctxH ctxM ctxF : BitVec 64} {ctxE ctxP : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hpL : params.length = 16) (hiL : indices.length = 16) (hmL : minors.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hm : (v2IndStHdrMem p rt pool env tcSt hooks lparams nparams indType indName origTy ctors
             nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
             tmpErr ⋆
           v2IndStCtxMem p lh ln lp ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
           array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
           array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
           array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
           array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
           array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
           array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
           array64 (p + 4400#64) rulesArr ⋆
           sfCtxMem (p + 4912#64) ctxSt ctxH ctxM ctxF ctxE ctxP ⋆ R) m) :
    (region p 4952 ⋆ R) m := by
  have h136 : (array64 p [rt, pool, env, tcSt, hooks, lparams, nparams, indType, indName, origTy,
      ctors, nctors, levels, indConst, resLvl, elimLvl, recNm] ⋆
      (cell (t := i32) (p + 136#64) isNz ⋆ cell (t := i32) (p + 140#64) isImp ⋆
       cell (t := i32) (p + 144#64) isK ⋆ cell (t := i32) (p + 148#64) hasPrj ⋆
       cell (t := i32) (p + 152#64) hasEta ⋆ cell (t := i32) (p + 156#64) hasLE ⋆
       cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m := by
    unfold v2IndStHdrMem v2IndStCtxMem sfLocalCtxMem sfNameGenMem sfCtxMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; fperm hm
  have hr0 : (region p 136 ⋆
      (cell (t := i32) (p + 136#64) isNz ⋆ cell (t := i32) (p + 140#64) isImp ⋆
       cell (t := i32) (p + 144#64) isK ⋆ cell (t := i32) (p + 148#64) hasPrj ⋆
       cell (t := i32) (p + 152#64) hasEta ⋆ cell (t := i32) (p + 156#64) hasLE ⋆
       cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m :=
    sep_mono (P := array64 p [rt, pool, env, tcSt, hooks, lparams, nparams, indType, indName,
        origTy, ctors, nctors, levels, indConst, resLvl, elimLvl, recNm]) (P' := region p 136)
      (fun _ h => by have := array64_to_region (by simp) h; simpa using this) h136
  have hr1 : (region (p + 136#64) 8 ⋆
      (region p 136 ⋆ cell (t := i32) (p + 144#64) isK ⋆ cell (t := i32) (p + 148#64) hasPrj ⋆
       cell (t := i32) (p + 152#64) hasEta ⋆ cell (t := i32) (p + 156#64) hasLE ⋆
       cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m :=
    v2_two_i32_to_region8 (a := p + 136#64) (v0 := isNz) (v1 := isImp)
      (by rw [BitVec.add_assoc, show (136#64 : BitVec 64) + 4#64 = 140#64 from rfl]; fperm hr0)
  have hr2 : (region (p + 144#64) 8 ⋆
      (region p 136 ⋆ region (p + 136#64) 8 ⋆
       cell (t := i32) (p + 152#64) hasEta ⋆ cell (t := i32) (p + 156#64) hasLE ⋆
       cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m :=
    v2_two_i32_to_region8 (a := p + 144#64) (v0 := isK) (v1 := hasPrj)
      (by rw [BitVec.add_assoc, show (144#64 : BitVec 64) + 4#64 = 148#64 from rfl]; fperm hr1)
  have hr3 : (region (p + 152#64) 8 ⋆
      (region p 136 ⋆ region (p + 136#64) 8 ⋆ region (p + 144#64) 8 ⋆
       cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m :=
    v2_two_i32_to_region8 (a := p + 152#64) (v0 := hasEta) (v1 := hasLE)
      (by rw [BitVec.add_assoc, show (152#64 : BitVec 64) + 4#64 = 156#64 from rfl]; fperm hr2)
  have hr4 : (region (p + 160#64) 8 ⋆
      (region p 136 ⋆ region (p + 136#64) 8 ⋆ region (p + 144#64) 8 ⋆ region (p + 152#64) 8 ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆
       cell (t := i32) (p + 4944#64) ctxE ⋆ cell (t := i32) (p + 4948#64) ctxP ⋆ R)) m :=
    v2_two_i32_to_region8 (a := p + 160#64) (v0 := isRec) (v1 := tmpErr)
      (by rw [BitVec.add_assoc, show (160#64 : BitVec 64) + 4#64 = 164#64 from rfl]; fperm hr3)
  have hr5 : (region (p + 4944#64) 8 ⋆
      (region p 136 ⋆ region (p + 136#64) 8 ⋆ region (p + 144#64) 8 ⋆ region (p + 152#64) 8 ⋆
       region (p + 160#64) 8 ⋆
       array64 (p + 168#64) [lh, ln, lp, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC,
         nMin, nAdd, tmpFv] ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       array64 (p + 4912#64) [ctxSt, ctxH, ctxM, ctxF] ⋆ R)) m :=
    v2_two_i32_to_region8 (a := p + 4944#64) (v0 := ctxE) (v1 := ctxP)
      (by rw [BitVec.add_assoc, show (4944#64 : BitVec 64) + 4#64 = 4948#64 from rfl]; fperm hr4)
  have hrm := fun (n1 n2 : Nat) (h2 : n1 + n2 ≤ 2 ^ 64) {Q : Mem 64 → Prop}
      (hx : ((region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) ⋆ Q) m) => by
    rw [region_merge_eq (n := n1 + n2) rfl h2] at hx; exact hx
  have hm144 := hrm 136 8 (by decide) (by fperm hr5)
  have hm152 := hrm 144 8 (by decide) (by fperm hm144)
  have hm160 := hrm 152 8 (by decide) (by fperm hm152)
  have hm168 := hrm 160 8 (by decide) (by fperm hm160)
  have hm272 := v2_arr64_merge (n1 := 168) (n2 := 13) rfl (by decide) (by fperm hm168)
  have hm400 := v2_arr64_merge (n1 := 272) (n2 := 16) hpL (by decide) (by fperm hm272)
  have hm528 := v2_arr64_merge (n1 := 400) (n2 := 16) hiL (by decide) (by fperm hm400)
  have hm1040 := v2_arr64_merge (n1 := 528) (n2 := 64) hmL (by decide) (by fperm hm528)
  have hm1584 := v2_arr64_merge (n1 := 1040) (n2 := 68) haL (by decide) (by fperm hm1040)
  have hm2096 := v2_arr64_merge (n1 := 1584) (n2 := 64) hsL (by decide) (by fperm hm1584)
  have hm2352 := v2_arr64_merge (n1 := 2096) (n2 := 32) htaL (by decide) (by fperm hm2096)
  have hm2480 := v2_arr64_merge (n1 := 2352) (n2 := 16) htiL (by decide) (by fperm hm2352)
  have hm2608 := v2_arr64_merge (n1 := 2480) (n2 := 16) huiL (by decide) (by fperm hm2480)
  have hm3120 := v2_arr64_merge (n1 := 2608) (n2 := 64) hbL (by decide) (by fperm hm2608)
  have hm3632 := v2_arr64_merge (n1 := 3120) (n2 := 64) huL (by decide) (by fperm hm3120)
  have hm4144 := v2_arr64_merge (n1 := 3632) (n2 := 64) hvL (by decide) (by fperm hm3632)
  have hm4400 := v2_arr64_merge (n1 := 4144) (n2 := 32) hxL (by decide) (by fperm hm4144)
  have hm4912 := v2_arr64_merge (n1 := 4400) (n2 := 64) hrL (by decide) (by fperm hm4400)
  have hm4944 := v2_arr64_merge (n1 := 4912) (n2 := 4) rfl (by decide) (by fperm hm4912)
  exact hrm 4944 8 (by decide) (by fperm hm4944)

private theorem v2_region_split_arr64 {p : BitVec 64} {a b : Nat} (hab : a ≤ b)
    (hb : b < 2 ^ 64) (hk : ∃ k, a = 8 * k) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p b ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = a / 8 ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 a) (b - a) ⋆ R) m := by
  obtain ⟨k, rfl⟩ := hk
  rw [region_split_at (a := 8 * k) (b := b) hab (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hr1, hm2⟩ := sep_iff.mp (by fperm hm :
    (region p (8 * k) ⋆ (region (p + BitVec.ofNat 64 (8 * k)) (b - 8 * k) ⋆ R)) m)
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 k (by omega) hr1
  have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hxs, hm2⟩
  exact ⟨xs, by omega, by fperm h1⟩

/-- Unpack a freshly allocated `region p 4952` into typed `LkSimpleIndSt` slices (keeping `lctx`
at `p + 168` as `region 24` and `ngen` at `p + 192` as `region 16` for `lk_lctx_init` /
`lk_ngen_init_kernel_fresh`)! -/
theorem v2_region4952_to_indSt {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4952 ⋆ R) m) :
    ∃ (rt pool env tcSt hooks lparams nparams indType indName origTy ctors nctors levels indConst
        resLvl elimLvl recNm : BitVec 64)
      (isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32)
      (nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64)
      (params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
        List (BitVec 64))
      (ctxSt ctxH ctxM ctxF : BitVec 64) (ctxE ctxP : BitVec 32),
      params.length = 16 ∧ indices.length = 16 ∧ minors.length = 64 ∧ added.length = 68 ∧
      seenCtors.length = 64 ∧ tmpArgs.length = 32 ∧ tmpIdxs.length = 16 ∧ uIdxs.length = 16 ∧
      bU.length = 64 ∧ uVec.length = 64 ∧ vVec.length = 64 ∧ xs.length = 32 ∧
      rulesArr.length = 64 ∧
      (v2IndStHdrMem p rt pool env tcSt hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
         tmpErr ⋆
       region (p + 168#64) 24 ⋆ region (p + 192#64) 16 ⋆
       cell64 (p + 208#64) nPInit ⋆ cell64 (p + 216#64) nIdx ⋆ cell64 (p + 224#64) nIdxInit ⋆
       cell64 (p + 232#64) mMaj ⋆ cell64 (p + 240#64) mC ⋆ cell64 (p + 248#64) nMin ⋆
       cell64 (p + 256#64) nAdd ⋆ cell64 (p + 264#64) tmpFv ⋆
       array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
       array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
       array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
       array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
       array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
       array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
       array64 (p + 4400#64) rulesArr ⋆
       sfCtxMem (p + 4912#64) ctxSt ctxH ctxM ctxF ctxE ctxP ⋆ R) m := by
  obtain ⟨h0, h0L, hm0⟩ := v2_region_split_arr64 (a := 168) (b := 4952) (by decide) (by decide)
    ⟨21, rfl⟩ hm
  rw [region_split_at (a := 24) (b := 4784) (by decide) (by decide)] at hm0
  simp only [BitVec.add_assoc] at hm0
  have hm0' : (region (p + 192#64) 4760 ⋆ (array64 p h0 ⋆ region (p + 168#64) 24 ⋆ R)) m := by
    fperm hm0
  rw [region_split_at (a := 16) (b := 4760) (by decide) (by decide)] at hm0'
  simp only [BitVec.add_assoc] at hm0'
  obtain ⟨c0, c0L, hm1⟩ := v2_region_split_arr64 (a := 64) (b := 4744) (by decide) (by decide)
    ⟨8, rfl⟩ (by fperm hm0' : (region (p + 208#64) 4744 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm1
  obtain ⟨params, hpL, hm2⟩ := v2_region_split_arr64 (a := 128) (b := 4680) (by decide) (by decide)
    ⟨16, rfl⟩ (by fperm hm1 : (region (p + 272#64) 4680 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm2
  obtain ⟨indices, hiL, hm3⟩ := v2_region_split_arr64 (a := 128) (b := 4552) (by decide) (by decide)
    ⟨16, rfl⟩ (by fperm hm2 : (region (p + 400#64) 4552 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm3
  obtain ⟨minors, hmL, hm4⟩ := v2_region_split_arr64 (a := 512) (b := 4424) (by decide) (by decide)
    ⟨64, rfl⟩ (by fperm hm3 : (region (p + 528#64) 4424 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm4
  obtain ⟨added, haL, hm5⟩ := v2_region_split_arr64 (a := 544) (b := 3912) (by decide) (by decide)
    ⟨68, rfl⟩ (by fperm hm4 : (region (p + 1040#64) 3912 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm5
  obtain ⟨seenCtors, hsL, hm6⟩ := v2_region_split_arr64 (a := 512) (b := 3368) (by decide)
    (by decide) ⟨64, rfl⟩ (by fperm hm5 : (region (p + 1584#64) 3368 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm6
  obtain ⟨tmpArgs, htaL, hm7⟩ := v2_region_split_arr64 (a := 256) (b := 2856) (by decide)
    (by decide) ⟨32, rfl⟩ (by fperm hm6 : (region (p + 2096#64) 2856 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm7
  obtain ⟨tmpIdxs, htiL, hm8⟩ := v2_region_split_arr64 (a := 128) (b := 2600) (by decide)
    (by decide) ⟨16, rfl⟩ (by fperm hm7 : (region (p + 2352#64) 2600 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm8
  obtain ⟨uIdxs, huiL, hm9⟩ := v2_region_split_arr64 (a := 128) (b := 2472) (by decide)
    (by decide) ⟨16, rfl⟩ (by fperm hm8 : (region (p + 2480#64) 2472 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm9
  obtain ⟨bU, hbL, hm10⟩ := v2_region_split_arr64 (a := 512) (b := 2344) (by decide) (by decide)
    ⟨64, rfl⟩ (by fperm hm9 : (region (p + 2608#64) 2344 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm10
  obtain ⟨uVec, huL, hm11⟩ := v2_region_split_arr64 (a := 512) (b := 1832) (by decide) (by decide)
    ⟨64, rfl⟩ (by fperm hm10 : (region (p + 3120#64) 1832 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm11
  obtain ⟨vVec, hvL, hm12⟩ := v2_region_split_arr64 (a := 512) (b := 1320) (by decide) (by decide)
    ⟨64, rfl⟩ (by fperm hm11 : (region (p + 3632#64) 1320 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm12
  obtain ⟨xs, hxL, hm13⟩ := v2_region_split_arr64 (a := 256) (b := 808) (by decide) (by decide)
    ⟨32, rfl⟩ (by fperm hm12 : (region (p + 4144#64) 808 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm13
  obtain ⟨rulesArr, hrL, hm14⟩ := v2_region_split_arr64 (a := 512) (b := 552) (by decide)
    (by decide) ⟨64, rfl⟩ (by fperm hm13 : (region (p + 4400#64) 552 ⋆ _) m)
  simp only [BitVec.add_assoc] at hm14
  obtain ⟨ctx0, hctxL, hm15⟩ := v2_region_split_arr64 (a := 40) (b := 40) (by decide) (by decide)
    ⟨5, rfl⟩ (by fperm hm14 : (region (p + 4912#64) 40 ⋆ _) m)
  have hm15' : (array64 p h0 ⋆ array64 (p + 208#64) c0 ⋆ array64 (p + 4912#64) ctx0 ⋆
      region (p + 168#64) 24 ⋆ region (p + 192#64) 16 ⋆
      array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
      array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
      array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
      array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
      array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
      array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
      array64 (p + 4400#64) rulesArr ⋆ R) m := by
    have h0r : region (p + 4912#64 + 40#64) 0 = emp := region_zero (a := p + 4912#64 + 40#64)
    rw [show 40 - 40 = 0 from rfl, h0r] at hm15; fperm hm15
  rcases h0 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ |
    ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ | ⟨v16, _ |
    ⟨v17, _ | ⟨v18, _ | ⟨v19, _ | ⟨v20, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at h0L)
  rcases c0 with _ | ⟨c00, _ | ⟨c01, _ | ⟨c02, _ | ⟨c03, _ | ⟨c04, _ | ⟨c05, _ | ⟨c06, _ |
    ⟨c07, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at c0L)
  rcases ctx0 with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hctxL)
  simp only [array64, BitVec.add_assoc] at hm15'
  obtain ⟨isNz, isImp, hA⟩ := v2_cell64_to_two_i32 (a := p + 136#64) (v := v17) (by fperm hm15')
  obtain ⟨isK, hasPrj, hB⟩ := v2_cell64_to_two_i32 (a := p + 144#64) (v := v18) (by fperm hA)
  obtain ⟨hasEta, hasLE, hC⟩ := v2_cell64_to_two_i32 (a := p + 152#64) (v := v19) (by fperm hB)
  obtain ⟨isRec, tmpErr, hD⟩ := v2_cell64_to_two_i32 (a := p + 160#64) (v := v20) (by fperm hC)
  obtain ⟨ctxE, ctxP, hE⟩ := v2_cell64_to_two_i32 (a := p + 4944#64) (v := k4) (by fperm hD)
  refine ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
    isNz, isImp, isK, hasPrj, hasEta, hasLE, isRec, tmpErr,
    c00, c01, c02, c03, c04, c05, c06, c07,
    params, indices, minors, added, seenCtors, tmpArgs, tmpIdxs, uIdxs, bU, uVec, vVec, xs,
    rulesArr, k0, k1, k2, k3, ctxE, ctxP,
    hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL, ?_⟩
  unfold v2IndStHdrMem sfCtxMem; simp only [BitVec.add_assoc] at hE ⊢; fperm hE

/-! ## 2. `lk_v2_ind_mk_local_for` (`18/32`) -/

private theorem v2_forall_fields {rt p : BitVec 64} {H : LkHeapMap} {un : LkName}
    {dom body : LkExpr} {bi : LkBinderInfo} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.forallE un dom body bi)) :
    ∃ unP domP bodyP : BitVec 64,
      LiveNameIn H unP un ∧ LiveExprIn H domP dom ∧ LiveExprIn H bodyP body ∧
      TwoZoneEdge H LkPersistMap.empty p unP ∧
      TwoZoneEdge H LkPersistMap.empty p domP ∧
      TwoZoneEdge H LkPersistMap.empty p bodyP ∧
      (∀ Q X, Q (unP, ()) m → lkCtorGetSpec (p, 0#32, ()) m Q X) ∧
      (∀ Q X, Q (domP, ()) m → lkCtorGetSpec (p, 1#32, ()) m Q X) ∧
      (∀ Q X, Q (bodyP, ()) m → lkCtorGetSpec (p, 2#32, ()) m Q X) ∧
      (∀ Q X, Q (bi.toU8.setWidth 32, ()) m → lkExprBinderInfoSpec (p, ()) m Q X) := by
  rcases he with ⟨unP, domP, bodyP, hc, hun, hdom, hbody⟩
  have ⟨h0, hns, hobj⟩ := hc
  rcases hobj with ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp, _⟩
  · have hEdge : ∀ q, q ∈ [unP, domP, bodyP] → TwoZoneEdge H LkPersistMap.empty p q :=
      fun q hq => Or.inl ⟨7, [unP, domP, bodyP], _, hc, hq⟩
    obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append,
      array64, BitVec.add_assoc] at hm
    have htag7 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 :=
      Or.inr (BitVec.eq_of_toNat_eq (by simpa using ht))
    have hmNorm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        cell64 (p + 8#64) unP ⋆ cell64 (p + 16#64) domP ⋆ cell64 (p + 24#64) bodyP ⋆
        bytes (p + 32#64)
          (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) ⋆
        region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
          (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F) m := by
      have hlen : (scalarToBytes i64 (LkExpr.forallE un dom body bi).data).length = 8 := by
        simp [scalarToBytes_length, show i64.bytes = 8 from rfl]
      rw [hlen] at hm; fperm hm
    have hbiSep : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8 ⋆
        (bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
         cell64 (p + 8#64) unP ⋆ cell64 (p + 16#64) domP ⋆ cell64 (p + 24#64) bodyP ⋆
         region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
           (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F)) m := by
      have hl := scalarToBytes_length i64 (LkExpr.forallE un dom body bi).data
      have happ := eq_append_At (p + 32#64)
        (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) [bi.toU8.toNat.toUInt8]
        (by rw [hl, List.length_singleton]; decide)
      have h40 : p + 32#64 + BitVec.ofNat 64 i64.bytes = p + 40#64 := by rw [BitVec.add_assoc]; rfl
      have hcell8 : bytes (p + 40#64) [bi.toU8.toNat.toUInt8] =
          cell (t := i8) (p + 40#64) bi.toU8 := by
        funext m1; have hb := bi.toU8.isLt
        have hx : Int.toBytes 1 bi.toU8.toInt = [bi.toU8.toNat.toUInt8] := by
          change [UInt8.ofNat (bi.toU8.toInt % 256).toNat] = [UInt8.ofNat bi.toU8.toNat]
          congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
        change bytes _ _ m1 = Eq ((Int.toBytes 1 bi.toU8.toInt).At _) m1; rw [hx]; rfl
      rw [show bytes (p + 32#64)
          (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) =
        (bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
         bytes (p + 32#64 + BitVec.ofNat 64
           (scalarToBytes i64 (LkExpr.forallE un dom body bi).data).length)
           [bi.toU8.toNat.toUInt8]) from happ, hl, h40, hcell8] at hmNorm
      fperm hmNorm
    have hGet0Eq : p + 8#64 + (BitVec.setWidth 64 0#32 <<< 3) = p + 8#64 := by
      rw [show (BitVec.setWidth 64 0#32 <<< 3) = 0#64 from by decide, BitVec.add_zero]
    have hGet1Eq : p + 8#64 + (BitVec.setWidth 64 1#32 <<< 3) = p + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have hGet2Eq : p + 8#64 + (BitVec.setWidth 64 2#32 <<< 3) = p + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    have hmG0 : (cell64 (p + 8#64) unP ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 16#64) domP ⋆ cell64 (p + 24#64) bodyP ⋆
         bytes (p + 32#64)
           (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) ⋆
         region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
           (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F)) m := by fperm hmNorm
    have hmG1 : (cell64 (p + 16#64) domP ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) unP ⋆ cell64 (p + 24#64) bodyP ⋆
         bytes (p + 32#64)
           (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) ⋆
         region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
           (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F)) m := by fperm hmNorm
    have hmG2 : (cell64 (p + 24#64) bodyP ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) unP ⋆ cell64 (p + 16#64) domP ⋆
         bytes (p + 32#64)
           (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) ⋆
         region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
           (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F)) m := by fperm hmNorm
    refine ⟨unP, domP, bodyP, hun, hdom, hbody,
      hEdge unP (by simp), hEdge domP (by simp), hEdge bodyP (by simp),
      fun Q X hq => ⟨unP, _, by rw [hGet0Eq]; exact hmG0, hq⟩,
      fun Q X hq => ⟨domP, _, by rw [hGet1Eq]; exact hmG1, hq⟩,
      fun Q X hq => ⟨bodyP, _, by rw [hGet2Eq]; exact hmG2, hq⟩,
      fun Q X hq => by
        dsimp only [lkExprBinderInfoSpec]
        refine ⟨hns, o.hdr,
          bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
          cell64 (p + 8#64) unP ⋆ cell64 (p + 16#64) domP ⋆ cell64 (p + 24#64) bodyP ⋆
          region (p + BitVec.ofNat 64 (8 + 3 * 8 + (8 + 1)))
            (o.cap - (8 + 3 * 8 + (8 + 1))) ⋆ F, ?_⟩
        rw [ite_eq_left htag7]; exact ⟨bi.toU8, hbiSep, hq⟩⟩
  · cases hp

/-- Exact WP spec of `lk_v2_ind_mk_local_for(st, pi_expr)` (`0` leaks). -/
@[expose] def lkV2IndMkLocalForSpec : Spec [i64, i64] [i64] :=
  fun (st, piExpr, ()) m Q _ =>
    ∃ (rt lh ln pool ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm un : LkName) (dom body : LkExpr) (bi : LkBinderInfo)
      (F : Mem 64 → Prop),
      st + 168#64 ≠ 0#64 ∧ st + 192#64 ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      LiveExprIn H piExpr (.forallE un dom body bi) ∧ HeapReach H (rcSupp R) piExpr ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv : BitVec 64) (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64)
        (lctxNodes' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxNodes' lh' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        ((fv = 0#64 → lh' = lh ∧ lctxNodes' = lctxNodes) ∧
         (fv ≠ 0#64 → ∃ fid dp, LiveExprIn H' fv (.fvar fid) ∧
          lctxNodes' = lh' :: lctxNodes ∧
          LkTwoZoneCtor H' LkPersistMap.empty lh' 0 [dp, lh] (scalarToBytes i64 fid.hash) ∧
          LiveLctxEntryMemSafe H' dp fid)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
           F) m' →
        Q (fv, ()) m'

theorem lk_v2_ind_mk_local_for_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBi : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMk : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec) :
    ∀ xs m Q, lkV2IndMkLocalForSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_mk_local_for.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_mk_local_for]; rintro ⟨st, piExpr, ⟨⟩⟩ m0 Q
    ⟨rt, lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom, body, bi, F,
      hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hPi, hPiR, hInv, hFr, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_mk_local_for_body
  have hLh : LkLiveHeapInv rt H0 m0 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      _) m0)
      hInv.1.2.2.2.2.2.1
  obtain ⟨unP, domP, _, hun, hdom, _, hedUn, hedDom, _, hGet0, hGet1, _, hBi0⟩ :=
    v2_forall_fields hLh hPi
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGet0 _ _ ?_
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine hGet1 _ _ ?_
          sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
              refine hBi0 _ _ ?_
              have hmRt : (cell64 st rt ⋆
                  (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                   sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                   sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F)) m0 := by fperm hm0
              clear hm0
              sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hMk; dsimp only [vals, Arg.val]
                  refine ⟨lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom,
                    cell64 st rt ⋆ F, hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hun,
                    TwoZoneReach.step hPiR hedUn, hdom, TwoZoneReach.step hPiR hedDom, hInv,
                    fun q c hq mx hmx => hFr q c hq mx (by fperm hmx), by fperm hmRt,
                    fun fv H1 lh1 ln1 ngIdx1 lctxNodes1 m1 hle hng hLctx1 hInv1 hfv hm1 => ?_⟩
                  sym => fsteps; ftactic =>
                      exact hQ fv H1 lh1 ln1 ngIdx1 lctxNodes1 m1 hle hng hLctx1 hInv1
                        hfv (by fperm hm1)

/-! ## 3. `lk_v2_ind_add_const` (`19/32`) -/

/-- Exact WP spec of `lk_v2_ind_add_const(st, ci, nm)` (`0` leaks). -/
@[expose] def lkV2IndAddConstSpec : Spec [i64, i64, i64] [i32] :=
  fun (st, ciPtr, nm, ()) m Q _ =>
    ∃ (rt pool envRaw nAdd : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (ci : LkConstInfo) (envData : LkDecodeEnvData) (added : List (BitVec 64))
      (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ added.length = 68 ∧
      sfSafeEnvInv (H, ext) envRaw envData ∧ v2EnvRecArityOk (H, ext) envData ∧
      (∀ rv, ci = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
      LiveCInfoIn H ciPtr ci ∧ HeapReach H (rcSupp R) ciPtr ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      v2EnvExtSplit ext envRaw envData (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
        F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd ⋆
       array64 (st + 1040#64) added ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (nAdd' : BitVec 64) (added' : List (BitVec 64)) (H' : LkHeapMap)
        (ext' : AllocMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
        H ⊆_heap H' →
        (∀ q c, (q = envRaw ∨ ∀ mF, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd ⋆
          array64 (st + 1040#64) added ⋆ F) mF → q ∈ mF) →
          ext q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c →
          (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) →
        sfSafeEnvInv (H', ext') envRaw envData' → v2EnvRecArityOk (H', ext') envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        (rc = 0#32 → nAdd.toNat < 68 ∧ nAdd' = nAdd + 1#64 ∧
          added' = added.set nAdd.toNat nm) →
        (rc ≠ 0#32 → nAdd' = nAdd ∧ added' = added) →
        LkExtFramed ext' (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
          cell64 (st + 256#64) nAdd' ⋆ array64 (st + 1040#64) added' ⋆
          envData'.mem (H', ext') envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd' ⋆
         array64 (st + 1040#64) added' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' →
        Q (rc, ()) m'

theorem lk_v2_ind_add_const_wp (Γ : Env)
    (hAdd : Γ.Has "lk_env_add_const" v2EnvAddConstSpec) :
    ∀ xs m Q, lkV2IndAddConstSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_add_const.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_add_const]; rintro ⟨st, ciPtr, nm, ⟨⟩⟩ m0 Q
    ⟨rt, pool, envRaw, nAdd, H0, ext0, R, ci, envData0, added, F,
      hrtNe, haLen, hEnv0, hAr0, hRecOk, hci, hciR, hInv0, hFr0, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_add_const_body
  have hmN : (cell64 (st + 256#64) nAdd ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 16#64) envRaw ⋆ array64 (st + 1040#64) added ⋆
       envData0.mem (H0, ext0) envRaw ⋆ F)) m0 := by fperm hm0
  by_cases hFull : 68 ≤ nAdd.toNat
  · have hge : nAdd.ule 67#64 = false := by
      simp [BitVec.ule]; omega
    have hult : nAdd.ult 68#64 = false := by
      simp [BitVec.ult]; omega
    have hm0_box : Unit → _ := fun () => hm0; clear hm0
    sym =>
      fsteps
      ftactic =>
        exact hQ 13#32 nAdd added H0 ext0 envData0 m0
          (fun _ _ _ h => ⟨_, h, rfl, rfl, rfl, rfl⟩)
          (fun _ _ _ h => h)
          (fun q c h => by
            by_cases hq : envData0.es ≠ 0#64 ∧ q = envData0.es
            · exact Or.inl hq
            · exact Or.inr ⟨fun h0 he => hq ⟨h0, he⟩, h⟩) hEnv0 hAr0 hInv0
          (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩)
          (fun q c hq mx hmx => v2EnvExtSplit_to_extFramed hFr0 q c hq mx (by fperm hmx))
          (hm0_box ())
  · have hlt : nAdd.toNat < 68 := by omega
    have hult : nAdd.ult 68#64 = true := by simpa [BitVec.ult] using hlt
    have hm1 : (cell64 (st + 256#64) nAdd ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ array64 (st + 1040#64) added ⋆
         envData0.mem (H0, ext0) envRaw ⋆ F)) m0 := by fperm hm0
    clear hm0 hmN
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
        refine ⟨H0, ext0, R, ci, envData0,
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
          cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F,
          hrtNe, hEnv0, hAr0, hRecOk, hci, hciR, hInv0, hFr0, by fperm hm1,
          fun arc H1 ext1 envData1 m1 hle01 hRawKeep hRawSub hEnv1 hAr1 hInv1 hFr1 hm1' => ?_⟩
        by_cases hDup : arc = 1#32
        · subst hDup
          sym => fsteps; ftactic =>
              exact hQ 2#32 nAdd added H1 ext1 envData1 m1 hle01 hRawKeep hRawSub hEnv1 hAr1 hInv1
                (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩)
                (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx)) (by fperm hm1')
        · by_cases hOk : arc = 0#32
          · subst hOk
            have hIdxDiv : (nAdd * 8#64).toNat / 8 = nAdd.toNat := by
              rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]
              omega
            sym =>
              fsteps
              ftactic =>
                rename_i pk hpk _ _ m3 hm3
                rw [hIdxDiv] at hpk; subst hpk
                have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
                    cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                    cell64 (st + 256#64) (nAdd + 1#64) ⋆
                    array64 (st + 1040#64) (added.set nAdd.toNat nm) ⋆
                    envData1.mem (H1, ext1) envRaw ⋆ F) m3 := by fperm hm3
                have hFr2 : LkExtFramed ext1 (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                    cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
                    array64 (st + 1040#64) (added.set nAdd.toNat nm) ⋆
                    envData1.mem (H1, ext1) envRaw ⋆ F) := by
                  have h1 : LkExtFramed ext1 (cell64 (st + 256#64) nAdd ⋆
                      (array64 (st + 1040#64) added ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                       cell64 (st + 16#64) envRaw ⋆ envData1.mem (H1, ext1) envRaw ⋆ F)) :=
                    fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx)
                  have h2 := v2_extFramed_cell64_upd (v2 := nAdd + 1#64) h1
                  have h3 : LkExtFramed ext1 (array64 (st + 1040#64) added ⋆
                      (cell64 (st + 256#64) (nAdd + 1#64) ⋆ cell64 st rt ⋆
                       cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                       envData1.mem (H1, ext1) envRaw ⋆ F)) :=
                    fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
                  have h4 := v2_extFramed_array64_len
                    (ys := added.set nAdd.toNat nm) (by simp) h3
                  exact fun q c hq mx hmx => h4 q c hq mx (by fperm hmx)
                exact hQ 0#32 (nAdd + 1#64) (added.set nAdd.toNat nm) H1 ext1 envData1 m3
                  hle01 hRawKeep hRawSub hEnv1 hAr1 hInv1
                  (fun _ => ⟨hlt, rfl, rfl⟩) (fun h => absurd rfl h) hFr2 hm3'
          · sym =>
              fsteps
              ftactic =>
                exact hQ 15#32 nAdd added H1 ext1 envData1 m1 hle01 hRawKeep hRawSub hEnv1 hAr1
                  hInv1
                  (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩)
                  (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx)) (by fperm hm1')

/-! ## 4. `lk_v2_ind_destroy` (`20/32`) -/

private theorem v2_destroy_env_mem_mono {d : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c)
    {m : Mem 64} (h : d.mem (HA, extA) envRaw m) : d.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hRaw c hes h.2.1.1, h.2.1.2⟩, h.2.2⟩

private theorem v2_destroy_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hst : (s.state &&& 3#64) = 1#64) : 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons hd tl ih =>
    unfold bagOfEnvSlots
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; split <;> omega
    · split
      · unfold bagAdd; have := ih htl; omega
      · exact ih htl

private theorem v2_destroy_envRecArityOk_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {envData : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H') :
    v2EnvRecArityOk (H', ext') envData := by
  intro s rv hmem hst hci'
  by_cases hes : envData.es = 0#64
  · have h0 := (hEnv.2.1 hes).2.2.2.1; rw [h0] at hmem; cases hmem
  · obtain ⟨_, ci0, _, _, hci0, _⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hmem hst
    have hbagPos : 0 < envData.bag s.cinfo := v2_destroy_bagOfEnvSlots_pos hmem hst
    have hRci : HeapReach H (rcSupp (bagAdd envData.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
    have hci0' : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle v2Step hRci hci0
    rcases hci' with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci0' with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := hAr s rv0 hmem hst hci0
      rcases hci0' with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨cv1, a1, np1, ni1, nm1, nmin1, r1, hrc1, _, _, hnp1, hni1, hnm1, hnmin1,
            _⟩
          rcases hrv0 with ⟨cv0, a0, np0, ni0, nm0, nmin0, r0, hrc0, _, _, hnp0, hni0, hnm0, hnmin0,
            _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hpe, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hwf' hnp1 hnp0, liveNatIn_func hwf' hni1 hni0,
                liveNatIn_func hwf' hnm1 hnm0, liveNatIn_func hwf' hnmin1 hnmin0]
              exact hAr0
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

private theorem v2_destroy_cell64_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem v2_destroy_env_es_ne {st rt envRaw : BitVec 64} {d : LkDecodeEnvData}
    {H : LkHeapMap} {ext : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : d.es ≠ 0#64) (hm : (cell64 st rt ⋆ d.mem (H, ext) envRaw ⋆ R) m) : d.es ≠ st := by
  obtain ⟨mC, mRest, _, hDisj, hmC, hmRest⟩ := sep_iff.mp (by fperm hm :
    (cell64 st rt ⋆ (d.mem (H, ext) envRaw ⋆ R)) m)
  obtain ⟨mE, mR, huE, _, hmE, _⟩ := sep_iff.mp hmRest
  have hStIn : st ∈ mC := v2_destroy_cell64_base hmC
  have hEsInE : d.es ∈ mE := by
    unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
    cases htok : d.tokEs with
    | none => simp only [htok] at hmE
    | some allocSz =>
      simp only [htok] at hmE; rcases hmE with ⟨hslen, hlive, hsep⟩
      have hsep' : ((lkEnvSlots d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) mE := by
        fperm hsep
      exact sep_mem_of_left hsep' fun mS hS => by
        cases hs : d.slots with
        | nil =>
          have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
          rw [hs, hcap0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
          have h16 := hlive.2.2.2.1
          dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
          simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
          exact region_mem_base (by omega) hS
        | cons s tl =>
          rw [hs] at hS
          exact sep_mem_of_left (P := cell64 d.es s.name)
            (by unfold lkEnvSlots LkEnvSlot.atPtr at hS; fperm hS) fun _ => v2_destroy_cell64_base
  have hEsInR : d.es ∈ mRest := by
    rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hEsInE
  intro heq; subst heq
  have h1 := congrArg (fun mp => d.es ∈ mp) hDisj
  simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hStIn, hEsInR] at h1

private theorem v2_destroy_env_base_mem {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
    exact sep_mem_of_left (by fperm h1 : (cell64 envRaw 0#64 ⋆ _) m) fun _ => v2_destroy_cell64_base
  · rw [ite_eq_right hes] at hm
    cases htok : d.tokEs with
    | none => simp only [htok] at hm
    | some allocSz =>
      simp only [htok] at hm
      have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
      exact sep_mem_of_left (by fperm h1 : (cell64 envRaw d.es ⋆ _) m) fun _ =>
        v2_destroy_cell64_base

private theorem v2_destroy_env_es_mem {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st envRaw m) : d.es ∈ m := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => simp only [htok] at hm
  | some allocSz =>
    simp only [htok] at hm; rcases hm with ⟨hslen, hlive, hsep⟩
    have hsep' : ((lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) m := by
      fperm hsep
    exact sep_mem_of_left hsep' fun mS hS => by
      cases hs : d.slots with
      | nil =>
        have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
        rw [hs, hcap0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
        have h16 := hlive.2.2.2.1
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by omega) hS
      | cons s tl =>
        rw [hs] at hS
        exact sep_mem_of_left (P := cell64 d.es s.name)
          (by unfold lkEnvSlots LkEnvSlot.atPtr at hS; fperm hS) fun _ => v2_destroy_cell64_base

private theorem v2_destroy_opt_dec_join {Γ : Env} {rt st off ptr : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {Rrem Rtot : Bag} {F : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post []} {k : Tup Val [] → Expr Val Cont []}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hBagEq : Rtot = bagAdd (v2BagOfOptPtr ptr) Rrem)
    (hInv0 : v2HeapInv H0 Rtot)
    (hFr : LkExtFramed ext (cell64 (st + off) ptr ⋆ F))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 (st + off) ptr ⋆ F) m0)
    (hK : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp Rrem)) H0 H1 →
      (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H1 Rrem →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 (st + off) ptr ⋆ F) m1 →
      wp Γ Q (fun _ _ _ _ => False) (k ()) m1) :
    wp Γ Q (fun _ _ _ _ => False)
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var st, Arg.imm off, PUnit.unit) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun c =>
              Expr.jnz (Arg.var c.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var st, Arg.imm off, PUnit.unit) } fun p2 =>
                  Expr.load i64 (Arg.var p2.fst) fun ld2 =>
                    Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (Arg.var rt, Arg.var ld2, PUnit.unit) fun _ =>
                      Expr.jump Js.fst PUnit.unit)
                (Expr.jump Js.fst PUnit.unit)) m0 := by
  refine wp_join_group (ts := [])
    (fun () m1 => ∃ H1 : LkHeapMap,
      LkHeapLeOn (HeapReach H0 (rcSupp Rrem)) H0 H1 ∧
      (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) ∧
      v2HeapInv H1 Rrem ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 (st + off) ptr ⋆ F) m1)
    (fun _J () m1 ⟨H1, hle, hsub, hinv, hm1⟩ => hK H1 m1 hle hsub hinv hm1)
    fun J hJ => ?_
  have hmA : (cell64 (st + off) ptr ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F)) m0 := by
    fperm hm0
  have hm0_box : Unit → _ := fun () => hm0; clear hm0
  by_cases hp0 : ptr = 0#64
  · subst hp0
    have hInv1 : v2HeapInv H0 Rrem := by
      rw [hBagEq, show v2BagOfOptPtr 0#64 = bagEmpty from rfl, bagAdd_empty_left] at hInv0
      exact hInv0
    sym =>
      fsteps
      ftactic =>
        exact ⟨H0, LkHeapLeOn.refl _ H0, fun _ _ h => ⟨_, h, rfl⟩, hInv1, hm0_box ()⟩
  · have hInvRc : v2HeapInv H0 (rcAdd1 Rrem ptr) := by
      have hEq : Rtot = rcAdd1 Rrem ptr := by
        rw [hBagEq]; funext q; unfold bagAdd v2BagOfOptPtr bagSingle rcAdd1
        rw [ite_eq_right hp0]; split <;> omega
      exact hEq ▸ hInv0
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine v2HeapInv_dec hFr hInvRc (by have h := hm0_box (); fperm h)
          fun _ H1 m1 hle hsub hInv1 hm1 => ?_
        sym => fsteps; ftactic => exact ⟨H1, hle, hsub, hInv1, by fperm hm1⟩

/-- Exact WP spec of `lk_v2_ind_destroy(st, do_rollback)` (`0` leaks, frees `st` completely!). -/
@[expose] def lkV2IndDestroySpec : Spec [i64, i32] [] :=
  fun (st, doRb, ()) m Q _ =>
    ∃ (rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
        indConst resLvl elimLvl recNm : BitVec 64)
      (isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32)
      (lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64)
      (params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
        List (BitVec 64))
      (stCap : Nat) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (envData : LkDecodeEnvData)
      (F : Mem 64 → Prop),
      let stBag := v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
        resLvl indConst levels lh ngPfx
      let stMem :=
        v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
          nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
          tmpErr ⋆
        v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
        v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
          vVec xs rulesArr tcSt ⋆
        region (st + 4952#64) (stCap - 4952)
      st ≠ 0#64 ∧ 4952 ≤ stCap ∧ st.toNat + stCap < 2 ^ 64 ∧ ext st = some stCap ∧
      params.length = 16 ∧ indices.length = 16 ∧ minors.length = 64 ∧ added.length = 68 ∧
      seenCtors.length = 64 ∧ tmpArgs.length = 32 ∧ tmpIdxs.length = 16 ∧ uIdxs.length = 16 ∧
      bU.length = 64 ∧ uVec.length = 64 ∧ vVec.length = 64 ∧ xs.length = 32 ∧
      rulesArr.length = 64 ∧
      nMin.toNat ≤ 64 ∧ nIdxInit.toNat ≤ 16 ∧ nPInit.toNat ≤ 16 ∧ nAdd.toNat ≤ 68 ∧
      (doRb ≠ 0#32 → ∀ k (_hk : k < nAdd.toNat) (hkl : k < added.length),
        ∃ nm, LiveNameIn H (added[k]'hkl) nm ∧
          HeapReach H (rcSupp (bagAdd stBag R)) (added[k]'hkl)) ∧
      sfSafeEnvInv (H, ext) envRaw envData ∧ v2EnvRecArityOk (H, ext) envData ∧
      v2HeapInv H (bagAdd envData.bag (bagAdd stBag R)) ∧
      LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ stMem ⋆ F) ∧
      (∀ q c, (AllocMap.erase ext st) q = some c →
        q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨ (∀ mF, F mF → q ∈ mF)) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ stMem ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        envData'.es = envData.es →
        sfSafeEnvInv (H', AllocMap.erase ext st) envRaw envData' →
        v2EnvRecArityOk (H', AllocMap.erase ext st) envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
         envData'.mem (H', AllocMap.erase ext st) envRaw ⋆ F) m' →
        Q () m'

private theorem v2_destroy_fr_after_lctx {st lh ln pool : BitVec 64} {ext : AllocMap}
    {F_rest : Mem 64 → Prop}
    (hFr : LkExtFramed ext (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ F_rest)) :
    LkExtFramed ext (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ F_rest) := by
  have hA : LkExtFramed ext (cell64 (st + 168#64) lh ⋆
      (cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆ F_rest)) :=
    fun q c hq mx hmx => hFr q c hq mx (by
      unfold sfLocalCtxMem; simp only [BitVec.add_assoc]; fperm hmx)
  have hB := v2_extFramed_cell64_upd (v2 := 1#64) hA
  have hC : LkExtFramed ext (cell64 (st + 176#64) ln ⋆
      (cell64 (st + 168#64) 1#64 ⋆ cell64 (st + 184#64) pool ⋆ F_rest)) :=
    fun q c hq mx hmx => hB q c hq mx (by fperm hmx)
  have hD := v2_extFramed_cell64_upd (v2 := 0#64) hC
  exact fun q c hq mx hmx => hD q c hq mx (by
    unfold sfLocalCtxMem at hmx; simp only [BitVec.add_assoc] at hmx; fperm hmx)

private theorem v2_destroy_free_st_step {Γ : Env}
    {st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params' indices' minors' added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)}
    {stCap : Nat} {H1 H13 : LkHeapMap} {ext : AllocMap} {R : Bag}
    {envData0 envData1 : LkDecodeEnvData} {F : Mem 64 → Prop} {m13 : Mem 64} {Q : Post []}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hextSt : ext st = some stCap)
    (hpL' : params'.length = 16) (hiL' : indices'.length = 16) (hmL' : minors'.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hes1 : envData1.es = envData0.es)
    (hEnvEsNeSt : envData0.es ≠ 0#64 → envData0.es ≠ st)
    (hEnv1 : sfSafeEnvInv (H1, ext) envRaw envData1)
    (hAr1 : v2EnvRecArityOk (H1, ext) envData1)
    (hInv13 : v2HeapInv H13 (bagAdd envData1.bag R))
    (hle1_13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd envData1.bag R))) H1 H13)
    (hFrErase0 : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = envRaw ∨ (envData0.es ≠ 0#64 ∧ q = envData0.es) ∨ (∀ mF, F mF → q ∈ mF))
    (hm13 : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆ envData1.mem (H1, ext) envRaw ⋆
      v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy ctors
        nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
        tmpErr ⋆
      v2IndStCtxMem st 1#64 0#64 pool 1#64 0#64 nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      v2IndStArrsMem st params' indices' minors' added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
        vVec xs rulesArr tcSt ⋆
      region (st + 4952#64) (stCap - 4952) ⋆ F) m13)
    (hQ : ∀ m14,
      sfSafeEnvInv (H13, AllocMap.erase ext st) envRaw envData1 →
      v2EnvRecArityOk (H13, AllocMap.erase ext st) envData1 →
      (LkTwoZoneExtInv rt H13 LkPersistMap.empty (AllocMap.erase ext st) ⋆
       envData1.mem (H13, AllocMap.erase ext st) envRaw ⋆ F) m14 →
      Q () m14) :
    Γ "c0_mheap_free" [i64, i64] [] (rt, st, ()) m13 Q (fun _ _ _ _ => False) := by
  apply hFree
  have hmReg4952 : (region st 4952 ⋆ (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆
      envData1.mem (H1, ext) envRaw ⋆ region (st + 4952#64) (stCap - 4952) ⋆ F)) m13 :=
    v2_indSt_to_region4952 hpL' hiL' hmL' haL hsL htaL htiL huiL hbL huL hvL hxL hrL
      (by unfold v2IndStArrsMem at hm13; fperm hm13)
  have hmRegCap : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆ envData1.mem (H1, ext) envRaw ⋆ F)) m13 := by
    fperm hmReg4952
  rw [region_merge_eq (n := stCap) (by omega) (by omega)] at hmRegCap
  let ext' := AllocMap.erase ext st
  have hEnv1EsNe : envData1.es ≠ 0#64 → envData1.es ≠ st := by rw [hes1]; exact hEnvEsNeSt
  have hmEnvUpd : (LkTwoZoneExtInv rt H13 LkPersistMap.empty ext ⋆ region st stCap ⋆
      (envData1.mem (H13, ext') envRaw ⋆ F)) m13 := by
    have h1 := sep_mono (fun _ => v2_destroy_env_mem_mono (d := envData1) (HA := H1) (HB := H13)
      (extA := ext) (extB := ext')
      (fun c hne hqc => by simp only [ext', AllocMap.erase, hEnv1EsNe hne, ↓reduceIte]; exact hqc))
      (by fperm hmRegCap)
    fperm h1
  have hFrFinal : LkExtFramed ext' (envData1.mem (H13, ext') envRaw ⋆ F) := by
    intro q c hq mx hmx
    rcases hFrErase0 q c hq with rfl | ⟨hne, rfl⟩ | hF
    · exact sep_mem_of_left (P := envData1.mem (H13, ext') q) hmx (fun _ => v2_destroy_env_base_mem)
    · rw [← hes1] at hne
      have h1 : envData1.es = envData0.es := hes1; rw [← h1]
      exact sep_mem_of_left (P := envData1.mem (H13, ext') envRaw) hmx (fun _ =>
        v2_destroy_env_es_mem hne)
    · exact sep_mem_of_left (P := F) (by fperm hmx) hF
  refine lkTwoZoneExt_free_buf hstNe (by omega) hextSt hFrFinal hmEnvUpd fun m14 hm14 => ?_
  have hEnv13 : sfSafeEnvInv (H13, ext') envRaw envData1 :=
    sfSafeEnvInv_preserve (KeepRaw := fun q => envData1.es ≠ 0#64 ∧ q = envData1.es) hEnv1
      (lkDecodePreservesOn_of_heapLeOn
        (hle1_13.anti fun p hp => heapReach_mono_roots
          (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
        fun q c ⟨hne, hqe⟩ hraw => by
          subst hqe; simp only [ext', AllocMap.erase, hEnv1EsNe hne, ↓reduceIte]; exact hraw)
      hInv13.1.1
  have hAr13 : v2EnvRecArityOk (H13, ext') envData1 :=
    v2_destroy_envRecArityOk_mono hEnv1 hAr1 hInv13.1.1 hle1_13
  exact hQ m14 hEnv13 hAr13 (by fperm hm14)

private theorem v2_destroy_dec_arr_step {Γ : Env} {rt arrPtr n : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {Rrem : Bag} {xs : List (BitVec 64)}
    {F_arr : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hnLe : n.toNat ≤ xs.length) (hfit : xs.length * 8 < 2 ^ 64)
    (hInv : v2HeapInv H (bagAdd (v2BagOfArrPrefix n.toNat xs) Rrem))
    (hFr : LkExtFramed ext (array64 arrPtr xs ⋆ F_arr))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 arrPtr xs ⋆ F_arr) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      let xs' := List.replicate n.toNat 0#64 ++ xs.drop n.toNat
      LkHeapLeOn (HeapReach H (rcSupp Rrem)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' Rrem →
      LkExtFramed ext (array64 arrPtr xs' ⋆ F_arr) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 arrPtr xs' ⋆ F_arr) m' →
      Q () m') :
    Γ "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, arrPtr, n, ()) m Q (fun _ _ _ _ => False) := by
  apply hDecArr
  refine ⟨H, ext, Rrem, xs, F_arr, hnLe, hfit, hInv, hFr, hm, fun H' m' hle hsub hInv' hm' => ?_⟩
  let xs' := List.replicate n.toNat 0#64 ++ xs.drop n.toNat
  have hlen : xs'.length = xs.length := by simp [xs']; omega
  exact hQ H' m' hle hsub hInv' (v2_extFramed_array64_len hlen.symm hFr) hm'

private theorem v2_destroy_sub_comp {H0 H1 H2 : LkHeapMap}
    (h1 : ∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
    (h2 : ∀ p o', H2 p = some o' → ∃ o1, H1 p = some o1 ∧ o'.pay = o1.pay) :
    ∀ p o', H2 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay := fun p o' hp => by
  obtain ⟨o1, h1', e1⟩ := h2 p o' hp; obtain ⟨o0, h0', e0⟩ := h1 p o1 h1'
  exact ⟨o0, h0', e1.trans e0⟩

private theorem v2_destroy_le_cons {H1 H2 H3 : LkHeapMap} {A B : Bag}
    (h1 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd A B))) H1 H2)
    (h2 : LkHeapLeOn (HeapReach H2 (rcSupp B)) H2 H3) :
    LkHeapLeOn (HeapReach H1 (rcSupp B)) H1 H3 :=
  lkHeapLeOn_reach_trans
    (h1.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
    h2

theorem lk_v2_ind_destroy_wp (Γ : Env)
    (hErase : Γ.Has "lk_env_erase" v2EnvEraseSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxD : Γ.Has "lk_lctx_destroy" v2LctxDestroySpec)
    (hNgD : Γ.Has "lk_ngen_destroy" v2NgenDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q, lkV2IndDestroySpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_destroy.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_destroy]; rintro ⟨st, doRb, ⟨⟩⟩ m0 Q
    ⟨rt, pool, envRaw, tcSt, hooks, lparams, nparams, indType, indName, origTy, ctors, nctors,
      levels, indConst, resLvl, elimLvl, recNm, isNz, isImp, isK, hasPrj, hasEta, hasLE, isRec,
      tmpErr, lh, ln, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC, nMin, nAdd, tmpFv,
      params, indices, minors, added, seenCtors, tmpArgs, tmpIdxs, uIdxs, bU, uVec, vVec, xs,
      rulesArr, stCap, H0, ext, R, envData0, F,
      hstNe, hcap4952, hstFit, hextSt, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL,
      hxL, hrL, hnMin, hnIdx, hnP, hnAdd, hAddedLive, hEnv0, hAr0, hInv0, hFr0, hFrErase0,
      hm0, hQ⟩
  unfold Func.wp lk_v2_ind_destroy_body
  let stBag := v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
    resLvl indConst levels lh ngPfx
  let Hdr := v2IndStHdrMem st rt pool envRaw tcSt hooks lparams nparams indType indName origTy
    ctors nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
      tmpErr
  let Ctx := v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv
  let ArrTail2 := array64 (st + 1584#64) seenCtors ⋆
    array64 (st + 2096#64) tmpArgs ⋆ array64 (st + 2352#64) tmpIdxs ⋆
    array64 (st + 2480#64) uIdxs ⋆ array64 (st + 2608#64) bU ⋆
    array64 (st + 3120#64) uVec ⋆ array64 (st + 3632#64) vVec ⋆
    array64 (st + 4144#64) xs ⋆ array64 (st + 4400#64) rulesArr ⋆
    sfCtxMem (st + 4912#64) tcSt 0#64 64#64 128#64 0#32 0#32 ⋆ region (st + 4952#64) (stCap - 4952)
  let ArrTail := array64 (st + 1040#64) added ⋆ ArrTail2
  let stMem := Hdr ⋆ Ctx ⋆
    v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
      vVec xs rulesArr tcSt ⋆
    region (st + 4952#64) (stCap - 4952)
  let Hdr3 := cell64 (st + 24#64) tcSt ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
    cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 112#64) resLvl ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 128#64) recNm ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
    cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
    cell (t := i32) (st + 160#64) isRec ⋆ cell (t := i32) (st + 164#64) tmpErr
  let HdrTail := cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ Hdr3 ⋆ Ctx ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
    array64 (st + 528#64) minors ⋆ ArrTail ⋆ F
  have hEnvEsNeSt : envData0.es ≠ 0#64 → envData0.es ≠ st := fun hne =>
    v2_destroy_env_es_ne (m := m0) (R := LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      HdrTail) hne (by
      dsimp only [HdrTail, Hdr3, Ctx, ArrTail, ArrTail2]
      unfold v2IndStHdrMem v2IndStArrsMem at hm0; fperm hm0)
  have hmRt0 : (cell64 st rt ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      envData0.mem (H0, ext) envRaw ⋆ HdrTail)) m0 := by
    dsimp only [HdrTail, Hdr3, Ctx, ArrTail, ArrTail2]
    unfold v2IndStHdrMem v2IndStArrsMem at hm0; fperm hm0
  have hm0_box : Unit → _ := fun () => hm0; clear hm0
  sym => fsteps_nogrp; ftactic =>
    clear hmRt0
    have hm0 := hm0_box ()
    -- Step 1: Rollback `if (do_rollback != 0u)` via `wp_join_group`
    refine wp_join_group (ts := [])
      (fun () m1 => ∃ (H1 : LkHeapMap) (envData1 : LkDecodeEnvData),
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd stBag R))) H0 H1 ∧
        (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) ∧
        envData1.es = envData0.es ∧
        sfSafeEnvInv (H1, ext) envRaw envData1 ∧ v2EnvRecArityOk (H1, ext) envData1 ∧
        v2HeapInv H1 (bagAdd envData1.bag (bagAdd stBag R)) ∧
        LkExtFramed ext (envData1.mem (H1, ext) envRaw ⋆ stMem ⋆ F) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         envData1.mem (H1, ext) envRaw ⋆ stMem ⋆ F) m1)
      (fun _J () m1 ⟨H1, envData1, hle01, hsub01, hes1, hEnv1, hAr1, hInv1, hFr1, hm1⟩ => by
        -- Continuation after rollback `if`: dec 3 arrays + 7 opt fields + lctx + ngen + free(st)!
        dsimp only [Blocks.get]
        let R13 := bagAdd envData1.bag R
        let R12 := bagAdd (v2BagOfOptPtr ngPfx) R13
        let R11 := bagAdd (v2BagOfOptPtr lh) R12
        let R10 := bagAdd (v2BagOfOptPtr levels) R11
        let R9 := bagAdd (v2BagOfOptPtr indConst) R10
        let R8 := bagAdd (v2BagOfOptPtr resLvl) R9
        let R7 := bagAdd (v2BagOfOptPtr elimLvl) R8
        let R6 := bagAdd (v2BagOfOptPtr recNm) R7
        let R5 := bagAdd (v2BagOfOptPtr mMaj) R6
        let R_afterPar := bagAdd (v2BagOfOptPtr mC) R5
        let R_afterIdx := bagAdd (v2BagOfArrPrefix nPInit.toNat params) R_afterPar
        let R_afterMin := bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices) R_afterIdx
        have hInvMin : v2HeapInv H1 (bagAdd (v2BagOfArrPrefix nMin.toNat minors) R_afterMin) := by
          have hEq : bagAdd envData1.bag (bagAdd stBag R) =
              bagAdd (v2BagOfArrPrefix nMin.toNat minors) R_afterMin := by
            funext q
            unfold stBag v2IndStBag R_afterMin R_afterIdx R_afterPar R5 R6 R7 R8 R9 R10 R11 R12
              R13 bagAdd
            omega
          exact hEq ▸ hInv1
        have hmNMin : (cell64 (st + 248#64) nMin ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 208#64) nPInit ⋆
            cell64 (st + 216#64) nIdx ⋆ cell64 (st + 224#64) nIdxInit ⋆
            cell64 (st + 232#64) mMaj ⋆ cell64 (st + 240#64) mC ⋆ cell64 (st + 256#64) nAdd ⋆
            cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
            array64 (st + 400#64) indices ⋆ array64 (st + 528#64) minors ⋆ ArrTail ⋆ F)) m1 := by
          dsimp only [stMem, Ctx] at hm1; dsimp only [ArrTail, ArrTail2]
          unfold v2IndStCtxMem v2IndStArrsMem at hm1; fperm hm1
        have hm1_box : Unit → _ := fun () => hm1; clear hm1
        sym => fsteps; ftactic => {
  clear hmNMin; have hm1 := hm1_box ()
  let F_min := envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆ ArrTail ⋆ F
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_destroy_dec_arr_step (Rrem := R_afterMin) (F_arr := F_min) hDecArr (by omega) (by
    rw [hmL]; decide) hInvMin
    (fun q c hq mx hmx => hFr1 q c hq mx (by
      dsimp only [F_min, ArrTail, ArrTail2] at hmx; dsimp only [stMem]; unfold v2IndStArrsMem
      fperm hmx))
    (by dsimp only [stMem] at hm1; dsimp only [F_min, ArrTail, ArrTail2]
        unfold v2IndStArrsMem at hm1; fperm hm1)
    fun H2 m2 hle12 hsub12 hInv2 hFr2A hm2 => ?_
  let minors' := List.replicate nMin.toNat 0#64 ++ minors.drop nMin.toNat
  have hmL' : minors'.length = 64 := by simp [minors']; omega
  have hmNIdx : (cell64 (st + 224#64) nIdxInit ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 208#64) nPInit ⋆
      cell64 (st + 216#64) nIdx ⋆ cell64 (st + 232#64) mMaj ⋆ cell64 (st + 240#64) mC ⋆
      cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F)) m2 := by
    dsimp only [F_min, Ctx] at hm2; unfold v2IndStCtxMem at hm2; fperm hm2
  have hm2_box : Unit → _ := fun () => hm2; clear hm2
  sym => fsteps; ftactic =>
    clear hmNIdx; have hm2 := hm2_box ()
    let F_idx := envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_destroy_dec_arr_step (Rrem := R_afterIdx) (F_arr := F_idx) hDecArr (by omega) (by
      rw [hiL]; decide) hInv2
      (fun q c hq mx hmx => hFr2A q c hq mx (by dsimp only [F_idx, F_min] at hmx ⊢; fperm hmx))
      (by dsimp only [F_min] at hm2; dsimp only [F_idx]; fperm hm2)
      fun H3 m3 hle23 hsub23 hInv3 hFr3A hm3 => ?_
    let indices' := List.replicate nIdxInit.toNat 0#64 ++ indices.drop nIdxInit.toNat
    have hiL' : indices'.length = 16 := by simp [indices']; omega
    have hmNPar : (cell64 (st + 208#64) nPInit ⋆ (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nIdx ⋆
        cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices' ⋆
        array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F)) m3 := by
      dsimp only [F_idx, Ctx] at hm3; unfold v2IndStCtxMem at hm3; fperm hm3
    have hm3_box : Unit → _ := fun () => hm3; clear hm3
    sym => fsteps; ftactic =>
      clear hmNPar; have hm3 := hm3_box ()
      let F_par := envData1.mem (H1, ext) envRaw ⋆ Hdr ⋆ Ctx ⋆
        array64 (st + 400#64) indices' ⋆ array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_destroy_dec_arr_step (Rrem := R_afterPar) (F_arr := F_par) hDecArr (by omega) (by
        rw [hpL]; decide) hInv3
        (fun q c hq mx hmx => hFr3A q c hq mx (by dsimp only [F_par, F_idx] at hmx ⊢; fperm hmx))
        (by dsimp only [F_idx] at hm3; dsimp only [F_par]; fperm hm3)
        fun H4 m4 hle34 hsub34 hInv4 hFr4A hm4 => ?_
      let params' := List.replicate nPInit.toNat 0#64 ++ params.drop nPInit.toNat
      have hpL' : params'.length = 16 := by simp [params']; omega
      let F_tail := envData1.mem (H1, ext) envRaw ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
        cell64 (st + 24#64) tcSt ⋆ cell64 (st + 32#64) hooks ⋆ cell64 (st + 40#64) lparams ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
        cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
        cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
        cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
        cell (t := i32) (st + 160#64) isRec ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
        cell64 (st + 208#64) nPInit ⋆ cell64 (st + 216#64) nIdx ⋆ cell64 (st + 224#64) nIdxInit ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆ cell64 (st + 264#64) tmpFv ⋆
        array64 (st + 272#64) params' ⋆ array64 (st + 400#64) indices' ⋆
        array64 (st + 528#64) minors' ⋆ ArrTail ⋆ F
      let OptRest := sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F_tail
      have hFr4F : LkExtFramed ext (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
          cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆ OptRest) :=
        fun q c hq mx hmx => hFr4A q c hq mx (by
          dsimp only [F_par, Hdr, Ctx, OptRest, F_tail] at hmx ⊢
          unfold v2IndStHdrMem v2IndStCtxMem; fperm hmx)
      have hm4_c : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ cell64 (st + 240#64) mC ⋆
          (cell64 (st + 232#64) mMaj ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 96#64) levels ⋆ OptRest)) m4 := by
        dsimp only [F_par, Hdr, Ctx] at hm4; dsimp only [OptRest, F_tail]
        unfold v2IndStHdrMem v2IndStCtxMem at hm4; fperm hm4
      sym => fsteps_nogrp; ftactic => {
  refine v2_destroy_opt_dec_join (Rrem := R5) hDec rfl hInv4
    (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx)) hm4_c
    fun H5 m5 hle45 hsub45 hInv5 hm5 => ?_
  sym => fsteps_nogrp; ftactic =>
    refine v2_destroy_opt_dec_join (Rrem := R6) hDec rfl hInv5
      (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
      (by fperm hm5 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆ cell64 (st + 232#64) mMaj ⋆
        (cell64 (st + 240#64) mC ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆
         cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
         cell64 (st + 96#64) levels ⋆ OptRest)) m5)
      fun H6 m6 hle56 hsub56 hInv6 hm6 => ?_
    sym => fsteps_nogrp; ftactic =>
      refine v2_destroy_opt_dec_join (Rrem := R7) hDec rfl hInv6
        (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
        (by fperm hm6 : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆ cell64 (st + 128#64) recNm ⋆
          (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 96#64) levels ⋆ OptRest)) m6)
        fun H7 m7 hle67 hsub67 hInv7 hm7 => ?_
      sym => fsteps_nogrp; ftactic =>
        refine v2_destroy_opt_dec_join (Rrem := R8) hDec rfl hInv7
          (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
          (by fperm hm7 : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
            cell64 (st + 120#64) elimLvl ⋆ (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
            cell64 (st + 128#64) recNm ⋆ cell64 (st + 112#64) resLvl ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆ OptRest)) m7)
          fun H8 m8 hle78 hsub78 hInv8 hm8 => ?_
        sym => fsteps_nogrp; ftactic =>
          refine v2_destroy_opt_dec_join (Rrem := R9) hDec rfl hInv8
            (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
            (by fperm hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆
              cell64 (st + 112#64) resLvl ⋆ (cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
              cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆
              cell64 (st + 104#64) indConst ⋆ cell64 (st + 96#64) levels ⋆ OptRest)) m8)
            fun H9 m9 hle89 hsub89 hInv9 hm9 => ?_
          sym => fsteps_nogrp; ftactic =>
            refine v2_destroy_opt_dec_join (Rrem := R10) hDec rfl hInv9
              (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
              (by fperm hm9 : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext ⋆
                cell64 (st + 104#64) indConst ⋆ (cell64 (st + 240#64) mC ⋆
                cell64 (st + 232#64) mMaj ⋆ cell64 (st + 128#64) recNm ⋆
                cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
                cell64 (st + 96#64) levels ⋆ OptRest)) m9)
              fun H10 m10 hle9a hsub9a hInv10 hm10 => ?_
            sym => fsteps_nogrp; ftactic =>
              refine v2_destroy_opt_dec_join (Rrem := R11) hDec rfl hInv10
                (fun q c hq mx hmx => hFr4F q c hq mx (by fperm hmx))
                (by fperm hm10 : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext ⋆
                  cell64 (st + 96#64) levels ⋆ (cell64 (st + 240#64) mC ⋆
                  cell64 (st + 232#64) mMaj ⋆ cell64 (st + 128#64) recNm ⋆
                  cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 112#64) resLvl ⋆
                  cell64 (st + 104#64) indConst ⋆ OptRest)) m10)
                fun H11 m11 hleab hsubab hInv11 hm11 => ?_
              let F_7 := cell64 (st + 240#64) mC ⋆ cell64 (st + 232#64) mMaj ⋆
                cell64 (st + 128#64) recNm ⋆ cell64 (st + 120#64) elimLvl ⋆
                cell64 (st + 112#64) resLvl ⋆ cell64 (st + 104#64) indConst ⋆
                cell64 (st + 96#64) levels ⋆ F_tail
              let F_lctx := sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F_7
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hLctxD; dsimp only [vals, Arg.val]
                refine ⟨lh, ln, pool, H11, ext, R12, F_lctx, hInv11,
                  fun q c hq mx hmx => hFr4F q c hq mx (by
                    dsimp only [F_lctx, F_7] at hmx; dsimp only [OptRest]; fperm hmx),
                  by dsimp only [OptRest] at hm11; dsimp only [F_lctx, F_7]; fperm hm11,
                  fun H12 m12 hlebc hsubbc hInv12 hm12 => ?_⟩
                let F_ng := sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ F_7
                have hFr5 : LkExtFramed ext (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F_ng) := by
                  have hA := v2_destroy_fr_after_lctx (F_rest := F_lctx)
                    (fun q c hq mx hmx => hFr4F q c hq mx (by
                      dsimp only [F_lctx, F_7] at hmx; dsimp only [OptRest]; fperm hmx))
                  exact fun q c hq mx hmx => hA q c hq mx (by
                    dsimp only [F_ng, F_lctx] at hmx ⊢; fperm hmx)
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hNgD; dsimp only [vals, Arg.val]
                  refine ⟨ngPfx, ngIdx, H12, ext, R13, F_ng, hInv12, hFr5,
                    by dsimp only [F_lctx] at hm12; dsimp only [F_ng]; fperm hm12,
                    fun H13 m13 hlecd hsubcd hInv13 hm13 => ?_⟩
                  have hle1_13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd envData1.bag R))) H1
                      H13 :=
                    v2_destroy_le_cons (v2_destroy_le_cons (v2_destroy_le_cons (v2_destroy_le_cons
                      (v2_destroy_le_cons (v2_destroy_le_cons (v2_destroy_le_cons
                        (v2_destroy_le_cons (v2_destroy_le_cons (v2_destroy_le_cons
                          (v2_destroy_le_cons hle12 hle23) hle34) hle45) hle56) hle67) hle78)
                        hle89) hle9a) hleab) hlebc) hlecd
                  have hle0_13 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H13 :=
                    lkHeapLeOn_reach_trans
                      (hle01.anti fun _ hp => heapReach_mono_roots
                        (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
                      (hle1_13.anti fun _ hp => heapReach_mono_roots
                        (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
                  have hsub0_13 : ∀ p o', H13 p = some o' → ∃ o0, H0 p = some o0 ∧
                      o'.pay = o0.pay :=
                    v2_destroy_sub_comp hsub01 (v2_destroy_sub_comp hsub12
                      (v2_destroy_sub_comp hsub23 (v2_destroy_sub_comp hsub34
                      (v2_destroy_sub_comp hsub45 (v2_destroy_sub_comp hsub56
                      (v2_destroy_sub_comp hsub67 (v2_destroy_sub_comp hsub78
                      (v2_destroy_sub_comp hsub89 (v2_destroy_sub_comp hsub9a
                      (v2_destroy_sub_comp hsubab (v2_destroy_sub_comp hsubbc hsubcd)))))))))))
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_destroy_free_st_step hFree hstNe hcap4952 hstFit hextSt
                      hpL' hiL' hmL' haL hsL htaL htiL huiL hbL huL hvL hxL hrL
                      hes1 hEnvEsNeSt hEnv1 hAr1 hInv13 hle1_13 hFrErase0
                      (by dsimp only [F_ng, F_7, F_tail, ArrTail, ArrTail2] at hm13
                          unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem; fperm hm13)
                      fun m14 hEnv13 hAr13 hm14 => ?_
                    sym => fsteps; ftactic =>
                      exact hQ H13 envData1 m14 hle0_13 hsub0_13 hes1 hEnv13 hAr13 hInv13 hm14
      }
        })
      fun Jrb hJrb => ?_
    -- Rollback branch: `if (do_rollback != 0u) { ... }`
    by_cases hRb : doRb = 0#32
    · subst hRb
      sym => fsteps; ftactic =>
        exact ⟨H0, envData0, LkHeapLeOn.refl _ H0, fun _ _ h => ⟨_, h, rfl⟩,
          rfl, hEnv0, hAr0, hInv0, hFr0, hm0⟩
    · have hRbLive := hAddedLive hRb
      have hmN0 : (cell64 (st + 256#64) nAdd ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
          envData0.mem (H0, ext) envRaw ⋆ Hdr ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 208#64) nPInit ⋆
          cell64 (st + 216#64) nIdx ⋆ cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
          cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
          array64 (st + 528#64) minors ⋆ ArrTail ⋆ F)) m0 := by
        dsimp only [Hdr, ArrTail, ArrTail2]; unfold v2IndStCtxMem v2IndStArrsMem at hm0; fperm hm0
      have hm0b : Unit → _ := fun () => hm0; clear hm0
      sym => fsteps_nogrp; ftactic => {
  clear hmN0
  have hm0 := hm0b ()
  let invRb : (BitVec 64 × LkHeapMap × LkDecodeEnvData) → Mem 64 → Prop :=
    fun ⟨k, Hk, edk⟩ m =>
      k.toNat ≤ nAdd.toNat ∧
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd stBag R))) H0 Hk ∧
      (∀ p o', Hk p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) ∧
      edk.es = envData0.es ∧
      sfSafeEnvInv (Hk, ext) envRaw edk ∧ v2EnvRecArityOk (Hk, ext) edk ∧
      v2HeapInv Hk (bagAdd edk.bag (bagAdd stBag R)) ∧
      LkExtFramed ext (edk.mem (Hk, ext) envRaw ⋆ stMem ⋆ F) ∧
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ edk.mem (Hk, ext) envRaw ⋆ stMem ⋆ F) m
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap × LkDecodeEnvData)
    (fun s => (s.1, ())) (fun s => s.1.toNat) (fun _ => True) invRb emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
        exact hL (nAdd, H0, envData0) m0 trivial (by
          rw [sep_emp]; exact ⟨Nat.le_refl _, LkHeapLeOn.refl _ H0,
            fun _ _ h => ⟨_, h, rfl⟩, rfl, hEnv0, hAr0, hInv0, hFr0, hm0⟩))
    fun _L ⟨k, Hk, edk⟩ mI _ hmI ih => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨hkLe, hleK, hsubK, hesK, hEnvK, hArK, hInvK, hFrK, hmK⟩
  dsimp only [Blocks.get]
  by_cases hk0 : k = 0#64
  · subst hk0
    sym => fsteps; ftactic =>
      exact ⟨Hk, edk, hleK, hsubK, hesK, hEnvK, hArK, hInvK, hFrK, hmK⟩
  · have hkPos : 0 < k.toNat :=
      Nat.pos_of_ne_zero fun h => hk0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hkm1 : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
    have hkmLt : (k - 1#64).toNat < added.length := by omega
    have hIdxDiv : ((k - 1#64) * 8#64).toNat / 8 = (k - 1#64).toNat := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hGetEq : added[((k - 1#64) * 8#64).toNat / 8]'(by omega) =
        added[(k - 1#64).toNat]'hkmLt := by congr 1
    have hmPE : (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
        array64 (st + 1040#64) added ⋆ (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆
        edk.mem (Hk, ext) envRaw ⋆ cell64 st rt ⋆ Hdr3 ⋆ Ctx ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 400#64) indices ⋆ array64 (st + 528#64) minors ⋆ ArrTail2 ⋆ F)) mI := by
      dsimp only [stMem, Hdr] at hmK; dsimp only [Hdr3, ArrTail2]
      unfold v2IndStHdrMem v2IndStArrsMem at hmK; fperm hmK
    have hmK_box : Unit → _ := fun () => hmK; clear hmK
    have hgt0 : (0#64 : BitVec 64).ult k = true := by simpa [BitVec.ult] using hkPos
    sym => fsteps; ftactic =>
      have hmK := hmK_box ()
      obtain ⟨nmV, hnm0, hnmR0⟩ := hRbLive (k - 1#64).toNat (by omega) hkmLt
      have hnmK : LiveNameIn Hk (added[(k - 1#64).toNat]'hkmLt) nmV :=
        liveNameIn_mono_on hleK v2Step hnmR0 hnm0
      have hnmRK : HeapReach Hk (rcSupp (bagAdd stBag R)) (added[(k - 1#64).toNat]'hkmLt) :=
        v2RMono hleK hnmR0
      apply wp_call_of_spec; apply hErase; dsimp only [vals, Arg.val]; rw [hGetEq]
      refine ⟨Hk, ext, bagAdd stBag R, nmV, edk, stMem ⋆ F,
        hEnvK, hArK, hnmK, hnmRK, hInvK,
        fun q c hq mx hmx => hFrK q c hq mx (by fperm hmx), by fperm hmK,
        fun _ Hk' edk' mI' hleStep hsubStep hesStep hEnvK' hArK' hInvK' hFrK' hmK' => ?_⟩
      sym => fsteps; ftactic =>
        exact ih (k - 1#64, Hk', edk') mI' (by dsimp only; rw [hkm1]; omega) trivial
          (by rw [sep_emp]; exact ⟨by rw [hkm1]; omega,
            lkHeapLeOn_reach_trans hleK hleStep,
            v2_destroy_sub_comp hsubK hsubStep,
            hesStep.trans hesK, hEnvK', hArK', hInvK',
            fun q c hq mx hmx => hFrK' q c hq mx (by fperm hmx),
            by fperm hmK'⟩)
      }

end

#assert_std3 v2IndStBag
#assert_std3 v2_indSt_to_region4952
#assert_std3 v2_region4952_to_indSt
#assert_std3 lkV2IndMkLocalForSpec
#assert_std3 lk_v2_ind_mk_local_for_wp
#assert_std3 lkV2IndAddConstSpec
#assert_std3 lk_v2_ind_add_const_wp
#assert_std3 lkV2IndDestroySpec
#assert_std3 lk_v2_ind_destroy_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeStOps
