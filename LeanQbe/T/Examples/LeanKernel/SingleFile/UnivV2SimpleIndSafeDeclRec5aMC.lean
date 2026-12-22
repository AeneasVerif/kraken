/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5b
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aMC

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
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeDeclRec5c UnivV2SimpleIndSafeDeclRec5cHead
open UnivV2SimpleIndSafeDeclRec5b
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec5aMC leaked arch imports: {arch.toList}"

public section

/-! ## 1. Continuation Extractor & Small Helpers -/

/-- Exact continuation at `lk_inc(st->elim_level); cty0 = lk_expr_mk_sort(...)` (second half of
Pass 5a-tail). -/
@[expose] def v2DrPass5aMCExpr (st rt : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 24 (v2DrPass5aTailExpr st rt)

private theorem v2_dr_5ab_ctor_list_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {cs : List LkConstructor} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) cs p) :
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty) cs p :=
  lkListRealizes_monoOn hle.to_lkHeapMonoOn v2Step
    (fun _ _ hR h => by
      rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
      have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
      have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
      exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hR hc,
        liveNameIn_mono_on hle v2Step (TwoZoneReach.step hR h1) hnm,
        liveExprIn_mono_on hle v2Step (TwoZoneReach.step hR h2) hty⟩)
    hp hL

private theorem v2_dr_5ab_cell64_as_arr (a v : BitVec 64) : array64 a [v] = cell64 a v := by
  funext m; simp [array64, sep_emp]

private theorem v2_dr_5ab_liveLevel_ne_zero {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | param _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem v2_dr_5ab_liveLevel_liveObj {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [h]; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | max _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | imax _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | param _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp

/-! ## 3. Pass 5a-Tail Part 2 (`cty0..cty2`, `nm_mot`, `m_C`) & Part 1 (`mty0`, `mty`, `nm_t`,
  `m_major`) -/

private theorem v2_dr_5a_opt_dec_join {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh1 ln1 x y : BitVec 64} {te1 : BitVec 32}
    {H1' H2' : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lctxN1 : List (BitVec 64)} {RbaseM : Bag} {F : Mem 64 → Prop} {m2' : Mem 64}
    {bD : Tup Cont [[]] → Blocks Val Cont [i32] [[]]}
    {eD : Tup Cont [[]] → Expr Val Cont [i32]}
    (_hle12 : LkHeapLeOn (HeapReach H1' (rcSupp (bagAdd (v2BagOfOptPtr x) RbaseM))) H1' H2')
    (_hy2 : y ≠ 0#64 → ∃ yE, LiveExprIn H2' y yE)
    (_hTc2 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2' ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr y) (bagAdd (v2BagOfOptPtr x) RbaseM)) F m2')
    (hEn : ∀ (JD : Cont []),
      (∀ H3' m3', LkHeapLeOn (HeapReach H1' (rcSupp RbaseM)) H1' H3' →
        (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
          (bagAdd (v2BagOfOptPtr y) RbaseM) F m3' → JD () m3') →
      wp Γ Q (fun _ _ _ _ => False) (eD (JD, ())) m2')
    (hBd : ∀ (JD : Cont []) (H3' : LkHeapMap) (m3' : Mem 64),
      LkHeapLeOn (HeapReach H1' (rcSupp RbaseM)) H1' H3' →
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) RbaseM) F m3' →
      wp Γ Q (fun _ _ _ _ => False) (Blocks.get (bD (JD, ())) .here ()) m3') :
    wp Γ Q (fun _ _ _ _ => False) (.group (sig := [[]]) bD eD) m2' :=
  wp_join_group (ts := [])
    (fun () m3' => ∃ H3', LkHeapLeOn (HeapReach H1' (rcSupp RbaseM)) H1' H3' ∧
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) RbaseM) F m3')
    (fun JD () m3' ⟨H3', hle3, hy3, hTc3⟩ => hBd JD H3' m3' hle3 hy3 hTc3)
    (fun JD hJD => hEn JD fun H3' m3' hle3 hy3 hTc3 => hJD () m3' ⟨H3', hle3, hy3, hTc3⟩)

private theorem v2_dr_5a_do_opt_dec {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh1 ln1 x y : BitVec 64} {te1 : BitVec 32}
    {H1' H2' : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lctxN1 : List (BitVec 64)} {RbaseM : Bag} {F : Mem 64 → Prop} {m2' : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hle12 : LkHeapLeOn (HeapReach H1' (rcSupp (bagAdd (v2BagOfOptPtr x) RbaseM))) H1' H2')
    (hy2 : y ≠ 0#64 → ∃ yE, LiveExprIn H2' y yE)
    (hTc2 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2' ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr y) (bagAdd (v2BagOfOptPtr x) RbaseM)) F m2')
    (JD : Cont [])
    (hJD : ∀ H3' m3', LkHeapLeOn (HeapReach H1' (rcSupp RbaseM)) H1' H3' →
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) RbaseM) F m3' → JD () m3') :
    wp Γ Q (fun _ _ _ _ => False)
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
               args := (Arg.var x, Arg.imm 0, ()) } fun p =>
        .jnz (Arg.var p.1)
          (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var x,
            ()) fun _ => .jump JD ())
          (.jump JD ())) m2' := by
  by_cases hx0 : x = 0#64
  · subst hx0
    sym => fsteps; ftactic =>
      exact hJD H2' m2'
        (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        hy2 (v2_pos_tcPre_rebag (fun q => by
          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2)
  · sym => fsteps; ftactic =>
      have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr x) (bagAdd (v2BagOfOptPtr y)
        RbaseM)) (fun q => by simp only [bagAdd]; omega) hTc2
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hx0 hTc2_d fun _ H3 m3 hle23 hTc3 => ?_
      have hle13 : LkHeapLeOn (HeapReach H1' (rcSupp RbaseM)) H1' H3 :=
        lkHeapLeOn_reach_trans
          (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      have hy3 : y ≠ 0#64 → ∃ yE, LiveExprIn H3 y yE := fun hne => by
        obtain ⟨yE, hyE⟩ := hy2 hne
        exact ⟨yE, liveExprIn_mono_on hle23 v2Step
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hyE⟩
      dsimp only [wp]; exact hJD H3 m3 hle13 hy3 hTc3

private theorem v2_dr_5a_mC_ret_oom {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 lh' ln' ng' nIdxInit1 mMaj1 : BitVec 64}
    {tmpErr0 isK hasLE te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      indices1 lctxN' : List (BitVec 64)}
    {H0 H' : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m' : Mem 64}
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hadd0 : added0.length = 68)
    (hrul0 : rulesArr0.length = 64) (hidx1 : indices1.length = 16)
    (hnIdxEq : nIdxInit1 = nindices) (hng' : ng'.toNat ≤ ngIdx0.toNat + 2600000)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hle0' : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H')
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te1 H' ext1 ed0 td1 lctxN'
      (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (v2BagOfOptPtr mMaj1))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m')
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    Q (15#32, ()) m' := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  have hTc'' := v2_pos_tcPre_rebag
    (R2 := bagAdd (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors0)
      (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (bagAdd (v2BagOfOptPtr 0#64)
        (v2BagOfOptPtr mMaj1)))) Rbase)
    (fun q => by simp [Rbase, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr, bagEmpty]) hTc'
  exact hQ 15#32 te1 lh' ln' ng' 0#64 0#64 mMaj1 nIdxInit1 mMaj1 nAdd0
    ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN'
    H' ext1 ed0 td1 m' hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx1 hadd0 hrul0
    (by rw [hnIdxEq]; omega) (by simp) (by omega) hng' hle0' hKeep1
    (v2_dr_add_live_mono hAddLive0 hle0') (fun h => absurd h (by decide)) hTc''

private theorem v2_dr_5a_mC_peel_tf
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng1 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN1 : List (BitVec 64)}
    {H3 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hTc3 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m3) :
    (cell64 (st + 232#64) mMaj1 ⋆ cell64 (st + 264#64) tmpFv0 ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
       td1.mem (H3, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
            array64 (st + 528#64) minors0 ⋆ array64 (st + 2352#64) ti0 ⋆
            array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) bu0 ⋆
            array64 (st + 3120#64) uv0 ⋆ array64 (st + 3632#64) vv0 ⋆
            array64 (st + 4144#64) xs0 ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
            cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
            cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
            cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 256#64) nAdd0 ⋆
            array64 (st + 400#64) indices1 ⋆ array64 (st + 1040#64) added0 ⋆
            array64 (st + 4400#64) rulesArr0 ⋆ F)))) m3 := by
  have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
    v2RecFullExtraMem at hm
  unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm

private theorem v2_dr_5a_mC_upd_tf
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng1 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN1 : List (BitVec 64)}
    {H3 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m3 m3s : Mem 64}
    (hTc3 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m3)
    (hm3s : (cell64 (st + 264#64) mMaj1 ⋆ cell64 (st + 232#64) mMaj1 ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
       td1.mem (H3, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
            array64 (st + 528#64) minors0 ⋆ array64 (st + 2352#64) ti0 ⋆
            array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) bu0 ⋆
            array64 (st + 3120#64) uv0 ⋆ array64 (st + 3632#64) vv0 ⋆
            array64 (st + 4144#64) xs0 ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
            cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
            cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
            cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 256#64) nAdd0 ⋆
            array64 (st + 400#64) indices1 ⋆ array64 (st + 1040#64) added0 ⋆
            array64 (st + 4400#64) rulesArr0 ⋆ F)))) m3s) :
    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m3s :=
  v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ng1) (mC2 := 0#64)
    (nMin2 := 0#64) (tf2 := mMaj1) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
    (nAdd2 := nAdd0) (e2 := te1) (ta2 := ta0) (min2 := minors0) (ti2 := ti0)
    (ui2 := ui0) (bu2 := bu0) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0)
    (idx2 := indices1) (add2 := added0) (rul2 := rulesArr0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hTc3 hTc3.2.2.2.2.2.2.2.1 hTc3.2.2.2.2.2.2.2.2.1
    (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
      unfold v2IndTcOuterMem v2IndPosExtraMem at hm3s; fperm hm3s)

private theorem v2_dr_5a_mC_peel_mc
    {st rt pool envRaw stRaw lh2 ln2 nparams indName indConst ngPfx ng2 nindices levels recNm
      lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN2 : List (BitVec 64)}
    {H11 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m11 : Mem 64}
    (hTc11 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te1 H11 ext1 ed0 td1 lctxN2 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m11) :
    (cell64 (st + 240#64) 0#64 ⋆
      (LkTwoZoneExtInv rt H11 LkPersistMap.empty ext1 ⋆
       td1.mem (H11, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H11, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta0
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 264#64) mMaj1 ⋆
            array64 (st + 528#64) minors0 ⋆ array64 (st + 2352#64) ti0 ⋆
            array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) bu0 ⋆
            array64 (st + 3120#64) uv0 ⋆ array64 (st + 3632#64) vv0 ⋆
            array64 (st + 4144#64) xs0 ⋆
            v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr0 F)))) m11 := by
  have hm := hTc11.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
  unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm

private theorem v2_dr_5a_mC_store_mc_post
    {st rt pool envRaw stRaw lh2 ln2 nparams indName indConst ngPfx ng2 nindices levels recNm
      lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 cfv : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN2 : List (BitVec 64)}
    {H1 H11 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {majFid mCFid : LkName} {F : Mem 64 → Prop} {m11 m11s : Mem 64}
    (hcfv0 : cfv ≠ 0#64) (hcfvL11 : LiveExprIn H11 cfv (.fvar mCFid))
    (hmMajL1 : LiveExprIn H1 mMaj1 (.fvar majFid))
    (hmMajR1 : HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest))) mMaj1)
    (hIdx1Ok : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
      ∃ fid, LiveExprIn H1 (indices1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
    (hle111 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat
      indices1) (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 H11)
    (hTc11 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te1 H11 ext1 ed0 td1 lctxN2
      (bagAdd (v2BagOfOptPtr cfv) (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m11)
    (hm11s : (cell64 (st + 240#64) cfv ⋆
      (LkTwoZoneExtInv rt H11 LkPersistMap.empty ext1 ⋆
       td1.mem (H11, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H11, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta0
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 264#64) mMaj1 ⋆
            array64 (st + 528#64) minors0 ⋆ array64 (st + 2352#64) ti0 ⋆
            array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) bu0 ⋆
            array64 (st + 3120#64) uv0 ⋆ array64 (st + 3632#64) vv0 ⋆
            array64 (st + 4144#64) xs0 ⋆
            v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr0 F)))) m11s) :
    let Rpre' := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr cfv) (v2BagOfOptPtr mMaj1))
    let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
    v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te1 H11 ext1 ed0 td1 lctxN2
      (bagAdd Rpre' Rbase)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta0
        (v2RecBuildExtraMem st levels recNm cfv 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m11s ∧
    (∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
      ∃ fid, LiveExprIn H11 (indices1[k]'hkl) (.fvar fid) ∧
        HeapReach H11 (rcSupp (bagAdd Rpre' Rbase)) (indices1[k]'hkl)) ∧
    (∃ majFid', LiveExprIn H11 mMaj1 (.fvar majFid') ∧
      HeapReach H11 (rcSupp (bagAdd Rpre' Rbase)) mMaj1) ∧
    (∃ mCFid', LiveExprIn H11 cfv (.fvar mCFid') ∧
      HeapReach H11 (rcSupp (bagAdd Rpre' Rbase)) cfv) := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Rmaj := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (v2BagOfOptPtr mMaj1)
  let RbaseM := bagAdd Rmaj Rbase
  let Rpre' := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
    (bagAdd (v2BagOfOptPtr cfv) (v2BagOfOptPtr mMaj1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact v2_rec_full_tcPre_upd (lh2 := lh2) (ln2 := ln2) (ng2 := ng2) (mC2 := cfv)
      (nMin2 := 0#64) (tf2 := mMaj1) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
      (nAdd2 := nAdd0) (e2 := te1) (ta2 := ta0) (min2 := minors0) (ti2 := ti0)
      (ui2 := ui0) (bu2 := bu0) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0)
      (idx2 := indices1) (add2 := added0) (rul2 := rulesArr0)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hTc11 hTc11.2.2.2.2.2.2.2.1
      (by
        have hEq : bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
            (bagAdd (v2BagOfOptPtr cfv) RbaseM))) =
            bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
              (bagAdd Rpre' Rbase))) := by
          funext q; simp only [RbaseM, Rmaj, Rpre', Rbase, bagAdd]; omega
        exact hEq ▸ hTc11.2.2.2.2.2.2.2.2.1)
      (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          unfold v2IndTcOuterMem v2IndPosExtraMem at hm11s; fperm hm11s)
  · intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hIdx1Ok k hk hkl
    exact ⟨fid, liveExprIn_mono_on hle111 v2Step hR hL,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2RMono hle111 hR)⟩
  · exact ⟨majFid, liveExprIn_mono_on hle111 v2Step hmMajR1 hmMajL1,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2RMono hle111 hmMajR1)⟩
  · exact ⟨mCFid, hcfvL11, TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcfv0, ↓reduceIte, bagSingle]; omega)⟩

theorem v2_dr_pass5a_mC_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 nIdxInit1 mMaj1 : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      indices1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE : LkExpr}
    {elimLvlV : LkLevel} {lps : List LkName} {lvlUs : List LkLevel}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hMkStr : Γ.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hInfImp : Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hBuildMinor : Γ.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hTiNe : st + 2352#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hidx1 : indices1.length = 16) (hnIdxEq : nIdxInit1 = nindices)
    (hng1Bud : ng1.toNat + 1 + ctorList.length * 40000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) levels)
    (hElim0 : LiveLevelIn H0 elimLvl elimLvlV) (hElimDb : elimLvlV.DepthBounded)
    (hElimR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) elimLvl)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hIdx1Ok : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
      ∃ fid, LiveExprIn H1 (indices1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
    (hmMaj1Ok : ∃ majFid, LiveExprIn H1 mMaj1 (.fvar majFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (v2BagOfOptPtr mMaj1)) (bagAdd (v2BagOfOptPtr ngPfx) rest))) mMaj1)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (v2BagOfOptPtr mMaj1))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5aMCExpr st rt) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Rmaj := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (v2BagOfOptPtr mMaj1)
  let RbaseM := bagAdd Rmaj Rbase
  have hSub0M : ∀ q, rcSupp Rbase q → rcSupp RbaseM q := fun q hq => by
    simp only [rcSupp, RbaseM, bagAdd] at hq ⊢; omega
  have hElim1 := liveLevelIn_mono_on hle01 v2Step hElimR0 hElim0
  have hElimNe : elimLvl ≠ 0#64 := v2_dr_5ab_liveLevel_ne_zero hElim1
  have hElimR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      RbaseM)))) elimLvl :=
    heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega) (v2RMono hle01 hElimR0)
  obtain ⟨majFid, hmMajL1, hmMajR1⟩ := hmMaj1Ok
  conv => arg 4; whnf
  obtain ⟨_, hm1_el⟩ : ∃ R, (cell64 (st + 120#64) elimLvl ⋆ R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
      v2RecFullExtraMem at hm
    exact ⟨_, by fperm hm⟩
  sym => fsteps; ftactic =>
    clear hm1_el
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hElimNe hTc1 (v2_dr_5ab_liveLevel_liveObj hElim1)
      (Or.inr (Or.inr hElimR1)) fun m2 hle12 hTc2 => ?_
    obtain ⟨hle02, hle12_r⟩ := v2_dr_le_step hSub0M
      (fun q hq => by simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
      hle01 (LkHeapLeOn.refl _ H1) hle12
    have hElim2 := liveLevelIn_mono_on hle02 v2Step hElimR0 hElim0
    obtain ⟨_, hm2_el⟩ : ∃ R, (cell64 (st + 120#64) elimLvl ⋆ R) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm
      exact ⟨_, by fperm hm⟩
    sym => fsteps; ftactic =>
      clear hm2_el
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_expr_mk_sort_step hMkSort hElimNe hTc2 hElim2 hElimDb fun cty0 H3 m3 hle23
        hcty0Ok hTc3 => ?_
      have hle23_r : LkHeapLeOn (HeapReach (LkHeapMap.incAtN H1 elimLvl 1) (rcSupp RbaseM))
          (LkHeapMap.incAtN H1 elimLvl 1) H3 :=
        hle23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega) hp
      have hle13 := lkHeapLeOn_reach_trans hle12_r hle23_r
      have hm3_tf := v2_dr_5a_mC_peel_tf hTc3
      sym => fsteps_nogrp; ftactic =>
        rename_i m3s hm3s
        clear hm3_tf
        have hTc3s := v2_dr_5a_mC_upd_tf hTc3 (by fperm hm3s)
        -- `cty1 = (cty0 != 0) ? mk_pi([m_major], cty0) : 0; if (cty0 != 0) dec(cty0);`
        refine wp_join_group (ts := [i64])
          (fun (cty1, ()) m4 => ∃ H4, LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr cty0)
            RbaseM))) H3 H4 ∧
            (cty1 ≠ 0#64 → ∃ e, LiveExprIn H4 cty1 e) ∧
            v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H4 ext1 ed0 td1 lctxN1
              (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr cty0) RbaseM))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
                (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                    indices1 added0 rulesArr0 F))) m4)
          (fun _J1 ⟨cty1, ()⟩ m4 ⟨H4, hle34, hcty1Ok, hTc4⟩ => by
            refine v2_dr_5a_opt_dec_join hle34 hcty1Ok hTc4
              (fun JD1 hJD1 => v2_dr_5a_do_opt_dec hDec hle34 hcty1Ok hTc4 JD1 hJD1)
              fun _JD1 H5 m5 hle35 hcty1_5 hTc5 => ?_
            have hle15 := lkHeapLeOn_reach_trans hle13 hle35
            -- `cty2 = (cty1 != 0) ? mk_pi(indices, cty1) : 0; if (cty1 != 0) dec(cty1);`
            refine wp_join_group (ts := [i64])
              (fun (cty2, ()) m6 => ∃ H6, LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd
                (v2BagOfOptPtr cty1) RbaseM))) H5 H6 ∧
                (cty2 ≠ 0#64 → ∃ e, LiveExprIn H6 cty2 e) ∧
                v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H6 ext1 ed0 td1 lctxN1
                  (bagAdd (v2BagOfOptPtr cty2) (bagAdd (v2BagOfOptPtr cty1) RbaseM))
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
                    (v2RecBuildExtraMem st levels recNm 0#64 0#64 mMaj1 minors0 ti0 ui0 bu0 uv0
                      vv0 xs0
                      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1
                        nAdd0 indices1 added0 rulesArr0 F))) m6)
              (fun _J2 ⟨cty2, ()⟩ m6 ⟨H6, hle56, hcty2Ok, hTc6⟩ => by
                refine v2_dr_5a_opt_dec_join hle56 hcty2Ok hTc6
                  (fun JD2 hJD2 => v2_dr_5a_do_opt_dec hDec hle56 hcty2Ok hTc6 JD2 hJD2)
                  fun _JD2 H7 m7 hle57 hcty2_7 hTc7 => ?_
                have hle17 := lkHeapLeOn_reach_trans hle15 hle57
                have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H7 :=
                  lkHeapLeOn_reach_trans hle01
                    (hle17.anti fun p hp => heapReach_mono_roots hSub0M hp)
                by_cases hc20 : cty2 = 0#64
                · subst hc20
                  have hTc7' := v2_pos_tcPre_rebag (R2 := RbaseM)
                    (fun q => by simp [RbaseM, Rmaj, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc7
                  sym => fsteps; ftactic =>
                    exact v2_dr_5a_mC_ret_oom hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hadd0 hrul0
                      hidx1 hnIdxEq (by omega) hAddLive0 hle07 hKeep1 hTc7' hQ
                · obtain ⟨cty2E, hcty2E⟩ := hcty2_7 hc20
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_mk_short_name_step hMkNm (by decide) hTc7
                      fun nmMot H8 m8 hle78 hnmMotOk hTc8 => ?_
                    obtain ⟨hle08, hle18⟩ := v2_dr_le_step hSub0M
                      (fun q hq => by
                        simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
                      hle07 hle17 hle78
                    by_cases hnm0 : nmMot = 0#64
                    · subst hnm0
                      sym => fsteps; ftactic =>
                        have hTc8_d := v2_pos_tcPre_rebag (R2 :=
                          bagAdd (v2BagOfOptPtr cty2) RbaseM)
                          (fun q => by simp [RbaseM, Rmaj, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty])
                          hTc8
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hc20 hTc8_d fun _ H9 m9 hle89 hTc9 => ?_
                        have hle09 := lkHeapLeOn_reach_trans hle08
                          (hle89.anti fun p hp => heapReach_mono_roots
                            (fun q hq => by
                              simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega) hp)
                        simp only [wp_ret, vals, Arg.val]
                        exact v2_dr_5a_mC_ret_oom hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hadd0
                          hrul0 hidx1 hnIdxEq (by omega) hAddLive0 hle09 hKeep1 hTc9 hQ
                    · have hnmMotL := hnmMotOk hnm0
                      have hcty2E8 := liveExprIn_mono_on hle78 v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hc20,
                            ↓reduceIte, bagSingle]; omega)) hcty2E
                      have hPfx8 := liveNameIn_mono_on hle08 v2Step
                        (TwoZoneReach.root (by
                          have hne : ngPfx ≠ 0#64 := by
                            cases pfxNm with
                            | anonymous => rw [hPfx0]; decide
                            | str _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
                            | num _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
                          simp only [rcSupp, Rbase, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte,
                            bagSingle]; omega)) hPfx0
                      sym => fsteps; ftactic =>
                        have hTc8_cd := v2_pos_tcPre_rebag
                          (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr nmMot)
                            (bagAdd (v2BagOfOptPtr cty2) (bagAdd Rmaj rest))))
                          (fun q => by simp only [RbaseM, Rmaj, Rbase, bagAdd]; omega) hTc8
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_rec_lctx_mk_cdecl_step hMkCd hNgNe (by omega) hPfx8 hnmMotL
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnm0,
                              ↓reduceIte, bagSingle]; omega))
                          hcty2E8
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hc20,
                              ↓reduceIte, bagSingle]; omega))
                          hTc8_cd fun cfv H9 lh2 ln2 ng2 lctxN2 m9 hle89 hng2 _ hcfvOk hTc9 => ?_
                        have hng2Le : ng2.toNat ≤ ng1.toNat + 1 := by
                          rcases hng2 with rfl | rfl
                          · omega
                          · bv_omega
                        have hTc9_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr nmMot)
                          (bagAdd (v2BagOfOptPtr cty2) (bagAdd (v2BagOfOptPtr cfv) RbaseM)))
                          (fun q => by simp only [RbaseM, Rmaj, Rbase, bagAdd]; omega) hTc9
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hnm0 hTc9_d1 fun _ H10 m10 hle910
                          hTc10 => ?_
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hc20 hTc10 fun _ H11 m11 hle1011
                          hTc11 => ?_
                        obtain ⟨hle09, hle19⟩ := v2_dr_le_step hSub0M
                          (fun q hq => by
                            simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
                          hle08 hle18 hle89
                        obtain ⟨hle010, hle110⟩ := v2_dr_le_step hSub0M
                          (fun q hq => by
                            simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
                          hle09 hle19 hle910
                        obtain ⟨hle011, hle111⟩ := v2_dr_le_step hSub0M
                          (fun q hq => by
                            simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
                          hle010 hle110 hle1011
                        by_cases hcfv0 : cfv = 0#64
                        · subst hcfv0
                          have hTc11' := v2_pos_tcPre_rebag (R2 := RbaseM)
                            (fun q => by
                              simp [RbaseM, Rmaj, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc11
                          sym => fsteps; ftactic =>
                            exact v2_dr_5a_mC_ret_oom hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0
                              hadd0 hrul0 hidx1 hnIdxEq (by omega) hAddLive0 hle011 hKeep1 hTc11' hQ
                        · obtain ⟨mCFid, hcfvL9, _, _⟩ := hcfvOk hcfv0
                          have hle911 : LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd
                              (v2BagOfOptPtr cfv) RbaseM))) H9 H11 :=
                            lkHeapLeOn_reach_trans
                              (hle910.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                              (hle1011.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          have hcfvL11 := liveExprIn_mono_on hle911 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcfv0,
                                ↓reduceIte, bagSingle]; omega)) hcfvL9
                          have hm11_mc := v2_dr_5a_mC_peel_mc hTc11
                          sym => fsteps_nogrp; ftactic =>
                            rename_i m11s hm11s
                            clear hm11_mc
                            obtain ⟨hTc11s, hIdx11, hmMaj11, hmC11⟩ := v2_dr_5a_mC_store_mc_post
                              hcfv0 hcfvL11 hmMajL1 hmMajR1 hIdx1Ok hle111 hTc11 (by fperm hm11s)
                            have h5b := v2_dr_pass5b_wp hIsSc hTag hGet hInc hDec hDecArr hMkStr
                              hNil hConsNm hConsLvl hConsRule hMkAppN hMkApp hMkPi hInfImp
                              hBuildMinor hBuildRule hCval hBox hRvMk hRvFin hCiRec hAddC hNgNe
                              hTiNe hUiNe hnpLe hniLe hctLen hpL hta0 hmin0 hti0 hui0
                              hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0 hidx1 hnIdxEq (by omega)
                              hngMax hArAll hLps0 hLpsR0 hCtors0 hCtorsR0 hIndNm0 hIndNmR0 hIndC0
                              hIndCR0 hRecNm0 hRecNmR0 hLvls0 hLvlDb hLvlsR0 hElim0 hElimDb hElimR0
                              hPfx0 hPar0 hAddLive0 hIdx11 hmMaj11 hmC11 hle011 hKeep1 hTc11s hQ
                            dsimp only [v2DrPass5bExpr, v2DrPass5aTailExpr] at h5b
                            exact h5b)
              (fun J2 hJ2 => by
                by_cases hc10 : cty1 = 0#64
                · subst hc10; sym => fsteps; ftactic =>
                    exact ⟨H5, LkHeapLeOn.refl _ H5, fun h => absurd rfl h,
                      v2_pos_tcPre_rebag (fun q => by
                        simp [RbaseM, Rmaj, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc5⟩
                · obtain ⟨cty1E, hcty1E⟩ := hcty1_5 hc10
                  obtain ⟨_, hm5_ni⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) m5 := by
                    have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                    exact ⟨_, by fperm hm⟩
                  sym => fsteps; ftactic =>
                    clear hm5_ni
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_lctx_mk_bind_step (fvPtrs := indices1) hMkPi (by omega) (by
                      rw [hidx1]; decide) hTc5 hcty1E
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hc10,
                          ↓reduceIte, bagSingle]; omega))
                      (fun k hk hkl => by
                        obtain ⟨fid, hL1, hR1⟩ := hIdx1Ok k hk hkl
                        exact ⟨fid, liveExprIn_mono_on hle15 v2Step hR1 hL1,
                          heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) (v2RMono hle15 hR1)⟩)
                      (fun mx => by
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                          v2RecBuildExtraMem v2RecFullExtraMem; constructor <;> (intro h; fperm h))
                      fun cty2 H6 m6 hle56 hcty2Ok hTc6 => ?_
                    dsimp only [wp]; exact hJ2 (cty2, ()) m6
                      ⟨H6, hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp, hcty2Ok, hTc6⟩))
          (fun J1 hJ1 => by
            by_cases hc00 : cty0 = 0#64
            · subst hc00; sym => fsteps; ftactic =>
                exact ⟨H3, LkHeapLeOn.refl _ H3, fun h => absurd rfl h,
                  v2_pos_tcPre_rebag (fun q => by
                    simp [RbaseM, Rmaj, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc3s⟩
            · have hcty0E := hcty0Ok hc00
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lctx_mk_bind_step (fvPtrs := [mMaj1]) hMkPi (by simp) (by simp)
                  hTc3s hcty0E
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hc00, ↓reduceIte, bagSingle]; omega))
                  (fun k hk hkl => by
                    have hk0 : k = 0 := by simp at hk; omega
                    subst hk0; simp only [List.getElem_cons_zero]
                    exact ⟨majFid, liveExprIn_mono_on hle13 v2Step hmMajR1 hmMajL1,
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega)
                        (v2RMono hle13 hmMajR1)⟩)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    rw [v2_dr_5ab_cell64_as_arr]; constructor <;> (intro h; fperm h))
                  fun cty1 H4 m4 hle34 hcty1Ok hTc4 => ?_
                dsimp only [wp]; exact hJ1 (cty1, ()) m4
                  ⟨H4, hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, RbaseM, Rmaj, Rbase, bagAdd] at hq ⊢; omega) hp,
                    hcty1Ok, hTc4⟩)

#assert_std3 v2DrPass5aMCExpr
#assert_std3 v2_dr_pass5a_mC_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aMC
