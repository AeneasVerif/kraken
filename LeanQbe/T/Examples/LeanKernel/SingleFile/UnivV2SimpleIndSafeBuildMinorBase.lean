/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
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
open UnivV2SimpleIndSafeRecBase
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
    throwError "SingleFile.UnivV2SimpleIndSafeBuildMinorBase leaked arch imports: {arch.toList}"

public section

/-- Exact WP spec of `lk_v2_ind_build_minor(st, cnstr, ih_str)` (`28/32`, `0` leaks, `M = 0`,
`fuel = 128`). -/
@[expose] def lkV2IndBuildMinorSpec (rt pool : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (st, cnstr, ihStr, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin
        tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
      (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (rest : Bag) (indNm pfxNm mCFid : LkName) (indConstE : LkExpr) (lvlUs : List LkLevel)
      (c0 : LkConstructor) (ihBs : List UInt8) (F : Mem 64 → Prop),
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧
      params.length = 16 ∧ ta0.length = 32 ∧ minors.length = 64 ∧
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧
      ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF ∧
      nparams.toNat ≤ v2ForallArity c0.type ∧ v2ForallArity c0.type ≤ nparams.toNat + 64 ∧
      LkConstructor.Realizes H0 LkPersistMap.empty c0 cnstr ∧ HeapReach H0 (rcSupp Rkeep) cnstr ∧
      LiveStrIn H0 ihStr ihBs ∧ HeapReach H0 (rcSupp Rkeep) ihStr ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rkeep) indName ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rkeep) indConst ∧
      LiveLevelsIn H0 levels lvlUs ∧ (∀ u ∈ lvlUs, u.DepthBounded) ∧
      HeapReach H0 (rcSupp Rkeep) levels ∧
      LiveExprIn H0 mC (.fvar mCFid) ∧ HeapReach H0 (rcSupp Rkeep) mC ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
        ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
          HeapReach H0 (rcSupp Rkeep) (params[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m ∧
      ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
        (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
        uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat ≤ ngIdx0.toNat + 20000 →
        LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
          mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
          ext0 q = some c → ext' q = some c) →
        (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh ∧ lctxN' = lctxNodes) →
        (mfv ≠ 0#64 → ∃ fid, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' fid) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
          (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
          m' →
        Q (mfv, ()) m'

@[expose] def v2BmSkipToCall (fn : Sym) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, e =>
    match e with
    | .call (bs := bs) f _ k => if f == fn then e else v2BmSkipToCall fn n (k (v2CcDefaultTup bs))
    | .let_ (ts := ts) _ k => v2BmSkipToCall fn n (k (v2CcDefaultTup ts))
    | .load (t := t) _ k => v2BmSkipToCall fn n (k (default : Val t))
    | .store _ _ k => v2BmSkipToCall fn n k
    | .jnz _ _ fls => v2BmSkipToCall fn n fls
    | _ => e

@[expose] def v2BmLoop1GroupExpr (st cnstr ihStr rt cnmP lh ln cur0 : BitVec 64) :
    Expr Val Cont [i64] :=
  lk_v2_ind_build_minor_body Val Cont (st, cnstr, ihStr, ())
    |> v2KLoad (t := i64) rt
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore
    |> v2KCall (bs := [i64]) (cnmP, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) lh
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ln
    |> v2KCall (bs := []) ()
    |> v2KCall (bs := [i64]) (cur0, ())
    |> v2KCall (bs := []) ()

private theorem v2_bm_frame_build {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx
    ng nindices levels recNm mC nMin tmpFv : BitVec 64} {te : BitVec 32}
    {params ta minors ti ui bu uv vv xs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m) :
    (∃ R, (cell64 (st + 240#64) mC ⋆ cell64 (st + 216#64) nindices ⋆
      cell64 (st + 96#64) levels ⋆ cell64 (st + 48#64) nparams ⋆ R) m) ∧
    (∃ R, (array64 (st + 3120#64) uv ⋆ R) m) ∧
    (∃ R, (cell64 (st + 64#64) indName ⋆ cell64 (st + 8#64) pool ⋆ R) m) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩


private theorem v2_bm_rep_anon_step {Γ : Env} {st rt pool envRaw stRaw lh ln nmP pfxP : BitVec 64}
    {te : BitVec 32} {nm pfxN : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hRep : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNm : LiveNameIn H nmP nm)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) nmP)
    (hPfx : LiveNameIn H pfxP pfxN)
    (hPfxR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) pfxP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_name_replace_prefix" [i64, i64, i64, i64, i64] [i64] (rt, pool, nmP, pfxP, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  have hInv1 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr 1#64) rest)))) := by
    have h1 := v2HeapInv_add_scalar (s := 1#64) hPre.2.2.2.2.2.2.2.2.1 (Or.inr (by decide))
    have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) 1#64 =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 1#64) rest))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
        ↓reduceIte, bagSingle]; split <;> omega
    exact hEq ▸ h1
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr 1#64) rest) F m :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hInv1, hPre.2.2.2.2.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2⟩
  refine v2_rec_name_replace_pfx_step hRep hPre1 hNm
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmR)
    hPfx (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPfxR)
    (by rfl : LiveNameIn H 1#64 .anonymous)
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
        ↓reduceIte, bagSingle]
      omega))
    fun r H' m' hle hrN hTc' => ?_
  have hInvW : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hTc'.2.2.2.2.2.2.2.2.1
  exact hQ r H' m'
    (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
    hrN ⟨hTc'.1, hTc'.2.1, hTc'.2.2.1, hTc'.2.2.2.1, hTc'.2.2.2.2.1, hTc'.2.2.2.2.2.1,
      hTc'.2.2.2.2.2.2.1, hTc'.2.2.2.2.2.2.2.1, hInvW, hTc'.2.2.2.2.2.2.2.2.2.1,
      hTc'.2.2.2.2.2.2.2.2.2.2.1, hTc'.2.2.2.2.2.2.2.2.2.2.2⟩


@[expose] def v2BmMidExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  v2BmLoop1GroupExpr st cnstr ihStr rt cnmP lh ln cur0
    |> v2KGrpB0 (ts := [i64, i64, i64, i64, i32]) J1 (cur1, nbu1, nu1, i1, rc1, ())

@[expose] def v2BmLoop2Expr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  v2BmMidExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 J1
    |> v2KGrpB0 (ts := [i32]) Jva (rcVa, ())
    |> v2KGrpB0 (ts := [i32, i64]) Jca (rcCa, cApp, ())
    |> v2KGrpE (ts := [i64, i32, i64]) J2

@[expose] def v2BmEpilogueExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nvF : BitVec 64) (rc2 : BitVec 32) (uiF : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  v2BmMidExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 J1
    |> v2KGrpB0 (ts := [i32]) Jva (rcVa, ())
    |> v2KGrpB0 (ts := [i32, i64]) Jca (rcCa, cApp, ())
    |> v2KGrpB0 (ts := [i64, i32, i64]) J2 (nvF, rc2, uiF, ())

@[expose] def v2BmLoop1Expr (st cnstr ihStr rt cnmP lh ln cur0 : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  v2BmLoop1GroupExpr st cnstr ihStr rt cnmP lh ln cur0
    |> v2KGrpE (ts := [i64, i64, i64, i64, i32]) J1

@[expose] def v2BmPostQ (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
    (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
    (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
    ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
    uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
    ng'.toNat ≤ ngIdx0.toNat + 20000 →
    LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' →
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
      mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext' q = some c) →
    (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh ∧ lctxN' = lctxNodes) →
    (mfv ≠ 0#64 → ∃ fid, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
      v2FvarInLctx H' lctxN' fid) →
    v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
      (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
      m' →
    Q (mfv, ()) m'

@[expose] def v2BmLoop1Exit (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) : Tup Val [i64, i64, i64, i64, i32] → Mem 64 → Prop :=
  fun (cur1, nbu1, nu1, _i1, rc1, _) m1 =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lh1 ln1 ng1 : BitVec 64) (te1 : BitVec 32)
      (ta1 bu1 uv1 lctxN1 : List (BitVec 64))
      (H1 : LkHeapMap) (ext1 : AllocMap) (td1 : LkDecodeTcStateData),
      ta1.length = 32 ∧ bu1.length = 64 ∧ uv1.length = 64 ∧
      nbu1.toNat ≤ 64 ∧ nu1.toNat ≤ nbu1.toNat ∧
      ng1.toNat ≤ ngIdx0.toNat + 16500 ∧
      (rc1 = 0#32 → cur1 ≠ 0#64 ∧ ∃ cur1E, LiveExprIn H1 cur1 cur1E) ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
        ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid) ∧
      (∀ k (_hk : k < nu1.toNat) (hkl : k < uv1.length),
        ∃ j, j < nbu1.toNat ∧ ∃ (hjl : j < bu1.length), uv1[k]'hkl = bu1[j]'hjl) ∧
      LiveLctxChainMemSafe H1 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H1 ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
        mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
        ext0 q = some c → ext1 q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu1 uv1 vv0 xs0 F)) m1

@[expose] def v2BmLoop2Exit (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) : Tup Val [i64, i32, i64] → Mem 64 → Prop :=
  fun (nvF, rc2, _uiF, _) m2 =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lh2 ln2 ng2 : BitVec 64) (te2 : BitVec 32)
      (ta2 ti2 ui2 vv2 xs2 lctxN2 : List (BitVec 64))
      (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData),
      ta2.length = 32 ∧ ti2.length = 16 ∧ ui2.length = 16 ∧ vv2.length = 64 ∧ xs2.length = 32 ∧
      nvF.toNat ≤ 64 ∧ ng2.toNat ≤ ngIdx0.toNat + 19999 ∧
      (rc2 = 0#32 → cApp ≠ 0#64 ∧ ∃ cAppE, LiveExprIn H2 cApp cAppE) ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
        ∃ fid, LiveExprIn H2 (bu1[k]'hkl) (.fvar fid)) ∧
      (∀ k (_hk : k < nvF.toNat) (hkl : k < vv2.length),
        ∃ fid, LiveExprIn H2 (vv2[k]'hkl) (.fvar fid)) ∧
      LiveLctxChainMemSafe H2 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H2 ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
        mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
        ext0 q = some c → ext2 q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H2 ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv2 xs2 F)) m2

private theorem v2_bm_te_frame {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m) :
    ∃ R, (cell (t := i32) (st + 164#64) te ⋆ R) m ∧
      ∀ te' m', (cell (t := i32) (st + 164#64) te' ⋆ R) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te' H ext ed td F) m' := by
  refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
    cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw, ?_, ?_⟩
  · have hm := hTc.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
  · intro te' m' hm'; unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm'

private theorem v2_bm_lctx_frame {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m) :
    ∃ R, (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ R) m ∧
      ∀ lh' ln' m', (cell64 (st + 168#64) lh' ⋆ cell64 (st + 176#64) ln' ⋆ R) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H ext ed td F) m' := by
  refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw, ?_, ?_⟩
  · have hm := hTc.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
    simp only [BitVec.add_assoc] at hm; fperm hm
  · intro lh' ln' m' hm'
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
    simp only [BitVec.add_assoc]; fperm hm'

private theorem v2_bm_vv_frame {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices levels recNm mC nMin tmpFv : BitVec 64} {te : BitVec 32}
    {params ta minors ti ui bu uv vv xs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m) :
    ∃ R, (array64 (st + 3632#64) vv ⋆ R) m ∧
      ∀ vv' m', (array64 (st + 3632#64) vv' ⋆ R) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv' xs F)))
          m' := by
  refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
    cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
    array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
    array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆ array64 (st + 4144#64) xs ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F, ?_, ?_⟩
  · have hm := hTc.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; fperm hm
  · intro vv' m' hm'
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm'

private theorem v2_bm_arr_fvar_mono {n : Nat} {arr : List (BitVec 64)}
    {H1 H2 : LkHeapMap} {R : Bag}
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2)
    (hSub : ∀ q, v2BagOfArrPrefix n arr q ≤ R q)
    (hLive : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H1 (arr[k]'hkl) (.fvar fid)) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H2 (arr[k]'hkl) (.fvar fid) := by
  intro k hk hkl
  obtain ⟨fid, hfk⟩ := hLive k hk hkl
  have hne := (v2_pos_expr_info (rt := 0#64) hfk).1
  have hin := v2_rec_arr_in_bag hk hkl hne
  have hq := hSub (arr[k]'hkl)
  exact ⟨fid, liveExprIn_mono_on hle v2Step
    (TwoZoneReach.root (by simp only [rcSupp]; omega)) hfk⟩

private theorem v2_bm_arr_fvar_lctx_mono {n : Nat} {arr lctxN : List (BitVec 64)} {lh : BitVec 64}
    {H1 H2 : LkHeapMap} {R : Bag}
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2)
    (hSub : ∀ q, v2BagOfArrPrefix n arr q ≤ R q)
    (hLctx : LiveLctxChainMemSafe H1 lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H1 (rcSupp R) lh)
    (hLive : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H1 (arr[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN fid) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H2 (arr[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxN fid := by
  intro k hk hkl
  obtain ⟨fid, hfk, hmemk⟩ := hLive k hk hkl
  have hne := (v2_pos_expr_info (rt := 0#64) hfk).1
  have hin := v2_rec_arr_in_bag hk hkl hne
  have hq := hSub (arr[k]'hkl)
  exact ⟨fid, liveExprIn_mono_on hle v2Step
    (TwoZoneReach.root (by simp only [rcSupp]; omega)) hfk,
    v2FvarInLctx_mono hle hLctx hLhR hmemk⟩

private theorem v2_bm_bu_lctx_cons_mono {n : Nat} {bu lctx1 lctx3 : List (BitVec 64)}
    {lh1 lh3 : BitVec 64} {H1 H3 H5 : LkHeapMap} {R1 R3 R5 : Bag}
    (hLctx1 : LiveLctxChainMemSafe H1 lctx1 lh1) (hLctx3 : LiveLctxChainMemSafe H3 lctx3 lh3)
    (hEq3 : lctx3 = lh3 :: lctx1)
    (hle13 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H3)
    (hle35 : LkHeapLeOn (HeapReach H3 (rcSupp R3)) H3 H5)
    (hle15 : LkHeapLeOn (HeapReach H1 (rcSupp R5)) H1 H5)
    (hSub1 : ∀ q, v2BagOfOptPtr lh1 q ≤ R1 q) (hSub3 : ∀ q, v2BagOfOptPtr lh3 q ≤ R3 q)
    (hSub5 : ∀ q, v2BagOfArrPrefix n bu q ≤ R5 q)
    (hLive1 : ∀ k (_hk : k < n) (hkl : k < bu.length),
      ∃ fid, LiveExprIn H1 (bu[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctx1 fid) :
    ∀ k (_hk : k < n) (hkl : k < bu.length),
      ∃ fid, LiveExprIn H5 (bu[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H5 lctx3 fid := by
  intro k hk hkl
  obtain ⟨fid, hfk1, hmem1⟩ := hLive1 k hk hkl
  have hne := (v2_pos_expr_info (rt := 0#64) hfk1).1
  have hin := v2_rec_arr_in_bag hk hkl hne
  have hq5 := hSub5 (bu[k]'hkl)
  have hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp R1) lh1 := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hLctx1).1; have hq := hSub1 lh1
    simp only [v2BagOfOptPtr] at hq; rw [ite_eq_right hne0] at hq
    simp only [bagSingle, ↓reduceIte] at hq; simp only [rcSupp]; omega)
  have hmem3 : v2FvarInLctx H3 lctx3 fid := by
    obtain ⟨p, dp, np, hpIn, hc, hent⟩ := v2FvarInLctx_mono hle13 hLctx1 hLh1R hmem1
    exact ⟨p, dp, np, by rw [hEq3]; exact List.mem_cons_of_mem _ hpIn, hc, hent⟩
  have hLh3R : lh3 ≠ 1#64 → HeapReach H3 (rcSupp R3) lh3 := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hLctx3).1; have hq := hSub3 lh3
    simp only [v2BagOfOptPtr] at hq; rw [ite_eq_right hne0] at hq
    simp only [bagSingle, ↓reduceIte] at hq; simp only [rcSupp]; omega)
  exact ⟨fid, liveExprIn_mono_on hle15 v2Step
    (TwoZoneReach.root (by simp only [rcSupp]; omega)) hfk1,
    v2FvarInLctx_mono hle35 hLctx3 hLh3R hmem3⟩

private def v2BmEpilogueTailExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nvF : BitVec 64) (rc2 : BitVec 32) (uiF : BitVec 64)
    (rc3 : BitVec 32) (mtF : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 : Cont [i64, i32, i64])
    (Jmt : Cont [i32, i64]) (Jc Jcur : Cont []) : Expr Val Cont [i64] :=
  v2BmEpilogueExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nvF
    rc2 uiF J1 Jva Jca J2
    |> v2KGrpB0 (ts := [i32, i64]) Jmt (rc3, mtF, ())
    |> v2KGrpB0 (ts := []) Jc ()
    |> v2KGrpB0 (ts := []) Jcur ()

private theorem v2_bm_epilogue_tail_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nvF uiF mtF lh2 ln2 ng2 : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa rc2 rc3 te2 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 ta2 ti2 ui2 bu1 uv1 vv2 xs2 lctxNodes
      lctxN2 : List (BitVec 64)}
    {H0 H5 : LkHeapMap} {ext0 ext2 : AllocMap} {ed0 : LkDecodeEnvData}
    {td2 : LkDecodeTcStateData}
    {indNm pfxNm : LkName} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]}
    {Jca : Cont [i32, i64]} {J2 : Cont [i64, i32, i64]}
    {Jmt : Cont [i32, i64]} {Jc Jcur : Cont []} {m5 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hta2 : ta2.length = 32) (hti2 : ti2.length = 16) (hui2 : ui2.length = 16)
    (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64) (hvv2 : vv2.length = 64)
    (hxs2 : xs2.length = 32) (hnbuLe : nbu1.toNat ≤ 64) (hnvLe : nvF.toNat ≤ 64)
    (hng2 : ng2.toNat ≤ ngIdx0.toNat + 19999)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hrc5Ok : rc3 = 0#32 → mtF ≠ 0#64 ∧ ∃ mtE, LiveExprIn H5 mtF mtE)
    (hSaved5 : LiveLctxChainMemSafe H5 lctxNodes lh)
    (hle05_k : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 H5)
    (hKeep2 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c)
    (hTc5 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H5 ext2 ed0 td2 lctxN2
      (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv2 xs2 F)) m5)
    (hQ : v2BmPostQ st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 rest F Q) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmEpilogueTailExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp
        nvF rc2 uiF rc3 mtF J1 Jva Jca J2 Jmt Jc Jcur) m5 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  let vv3 := List.replicate nvF.toNat 0#64 ++ vv2.drop nvF.toNat
  have hvv3L : vv3.length = 64 := by simp [vv3, hvv2]; omega
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst
        ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv3 xs2 F))
      hDecArr (by omega) (by rw [hvv2]; decide) hTc5
      (fun mx => by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        constructor <;> (intro hm; fperm hm))
      (fun H' mx hm => by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H')) (by fperm hm)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H')) (by fperm h1)
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
      (v2_rec_build_split_upd rfl rfl rfl rfl rfl (by omega) rfl hTc5.2.2.2.2.2.2.2.2.2.1)
      fun H6 m6 hle56 hTc6 => ?_
    have hle56_k : LkHeapLeOn (HeapReach H5 (rcSupp Rkeep)) H5 H6 :=
      hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
    let bu3 := List.replicate nbu1.toNat 0#64 ++ bu1.drop nbu1.toNat
    have hbu3L : bu3.length = 64 := by simp [bu3, hbu1L]; omega
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst
          ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu3 uv1 vv3 xs2 F))
        hDecArr (by omega) (by rw [hbu1L]; decide) hTc6
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          constructor <;> (intro hm; fperm hm))
        (fun H' mx hm => by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H')) (by fperm hm)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H')) (by fperm h1)
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
        (v2_rec_build_split_upd rfl rfl rfl (by omega) rfl rfl rfl hTc6.2.2.2.2.2.2.2.2.2.1)
        fun H7 m7 hle67 hTc7 => ?_
      have hle67_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep)) H6 H7 :=
        hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
      have hle57 := lkHeapLeOn_reach_trans
        (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        hle67
      have hSaved7 := v2_ct_lctx_mono_bag (lkHeapLeOn_reach_trans hle56_k hle67_k)
        (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved5
      have hLh2Ne := (v2_pos_lctx_live_info hTc7.2.2.2.2.2.2.2.1).1
      obtain ⟨_, hm7_l, hMerge7⟩ := v2_bm_lctx_frame hTc7
      sym => fsteps; ftactic =>
        rename_i _ _ m7s hm7s
        have hInv7s : v2HeapInv H7 (bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr lh2) (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr ngPfx)
              rest)))))) := by
          have hEq : bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
              (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
                rest))))) =
              bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr lh2) (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr
                  ngPfx) rest))))) := by
            funext q; simp only [bagAdd]; omega
          exact hEq ▸ hTc7.2.2.2.2.2.2.2.2.1
        have hTc7s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := te2) (ng2 := ng2)
          (tf2 := tmpFv) (ta2 := ta2) (ti2 := ti2) (ui2 := ui2) (bu2 := bu3) (uv2 := uv1)
          (vv2 := vv3) (xs2 := xs2) rfl rfl rfl rfl rfl rfl rfl hTc7 hSaved7 hInv7s
          (hMerge7 lh ln m7s (by fperm hm7s))
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_dec_extra_step hDec hLh2Ne hTc7s fun _ H8 m8 hle78 hTc8 => ?_
        have hle78_k : LkHeapLeOn (HeapReach H7 (rcSupp Rkeep)) H7 H8 :=
          hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
        have hle08_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H8 :=
          lkHeapLeOn_reach_trans hle05_k
            (lkHeapLeOn_reach_trans hle56_k (lkHeapLeOn_reach_trans hle67_k hle78_k))
        have hle58_mt : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr mtF) Rkeep)))
            H5 H8 :=
          lkHeapLeOn_reach_trans
            (hle57.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
            (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
        by_cases hrc3 : rc3 ≠ 0#32
        · sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := [])
              (fun _ m9 => ∃ H9,
                LkHeapLeOn (HeapReach H8 (rcSupp Rkeep)) H8 H9 ∧
                v2IndTcPre st rt pool envRaw stRaw lh ln te2 H9 ext2 ed0 td2 lctxNodes
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                    (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu3 uv1 vv3
                      xs2 F)) m9)
              (fun _Jm _ m9 ⟨H9, hle89_k, hTc9⟩ => by
                obtain ⟨_, hm9_te, hMerge9⟩ := v2_bm_te_frame hTc9
                sym => fsteps; ftactic =>
                  rename_i m9s hm9s
                  have hTc9s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := rc3)
                    (ng2 := ng2) (tf2 := tmpFv) (ta2 := ta2) (ti2 := ti2) (ui2 := ui2)
                    (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
                    rfl rfl rfl rfl rfl rfl rfl hTc9 hTc9.2.2.2.2.2.2.2.1
                    (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd
                      (v2BagOfOptPtr ngPfx) rest))
                      (fun q => by
                        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                        omega) hTc9).2.2.2.2.2.2.2.2.1
                    (hMerge9 rc3 m9s (by fperm hm9s))
                  exact hQ 0#64 lh ln ng2 rc3 ta2 ti2 ui2 bu3 uv1 vv3 xs2 lctxNodes H9 ext2 td2 m9s
                    hta2 hti2 hui2 hbu3L huv1L hvv3L hxs2 (by omega)
                    (lkHeapLeOn_reach_trans hle08_k hle89_k) hKeep2
                    (fun _ => ⟨hrc3, rfl, rfl⟩) (fun h => absurd rfl h) hTc9s)
              (fun Jm hJm => by
                by_cases hmt0 : mtF = 0#64
                · subst hmt0; sym => fsteps; ftactic =>
                    exact ⟨H8, LkHeapLeOn.refl _ H8,
                      v2_pos_tcPre_rebag (fun q => by
                        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc8⟩
                · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hmt0 hTc8 fun _ H9 m9 hle89 hTc9 => ?_
                    sym => fsteps; ftactic =>
                      exact ⟨H9, hle89.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp, hTc9⟩)
        · have hrc3z : rc3 = 0#32 := Classical.not_not.mp hrc3; subst hrc3z
          obtain ⟨hmtNe, mtE5, hmtE5⟩ := hrc5Ok rfl
          have hmtE8 : LiveExprIn H8 mtF mtE5 :=
            liveExprIn_mono_on hle58_mt v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtNe]
                simp only [bagSingle, ↓reduceIte]; omega)) hmtE5
          have hcnm8 := liveNameIn_mono_on hle08_k v2Step hcnmR0 hcnm0
          have hcnmR8 := v2RMono hle08_k hcnmR0
          have hindNm8 := liveNameIn_mono_on hle08_k v2Step hindNmR0 hindNm0
          have hindNmR8 := v2RMono hle08_k hindNmR0
          obtain ⟨_, hm8_in⟩ := (v2_bm_frame_build hTc8).2.2
          sym => fsteps; ftactic =>
            clear hm8_in
            apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_bm_rep_anon_step hRepPfx hTc8 hcnm8
                (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcnmR8)
                hindNm8
                (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hindNmR8)
                fun mnm H9 m9 hle89 hmnmL hTc9 => ?_
              have hle89_k : LkHeapLeOn (HeapReach H8 (rcSupp Rkeep)) H8 H9 :=
                hle89.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
              have hle09_k := lkHeapLeOn_reach_trans hle08_k hle89_k
              by_cases hmnm0 : mnm = 0#64
              · subst hmnm0
                have hTc9_d := v2_pos_tcPre_rebag (R2 :=
                  bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr ngPfx) rest))
                  (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc9
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hmtNe hTc9_d fun _ H10 m10 hle910 hTc10 => ?_
                  have hle010_k := lkHeapLeOn_reach_trans hle09_k
                    (hle910.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                  obtain ⟨_, hm10_te, hMerge10⟩ := v2_bm_te_frame hTc10
                  sym => fsteps; ftactic =>
                    rename_i m10s hm10s
                    have hTc10s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := 15#32)
                      (ng2 := ng2) (tf2 := tmpFv) (ta2 := ta2) (ti2 := ti2) (ui2 := ui2)
                      (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
                      rfl rfl rfl rfl rfl rfl rfl hTc10 hTc10.2.2.2.2.2.2.2.1
                      (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd
                        (v2BagOfOptPtr ngPfx) rest))
                        (fun q => by
                          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                          omega) hTc10).2.2.2.2.2.2.2.2.1
                      (hMerge10 15#32 m10s (by fperm hm10s))
                    exact hQ 0#64 lh ln ng2 15#32 ta2 ti2 ui2 bu3 uv1 vv3 xs2 lctxNodes
                      H10 ext2 td2 m10s hta2 hti2 hui2 hbu3L huv1L hvv3L hxs2 (by omega) hle010_k
                      hKeep2 (fun _ => ⟨by decide, rfl, rfl⟩) (fun h => absurd rfl h) hTc10s
              · obtain ⟨mnmV, hmnmV⟩ := hmnmL hmnm0
                have hpfx9 := liveNameIn_mono_on hle09_k v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, Rkeep, bagAdd, v2BagOfOptPtr]
                    rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)]
                    simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
                have hmtE9 := liveExprIn_mono_on hle89 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hmtE8
                have hTc9_cd := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr mnm) (bagAdd (v2BagOfOptPtr mtF) rest)))
                  (fun q => by simp only [bagAdd]; omega) hTc9
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_rec_lctx_mk_cdecl_step hMkCd hNgNe (by omega) hpfx9 hmnmV
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmnm0]
                      simp only [bagSingle, ↓reduceIte]; omega))
                    hmtE9
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtNe]
                      simp only [bagSingle, ↓reduceIte]; omega))
                    hTc9_cd fun mfv H10 lh10 ln10 ng10 lctxN10 m10 hle910 hng10 hmfv0
                      hmfvOk hTc10 => ?_
                  have hng10Le : ng10.toNat ≤ ngIdx0.toNat + 20000 := by
                    rcases hng10 with rfl | rfl
                    · omega
                    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                  have hTc10_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mnm)
                    (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr mfv) (bagAdd
                      (v2BagOfOptPtr ngPfx) rest))))
                    (fun q => by simp only [bagAdd]; omega) hTc10
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hmnm0 hTc10_d1 fun _ H11 m11 hle1011
                      hTc11 => ?_
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec hmtNe hTc11 fun _ H12 m12 hle1112
                        hTc12 => ?_
                      by_cases hmfvZ : mfv = 0#64
                      · subst hmfvZ
                        obtain ⟨hlhE, hlctxE⟩ := hmfv0 rfl
                        rw [hlhE, hlctxE] at hTc12; rw [hlhE] at hle1011 hle1112
                        have hle912_k : LkHeapLeOn (HeapReach H9 (rcSupp Rkeep)) H9 H12 :=
                          lkHeapLeOn_reach_trans
                            (hle910.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                            (lkHeapLeOn_reach_trans
                              (hle1011.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                              (hle1112.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp))
                        have hle012_k := lkHeapLeOn_reach_trans hle09_k hle912_k
                        obtain ⟨_, hm12_te, hMerge12⟩ := v2_bm_te_frame hTc12
                        sym => fsteps; ftactic =>
                          rename_i m12s hm12s
                          have hTc12s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln10)
                            (e2 := 15#32) (ng2 := ng10) (tf2 := tmpFv) (ta2 := ta2) (ti2 := ti2)
                            (ui2 := ui2) (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
                            rfl rfl rfl rfl rfl rfl rfl hTc12 hTc12.2.2.2.2.2.2.2.1
                            hTc12.2.2.2.2.2.2.2.2.1 (hMerge12 15#32 m12s (by fperm hm12s))
                          exact hQ 0#64 lh ln10 ng10 15#32 ta2 ti2 ui2 bu3 uv1 vv3 xs2 lctxNodes
                            H12 ext2 td2 m12s hta2 hti2 hui2 hbu3L huv1L hvv3L hxs2 hng10Le
                            hle012_k hKeep2 (fun _ => ⟨by decide, rfl, rfl⟩)
                            (fun h => absurd rfl h) hTc12s
                      · obtain ⟨fidM, hmfvE10, hEqN10, hfidMem10⟩ := hmfvOk hmfvZ
                        have hle1012 : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd
                          ed0.bag (bagAdd (v2BagOfOptPtr lh10) (bagAdd (v2BagOfOptPtr mfv)
                            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H10 H12 :=
                          lkHeapLeOn_reach_trans
                            (hle1011.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                            hle1112
                        have hLctx10 := hTc10.2.2.2.2.2.2.2.1
                        rw [hEqN10] at hLctx10
                        have hedLh10 : TwoZoneEdge H10 LkPersistMap.empty lh10 lh := by
                          cases hLctx10 with
                          | cons _ hc _ htl =>
                            cases htl <;> cases hTc8.2.2.2.2.2.2.2.1 <;>
                              exact Or.inl ⟨0, _, _, hc, by simp⟩
                        have hLh10Ne : lh10 ≠ 0#64 :=
                          (v2_pos_lctx_live_info hTc10.2.2.2.2.2.2.2.1).1
                        have hSub10 : ∀ p, HeapReach H10 (rcSupp Rkeep) p →
                            HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag
                              (bagAdd (v2BagOfOptPtr lh10) (bagAdd (v2BagOfOptPtr mfv)
                                (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) p := by
                          intro p hp
                          induction hp with
                          | @root q hq =>
                            by_cases hql : q = lh
                            · subst hql
                              exact TwoZoneReach.step (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr];
                                rw [ite_eq_right hLh10Ne]; simp only [bagSingle, ↓reduceIte];
                                omega)) hedLh10
                            · exact TwoZoneReach.root (by
                                simp only [rcSupp, Rkeep, bagAdd, v2BagOfOptPtr] at hq ⊢
                                by_cases hl0 : lh = 0#64
                                · simp [hl0, bagEmpty] at hq; omega
                                · rw [ite_eq_right hl0] at hq; simp only [bagSingle, hql,
                                    ↓reduceIte] at hq; omega)
                          | step _ he ih => exact TwoZoneReach.step ih he
                        have hle012_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H12 :=
                          lkHeapLeOn_reach_trans hle09_k (lkHeapLeOn_reach_trans
                            (hle910.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                            (hle1012.anti hSub10))
                        have hmfvE12 := liveExprIn_mono_on hle1012 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmfvZ]
                            simp only [bagSingle, ↓reduceIte]; omega))
                          hmfvE10
                        have hLh10R : lh10 ≠ 1#64 →
                          HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag
                            (bagAdd (v2BagOfOptPtr lh10) (bagAdd (v2BagOfOptPtr mfv)
                              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lh10 := fun _ =>
                          TwoZoneReach.root (by
                            have hne0 := (v2_pos_lctx_live_info hTc10.2.2.2.2.2.2.2.1).1
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0];
                            simp only [bagSingle, ↓reduceIte]; omega)
                        have hfidMem12 := v2FvarInLctx_mono hle1012 hTc10.2.2.2.2.2.2.2.1 hLh10R
                          hfidMem10
                        sym => fsteps; ftactic =>
                          exact hQ mfv lh10 ln10 ng10 te2 ta2 ti2 ui2 bu3 uv1 vv3 xs2 lctxN10 H12
                            ext2 td2 m12 hta2 hti2 hui2 hbu3L huv1L hvv3L hxs2 hng10Le hle012_k
                            hKeep2 (fun h => absurd h hmfvZ)
                            (fun _ => ⟨fidM, hmfvE12, hEqN10, hfidMem12⟩) hTc12

theorem v2_bm_epilogue_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nvF uiF : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa rc2 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData}
    {indNm pfxNm : LkName} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]}
    {Jca : Cont [i32, i64]} {J2 : Cont [i64, i32, i64]} {m2 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64) (hnbuLe : nbu1.toNat ≤ 64)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hExit : v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F (nvF, rc2, uiF, ()) m2)
    (hQ : v2BmPostQ st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 rest F Q) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmEpilogueExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nvF
        rc2 uiF J1 Jva Jca J2) m2 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  rcases hExit with ⟨lh2, ln2, ng2, te2, ta2, ti2, ui2, vv2, xs2, lctxN2, H2, ext2, td2,
    hta2, hti2, hui2, hvv2, hxs2, hnvLe, hng2, hrc2Ok, hbuLive2, hvvLive2, hSaved2,
    hle02, hKeep2, hTc2⟩
  conv => arg 4; whnf
  -- Grp 3: `minor_ty = 0; if (rc == 0) { mt1 = mk_pi(v_vec, c_app); minor_ty = mk_pi(b_u, mt1); dec
  -- mt1; }`
  refine wp_join_group (ts := [i32, i64])
    (fun (rc3, mtF, _) m3 => ∃ H3,
      (rc3 = 0#32 → mtF ≠ 0#64 ∧ ∃ mtE, LiveExprIn H3 mtF mtE) ∧
      LiveLctxChainMemSafe H3 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H3 ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv2 xs2 F)) m3)
    (fun Jmt (rc3, mtF, ()) m3 ⟨H3, hrc3Ok, hSaved3, hle23_k, hTc3⟩ => by
      -- Grp 4: `if (c_app != 0) lk_dec(rt, c_app);`
      refine wp_join_group (ts := [])
        (fun _ m4 => ∃ H4,
          (rc3 = 0#32 → mtF ≠ 0#64 ∧ ∃ mtE, LiveExprIn H4 mtF mtE) ∧
          LiveLctxChainMemSafe H4 lctxNodes lh ∧
          LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 H4 ∧
          v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H4 ext2 ed0 td2 lctxN2
            (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfOptPtr mtF)
              (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv2 xs2 F))
                m4)
        (fun Jc _ m4 ⟨H4, hrc4Ok, hSaved4, hle34_k, hTc4⟩ => by
          -- Grp 5: `if (cur != 0) lk_dec(rt, cur);`
          refine wp_join_group (ts := [])
            (fun _ m5 => ∃ H5,
              (rc3 = 0#32 → mtF ≠ 0#64 ∧ ∃ mtE, LiveExprIn H5 mtF mtE) ∧
              LiveLctxChainMemSafe H5 lctxNodes lh ∧
              LkHeapLeOn (HeapReach H4 (rcSupp Rkeep)) H4 H5 ∧
              v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H5 ext2 ed0 td2 lctxN2
                (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                  (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
                    ngPfx) rest)))))
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                  (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti2 ui2 bu1 uv1 vv2 xs2
                    F)) m5)
            (fun Jcur _ m5 ⟨H5, hrc5Ok, hSaved5, hle45_k, hTc5⟩ => by
              exact v2_bm_epilogue_tail_wp (Q := Q) (c0 := c0) (cnstr := cnstr) (ihStr := ihStr)
                (cur0 := cur0) (cur1 := cur1) (nu1 := nu1) (i1 := i1) (rc1 := rc1) (rcVa := rcVa)
                (rcCa := rcCa) (cApp := cApp) (rc2 := rc2) (uiF := uiF)
                (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2) (Jmt := Jmt) (Jc := Jc)
                (Jcur := Jcur)
                hDec hDecArr hAnon hRepPfx hMkCd hNgNe hNgBud hta2 hti2 hui2 hbu1L huv1L hvv2 hxs2
                hnbuLe hnvLe hng2 hindNm0 hindNmR0 hcnm0 hcnmR0 hPfx0 hrc5Ok hSaved5
                (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle23_k
                  (lkHeapLeOn_reach_trans hle34_k hle45_k)))
                hKeep2 hTc5 hQ)
            (fun Jcur hJcur => by
              by_cases hcur0 : cur1 = 0#64
              · subst hcur0; sym => fsteps; ftactic =>
                  exact ⟨H4, hrc4Ok, hSaved4, LkHeapLeOn.refl _ H4,
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc4⟩
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hcur0 hTc4 fun _ H5 m5 hle45 hTc5 => ?_
                  have hle45_k : LkHeapLeOn (HeapReach H4 (rcSupp Rkeep)) H4 H5 :=
                    hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                  sym => fsteps; ftactic =>
                    exact ⟨H5, fun h => by
                        obtain ⟨hmtNe, mtE, hmtE⟩ := hrc4Ok h
                        exact ⟨hmtNe, mtE, liveExprIn_mono_on hle45 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtNe]
                            simp only [bagSingle, ↓reduceIte]; omega)) hmtE⟩,
                      v2_ct_lctx_mono_bag hle45_k (fun q => by
                        simp only [Rkeep, bagAdd]; omega) hSaved4,
                      hle45_k, v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega) hTc5⟩))
        (fun Jc hJc => by
          have hTc3_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cApp) (bagAdd
            (v2BagOfOptPtr cur1)
            (bagAdd (v2BagOfOptPtr mtF) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
              (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr lh) (bagAdd
                (v2BagOfOptPtr ngPfx) rest)))))))
            (fun q => by simp only [bagAdd]; omega) hTc3
          by_cases hca0 : cApp = 0#64
          · subst hca0; sym => fsteps; ftactic =>
              exact ⟨H3, hrc3Ok, hSaved3, LkHeapLeOn.refl _ H3,
                v2_pos_tcPre_rebag (fun q => by
                  simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc3_c⟩
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_dec_extra_step hDec hca0 hTc3_c fun _ H4 m4 hle34 hTc4 => ?_
              have hle34_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 H4 :=
                hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
              sym => fsteps; ftactic =>
                exact ⟨H4, fun h => by
                    obtain ⟨hmtNe, mtE, hmtE⟩ := hrc3Ok h
                    exact ⟨hmtNe, mtE, liveExprIn_mono_on hle34 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtNe]
                        simp only [bagSingle, ↓reduceIte]; omega)) hmtE⟩,
                  v2_ct_lctx_mono_bag hle34_k (fun q => by
                    simp only [Rkeep, bagAdd]; omega) hSaved3,
                  hle34_k, hTc4⟩))
    (fun Jmt hJmt => by
      by_cases hrc2z : rc2 = 0#32
      · subst hrc2z
        obtain ⟨hcaNe, cAppE, hcaE⟩ := hrc2Ok rfl
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_lctx_mk_bind_step hMkPi (by rw [hvv2]; omega) (by
            rw [hvv2]; decide) hTc2 hcaE
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcaNe]
              simp only [bagSingle, ↓reduceIte]; omega))
            (fun k hk hkl => by
              obtain ⟨fid, hfk⟩ := hvvLive2 k hk hkl
              have hne := (v2_pos_expr_info (rt := rt) hfk).1
              have hin := v2_rec_arr_in_bag hk hkl hne
              exact ⟨fid, hfk, TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)⟩)
            (fun mx => by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              constructor <;> (intro hm; fperm hm))
            fun mt1 H2a m2a hle2a hmt1E hTc2a => ?_
          have hle2a_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H2a :=
            hle2a.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
          by_cases hmt10 : mt1 = 0#64
          · subst hmt10; sym => fsteps; ftactic =>
              exact ⟨H2a, (fun h => by cases h),
                v2_ct_lctx_mono_bag hle2a_k (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved2,
                hle2a_k, hTc2a⟩
          · obtain ⟨mt1E, hmt1L⟩ := hmt1E hmt10
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_rec_lctx_mk_bind_step hMkPi (by rw [hbu1L]; omega) (by
                rw [hbu1L]; decide) hTc2a hmt1L
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmt10]
                  simp only [bagSingle, ↓reduceIte]; omega))
                (fun k hk hkl => by
                  obtain ⟨fid, hfk2⟩ := hbuLive2 k hk hkl
                  have hne := (v2_pos_expr_info (rt := rt) hfk2).1
                  have hin := v2_rec_arr_in_bag hk hkl hne
                  have hfkA := liveExprIn_mono_on hle2a v2Step
                    (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hfk2
                  exact ⟨fid, hfkA, TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)⟩)
                (fun mx => by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  constructor <;> (intro hm; fperm hm))
                fun mtF H2b m2b hleab hmtFE hTc2b => ?_
              have hTc2b_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mt1) (bagAdd
                (v2BagOfOptPtr mtF)
                (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                  (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                    (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))
                (fun q => by simp only [bagAdd]; omega) hTc2b
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hmt10 hTc2b_s fun _ H3 m3 hleb3 hTc3 => ?_
                have hle23_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 :=
                  lkHeapLeOn_reach_trans hle2a_k (lkHeapLeOn_reach_trans
                    (hleab.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                    (hleb3.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp))
                have hSaved3 := v2_ct_lctx_mono_bag hle23_k (fun q => by
                  simp only [Rkeep, bagAdd]; omega) hSaved2
                by_cases hmtF0 : mtF = 0#64
                · subst hmtF0; sym => fsteps; ftactic =>
                    exact ⟨H3, (fun h => by cases h), hSaved3, hle23_k, hTc3⟩
                · obtain ⟨mtFE, hmtFL⟩ := hmtFE hmtF0
                  have hmtF3 := liveExprIn_mono_on hleb3 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmtF0]
                      simp only [bagSingle, ↓reduceIte]; omega)) hmtFL
                  sym => fsteps; ftactic =>
                    exact ⟨H3, fun _ => ⟨hmtF0, mtFE, hmtF3⟩, hSaved3, hle23_k, hTc3⟩
      · sym => fsteps; ftactic =>
          exact ⟨H2, fun h => absurd h hrc2z, hSaved2, LkHeapLeOn.refl _ H2,
            v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cApp)
              (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd
              (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
              ngPfx) rest))))))) (fun q => by
                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2⟩)


@[expose] def v2BmUxsExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nv ui uI uTy0 xsH xsNum : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 L2 : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  v2BmLoop2Expr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp J1 Jva Jca J2
    |> v2KGrpB0 (ts := [i64, i32, i64]) L2 (nv, 0#32, ui, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLet (ts := [i64]) (0#64, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) uI
    |> v2KCall (bs := [i64]) (0#64, ()) |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KCall (bs := [i64]) (uTy0, ()) |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) xsH
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) xsNum
    |> v2KCall (bs := []) ()

@[expose] def v2BmUviExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64)
    (rcX : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 L2 : Cont [i64, i32, i64])
    (Jxs : Cont [i32, i64, i64]) : Expr Val Cont [i64] :=
  v2BmUxsExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI uTy0
    xsH xsNum J1 Jva Jca J2 L2
    |> v2KGrpB0 (ts := [i32, i64, i64]) Jxs (rcX, uTyX, nxsX, ())

@[expose] def v2BmUpostExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nv ui uI uTy0 xsH xsNum uTyX nxsX viTy : BitVec 64)
    (rcX rcV rcVi : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 L2 : Cont [i64, i32, i64]) (Jxs : Cont [i32, i64, i64])
    (Juv : Cont [i32]) (Jvi : Cont [i32, i64]) : Expr Val Cont [i64] :=
  v2BmUviExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI uTy0
    xsH xsNum uTyX nxsX rcX J1 Jva Jca J2 L2 Jxs
    |> v2KGrpB0 (ts := [i32]) Juv (rcV, ())
    |> v2KGrpB0 (ts := [i32, i64]) Jvi (rcVi, viTy, ())

@[expose] def v2BmLoop2Inv (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 nu1 cApp : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData) →
    Mem 64 → Prop :=
  fun ⟨nv, rc, ui, lhI, lnI, ngI, teI, taI, tiI, uiI, vvI, xsI, lctxNI, HI, extI, tdI⟩ mI =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taI.length = 32 ∧ tiI.length = 16 ∧ uiI.length = 16 ∧ vvI.length = 64 ∧ xsI.length = 32 ∧
    ui.toNat ≤ nu1.toNat ∧ nv.toNat ≤ ui.toNat ∧
    ngI.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 ∧
    (rc = 0#32 → cApp ≠ 0#64 ∧ ∃ cAppE, LiveExprIn HI cApp cAppE) ∧
    (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HI (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∧
    (∀ k (_hk : k < nv.toNat) (hkl : k < vvI.length),
      ∃ fid, LiveExprIn HI (vvI[k]'hkl) (.fvar fid)) ∧
    LiveLctxChainMemSafe HI lctxNodes lh ∧
    LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nv.toNat vvI) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiI uiI bu1 uv1 vvI xsI F)) mI


theorem v2_bm_u_post_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nv ui uI uTy0 xsH xsNum uTyX nxsX
      viTy lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa rcX rcV rcVi teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 taV tiL uiV bu1 uv1 vvL xsX lctxNodes lctxNL
      lctxNX : List (BitVec 64)}
    {H0 HL HVi : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData} {pfxNm uFid : LkName} {ihBs : List UInt8}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]}
    {Jca : Cont [i32, i64]} {J2 L2 : Cont [i64, i32, i64]} {Jxs : Cont [i32, i64, i64]}
    {Juv : Cont [i32]} {Jvi : Cont [i32, i64]} {mVi : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFindD : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γ.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γ.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (htaV : taV.length = 32) (htiL : tiL.length = 16) (huiV : uiV.length = 16)
    (_hbu1L : bu1.length = 64) (_huv1L : uv1.length = 64) (hvvL : vvL.length =
      64) (hxsXL : xsX.length = 32)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat) (hnxsLe : nxsX.toNat ≤ 32)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat)
    (hngX : ngX.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 + 32)
    (hih0 : LiveStrIn H0 ihStr ihBs)
    (hihR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ihStr)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hcAppNe : cApp ≠ 0#64) (hcAppL : ∃ cAppE, LiveExprIn HL cApp cAppE)
    (huIL : LiveExprIn HL uI (.fvar uFid)) (huIMem : v2FvarInLctx HL lctxNL uFid)
    (huIBag : 1 ≤ v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hXsLctx : LiveLctxChainMemSafe HL lctxNL xsH)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
      ∃ fid, LiveExprIn HL (vvL[k]'hkl) (.fvar fid))
    (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HL)
    (hrcViOk : rcVi = 0#32 → viTy ≠ 0#64 ∧ ∃ viE, LiveExprIn HVi viTy viE)
    (hrcViErr : rcVi ≠ 0#32 → viTy = 0#64)
    (hSavedXsVi : LiveLctxChainMemSafe HVi lctxNL xsH)
    (hSavedLhVi : LiveLctxChainMemSafe HVi lctxNodes lh)
    (hleLVi : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr
      cApp)
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HVi)
    (hKeepX : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c)
    (hTcVi : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HVi extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
        (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp)
          (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
            (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) mVi)
    (hJ2 : ∀ v m, v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F v m → J2 v m)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BmLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 nu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
        vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmUpostExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI
        uTy0 xsH xsNum uTyX nxsX viTy rcX rcV rcVi J1 Jva Jca J2 L2 Jxs Juv Jvi) mVi := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
  have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun _ mU => ∃ HU,
      (rcVi = 0#32 → viTy ≠ 0#64 ∧ ∃ viE, LiveExprIn HU viTy viE) ∧
      LiveLctxChainMemSafe HU lctxNL xsH ∧ LiveLctxChainMemSafe HU lctxNodes lh ∧
      LkHeapLeOn (HeapReach HVi (rcSupp Riter)) HVi HU ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HU extX ed0 tdX lctxNX
        (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) (bagAdd (v2BagOfOptPtr viTy) Riter))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) mU)
    (fun _Ju _ mU ⟨HU, hrcUOk, hSavedXsU, hSavedLhU, hleViU, hTcU⟩ => by
      let xsN := List.replicate nxsX.toNat 0#64 ++ xsX.drop nxsX.toNat
      have hxsNL : xsN.length = 32 := by simp [xsN, hxsXL]; omega
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst ngPfx
          ngX
            nindices params taV
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsN F))
          hDecArr (by rw [hxsXL]; omega) (by rw [hxsXL]; decide) hTcU
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            constructor <;> (intro hm; fperm hm))
          (fun H' mx hm => by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HU) (HB := H')) (by fperm hm)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HU) (HB := H')) (by fperm h1)
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
          (v2_rec_build_split_upd rfl rfl rfl rfl rfl rfl (by omega) hTcU.2.2.2.2.2.2.2.2.2.1)
          fun HD mD hleUD hTcD => ?_
        have hleUD_it : LkHeapLeOn (HeapReach HU (rcSupp Riter)) HU HD :=
          hleUD.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLhXNe := (v2_pos_lctx_live_info hTcD.2.2.2.2.2.2.2.1).1
        obtain ⟨_, hmD_l, hMergeD⟩ := v2_bm_lctx_frame hTcD
        sym => fsteps; ftactic =>
          rename_i _ _ mDs hmDs
          have hSavedXsD := v2_ct_lctx_mono_bag hleUD_it (fun q => by
            simp only [Riter, bagAdd]; omega) hSavedXsU
          have hInvDs : v2HeapInv HD (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
              (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr cApp)
                (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                  (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))))))) := by
            have hEq : bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
                (bagAdd (v2BagOfOptPtr viTy) Riter))) =
              bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
                (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr viTy)
                  (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                    (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                      (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))))) := by
              funext q; simp only [Riter, bagAdd]; omega
            exact hEq ▸ hTcD.2.2.2.2.2.2.2.2.1
          have hTcDs := v2_rec_build_tcPre_upd (lh2 := xsH) (ln2 := xsNum) (e2 := teX)
            (ng2 := ngX) (tf2 := tmpFv) (ta2 := taV) (ti2 := tiL) (ui2 := uiV)
            (bu2 := bu1) (uv2 := uv1) (vv2 := vvL) (xs2 := xsN)
            rfl rfl rfl rfl rfl rfl rfl hTcD hSavedXsD hInvDs
            (hMergeD xsH xsNum mDs (by fperm hmDs))
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hLhXNe hTcDs fun _ H1 m1 hleD1 hTc1 => ?_
          have hleD1_it : LkHeapLeOn (HeapReach HD (rcSupp Riter)) HD H1 :=
            hleD1.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp
          have hleL1_it : LkHeapLeOn (HeapReach HL (rcSupp Riter)) HL H1 :=
            lkHeapLeOn_reach_trans hleLVi (lkHeapLeOn_reach_trans hleViU
              (lkHeapLeOn_reach_trans hleUD_it hleD1_it))
          have hleL1_k : LkHeapLeOn (HeapReach HL (rcSupp Rkeep)) HL H1 :=
            hleL1_it.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp
          have hle01 := lkHeapLeOn_reach_trans hle0L hleL1_k
          have hSavedLh1 := v2_ct_lctx_mono_bag hleL1_k (fun q => by
            simp only [Rkeep, bagAdd]; omega) hSavedL
          have hXsR : xsH ≠ 1#64 → HeapReach HL (rcSupp Riter) xsH := fun _ => TwoZoneReach.root (by
            have hne0 := (v2_pos_lctx_live_info hXsLctx).1
            simp only [rcSupp, Riter, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0];
              simp only [bagSingle, ↓reduceIte]; omega)
          have hbuLive1 := v2_bm_arr_fvar_lctx_mono hleL1_it
            (fun q => by simp only [Riter, bagAdd]; omega) hXsLctx hXsR hbuLiveL
          have hvvLive1 := v2_bm_arr_fvar_mono hleL1_it
            (fun q => by simp only [Riter, bagAdd]; omega) hvvLiveL
          have ih2_b : Unit → _ := fun () => ih2; clear ih2
          by_cases hrcVi0 : rcVi = 0#32
          · subst hrcVi0
            obtain ⟨hviNe, viE, hviEU⟩ := hrcUOk rfl
            have hleU1_vi : LkHeapLeOn (HeapReach HU (rcSupp (v2BagOfOptPtr viTy))) HU H1 :=
              lkHeapLeOn_reach_trans
                (hleUD.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hleD1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            have hviE1 := liveExprIn_mono_on hleU1_vi v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hviNe]
                simp only [bagSingle, ↓reduceIte]; omega)) hviEU
            have huI1 := liveExprIn_mono_on hleL1_it v2Step
              (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) huIL
            have huIMem1 := v2FvarInLctx_mono hleL1_it hXsLctx hXsR huIMem
            obtain ⟨fidP, hfidL1, hedFid1, hGetFid1⟩ := v2_fvar_id_get (rt := rt) huI1
            have hLh1 : LkLiveHeapInv rt H1 m1 :=
              lkTwoZoneExt_to_liveHeapInv (by have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty extX ⋆
                  _) m1) hTc1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetFid1 m1 hLh1 _ _ ?_
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lctx_find_decl_step hFindD hTc1 hfidL1
                  (TwoZoneReach.step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd]; omega)) hedFid1)
                  huIMem1 fun dp _ hdpEnt hdpR => ?_
                apply wp_call_of_spec; apply hUserNm; dsimp only [vals, Arg.val]
                refine v2_ldecl_user_name_of_entry hLh1 hdpEnt fun unP un hunL hedUn => ?_
                have hih1 := liveStrIn_mono_on hle01 hihR0 hih0
                have hihR1 := v2RMono hle01 hihR0
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_name_append_after_step hAppAft hTc1 hunL
                  (TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hdpR) hedUn)
                  hih1 (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hihR1)
                  fun vnm H2 m2 hle12 hvnmL hTc2 => ?_
                have hle12_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H2 :=
                  hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                have hle02 := lkHeapLeOn_reach_trans hle01 hle12_k
                by_cases hvnm0 : vnm = 0#64
                · subst hvnm0
                  have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr viTy) (bagAdd
                    (v2BagOfOptPtr cApp)
                    (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                      (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))
                    (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hviNe hTc2_d fun _ H3 m3 hle23 hTc3 => ?_
                    have hle13_it : LkHeapLeOn (HeapReach H1 (rcSupp Riter)) H1 H3 :=
                      lkHeapLeOn_reach_trans
                        (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                        (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                    have hle13_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H3 :=
                      hle13_it.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp
                    sym => fsteps; ftactic =>
                      exact ⟨xsH, xsNum, ngX, teX, taV, tiL, uiV, vvL, xsN, lctxNL, H3, extX, tdX,
                        htaV, htiL, huiV, hvvL, hxsNL, by omega, by omega, (fun h => by cases h),
                        v2_bm_arr_fvar_mono hle13_it (fun q => by simp only [Riter, bagAdd]; omega)
                          (fun k hk hkl => let ⟨f, h, _⟩ := hbuLive1 k hk hkl; ⟨f, h⟩),
                        v2_bm_arr_fvar_mono hle13_it (fun q => by simp only [Riter, bagAdd]; omega)
                          hvvLive1,
                        v2_ct_lctx_mono_bag hle13_k (fun q => by
                          simp only [Rkeep, bagAdd]; omega) hSavedLh1,
                        lkHeapLeOn_reach_trans hle01 hle13_k, hKeepX, hTc3⟩
                · have hpfx2 := liveNameIn_mono_on hle02 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                      rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)]
                      simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
                  have hviE2 := liveExprIn_mono_on hle12 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hviNe]
                      simp only [bagSingle, ↓reduceIte]; omega)) hviE1
                  have hTc2_cd := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
                    (bagAdd (v2BagOfOptPtr vnm) (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr
                      cApp)
                      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr lh)
                          rest))))))))
                    (fun q => by simp only [Rkeep, bagAdd]; omega) hTc2
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_lctx_mk_cdecl_step hMkCd hNgNe (by omega) hpfx2 (hvnmL hvnm0)
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hvnm0]
                        simp only [bagSingle, ↓reduceIte]; omega))
                      hviE2
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hviNe]
                        simp only [bagSingle, ↓reduceIte]; omega))
                      hTc2_cd fun vi H3 lh3 ln3 ng3 lctxN3 m3 hle23 hng3 hvi0 hviOk hTc3 => ?_
                    have hng3Le : ng3.toNat ≤ ngIdx0.toNat + 16500 + (ui + 1#64).toNat * 40 := by
                      rcases hng3 with rfl | rfl
                      · rw [hui1]; omega
                      · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega), hui1]; omega
                    have hTc3_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr vnm)
                      (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr
                        cApp)
                        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))))
                      (fun q => by simp only [Rkeep, bagAdd]; omega) hTc3
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec hvnm0 hTc3_d1 fun _ H4 m4 hle34 hTc4 => ?_
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hviNe hTc4 fun _ H5 m5 hle45 hTc5 => ?_
                        have hle35 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd tdX.bag (bagAdd
                          ed0.bag
                            (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr vi) (bagAdd
                              (v2BagOfOptPtr cApp)
                              (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                                (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))))))) H3 H5 :=
                          lkHeapLeOn_reach_trans
                            (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                            hle45
                        have hle15_noXs : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr
                          cApp)
                            (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                              (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))) H1 H5 :=
                          lkHeapLeOn_reach_trans
                            (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                            (lkHeapLeOn_reach_trans
                              (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                              (hle35.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                        have hle15_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H5 :=
                          hle15_noXs.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                        have hle05 := lkHeapLeOn_reach_trans hle01 hle15_k
                        have hSavedLh5 := v2_ct_lctx_mono_bag hle15_k (fun q => by
                          simp only [Rkeep, bagAdd]; omega) hSavedLh1
                        by_cases hviZ : vi = 0#64
                        · subst hviZ; sym => fsteps; ftactic =>
                            exact ⟨lh3, ln3, ng3, teX, taV, tiL, uiV, vvL, xsN, lctxN3, H5, extX,
                              tdX, htaV, htiL, huiV, hvvL, hxsNL, by omega, by omega,
                              (fun h => by cases h),
                              v2_bm_arr_fvar_mono hle15_noXs (fun q => by simp only [bagAdd]; omega)
                                (fun k hk hkl => let ⟨f, h, _⟩ := hbuLive1 k hk hkl; ⟨f, h⟩),
                              v2_bm_arr_fvar_mono hle15_noXs (fun q => by simp only [bagAdd]; omega)
                                hvvLive1,
                              hSavedLh5, hle05, hKeepX,
                              v2_pos_tcPre_rebag (fun q => by
                                simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                                omega) hTc5⟩
                        · obtain ⟨fidV, hviE3, hEqN3, _⟩ := hviOk hviZ
                          have hviE5 := liveExprIn_mono_on hle35 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hviZ]
                              simp only [bagSingle, ↓reduceIte]; omega)) hviE3
                          have hnv1 : (nv + 1#64).toNat = nv.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hnvDiv : (nv * 8#64).toNat / 8 = nv.toNat := by
                            rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                              Nat.mod_eq_of_lt (by omega)]; omega
                          obtain ⟨_, hm5_vv, hMerge5⟩ := v2_bm_vv_frame hTc5
                          sym => fsteps; ftactic =>
                            rename_i m5s pk hpk _ hm5s
                            rw [hnvDiv] at hpk; subst hpk
                            let vvN := vvL.set nv.toNat vi
                            have hvvNL : vvN.length = 64 := by simp [vvN, hvvL]
                            have hInv5s : v2HeapInv H5 (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd
                              (v2BagOfOptPtr lh3)
                                (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                                  (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat vvN)
                                    (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))))) := by
                              have hEq : bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh3)
                                  (bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr cApp)
                                    (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat
                                      vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))))) =
                                bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh3)
                                  (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                                    (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat vvN)
                                      (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))) := by
                                funext q
                                have hSet := v2_bagOfArrPrefix_set_append (n := nv.toNat)
                                  (arr := vvL) (x := vi) (by omega) q
                                rw [hnv1]; simp only [vvN, bagAdd] at hSet ⊢; omega
                              exact hEq ▸ hTc5.2.2.2.2.2.2.2.2.1
                            have hTc5s := v2_rec_build_tcPre_upd (lh2 := lh3) (ln2 := ln3)
                              (e2 := teX) (ng2 := ng3) (tf2 := tmpFv) (ta2 := taV) (ti2 := tiL)
                              (ui2 := uiV) (bu2 := bu1) (uv2 := uv1) (vv2 := vvN) (xs2 := xsN)
                              rfl rfl rfl rfl rfl (by omega) rfl hTc5 hTc5.2.2.2.2.2.2.2.1 hInv5s
                              (hMerge5 vvN m5s (by fperm hm5s))
                            have hbuLive5 := v2_bm_bu_lctx_cons_mono
                              hTc1.2.2.2.2.2.2.2.1 hTc3.2.2.2.2.2.2.2.1 hEqN3
                              (lkHeapLeOn_reach_trans hle12 (hle23.anti fun p hp =>
                                heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp))
                              hle35 hle15_noXs
                              (fun q => by simp only [bagAdd]; omega)
                              (fun q => by simp only [bagAdd]; omega)
                              (fun q => by simp only [bagAdd]; omega) hbuLive1
                            have hvvLive5 := v2_bm_arr_fvar_mono hle15_noXs
                              (fun q => by simp only [bagAdd]; omega) hvvLive1
                            exact ih2_b () (nv + 1#64, 0#32, ui + 1#64, lh3, ln3, ng3, teX, taV,
                              tiL, uiV, vvN, xsN, lctxN3, H5, extX, tdX) m5s
                              (by dsimp only; rw [hui1]; omega) trivial
                              ⟨htaV, htiL, huiV, hvvNL, hxsNL, by rw [hui1]; omega, by
                                rw [hnv1, hui1]; omega, hng3Le,
                                fun _ => by
                                  obtain ⟨cAppE, hcE⟩ := hcAppL
                                  exact ⟨hcAppNe, cAppE,
                                    liveExprIn_mono_on (lkHeapLeOn_reach_trans (hleL1_it.anti fun p
                                      hp => heapReach_mono_roots (fun q hq => by
                                        simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                                      hle15_noXs) v2Step (TwoZoneReach.root (by
                                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                        rw [ite_eq_right hcAppNe]
                                        simp only [bagSingle, ↓reduceIte]; omega)) hcE⟩,
                                hbuLive5,
                                fun k hk hkl => by
                                  by_cases hke : k = nv.toNat
                                  · subst hke; simp only [vvN, List.getElem_set_self]; exact ⟨fidV,
                                      hviE5⟩
                                  · rw [List.getElem_set_ne (by omega)]
                                    exact hvvLive5 k (by rw [hnv1] at hk; omega) (by omega),
                                hSavedLh5, hle05, hKeepX, hTc5s⟩
          · have hvi0 := hrcViErr hrcVi0; subst hvi0
            have hTc1_n := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cApp) (bagAdd
              (v2BagOfOptPtr cur1)
              (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                Rkeep))))
              (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc1
            sym => fsteps; ftactic =>
              exact ih2_b () (nv, rcVi, ui + 1#64, xsH, xsNum, ngX, teX, taV, tiL, uiV, vvL, xsN,
                lctxNL, H1, extX, tdX) m1
                (by dsimp only; rw [hui1]; omega) trivial
                ⟨htaV, htiL, huiV, hvvL, hxsNL, by rw [hui1]; omega, by rw [hui1]; omega, by
                  rw [hui1]; omega,
                  fun h => absurd h hrcVi0, hbuLive1, hvvLive1, hSavedLh1, hle01, hKeepX, hTc1_n⟩)
    (fun Ju hJu => by
      by_cases huty0 : uTyX = 0#64
      · subst huty0; sym => fsteps; ftactic =>
          exact ⟨HVi, hrcViOk, hSavedXsVi, hSavedLhVi, LkHeapLeOn.refl _ HVi,
            v2_pos_tcPre_rebag (fun q => by
              simp only [Riter, Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcVi⟩
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec huty0 hTcVi fun _ HU mU hleViU hTcU => ?_
          have hleViU_it : LkHeapLeOn (HeapReach HVi (rcSupp Riter)) HVi HU :=
            hleViU.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp
          sym => fsteps; ftactic =>
            exact ⟨HU, fun h => by
                obtain ⟨hviNe, viE, hviE⟩ := hrcViOk h
                exact ⟨hviNe, viE, liveExprIn_mono_on hleViU v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hviNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hviE⟩,
              v2_ct_lctx_mono_bag hleViU_it (fun q => by
                simp only [Riter, bagAdd]; omega) hSavedXsVi,
              v2_ct_lctx_mono_bag (hleViU_it.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhVi,
              hleViU_it, hTcU⟩)


private abbrev v2BmUviPost (st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
    nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH uTyX nxsX lhX lnX : BitVec 64)
    (teX : BitVec 32) (params taV minors tiL uiV bu1 uv1 vvL xsX lctxNodes lctxNL
    lctxNX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap) (ed0 : LkDecodeEnvData)
    (tdX : LkDecodeTcStateData) (rest : Bag) (F : Mem 64 → Prop) :
    Tup Val [i32, i64] → Mem 64 → Prop :=
  fun (rcVi, viTy, _) mVi =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr
      cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
      Rkeep))))
    ∃ HVi,
      (rcVi = 0#32 → viTy ≠ 0#64 ∧ ∃ viE, LiveExprIn HVi viTy viE) ∧
      (rcVi ≠ 0#32 → viTy = 0#64) ∧
      LiveLctxChainMemSafe HVi lctxNL xsH ∧ LiveLctxChainMemSafe HVi lctxNodes lh ∧
      LkHeapLeOn (HeapReach HX (rcSupp Riter)) HX HVi ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HVi extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
          (bagAdd (v2BagOfOptPtr viTy) Riter)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F))
        mVi

private def v2BmUviBodyExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64)
    (rcX rcV : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32])
    (Jca : Cont [i32, i64]) (J2 L2 : Cont [i64, i32, i64])
    (Jxs : Cont [i32, i64, i64]) (Juv : Cont [i32]) (Jvi : Cont [i32, i64]) :
    Expr Val Cont [i64] :=
  v2BmUviExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI uTy0
    xsH xsNum uTyX nxsX rcX J1 Jva Jca J2 L2 Jxs
    |> v2KGrpB0 (ts := [i32]) Juv (rcV, ())
    |> v2KGrpE (ts := [i32, i64]) Jvi

private theorem v2_bm_u_vi_body_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nv ui uI uTy0 xsH xsNum uTyX nxsX
      lhX lnX ngX : BitVec 64}
    {rc1 rcVa rcCa rcX rcV teX : BitVec 32}
    {params minors tiL bu1 uv1 lctxNodes taV uiV vvL xsX lctxNL lctxNX : List (BitVec 64)}
    {HL HX : LkHeapMap} {extX : AllocMap} {ed0 : LkDecodeEnvData} {tdX : LkDecodeTcStateData}
    {mCFid huIFid : LkName} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {J2 L2 : Cont [i64, i32, i64]} {Jxs : Cont [i32, i64, i64]}
    {Juv : Cont [i32]} {Jvi : Cont [i32, i64]} {mV : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hniLe : nindices.toNat ≤ 16) (huiV : uiV.length = 16)
    (hxsXL : xsX.length = 32) (hnxsLe : nxsX.toNat ≤ 32)
    (huIL : LiveExprIn HL uI (.fvar huIFid))
    (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hmC_X : LiveExprIn HX mC (.fvar mCFid))
    (hmCR_X : HeapReach HX (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hSavedXsX : LiveLctxChainMemSafe HX lctxNL xsH)
    (hSavedLhX : LiveLctxChainMemSafe HX lctxNodes lh)
    (hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr
      cApp) (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HX)
    (huiLive : rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length),
      ∃ ie, LiveExprIn HX (uiV[k]'hkl) ie ∧
        HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
          (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
              (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))))))
          (uiV[k]'hkl))
    (hTcV : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) mV)
    (hJvi : ∀ v m, v2BmUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH uTyX nxsX lhX lnX teX params taV
      minors tiL uiV bu1 uv1 vvL xsX lctxNodes lctxNL lctxNX HX extX ed0 tdX rest F v m → Jvi v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmUviBodyExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui
        uI uTy0 xsH xsNum uTyX nxsX rcX rcV J1 Jva Jca J2 L2 Jxs Juv Jvi) mV := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
  have hmCR_X : HeapReach HX (rcSupp Rkeep) mC := hmCR_X
  have hleLX : LkHeapLeOn (HeapReach HL (rcSupp Riter)) HL HX := hleLX
  have huiLive : rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length),
      ∃ ie, LiveExprIn HX (uiV[k]'hkl) ie ∧
        HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
          (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))
          (uiV[k]'hkl) := huiLive
  have hTcV : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) mV :=
    hTcV
  conv => arg 4; whnf
  by_cases hrcV0 : rcV = 0#32
  · subst hrcV0
    have hmCNe := (v2_pos_expr_info (rt := rt) hmC_X).1
    have hmV_mC : ∃ R, (cell64 (st + 240#64) mC ⋆ R) mV := by
      have hm := hTcV.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
      exact ⟨_, by fperm hm⟩
    obtain ⟨_, hmV_mC⟩ := hmV_mC
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hmCNe hTcV (v2_pos_liveExpr_liveObj hmC_X)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hmCR_X)))
        fun m1 _ hTc1 => ?_
      let H1 := LkHeapMap.incAtN HX mC 1
      have hleX1_r : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr uTyX)
            (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))) HX H1 :=
        (lkHeapLe_of_incAtN HX mC 1).anti fun _ _ => trivial
      have hmC1 := liveExprIn_mono_on hleX1_r v2Step
        (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hmCR_X) hmC_X
      have hm1_mC : ∃ R, (cell64 (st + 240#64) mC ⋆ cell64 (st + 216#64) nindices ⋆ R) m1 := by
        have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
        exact ⟨_, by fperm hm⟩
      obtain ⟨_, hm1_mC⟩ := hm1_mC
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_mk_app_n_step (argPtrs := uiV) (Frest := cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
            cell (t := i32) (st + 164#64) teX ⋆
            sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
            array64 (st + 2096#64) taV ⋆ cell64 (st + 96#64) levels ⋆
            cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
            cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
            array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiL ⋆
            array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
            array64 (st + 3632#64) vvL ⋆ array64 (st + 4144#64) xsX ⋆
            tdX.mem (H1, extX) stRaw rt pool envRaw ⋆ ed0.mem (H1, extX) envRaw ⋆ F)
          hMkAppN hmCNe (by omega) (by omega) hTc1 hmC1
          (fun k hk hkl => by
            obtain ⟨ie, hie, hieR⟩ := huiLive rfl k hk hkl
            exact ⟨ie, liveExprIn_mono_on hleX1_r v2Step hieR hie, v2RMono hleX1_r hieR⟩)
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            constructor <;> (intro h; fperm h))
          fun uc0 H2 m2 hle12 huc0E hTc2 => ?_
        have hleX2_r := lkHeapLeOn_reach_trans hleX1_r hle12
        have huI2 := liveExprIn_mono_on (lkHeapLeOn_reach_trans hleLX (hleX2_r.anti fun p hp =>
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp))
          v2Step (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) huIL
        have huINe := (v2_pos_expr_info (rt := rt) huI2).1
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc huINe hTc2 (v2_pos_liveExpr_liveObj huI2)
            (Or.inr (Or.inr (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega))))
            fun m3 _ hTc3 => ?_
          let H3 := LkHeapMap.incAtN H2 uI 1
          have hleX3_r : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag
              (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr uTyX)
                (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))) HX H3 :=
            lkHeapLeOn_reach_trans hleX2_r ((lkHeapLe_of_incAtN H2 uI 1).anti fun _ _ => trivial)
          have huI3 := liveExprIn_mono_on (lkHeapLeOn_reach_trans hleLX (hleX3_r.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp))
            v2Step (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) huIL
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_rec_mk_app_n_step (argPtrs := xsX) (Frest := cell64 st rt ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                cell (t := i32) (st + 164#64) teX ⋆ sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
                cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                array64 (st + 2096#64) taV ⋆ cell64 (st + 96#64) levels ⋆
                cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiL ⋆
                array64 (st + 2480#64) uiV ⋆ array64 (st + 2608#64) bu1 ⋆
                array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vvL ⋆
                tdX.mem (H3, extX) stRaw rt pool envRaw ⋆ ed0.mem (H3, extX) envRaw ⋆ F)
              hMkAppN huINe (by omega) (by omega) hTc3 huI3
              (fun k hk hkl => by
                obtain ⟨fid, hfk⟩ := hxsLive k hk hkl
                have hne := (v2_pos_expr_info (rt := rt) hfk).1
                have hin := v2_rec_arr_in_bag hk hkl hne
                exact ⟨.fvar fid, liveExprIn_mono_on hleX3_r v2Step
                  (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hfk,
                  TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)⟩)
              (fun mx => by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                constructor <;> (intro h; fperm h))
              fun ua H4 m4 hle34 huaE hTc4 => ?_
            have hleX4_r : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr uTyX)
                  (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))) HX H4 :=
              lkHeapLeOn_reach_trans hleX3_r (hle34.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            let Ruc2 (uc2 : BitVec 64) : Bag :=
              if uc2 ≠ 0#64 then v2BagOfOptPtr uc2
              else if uc0 ≠ 0#64 ∧ ua = 0#64 then v2BagOfOptPtr uc0
              else if uc0 = 0#64 ∧ ua ≠ 0#64 then v2BagOfOptPtr ua
              else bagEmpty
            refine wp_join_group (ts := [i64])
              (fun (uc2, _) m5 => ∃ H5,
                (uc2 ≠ 0#64 → ∃ uc2E, LiveExprIn H5 uc2 uc2E) ∧
                LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag
                  (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr uTyX)
                    (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))) HX H5 ∧
                v2IndTcPre st rt pool envRaw stRaw lhX lnX teX H5 extX ed0 tdX lctxNX
                  (bagAdd (Ruc2 uc2) (bagAdd (v2BagOfOptPtr uTyX)
                    (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter)))
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices
                    params taV (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors
                      tiL uiV bu1 uv1 vvL xsX F)) m5)
              (fun _Juc2 (uc2, ()) m5 ⟨H5, huc2E, hleX5_r, hTc5⟩ => by
                by_cases huc2Z : uc2 = 0#64
                · subst huc2Z
                  have hleX5_it : LkHeapLeOn (HeapReach HX (rcSupp Riter)) HX H5 :=
                    hleX5_r.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                  have mkRet := fun (H7 : LkHeapMap) (m7 : Mem 64)
                      (hleX7 : LkHeapLeOn (HeapReach HX (rcSupp Riter)) HX H7)
                      (hTc7 : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX H7 extX ed0 tdX
                        lctxNX (bagAdd (v2BagOfOptPtr uTyX)
                          (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
                        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX
                          nindices params taV (v2RecBuildExtraMem st levels recNm mC nMin
                            tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) m7) =>
                    (⟨H7, (fun h => by cases h), (fun _ => rfl),
                      v2_ct_lctx_mono_bag hleX7 (fun q => by
                        simp only [Riter, bagAdd]; omega) hSavedXsX,
                      v2_ct_lctx_mono_bag (hleX7.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                        (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhX,
                      hleX7,
                      v2_pos_tcPre_rebag (fun q => by
                        simp [Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc7⟩ :
                      v2BmUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
                        nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH uTyX nxsX lhX lnX
                        teX params taV minors tiL uiV bu1 uv1 vvL xsX lctxNodes lctxNL lctxNX HX
                        extX ed0 tdX rest F (15#32, 0#64, ()) m7)
                  by_cases huc0Z : uc0 = 0#64
                  · subst huc0Z
                    by_cases huaZ : ua = 0#64
                    · subst huaZ; sym => fsteps; ftactic =>
                        exact mkRet H5 m5 hleX5_it (v2_pos_tcPre_rebag (fun q => by
                          simp [Ruc2, bagAdd, bagEmpty]) hTc5)
                    · have hTc5_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ua)
                        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
                          Riter)))
                        (fun q => by simp [Ruc2, huaZ, bagAdd]) hTc5
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec huaZ hTc5_d fun _ H7 m7 hle57 hTc7 => ?_
                        sym => fsteps; ftactic =>
                          exact mkRet H7 m7 (lkHeapLeOn_reach_trans hleX5_it
                            (hle57.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)) hTc7
                  · by_cases huaZ : ua = 0#64
                    · subst huaZ
                      have hTc5_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc0)
                        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
                          Riter)))
                        (fun q => by simp [Ruc2, huc0Z, bagAdd]) hTc5
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec huc0Z hTc5_d fun _ H7 m7 hle57 hTc7 => ?_
                        sym => fsteps; ftactic =>
                          exact mkRet H7 m7 (lkHeapLeOn_reach_trans hleX5_it
                            (hle57.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)) hTc7
                    · sym => fsteps; ftactic =>
                        exact mkRet H5 m5 hleX5_it (v2_pos_tcPre_rebag (fun q => by
                          simp [Ruc2, huc0Z, huaZ, bagAdd, bagEmpty]) hTc5)
                · obtain ⟨uc2E, huc2L⟩ := huc2E huc2Z
                  have hTc5_p := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc2)
                    (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter)))
                    (fun q => by simp [Ruc2, huc2Z, bagAdd]) hTc5
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_lctx_mk_bind_step (fvPtrs := xsX) (Frest := cell64 st rt ⋆
                        cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                        cell (t := i32) (st + 164#64) teX ⋆
                        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
                        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                        array64 (st + 2096#64) taV ⋆ cell64 (st + 96#64) levels ⋆
                        cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                        array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiL ⋆
                        array64 (st + 2480#64) uiV ⋆ array64 (st + 2608#64) bu1 ⋆
                        array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vvL ⋆
                        tdX.mem (H5, extX) stRaw rt pool envRaw ⋆ ed0.mem (H5, extX) envRaw ⋆ F)
                      hMkPi (by omega) (by omega) hTc5_p huc2L
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huc2Z]
                        simp only [bagSingle, ↓reduceIte]; omega))
                      (fun k hk hkl => by
                        obtain ⟨fid, hfk⟩ := hxsLive k hk hkl
                        have hne := (v2_pos_expr_info (rt := rt) hfk).1
                        have hin := v2_rec_arr_in_bag hk hkl hne
                        exact ⟨fid, liveExprIn_mono_on hleX5_r v2Step
                          (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hfk,
                          TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)⟩)
                      (fun mx => by
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        constructor <;> (intro h; fperm h))
                      fun viTy H6 m6 hle56 hviE hTc6 => ?_
                    have hTc6_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc2)
                      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
                        (bagAdd (v2BagOfOptPtr viTy) Riter))))
                      (fun q => by simp only [bagAdd]; omega) hTc6
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec huc2Z hTc6_d fun _ H7 m7 hle67 hTc7 => ?_
                      have hleX7_it : LkHeapLeOn (HeapReach HX (rcSupp Riter)) HX H7 :=
                        lkHeapLeOn_reach_trans
                          (hleX5_r.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          (lkHeapLeOn_reach_trans
                            (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                            (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                      have hSX7 := v2_ct_lctx_mono_bag hleX7_it (fun q => by
                        simp only [Riter, bagAdd]; omega) hSavedXsX
                      have hSL7 := v2_ct_lctx_mono_bag (hleX7_it.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp)
                        (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhX
                      by_cases hvi0 : viTy = 0#64
                      · subst hvi0; sym => fsteps; ftactic =>
                          exact ⟨H7, (fun h => by cases h), (fun _ => rfl), hSX7, hSL7,
                            hleX7_it, hTc7⟩
                      · obtain ⟨viE, hviL6⟩ := hviE hvi0
                        have hviL7 := liveExprIn_mono_on hle67 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hvi0]
                            simp only [bagSingle, ↓reduceIte]; omega)) hviL6
                        sym => fsteps; ftactic =>
                          exact ⟨H7, (fun _ => ⟨hvi0, viE, hviL7⟩), (fun h => absurd rfl h),
                            hSX7, hSL7, hleX7_it, hTc7⟩)
              (fun Juc2 hJuc2 => by
                by_cases huc0Z : uc0 = 0#64
                · subst huc0Z; sym => fsteps; ftactic =>
                    exact ⟨H4, (fun h => absurd rfl h), hleX4_r,
                      v2_pos_tcPre_rebag (fun q => by
                        by_cases huaZ : ua = 0#64
                        · subst huaZ; simp [Ruc2, v2BagOfOptPtr, bagEmpty, bagAdd]
                        · simp [Ruc2, huaZ, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc4⟩
                · by_cases huaZ : ua = 0#64
                  · subst huaZ; sym => fsteps; ftactic =>
                      exact ⟨H4, (fun h => absurd rfl h), hleX4_r,
                        v2_pos_tcPre_rebag (fun q => by
                          simp [Ruc2, huc0Z, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc4⟩
                  · obtain ⟨uc0E, huc0L2⟩ := huc0E huc0Z
                    obtain ⟨uaE, huaL4⟩ := huaE huaZ
                    have hle24_u : LkHeapLeOn (HeapReach H2 (rcSupp (v2BagOfOptPtr uc0))) H2 H4 :=
                      lkHeapLeOn_reach_trans
                        ((lkHeapLe_of_incAtN H2 uI 1).anti fun _ _ => trivial)
                        (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    have huc0L4 := liveExprIn_mono_on hle24_u v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right huc0Z]
                        simp only [bagSingle, ↓reduceIte]; omega)) huc0L2
                    have hTc4_a := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc0)
                      (bagAdd (v2BagOfOptPtr ua) (bagAdd (v2BagOfOptPtr uTyX)
                        (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))
                      (fun q => by simp only [bagAdd]; omega) hTc4
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_rec_expr_mk_app_step hMkApp huc0Z huaZ hTc4_a huc0L4 huaL4
                        fun uc2 H5 m5 hle45 huc2L hTc5 => ?_
                      sym => fsteps; ftactic =>
                        exact ⟨H5, fun hne => ⟨_, huc2L hne⟩,
                          lkHeapLeOn_reach_trans hleX4_r hle45,
                          v2_pos_tcPre_rebag (fun q => by
                            by_cases h2z : uc2 = 0#64
                            · subst h2z; simp [Ruc2, huc0Z, huaZ, v2BagOfOptPtr, bagEmpty, bagAdd]
                            · simp [Ruc2, h2z, bagAdd]) hTc5⟩)
  · sym => fsteps; ftactic =>
      exact hJvi _ _ ⟨HX, (fun h => absurd h hrcV0), (fun _ => rfl),
        hSavedXsX, hSavedLhX, LkHeapLeOn.refl _ HX,
        v2_pos_tcPre_rebag (fun q => by
          simp [Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcV⟩


theorem v2_bm_u_vi_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nv ui uI uTy0 xsH xsNum uTyX nxsX
      lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa rcX teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes taX tiL uiL vvL xsX
      lctxNL lctxNX : List (BitVec 64)}
    {H0 HL HX : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData}
    {indNm pfxNm mCFid : LkName} {indConstE : LkExpr} {ihBs : List UInt8}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {J2 L2 : Cont [i64, i32, i64]} {Jxs : Cont [i32, i64, i64]} {mX : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFindD : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γ.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γ.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaX : taX.length = 32) (htiL : tiL.length = 16)
    (huiL : uiL.length = 16) (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64)
    (hvvL : vvL.length = 64)
    (hxsXL : xsX.length = 32) (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat) (hnxsLe : nxsX.toNat ≤ 32)
    (hngXLe : ngX.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 + 32)
    (hcAppNe : cApp ≠ 0#64) (hcAppL : ∃ cAppE, LiveExprIn HL cApp cAppE)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
      ∃ fid, LiveExprIn HL (vvL[k]'hkl) (.fvar fid))
    (huIFid : LkName) (huIL : LiveExprIn HL uI (.fvar huIFid))
    (huIMem : v2FvarInLctx HL lctxNL huIFid)
    (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hih0 : LiveStrIn H0 ihStr ihBs)
    (hihR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ihStr)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hXsLctx : LiveLctxChainMemSafe HL lctxNL xsH) (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HL)
    (hrcXOk : rcX = 0#32 → uTyX ≠ 0#64 ∧ ∃ uTyE, LiveExprIn HX uTyX uTyE)
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hSavedXsX : LiveLctxChainMemSafe HX lctxNL xsH) (hSavedLhX : LiveLctxChainMemSafe HX lctxNodes
      lh)
    (hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr
      cApp)
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HX)
    (hKeepX : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c)
    (hTcX : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiL bu1 uv1 vvL xsX F)) mX)
    (hJ2 : ∀ v m, v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F v m → J2 v m)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BmLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 nu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
        vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmUviExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI
        uTy0 xsH xsNum uTyX nxsX rcX J1 Jva Jca J2 L2 Jxs) mX := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
  have hle0X : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HX :=
    lkHeapLeOn_reach_trans hle0L (hleLX.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
  have hTcX_r : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiL bu1 uv1 vvL xsX F)) mX :=
    hTcX
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32])
    (fun (rcV, _) mV => ∃ (taV uiV : List (BitVec 64)),
      taV.length = 32 ∧ uiV.length = 16 ∧
      (rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length),
        ∃ ie, LiveExprIn HX (uiV[k]'hkl) ie ∧
          HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
            (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))))))
            (uiV[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiV bu1 uv1 vvL xsX F)) mV)
    (fun Juv (rcV, ()) mV ⟨taV, uiV, htaV, huiV, huiLive, hTcV⟩ => by
      refine wp_join_group (ts := [i32, i64])
        (v2BmUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX nindices levels
          recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH uTyX nxsX lhX lnX teX params taV minors tiL
          uiV bu1 uv1 vvL xsX lctxNodes lctxNL lctxNX HX extX ed0 tdX rest F)
        (fun Jvi (rcVi, viTy, ()) mVi ⟨HVi, hrcViOk, hrcViErr, hSXVi, hSLVi, hleXVi, hTcVi⟩ => by
          exact v2_bm_u_post_wp (Q := Q) (ihBs := ihBs) (cnstr := cnstr) (cnmP := cnmP)
            (cur0 := cur0) (i1 := i1) (rc1 := rc1) (rcVa := rcVa) (rcCa := rcCa)
            (uTy0 := uTy0) (xsNum := xsNum) (rcX := rcX) (rcV := rcV)
            (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2) (L2 := L2) (Jxs := Jxs)
            (Juv := Juv) (Jvi := Jvi)
            hDec hDecArr hGet hFindD hUserNm hAppAft hMkCd hNgNe hNgBud htaV htiL huiV hbu1L huv1L
            hvvL hxsXL hnbuLe hnuLe hnxsLe huiLt hnvLe hngXLe hih0 hihR0 hPfx0
            hcAppNe hcAppL huIL huIMem huInBu hXsLctx hbuLiveL hvvLiveL hSavedL hle0L
            hrcViOk hrcViErr hSXVi hSLVi (lkHeapLeOn_reach_trans hleLX hleXVi) hKeepX
            hTcVi hJ2 ih2)
        (fun Jvi hJvi => by
          exact v2_bm_u_vi_body_wp (Q := Q) (cnstr := cnstr) (ihStr := ihStr) (cnmP := cnmP)
            (ln := ln) (cur0 := cur0) (nu1 := nu1) (i1 := i1) (rc1 := rc1) (rcVa := rcVa)
            (rcCa := rcCa) (ui := ui) (uTy0 := uTy0) (xsNum := xsNum) (rcX := rcX)
            (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2) (L2 := L2) (Jxs := Jxs)
            (Juv := Juv) (Jvi := Jvi)
            hDec hInc hMkAppN hMkApp hMkPi hniLe huiV hxsXL hnxsLe huIL huInBu
            (liveExprIn_mono_on hle0X v2Step hmCR0 hmC0) (v2RMono hle0X hmCR0)
            hxsLive hSavedXsX hSavedLhX hleLX huiLive hTcV hJvi))
    (fun Juv hJuv => by
      by_cases hrcX0 : rcX = 0#32
      · subst hrcX0
        obtain ⟨huTyNe, uTyE, huTyE⟩ := hrcXOk rfl
        have hIndC_X := liveExprIn_mono_on hle0X v2Step hIndCR0 hIndC0
        have hIndCR_X := v2RMono hle0X hIndCR0
        have hIndNm_X := liveNameIn_mono_on hle0X v2Step hIndNmR0 hIndNm0
        have hIndNmR_X := v2RMono hle0X hIndNmR0
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_valid_app_out_step (outInit := uiL) (Frest := cell64 (st + 96#64) levels ⋆
              cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆
              cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
              array64 (st + 2352#64) tiL ⋆ array64 (st + 2608#64) bu1 ⋆
              array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vvL ⋆
              array64 (st + 4144#64) xsX ⋆ F)
            hValApp hUiNe hnpLe hniLe hpL htaX (by omega) (by omega) hTcX_r huTyE
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTyNe]
              simp only [bagSingle, ↓reduceIte]; omega))
            hIndC_X (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hIndCR_X)
            hIndNm_X (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hIndNmR_X)
            (fun k hk hkl => by
              obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
              exact ⟨.fvar fid, liveExprIn_mono_on hle0X v2Step hfkR hfk,
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega)
                  (v2RMono hle0X hfkR)⟩)
            (fun mx => by unfold v2RecBuildExtraMem; constructor <;> (intro h; fperm h))
            fun vid taV uiV mV htaV huiV huiLive hmV => ?_
          have hTcV := v2_rec_build_tcPre_upd (lh2 := lhX) (ln2 := lnX) (e2 := teX)
            (ng2 := ngX) (tf2 := tmpFv) (ta2 := taV) (ti2 := tiL) (ui2 := uiV)
            (bu2 := bu1) (uv2 := uv1) (vv2 := vvL) (xs2 := xsX)
            (by omega) rfl (by omega) rfl rfl rfl rfl hTcX_r hTcX_r.2.2.2.2.2.2.2.1
              hTcX_r.2.2.2.2.2.2.2.2.1
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmV ⊢
              unfold v2RecBuildExtraMem; fperm hmV)
          by_cases hvid1 : vid = 1#32
          · subst hvid1; sym => fsteps; ftactic =>
              exact ⟨taV, uiV, htaV, huiV.trans huiL, fun _ => huiLive rfl, hTcV⟩
          · by_cases hvid2 : vid = 2#32
            · subst hvid2; sym => fsteps; ftactic =>
                exact ⟨taV, uiV, htaV, huiV.trans huiL, (fun h => by cases h), hTcV⟩
            · sym => fsteps; ftactic =>
                exact ⟨taV, uiV, htaV, huiV.trans huiL, (fun h => by cases h), hTcV⟩
      · sym => fsteps; ftactic =>
          exact ⟨taX, uiL, htaX, huiL, fun h => absurd h hrcX0, hTcX_r⟩)

end

#assert_std3 lkV2IndBuildMinorSpec
#assert_std3 v2BmSkipToCall
#assert_std3 v2BmLoop1GroupExpr
#assert_std3 v2BmMidExpr
#assert_std3 v2BmLoop2Expr
#assert_std3 v2BmEpilogueExpr
#assert_std3 v2BmLoop1Expr
#assert_std3 v2BmPostQ
#assert_std3 v2BmLoop1Exit
#assert_std3 v2BmLoop2Exit
#assert_std3 v2BmUxsExpr
#assert_std3 v2BmUviExpr
#assert_std3 v2BmUpostExpr
#assert_std3 v2BmLoop2Inv
#assert_std3 v2_bm_epilogue_wp
#assert_std3 v2_bm_u_post_wp
#assert_std3 v2_bm_u_vi_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
