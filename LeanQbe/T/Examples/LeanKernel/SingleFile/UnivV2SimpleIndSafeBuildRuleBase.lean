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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRuleBase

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
    throwError "SingleFile.UnivV2SimpleIndSafeBuildRuleBase leaked arch imports: {arch.toList}"

public section

/-- Exact WP spec of `lk_v2_ind_build_rule(st, cnstr, cidx, rec_lvls)` (`29/32`, `0` leaks,
`M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndBuildRuleSpec (rt pool : BitVec 64) : Spec [i64, i64, i64, i64] [i64] :=
  fun (st, cnstr, cidx, recLvls, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin
        tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
      (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (rest : Bag) (indNm recNmV pfxNm mCFid : LkName) (indConstE : LkExpr)
      (recLvlUs : List LkLevel) (c0 : LkConstructor) (F : Mem 64 → Prop),
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      st + 192#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ nMin.toNat ≤ 64 ∧ cidx.toNat < nMin.toNat ∧
      params.length = 16 ∧ ta0.length = 32 ∧ minors.length = 64 ∧
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧
      ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF ∧
      nparams.toNat ≤ v2ForallArity c0.type ∧ v2ForallArity c0.type ≤ nparams.toNat + 64 ∧
      LkConstructor.Realizes H0 LkPersistMap.empty c0 cnstr ∧ HeapReach H0 (rcSupp Rkeep) cnstr ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rkeep) indName ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rkeep) indConst ∧
      LiveNameIn H0 recNm recNmV ∧ HeapReach H0 (rcSupp Rkeep) recNm ∧
      LiveLevelsIn H0 recLvls recLvlUs ∧ (∀ u ∈ recLvlUs, u.DepthBounded) ∧
      HeapReach H0 (rcSupp Rkeep) recLvls ∧
      LiveExprIn H0 mC (.fvar mCFid) ∧ HeapReach H0 (rcSupp Rkeep) mC ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
        ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
          HeapReach H0 (rcSupp Rkeep) (params[k]'hkl)) ∧
      (∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
        ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
          HeapReach H0 (rcSupp Rkeep) (minors[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m ∧
      ∀ (rule ng' tmpFv' : BitVec 64) (te' : BitVec 32)
        (ta' ui' bu' uv' vv' xs' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ui'.length = 16 → bu'.length = 64 →
        uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat ≤ ngIdx0.toNat + 20000 →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
          mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
          ext0 q = some c → ext' q = some c) →
        (rule = 0#64 → te' ≠ 0#32) →
        (rule ≠ 0#64 → ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H' LkPersistMap.empty r0 rule)
          →
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed0 td' lctxNodes
          (bagAdd (v2BagOfOptPtr rule) (bagAdd (v2BagOfOptPtr ngPfx) rest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv' minors ti0 ui' bu' uv' vv' xs' F))
          m' →
        Q (rule, ()) m'

@[expose] def v2BrSkipToCall (fn : Sym) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, e =>
    match e with
    | .let_ _ k => v2BrSkipToCall fn n (k (v2CcDefaultTup _))
    | .load _ _ k => v2BrSkipToCall fn n (k default)
    | .store _ _ k => v2BrSkipToCall fn n k
    | .call f _ k => if f == fn then e else v2BrSkipToCall fn n (k (v2CcDefaultTup _))
    | _ => e

@[expose] def v2BrLoop1GroupExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 : BitVec 64) :
    Expr Val Cont [i64] :=
  lk_v2_ind_build_rule_body Val Cont (st, cnstr, cidx, recLvls, ())
    |> v2KLoad (t := i64) rt
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore
    |> v2KCall (bs := [i64]) (cnmP, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) lh
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ln
    |> v2KCall (bs := []) ()
    |> v2KCall (bs := [i64]) (cur0, ())
    |> v2KCall (bs := []) ()

@[expose] def v2BrLoop1Expr (st cnstr cidx recLvls rt cnmP lh ln cur0 : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  v2BrLoop1GroupExpr st cnstr cidx recLvls rt cnmP lh ln cur0
    |> v2KGrpE (ts := [i64, i64, i64, i64, i32]) J1

@[expose] def v2BrLoop2Expr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32]) (J2 : Cont [i64, i32, i64]) :
    Expr Val Cont [i64] :=
  v2BrLoop1GroupExpr st cnstr cidx recLvls rt cnmP lh ln cur0
    |> v2KGrpB0 (ts := [i64, i64, i64, i64, i32]) J1 (cur1, nbu1, nu1, i1, rc1, ())
    |> v2KGrpE (ts := [i64, i32, i64]) J2

@[expose] def v2BrEpilogueExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec
  64)
    (rc1 : BitVec 32) (nvF : BitVec 64) (rc2 : BitVec 32) (uiF : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  v2BrLoop1GroupExpr st cnstr cidx recLvls rt cnmP lh ln cur0
    |> v2KGrpB0 (ts := [i64, i64, i64, i64, i32]) J1 (cur1, nbu1, nu1, i1, rc1, ())
    |> v2KGrpB0 (ts := [i64, i32, i64]) J2 (nvF, rc2, uiF, ())

@[expose] def v2BrCleanupExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec
  64)
    (rc1 : BitVec 32) (nvF : BitVec 64) (rc2 : BitVec 32) (uiF rhsF : BitVec 64) (rcR : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 : Cont [i64, i32, i64])
    (Jrhs : Cont [i32, i64]) : Expr Val Cont [i64] :=
  v2BrEpilogueExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nvF rc2 uiF J1 J2
    |> v2KGrpB0 (ts := [i32, i64]) Jrhs (rcR, rhsF, ())

@[expose] def v2BrUxsExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (nv ui uI uTy0 xsH xsNum : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 L2 : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  v2BrLoop2Expr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 J1 J2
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

@[expose] def v2BrUviExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64) (rcX : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 L2 : Cont [i64, i32, i64])
    (Jxs : Cont [i32, i64, i64]) : Expr Val Cont [i64] :=
  v2BrUxsExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI uTy0 xsH xsNum
    J1 J2 L2
    |> v2KGrpB0 (ts := [i32, i64, i64]) Jxs (rcX, uTyX, nxsX, ())

@[expose] def v2BrUpostExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (nv ui uI uTy0 xsH xsNum uTyX nxsX vLam : BitVec 64)
    (rcX rcV rcVi : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32])
    (J2 L2 : Cont [i64, i32, i64]) (Jxs : Cont [i32, i64, i64])
    (Juv : Cont [i32]) (Jvi : Cont [i32, i64]) : Expr Val Cont [i64] :=
  v2BrUviExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI uTy0 xsH xsNum
    uTyX nxsX rcX J1 J2 L2 Jxs
    |> v2KGrpB0 (ts := [i32]) Juv (rcV, ())
    |> v2KGrpB0 (ts := [i32, i64]) Jvi (rcVi, vLam, ())

@[expose] def v2BrPostQ (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  ∀ (rule ng' tmpFv' : BitVec 64) (te' : BitVec 32)
    (ta' ui' bu' uv' vv' xs' : List (BitVec 64))
    (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
    ta'.length = 32 → ui'.length = 16 → bu'.length = 64 →
    uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
    ng'.toNat ≤ ngIdx0.toNat + 20000 →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H' →
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
      mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext' q = some c) →
    (rule = 0#64 → te' ≠ 0#32) →
    (rule ≠ 0#64 → ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H' LkPersistMap.empty r0 rule) →
    v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed0 td' lctxNodes
      (bagAdd (v2BagOfOptPtr rule) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv' minors ti0 ui' bu' uv' vv' xs' F))
      m' →
    Q (rule, ()) m'

@[expose] def v2BrLoop1Exit (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) : Tup Val [i64, i64, i64, i64, i32] → Mem 64 → Prop :=
  fun (cur1, nbu1, nu1, _i1, _rc1, _) m1 =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lh1 ln1 ng1 : BitVec 64) (te1 : BitVec 32)
      (ta1 bu1 uv1 lctxN1 : List (BitVec 64))
      (H1 : LkHeapMap) (ext1 : AllocMap) (td1 : LkDecodeTcStateData),
      ta1.length = 32 ∧ bu1.length = 64 ∧ uv1.length = 64 ∧
      nbu1.toNat ≤ 64 ∧ nu1.toNat ≤ nbu1.toNat ∧
      ng1.toNat ≤ ngIdx0.toNat + 16500 ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
        ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid) ∧
      (∀ k (_hk : k < nu1.toNat) (hkl : k < uv1.length),
        ∃ j, j < nbu1.toNat ∧ ∃ (hjl : j < bu1.length), uv1[k]'hkl = bu1[j]'hjl) ∧
      LiveLctxChainMemSafe H1 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H1 ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
        mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
        ext0 q = some c → ext1 q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu1 uv1 vv0 xs0 F)) m1

@[expose] def v2BrLoop2Exit (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) : Tup Val [i64, i32, i64] → Mem 64 → Prop :=
  fun (nvF, _rc2, _uiF, _) m2 =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lh2 ln2 ng2 : BitVec 64) (te2 : BitVec 32)
      (ta2 ui2 vv2 xs2 lctxN2 : List (BitVec 64))
      (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData),
      ta2.length = 32 ∧ ui2.length = 16 ∧ vv2.length = 64 ∧ xs2.length = 32 ∧
      nvF.toNat ≤ 64 ∧ ng2.toNat ≤ ngIdx0.toNat + 19999 ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
        ∃ fid, LiveExprIn H2 (bu1[k]'hkl) (.fvar fid)) ∧
      (∀ k (_hk : k < nvF.toNat) (hkl : k < vv2.length),
        ∃ vE, LiveExprIn H2 (vv2[k]'hkl) vE) ∧
      LiveLctxChainMemSafe H2 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H2 ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F))
        mX → q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
        ext0 q = some c → ext2 q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H2 ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui2 bu1 uv1 vv2 xs2 F)) m2

@[expose] def v2BrLoop2Inv (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 nu1 : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag)
    (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData) →
    Mem 64 → Prop :=
  fun ⟨nv, _rc, ui, lhI, lnI, ngI, teI, taI, uiI, vvI, xsI, lctxNI, HI, extI, tdI⟩ mI =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taI.length = 32 ∧ uiI.length = 16 ∧ vvI.length = 64 ∧ xsI.length = 32 ∧
    ui.toNat ≤ nu1.toNat ∧ nv.toNat ≤ ui.toNat ∧
    ngI.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 ∧
    (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HI (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∧
    (∀ k (_hk : k < nv.toNat) (hkl : k < vvI.length),
      ∃ vE, LiveExprIn HI (vvI[k]'hkl) vE) ∧
    LiveLctxChainMemSafe HI lctxNodes lh ∧
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvI)
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiI bu1 uv1 vvI xsI F)) mI

theorem v2_br_cleanup_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv tmpFvR cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nvF uiF rhsF lh2 ln2
      ng2 : BitVec 64} {tmpErr0 rc1 rc2 rcR te2 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 ta2 ui2 bu1 uv1 vv2 xs2 lctxNodes
      lctxN2 : List (BitVec 64)}
    {H0 H2 : LkHeapMap} {ext0 ext2 : AllocMap} {ed0 : LkDecodeEnvData} {td2 : LkDecodeTcStateData}
    {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 : Cont [i64, i32, i64]}
    {Jrhs : Cont [i32, i64]} {m2 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hMkRule : Γ.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hta2 : ta2.length = 32) (hui2 : ui2.length = 16) (hbu1L : bu1.length = 64)
    (huv1L : uv1.length = 64) (hvv2 : vv2.length = 64) (hxs2 : xs2.length = 32)
    (hnbuLe : nbu1.toNat ≤ 64) (hnvLe : nvF.toNat ≤ 64)
    (hng2Le : ng2.toNat ≤ ngIdx0.toNat + 19999)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hrcROk : rcR = 0#32 → rhsF ≠ 0#64 ∧ ∃ rhsE, LiveExprIn H2 rhsF rhsE)
    (hrcRErr : rcR ≠ 0#32 → rhsF = 0#64)
    (hSaved2 : LiveLctxChainMemSafe H2 lctxNodes lh)
    (hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H2)
    (hKeep2 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c)
    (hTc2 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H2 ext2 ed0 td2 lctxN2
      (bagAdd (v2BagOfOptPtr rhsF) (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nvF.toNat vv2) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu1 uv1 vv2 xs2 F)) m2)
    (hQ : v2BrPostQ st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 rest F Q) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrCleanupExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nvF rc2 uiF
        rhsF rcR J1 J2 Jrhs) m2 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun _ m3 => ∃ H3,
      (rcR = 0#32 → rhsF ≠ 0#64 ∧ ∃ rhsE, LiveExprIn H3 rhsF rhsE) ∧
      LiveLctxChainMemSafe H3 lctxNodes lh ∧
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag Rkeep))) H2 H3 ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H3 ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr rhsF) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu1 uv1 vv2 xs2 F)) m3)
    (fun _Jcur _ m3 ⟨H3, hrc3Ok, hSaved3, hle23_k, hTc3⟩ => by
      let vv3 := List.replicate nvF.toNat 0#64 ++ vv2.drop nvF.toNat
      have hvv3L : vv3.length = 64 := by simp [vv3, hvv2]; omega
      let bu3 := List.replicate nbu1.toNat 0#64 ++ bu1.drop nbu1.toNat
      have hbu3L : bu3.length = 64 := by simp [bu3, hbu1L]; omega
      have hTc3_v := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
        (bagAdd (v2BagOfOptPtr rhsF) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
        (fun q => by simp only [bagAdd]; omega) hTc3
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst ngPfx
          ng2
            nindices params ta2 (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2
              bu1 uv1 vv3 xs2 F))
          hDecArr (by omega) (by rw [hvv2]; decide) hTc3_v
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            constructor <;> (intro hm; fperm hm))
          (fun H' mx hm => by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H3) (HB := H')) (by fperm hm)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H3) (HB := H')) (by fperm h1)
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
          (v2_rec_build_split_upd rfl rfl rfl rfl rfl (by omega) rfl hTc3_v.2.2.2.2.2.2.2.2.2.1)
          fun H4 m4 hle34 hTc4 => ?_
        have hTc4_b := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr rhsF) Rkeep)) (fun q => by simp only [bagAdd]; omega) hTc4
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst ngPfx
              ng2 nindices params ta2 (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0
                ui2 bu3 uv1 vv3 xs2 F))
            hDecArr (by omega) (by rw [hbu1L]; decide) hTc4_b
            (fun mx => by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              constructor <;> (intro hm; fperm hm))
            (fun H' mx hm => by
              have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H4) (HB := H')) (by fperm hm)
              have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H4) (HB := H')) (by fperm h1)
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
            (v2_rec_build_split_upd rfl rfl rfl (by omega) rfl rfl rfl hTc4_b.2.2.2.2.2.2.2.2.2.1)
            fun H5 m5 hle45 hTc5 => ?_
          have hle35 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed0.bag
            (bagAdd (v2BagOfOptPtr rhsF) Rkeep)))) H3 H5 :=
            lkHeapLeOn_reach_trans
              (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          have hle35_k : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed0.bag Rkeep))) H3 H5 :=
            hle35.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
          have hSaved5 := v2_ct_lctx_mono_bag hle35_k (fun q => by
            simp only [Rkeep, bagAdd]; omega) hSaved3
          have hLh2Ne := (v2_pos_lctx_live_info hTc5.2.2.2.2.2.2.2.1).1
          have hm5_l : (cell64 (st + 168#64) lh2 ⋆ cell64 (st + 176#64) ln2 ⋆
              (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆ cell64 st rt ⋆
               cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
               cell64 (st + 184#64) pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                 (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu3 uv1 vv3 xs2
                   F) ⋆
               td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext2) envRaw)) m5 := by
            have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
              simp only [BitVec.add_assoc] at hm; fperm hm
          sym => fsteps; ftactic =>
            rename_i _ _ m5s hm5s
            have hInv5s : v2HeapInv H5 (bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr lh2) (bagAdd (v2BagOfOptPtr rhsF)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
              have hEq : bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
                  (bagAdd (v2BagOfOptPtr rhsF) Rkeep))) =
                  bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr lh2) (bagAdd (v2BagOfOptPtr rhsF)
                      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
                funext q; simp only [Rkeep, bagAdd]; omega
              exact hEq ▸ hTc5.2.2.2.2.2.2.2.2.1
            have hTc5s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := te2)
              (ng2 := ng2) (tf2 := tmpFvR) (ta2 := ta2) (ti2 := ti0) (ui2 := ui2)
              (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
              rfl rfl rfl rfl rfl rfl rfl hTc5 hSaved5 hInv5s
              (by
                unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; simp only [BitVec.add_assoc];
                fperm hm5s)
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_dec_extra_step hDec hLh2Ne hTc5s fun _ H6 m6 hle56 hTc6 => ?_
            have hle56_k : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed0.bag Rkeep))) H5 H6 :=
              hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
            have hle06 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H6 :=
              lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle23_k (lkHeapLeOn_reach_trans
                hle35_k hle56_k))
            by_cases hrcR0 : rcR = 0#32
            · subst hrcR0
              obtain ⟨hrhsNe, rhsE, hrhs3⟩ := hrc3Ok rfl
              have hrhs6 := liveExprIn_mono_on (lkHeapLeOn_reach_trans hle35
                  (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp))
                v2Step
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrhsNe]
                  simp only [bagSingle, ↓reduceIte]; omega)) hrhs3
              have hle06_r : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H6 :=
                hle06.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
              have hcnm6 := liveNameIn_mono_on hle06_r v2Step hcnmR0 hcnm0
              have hcnmR6 := v2RMono hle06_r hcnmR0
              have hcnmNe := v2_pos_liveName_ne_zero hcnm6
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_inc_step hInc hcnmNe hTc6 (v2_liveName_liveObj hcnm6)
                  (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcnmR6)))
                  fun m7 _ hTc7 => ?_
                let H7 := LkHeapMap.incAtN H6 cnmP 1
                have hle67 : H6 ⊆_heap H7 := lkHeapLe_of_incAtN H6 cnmP 1
                have hcnm7 := liveNameIn_mono_on hle67 (fun _ _ _ _ => trivial) trivial hcnm6
                have hrhs7 := liveExprIn_mono_on hle67 (fun _ _ _ _ => trivial) trivial hrhs6
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_rule_mk_step hMkRule hcnmNe hrhsNe hTc7 hcnm7
                      (v2_di_liveNat_lkBox nbu1 (by omega))
                      (by
                        simp only [isTaggedScalar, lkBox, bne_iff_ne, ne_eq]; intro h
                        have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h; simp at h0) hrhs7
                      fun rule H8 m8 hle78 hruleOk hTc8 => ?_
                    have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H8 :=
                      lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans (hle67.anti fun _ _ =>
                        trivial)
                        (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp))
                    by_cases hruleZ : rule = 0#64
                    · subst hruleZ
                      have hm8_te : (cell (t := i32) (st + 164#64) te2 ⋆
                          (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext2 ⋆ cell64 st rt ⋆
                           cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                           v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices
                             params ta2
                             (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu3
                               uv1 vv3 xs2 F) ⋆
                           td2.mem (H8, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H8,
                             ext2) envRaw)) m8 := by
                        have hm := hTc8.2.2.2.2.2.2.2.2.2.2.2;
                          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
                      sym => fsteps; ftactic =>
                        rename_i m8s hm8s
                        have hTc8s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := 15#32)
                          (ng2 := ng2) (tf2 := tmpFvR) (ta2 := ta2) (ti2 := ti0) (ui2 := ui2)
                          (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
                          rfl rfl rfl rfl rfl rfl rfl hTc8 hTc8.2.2.2.2.2.2.2.1
                            hTc8.2.2.2.2.2.2.2.2.1
                          (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm8s)
                        exact hQ 0#64 ng2 tmpFvR 15#32 ta2 ui2 bu3 uv1 vv3 xs2 H8 ext2 td2 m8s
                          hta2 hui2 hbu3L huv1L hvv3L hxs2 (by omega) hle08 hKeep2
                          (fun _ => by decide) (fun h => absurd rfl h) hTc8s
                    · sym => fsteps; ftactic =>
                        exact hQ rule ng2 tmpFvR te2 ta2 ui2 bu3 uv1 vv3 xs2 H8 ext2 td2 m8
                          hta2 hui2 hbu3L huv1L hvv3L hxs2 (by omega) hle08 hKeep2
                          (fun h => absurd h hruleZ) (fun _ => ⟨_, hruleOk hruleZ⟩) hTc8
            · have hrhs0 := hrcRErr hrcR0; subst hrhs0
              have hm6_te : (cell (t := i32) (st + 164#64) te2 ⋆
                  (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext2 ⋆ cell64 st rt ⋆
                   cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                   sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                   v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                     (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu3 uv1 vv3
                       xs2 F) ⋆
                   td2.mem (H6, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H6, ext2) envRaw)) m6 := by
                have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm;
                  fperm hm
              sym => fsteps; ftactic =>
                rename_i m6s hm6s
                have hTc6s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := rcR)
                  (ng2 := ng2) (tf2 := tmpFvR) (ta2 := ta2) (ti2 := ti0) (ui2 := ui2)
                  (bu2 := bu3) (uv2 := uv1) (vv2 := vv3) (xs2 := xs2)
                  rfl rfl rfl rfl rfl rfl rfl hTc6 hTc6.2.2.2.2.2.2.2.1 hTc6.2.2.2.2.2.2.2.2.1
                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm6s)
                exact hQ 0#64 ng2 tmpFvR rcR ta2 ui2 bu3 uv1 vv3 xs2 H6 ext2 td2 m6s
                  hta2 hui2 hbu3L huv1L hvv3L hxs2 (by omega) hle06 hKeep2
                  (fun _ => hrcR0) (fun h => absurd rfl h) hTc6s)
    (fun _Jcur _ => by
      have hTc2_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfOptPtr rhsF) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
        (fun q => by simp only [Rkeep, bagAdd]; omega) hTc2
      by_cases hcur0 : cur1 = 0#64
      · subst hcur0; sym => fsteps; ftactic =>
          exact ⟨H2, hrcROk, hSaved2, LkHeapLeOn.refl _ H2,
            v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc2_c⟩
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hcur0 hTc2_c fun _ H3 m3 hle23 hTc3 => ?_
          have hle23_k : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag Rkeep))) H2 H3 :=
            hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
          sym => fsteps; ftactic =>
            exact ⟨H3, fun h => by
                obtain ⟨hrNe, rE, hrE⟩ := hrcROk h
                exact ⟨hrNe, rE, liveExprIn_mono_on hle23 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hrE⟩,
              v2_ct_lctx_mono_bag hle23_k (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved2,
              hle23_k, hTc3⟩)

private def v2BrCoreF (st rt pool envRaw stRaw : BitVec 64) (te : BitVec 32)
    (nparams indName indConst ngPfx ng nindices levels recNm mC nMin : BitVec 64)
    (ta ti uv : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
  cell (t := i32) (st + 164#64) te ⋆
  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
  cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
  cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
  cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
  cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
  cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆
  array64 (st + 2352#64) ti ⋆ array64 (st + 3120#64) uv ⋆
  td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F

private theorem v2_br_tf_frame {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices levels recNm mC nMin tmpFv : BitVec 64} {te : BitVec 32}
    {params ta minors ti ui bu uv vv xs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m) :
    ∃ R, (cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tmpFv ⋆ R) m ∧
      ∀ tf' m', (cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tf' ⋆ R) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
              (v2RecBuildExtraMem st levels recNm mC nMin tf' minors ti ui bu uv vv xs F)))
          m' := by
  refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
    cell64 (st + 248#64) nMin ⋆ array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
    array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
    array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F, ?_, ?_⟩
  · have hm := hTc.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; fperm hm
  · intro tf' m' hm'
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm'

private theorem v2_br_cell_frames {st rt pool envRaw stRaw lh ln nparams indName indConst
    ngPfx ng nindices levels recNm mC nMin tmpFv : BitVec 64} {te : BitVec 32}
    {params ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m) :
    (∃ R, (cell64 (st + 128#64) recNm ⋆ R) m) ∧
    (∃ R, (cell64 (st + 48#64) nparams ⋆ R) m) ∧
    (∃ R, (cell64 (st + 240#64) mC ⋆ R) m) ∧
    (∃ R, (cell64 (st + 248#64) nMin ⋆ R) m) ∧
    (∃ R, (cell64 (st + 216#64) nindices ⋆ R) m) ∧
    (∃ R, (array64 (st + 528#64) minors ⋆ R) m) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩,
    ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩

private theorem v2_br_opt_reach {H : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hne : p ≠ 0#64) (hSub : ∀ q, v2BagOfOptPtr p q ≤ R q) :
    HeapReach H (rcSupp R) p :=
  TwoZoneReach.root (by
    have hq := hSub p; simp only [v2BagOfOptPtr] at hq; rw [ite_eq_right hne] at hq
    simp only [bagSingle, ↓reduceIte] at hq; simp only [rcSupp]; omega)

private theorem v2_br_reach_fvar_args {n : Nat} {arr : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {R0 R1 : Bag}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1) (hSub : ∀ q, R0 q ≤ R1 q)
    (hArr : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H0 (arr[k]'hkl) (.fvar fid) ∧ HeapReach H0 (rcSupp R0) (arr[k]'hkl)) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H1 (arr[k]'hkl) (.fvar fid) ∧ HeapReach H1 (rcSupp R1) (arr[k]'hkl) := by
  intro k hk hkl
  obtain ⟨fid, hfk, hfkR⟩ := hArr k hk hkl
  exact ⟨fid, liveExprIn_mono_on hle v2Step hfkR hfk,
    heapReach_mono_roots (fun q hq => by have := hSub q; simp only [rcSupp] at hq ⊢; omega)
      (v2RMono hle hfkR)⟩

private theorem v2_br_reach_expr_args {n : Nat} {arr : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {R0 R1 : Bag}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1) (hSub : ∀ q, R0 q ≤ R1 q)
    (hArr : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H0 (arr[k]'hkl) (.fvar fid) ∧ HeapReach H0 (rcSupp R0) (arr[k]'hkl)) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ aE, LiveExprIn H1 (arr[k]'hkl) aE ∧ HeapReach H1 (rcSupp R1) (arr[k]'hkl) := fun k hk hkl =>
  let ⟨fid, h1, h2⟩ := v2_br_reach_fvar_args hle hSub hArr k hk hkl; ⟨.fvar fid, h1, h2⟩

private theorem v2_br_arr_fvar_args {n : Nat} {arr : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {R0 R1 : Bag}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hSub0 : ∀ q, v2BagOfArrPrefix n arr q ≤ R0 q)
    (hSub1 : ∀ q, v2BagOfArrPrefix n arr q ≤ R1 q)
    (hArr : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H0 (arr[k]'hkl) (.fvar fid)) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ fid, LiveExprIn H1 (arr[k]'hkl) (.fvar fid) ∧ HeapReach H1 (rcSupp R1) (arr[k]'hkl) := by
  intro k hk hkl
  obtain ⟨fid, hfk⟩ := hArr k hk hkl
  have hne := (v2_pos_expr_info (rt := 0#64) hfk).1
  have hin := v2_rec_arr_in_bag hk hkl hne
  have hq0 := hSub0 (arr[k]'hkl); have hq1 := hSub1 (arr[k]'hkl)
  exact ⟨fid, liveExprIn_mono_on hle v2Step
    (TwoZoneReach.root (by simp only [rcSupp]; omega)) hfk,
    TwoZoneReach.root (by simp only [rcSupp]; omega)⟩

private theorem v2_br_arr_expr_args {n : Nat} {arr : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {R0 R1 : Bag}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hSub0 : ∀ q, v2BagOfArrPrefix n arr q ≤ R0 q)
    (hSub1 : ∀ q, v2BagOfArrPrefix n arr q ≤ R1 q)
    (hArr : ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ e, LiveExprIn H0 (arr[k]'hkl) e) :
    ∀ k (_hk : k < n) (hkl : k < arr.length),
      ∃ e, LiveExprIn H1 (arr[k]'hkl) e ∧ HeapReach H1 (rcSupp R1) (arr[k]'hkl) := by
  intro k hk hkl
  obtain ⟨e, hfk⟩ := hArr k hk hkl
  have hne := (v2_pos_expr_info (rt := 0#64) hfk).1
  have hin := v2_rec_arr_in_bag hk hkl hne
  have hq0 := hSub0 (arr[k]'hkl); have hq1 := hSub1 (arr[k]'hkl)
  exact ⟨e, liveExprIn_mono_on hle v2Step
    (TwoZoneReach.root (by simp only [rcSupp]; omega)) hfk,
    TwoZoneReach.root (by simp only [rcSupp]; omega)⟩

private abbrev v2BrRkeep (lh ngPfx : BitVec 64) (rest : Bag) : Bag :=
  bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)

private abbrev v2BrRiter (lh ngPfx cur1 nbu1 nv xsH : BitVec 64)
    (bu1 vvL : List (BitVec 64)) (rest : Bag) : Bag :=
  bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
      (v2BrRkeep lh ngPfx rest))))

private abbrev v2BrRx (lh ngPfx cur1 nbu1 nv xsH uTyX nxsX : BitVec 64)
    (bu1 vvL xsX : List (BitVec 64)) (rest : Bag) : Bag :=
  bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
    (v2BrRiter lh ngPfx cur1 nbu1 nv xsH bu1 vvL rest))

theorem v2_br_epilogue_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nvF uiF : BitVec 64}
    {tmpErr0 rc1 rc2 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData}
    {mCFid : LkName} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 : Cont [i64, i32, i64]} {m2 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkLam : Γ.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hMkRule : Γ.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hnpLe : nparams.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64) (hcidxLt : cidx.toNat < nMin.toNat)
    (hpL : params.length = 16) (hminL : minors.length = 64)
    (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64) (hnbuLe : nbu1.toNat ≤ 64)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hMin0 : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (minors[k]'hkl))
    (hExit : v2BrLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F (nvF, rc2, uiF, ()) m2)
    (hQ : v2BrPostQ st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 rest F Q) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrEpilogueExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nvF rc2 uiF
        J1 J2) m2 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  obtain ⟨lh2, ln2, ng2, te2, ta2, ui2, vv2, xs2, lctxN2, H2, ext2, td2,
    hta2, hui2, hvv2, hxs2, hnvLe, hng2Le, hbuLive2, hvvLive2, hSaved2, hle02, hKeep2, hTc2⟩ :=
      hExit
  let R2b := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nvF.toNat vv2)
    (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))
  let Pstep (tf : BitVec 64) (R : Bag) (x : BitVec 64) (m : Mem 64) : Prop :=
    ∃ H, (x ≠ 0#64 → ∃ e, LiveExprIn H x e) ∧
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag (bagAdd
        (v2BagOfOptPtr lh2) R2b))))) H2 H ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr x) R)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tf minors ti0 ui2 bu1 uv1 vv2 xs2 F)) m
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32, i64])
    (fun (rcR, rhsF, _) mR => ∃ tmpFvR HR,
      (rcR = 0#32 → rhsF ≠ 0#64 ∧ ∃ rhsE, LiveExprIn HR rhsF rhsE) ∧
      (rcR ≠ 0#32 → rhsF = 0#64) ∧
      LiveLctxChainMemSafe HR lctxNodes lh ∧
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag Rkeep))) H2 HR ∧
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 HR ext2 ed0 td2 lctxN2
        (bagAdd (v2BagOfOptPtr rhsF) R2b)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFvR minors ti0 ui2 bu1 uv1 vv2 xs2 F)) mR)
    (fun Jrhs (rcR, rhsF, ()) mR ⟨tmpFvR, HR, hrcROk, hrcRErr, hSavedR, hle2R_k, hTcR⟩ => by
      exact v2_br_cleanup_wp (Q := Q) (c0 := c0) (cnstr := cnstr) (cidx := cidx)
        (recLvls := recLvls) (cnmP := cnmP) (cur0 := cur0) (nu1 := nu1) (i1 := i1) (rc1 := rc1)
        (rc2 := rc2) (uiF := uiF) (J1 := J1) (J2 := J2) (Jrhs := Jrhs)
        hDec hInc hDecArr hBox hMkRule hta2 hui2 hbu1L huv1L hvv2 hxs2 hnbuLe hnvLe hng2Le
        hcnm0 hcnmR0 hrcROk hrcRErr hSavedR (lkHeapLeOn_reach_trans hle02 hle2R_k) hKeep2 hTcR hQ)
    (fun _Jrhs _ => by
      by_cases hrc2z : rc2 = 0#32
      · subst hrc2z
        have hcidxDiv : (cidx * 8#64).toNat / 8 = cidx.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        obtain ⟨minFid, hmin0, hminR0⟩ := hMin0 cidx.toNat hcidxLt (by omega)
        have hle02_r : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H2 :=
          hle02.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
        have hmin2 := liveExprIn_mono_on hle02_r v2Step hminR0 hmin0
        have hminR2 := v2RMono hle02_r hminR0
        have hminNe := (v2_pos_expr_info (rt := rt) hmin2).1
        obtain ⟨_, hm2_min⟩ := (v2_br_cell_frames hTc2).2.2.2.2.2
        sym => fsteps; ftactic =>
          simp only [hcidxDiv]
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hminNe hTc2 (v2_pos_liveExpr_liveObj hmin2)
            (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hminR2)))
            fun m2a _ hTc2a => ?_
          let H2a := LkHeapMap.incAtN H2 (minors[cidx.toNat]'(by omega)) 1
          have hle22a : H2 ⊆_heap H2a := lkHeapLe_of_incAtN H2 _ 1
          have hmin2a := liveExprIn_mono_on hle22a (fun _ _ _ _ => trivial) trivial hmin2
          obtain ⟨_, hm2a_min⟩ := (v2_br_cell_frames hTc2a).2.2.2.2.2
          sym => fsteps; ftactic =>
            simp only [hcidxDiv]
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_rec_mk_app_n_step (argPtrs := bu1)
              (Frest := sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆ cell64 (st + 264#64) tmpFv ⋆
                array64 (st + 272#64) params ⋆ array64 (st + 528#64) minors ⋆
                array64 (st + 2480#64) ui2 ⋆ array64 (st + 3632#64) vv2 ⋆
                array64 (st + 4144#64) xs2 ⋆ v2BrCoreF st rt pool envRaw stRaw te2 nparams
                  indName indConst ngPfx ng2 nindices levels recNm mC nMin ta2 ti0 uv1 H2a ext2
                  ed0 td2 F)
              hMkAppN hminNe (by omega) (by omega) hTc2a hmin2a
              (v2_br_arr_expr_args (hle22a.anti fun _ _ => trivial) (fun _ => Nat.le_refl _)
                (fun q => by simp only [bagAdd]; omega)
                (fun k hk hkl => let ⟨f, h⟩ := hbuLive2 k hk hkl; ⟨.fvar f, h⟩))
              (fun mx => by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2BrCoreF
                constructor <;> (intro h; fperm h))
              fun e0 H3 m3 hle2a3 he0E hTc3 => ?_
            have hle23 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag (bagAdd
              (v2BagOfOptPtr lh2) R2b))))) H2 H3 :=
              lkHeapLeOn_reach_trans (hle22a.anti fun _ _ => trivial) hle2a3
            refine wp_join_group (ts := [i64]) (fun (ea, _) m4 => Pstep tmpFv R2b ea m4)
              (fun _Jea (ea, ()) m4 ⟨H4, heaE, hle24, hTc4⟩ => ?_)
              (fun _Jea _ => by
                by_cases he0Z : e0 = 0#64
                · subst he0Z; sym => fsteps; ftactic =>
                    exact ⟨H3, (fun h => absurd rfl h), hle23, hTc3⟩
                · obtain ⟨e0E, he0L3⟩ := he0E he0Z
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_mk_app_n_step (argPtrs := vv2)
                      (Frest := sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆
                        cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                        array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui2 ⋆
                        array64 (st + 2608#64) bu1 ⋆ array64 (st + 4144#64) xs2 ⋆
                        v2BrCoreF st rt pool envRaw stRaw te2 nparams indName indConst ngPfx ng2
                          nindices levels recNm mC nMin ta2 ti0 uv1 H3 ext2 ed0 td2 F)
                      hMkAppN he0Z (by omega) (by omega) hTc3 he0L3
                      (v2_br_arr_expr_args hle23 (fun q => by simp only [R2b, bagAdd]; omega)
                        (fun q => by simp only [bagAdd]; omega) hvvLive2)
                      (fun mx => by
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                          v2BrCoreF
                        constructor <;> (intro h; fperm h))
                      fun ea H4 m4 hle34 heaE hTc4 => ?_
                    sym => fsteps; ftactic =>
                      exact ⟨H4, heaE, lkHeapLeOn_reach_trans hle23 hle34, hTc4⟩)
            by_cases hea0 : ea = 0#64
            · subst hea0
              have hle24_k : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag Rkeep))) H2 H4 :=
                hle24.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp
              sym => fsteps; ftactic =>
                exact ⟨tmpFv, H4, (fun h => by cases h), (fun _ => rfl),
                  v2_ct_lctx_mono_bag hle24_k (fun q => by simp only [Rkeep, bagAdd]; omega)
                    hSaved2, hle24_k, hTc4⟩
            · obtain ⟨eaE, heaL4⟩ := heaE hea0
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lctx_mk_bind_step (fvPtrs := bu1)
                  (Frest := cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                    array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui2 ⋆
                    array64 (st + 3632#64) vv2 ⋆ array64 (st + 4144#64) xs2 ⋆
                    v2BrCoreF st rt pool envRaw stRaw te2 nparams indName indConst ngPfx ng2
                      nindices levels recNm mC nMin ta2 ti0 uv1 H4 ext2 ed0 td2 F)
                  hMkLam (by omega) (by omega) hTc4 heaL4
                  (v2_br_opt_reach hea0 fun q => by simp only [bagAdd]; omega)
                  (v2_br_arr_fvar_args hle24 (fun q => by simp only [R2b, bagAdd]; omega)
                    (fun q => by simp only [R2b, bagAdd]; omega) hbuLive2)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2BrCoreF
                    constructor <;> (intro h; fperm h))
                  fun l1 H5 m5 hle45 hl1E hTc5 => ?_
                have hTc5_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ea) (bagAdd
                  (v2BagOfOptPtr l1) R2b)) (fun q => by simp only [bagAdd]; omega) hTc5
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hea0 hTc5_d fun _ H6 m6 hle56 hTc6 => ?_
                  have hle26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag
                    (bagAdd (v2BagOfOptPtr lh2) R2b))))) H2 H6 :=
                    lkHeapLeOn_reach_trans hle24 (lkHeapLeOn_reach_trans
                      (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                      (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                  have hle06 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H6 :=
                    lkHeapLeOn_reach_trans
                      (hle02.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                      (hle26.anti fun p hp =>
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp)
                  refine wp_join_group (ts := [i64])
                    (fun (l2, _) m7 => Pstep tmpFv (bagAdd (v2BagOfOptPtr l1) R2b) l2 m7)
                    (fun _Jl2 (l2, ()) m7 ⟨H7, hl2E, hle27, hTc7⟩ => ?_)
                    (fun _Jl2 _ => by
                      by_cases hl1Z : l1 = 0#64
                      · subst hl1Z; sym => fsteps; ftactic =>
                          exact ⟨H6, (fun h => absurd rfl h), hle26,
                            v2_pos_tcPre_rebag (fun q => by
                              simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc6⟩
                      · obtain ⟨l1E, hl1L5⟩ := hl1E hl1Z
                        have hl1L6 := liveExprIn_mono_on hle56 v2Step
                          (v2_br_opt_reach hl1Z fun q => by simp only [bagAdd]; omega) hl1L5
                        obtain ⟨_, hm6_nm⟩ := (v2_br_cell_frames hTc6).2.2.2.1
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_rec_lctx_mk_bind_step (fvPtrs := minors)
                            (Frest := cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                              array64 (st + 2480#64) ui2 ⋆ array64 (st + 2608#64) bu1 ⋆
                              array64 (st + 3632#64) vv2 ⋆ array64 (st + 4144#64) xs2 ⋆
                              v2BrCoreF st rt pool envRaw stRaw te2 nparams indName indConst ngPfx
                                ng2 nindices levels recNm mC nMin ta2 ti0 uv1 H6 ext2 ed0 td2 F)
                            hMkLam (by omega) (by omega) hTc6 hl1L6
                            (v2_br_opt_reach hl1Z fun q => by simp only [bagAdd]; omega)
                            (v2_br_reach_fvar_args hle06
                              (fun q => by simp only [R2b, bagAdd]; omega) hMin0)
                            (fun mx => by
                              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                v2RecBuildExtraMem v2BrCoreF
                              constructor <;> (intro h; fperm h))
                            fun l2 H7 m7 hle67 hl2E hTc7 => ?_
                          sym => fsteps; ftactic =>
                            exact ⟨H7, hl2E, lkHeapLeOn_reach_trans hle26
                              (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTc7⟩)
                  refine wp_join_group (ts := []) (fun _ m8 => Pstep tmpFv R2b l2 m8)
                    (fun _Jdl1 _ m8 ⟨H8, hl2E8, hle28, hTc8⟩ => ?_)
                    (fun _Jdl1 _ => by
                      have hTc7_d := v2_pos_tcPre_rebag (R2 :=
                        bagAdd (v2BagOfOptPtr l1) (bagAdd (v2BagOfOptPtr l2) R2b))
                        (fun q => by simp only [bagAdd]; omega) hTc7
                      by_cases hl1Z : l1 = 0#64
                      · subst hl1Z; sym => fsteps; ftactic =>
                          exact ⟨H7, hl2E, hle27, v2_pos_tcPre_rebag (fun q => by
                            simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc7_d⟩
                      · sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_pos_dec_extra_step hDec hl1Z hTc7_d fun _ H8 m8 hle78
                            hTc8 => ?_
                          sym => fsteps; ftactic =>
                            exact ⟨H8, fun h => by
                                obtain ⟨l2E, hl2E7⟩ := hl2E h
                                exact ⟨l2E, liveExprIn_mono_on hle78 v2Step
                                  (v2_br_opt_reach h fun q => by simp only [bagAdd]; omega) hl2E7⟩,
                              lkHeapLeOn_reach_trans hle27 (hle78.anti fun p hp =>
                                heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTc8⟩)
                  obtain ⟨_, hm8_tf, hMerge8⟩ := v2_br_tf_frame hTc8
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m8s hm8s
                    have hTc8s := v2_rec_build_tcPre_upd (lh2 := lh2) (ln2 := ln2) (e2 := te2)
                      (ng2 := ng2) (tf2 := mC) (ta2 := ta2) (ti2 := ti0) (ui2 := ui2)
                      (bu2 := bu1) (uv2 := uv1) (vv2 := vv2) (xs2 := xs2)
                      rfl rfl rfl rfl rfl rfl rfl hTc8 hTc8.2.2.2.2.2.2.2.1 hTc8.2.2.2.2.2.2.2.2.1
                      (hMerge8 mC m8s (by fperm hm8s))
                    refine wp_join_group (ts := [i64])
                      (fun (l3, _) m9 => Pstep mC (bagAdd (v2BagOfOptPtr l2) R2b) l3 m9)
                      (fun _Jl3 (l3, ()) m9 ⟨H9, hl3E, hle29, hTc9⟩ => ?_)
                      (fun _Jl3 _ => by
                        by_cases hl2Z : l2 = 0#64
                        · subst hl2Z; sym => fsteps; ftactic =>
                            exact ⟨H8, (fun h => absurd rfl h), hle28,
                              v2_pos_tcPre_rebag (fun q => by
                                simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8s⟩
                        · obtain ⟨l2E, hl2L8⟩ := hl2E8 hl2Z
                          have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H8 :=
                            lkHeapLeOn_reach_trans
                              (hle02.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                              (hle28.anti fun p hp =>
                              heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp)
                          have hmC8 := liveExprIn_mono_on hle08 v2Step hmCR0 hmC0
                          have hmCR8 := v2RMono hle08 hmCR0
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_rec_lctx_mk_bind_step (fvPtrs := [mC])
                              (Frest := array64 (st + 272#64) params ⋆
                                array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui2 ⋆
                                array64 (st + 2608#64) bu1 ⋆ array64 (st + 3632#64) vv2 ⋆
                                array64 (st + 4144#64) xs2 ⋆ v2BrCoreF st rt pool envRaw stRaw te2
                                  nparams indName indConst ngPfx ng2 nindices levels recNm mC nMin
                                  ta2 ti0 uv1 H8 ext2 ed0 td2 F)
                              hMkLam (by simp) (by simp) hTc8s hl2L8
                              (v2_br_opt_reach hl2Z fun q => by simp only [bagAdd]; omega)
                              (fun k hk _ => by
                                have hk0 : k = 0 := by simp at hk; omega
                                subst hk0
                                exact ⟨mCFid, hmC8, heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hmCR8⟩)
                              (fun mx => by
                                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                  v2RecBuildExtraMem v2BrCoreF
                                simp only [array64, sep_emp]; constructor <;> (intro h; fperm h))
                              fun l3 H9 m9 hle89 hl3E hTc9 => ?_
                            sym => fsteps; ftactic =>
                              exact ⟨H9, hl3E, lkHeapLeOn_reach_trans hle28
                                (hle89.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTc9⟩)
                    refine wp_join_group (ts := []) (fun _ m10 => Pstep mC R2b l3 m10)
                      (fun _Jdl2 _ m10 ⟨H10, hl3E10, hle210, hTc10⟩ => ?_)
                      (fun _Jdl2 _ => by
                        have hTc9_d := v2_pos_tcPre_rebag (R2 :=
                          bagAdd (v2BagOfOptPtr l2) (bagAdd (v2BagOfOptPtr l3) R2b))
                          (fun q => by simp only [bagAdd]; omega) hTc9
                        by_cases hl2Z : l2 = 0#64
                        · subst hl2Z; sym => fsteps; ftactic =>
                            exact ⟨H9, hl3E, hle29, v2_pos_tcPre_rebag (fun q => by
                              simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc9_d⟩
                        · sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_pos_dec_extra_step hDec hl2Z hTc9_d fun _ H10 m10 hle910
                              hTc10 => ?_
                            sym => fsteps; ftactic =>
                              exact ⟨H10, fun h => by
                                  obtain ⟨l3E, hl3E9⟩ := hl3E h
                                  exact ⟨l3E, liveExprIn_mono_on hle910 v2Step
                                    (v2_br_opt_reach h fun q => by simp only [bagAdd]; omega)
                                    hl3E9⟩,
                                lkHeapLeOn_reach_trans hle29 (hle910.anti fun p hp =>
                                  heapReach_mono_roots (fun q hq => by
                                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTc10⟩)
                    refine wp_join_group (ts := [i64])
                      (fun (rhs, _) m11 => Pstep mC (bagAdd (v2BagOfOptPtr l3) R2b) rhs m11)
                      (fun _Jr (rhs, ()) m11 ⟨H11, hrhsE, hle211, hTc11⟩ => ?_)
                      (fun _Jr _ => by
                        by_cases hl3Z : l3 = 0#64
                        · subst hl3Z; sym => fsteps; ftactic =>
                            exact ⟨H10, (fun h => absurd rfl h), hle210,
                              v2_pos_tcPre_rebag (fun q => by
                                simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc10⟩
                        · obtain ⟨l3E, hl3L10⟩ := hl3E10 hl3Z
                          have hle010 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H10 :=
                            lkHeapLeOn_reach_trans
                              (hle02.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                              (hle210.anti fun p hp =>
                              heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp)
                          obtain ⟨_, hm10_np⟩ := (v2_br_cell_frames hTc10).2.1
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_rec_lctx_mk_bind_step (fvPtrs := params)
                              (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
                                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                                cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                                cell64 (st + 104#64) indConst ⋆
                                sfNameGenMem (st + 192#64) ngPfx ng2 ⋆
                                cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta2 ⋆
                                v2RecBuildExtraMem st levels recNm mC nMin mC minors ti0 ui2 bu1
                                  uv1 vv2 xs2 F ⋆
                                td2.mem (H10, ext2) stRaw rt pool envRaw ⋆
                                ed0.mem (H10, ext2) envRaw)
                              hMkLam (by omega) (by omega) hTc10 hl3L10
                              (v2_br_opt_reach hl3Z fun q => by simp only [bagAdd]; omega)
                              (v2_br_reach_fvar_args hle010
                                (fun q => by simp only [R2b, bagAdd]; omega) hPar0)
                              (fun mx => by
                                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                constructor <;> (intro h; fperm h))
                              fun rhs H11 m11 hle1011 hrhsE hTc11 => ?_
                            sym => fsteps; ftactic =>
                              exact ⟨H11, hrhsE, lkHeapLeOn_reach_trans hle210
                                (hle1011.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTc11⟩)
                    refine wp_join_group (ts := [])
                      (fun _ m12 => ∃ H12,
                        (rhs ≠ 0#64 → ∃ rhsE, LiveExprIn H12 rhs rhsE) ∧
                        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag Rkeep))) H2 H12 ∧
                        v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H12 ext2 ed0 td2 lctxN2
                          (bagAdd (v2BagOfOptPtr rhs) R2b)
                          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices
                            params ta2 (v2RecBuildExtraMem st levels recNm mC nMin mC minors ti0
                              ui2 bu1 uv1 vv2 xs2 F)) m12)
                      (fun _Jdl3 _ m12 ⟨H12, hrhsE12, hle212_k, hTc12⟩ => ?_)
                      (fun _Jdl3 _ => by
                        have hTc11_d := v2_pos_tcPre_rebag (R2 :=
                          bagAdd (v2BagOfOptPtr l3) (bagAdd (v2BagOfOptPtr rhs) R2b))
                          (fun q => by simp only [bagAdd]; omega) hTc11
                        by_cases hl3Z : l3 = 0#64
                        · subst hl3Z; sym => fsteps; ftactic =>
                            exact ⟨H11, hrhsE, hle211.anti fun p hp => heapReach_mono_roots
                              (fun q hq => by simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp,
                              v2_pos_tcPre_rebag (fun q => by
                                simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc11_d⟩
                        · sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_pos_dec_extra_step hDec hl3Z hTc11_d fun _ H12 m12 hle1112
                              hTc12 => ?_
                            sym => fsteps; ftactic =>
                              exact ⟨H12, fun h => by
                                  obtain ⟨rE, hrE⟩ := hrhsE h
                                  exact ⟨rE, liveExprIn_mono_on hle1112 v2Step
                                    (v2_br_opt_reach h fun q => by simp only [bagAdd]; omega) hrE⟩,
                                lkHeapLeOn_reach_trans
                                  (hle211.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                    simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp)
                                  (hle1112.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                    simp only [rcSupp, R2b, bagAdd] at hq ⊢; omega) hp), hTc12⟩)
                    have hSaved12 := v2_ct_lctx_mono_bag hle212_k
                      (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved2
                    by_cases hrhsZ : rhs = 0#64
                    · subst hrhsZ; sym => fsteps; ftactic =>
                        exact ⟨mC, H12, (fun h => by cases h), (fun _ => rfl), hSaved12,
                          hle212_k, hTc12⟩
                    · sym => fsteps; ftactic =>
                        exact ⟨mC, H12, fun _ => ⟨hrhsZ, hrhsE12 hrhsZ⟩, (fun h => absurd rfl h),
                          hSaved12, hle212_k, hTc12⟩
      · sym => fsteps; ftactic =>
          exact ⟨tmpFv, H2, fun h => absurd h hrc2z, (fun _ => rfl), hSaved2, LkHeapLeOn.refl _ H2,
            v2_pos_tcPre_rebag (fun q => by
              simp [R2b, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc2⟩)

theorem v2_br_u_post_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nv ui uI uTy0 xsH xsNum uTyX nxsX
      vLam lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcX rcV rcVi teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 taV uiV bu1 uv1 vvL xsX lctxNodes lctxNL
      lctxNX : List (BitVec 64)}
    {H0 HL HVi : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 L2 : Cont [i64, i32, i64]}
    {Jxs : Cont [i32, i64, i64]} {Juv : Cont [i32]} {Jvi : Cont [i32, i64]} {mVi : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (htaV : taV.length = 32) (huiV : uiV.length = 16)
    (hvvL : vvL.length = 64) (hxsXL : xsX.length = 32)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat) (hnxsLe : nxsX.toNat ≤ 32)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat)
    (hngX : ngX.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 + 32)
    (hXsLctx : LiveLctxChainMemSafe HL lctxNL xsH)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
      ∃ vE, LiveExprIn HL (vvL[k]'hkl) vE)
    (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 HL)
    (hrcViOk : rcVi = 0#32 → vLam ≠ 0#64 ∧ ∃ vE, LiveExprIn HVi vLam vE)
    (hrcViErr : rcVi ≠ 0#32 → vLam = 0#64)
    (hSavedXsVi : LiveLctxChainMemSafe HVi lctxNL xsH)
    (hSavedLhVi : LiveLctxChainMemSafe HVi lctxNodes lh)
    (hleLVi : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HVi)
    (hKeepX : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c)
    (hTcVi : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HVi extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
        (bagAdd (v2BagOfOptPtr vLam) (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mVi)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BrLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 nu1 tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
        vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrUpostExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI
        uTy0 xsH xsNum uTyX nxsX vLam rcX rcV rcVi J1 J2 L2 Jxs Juv Jvi) mVi := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
  have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun _ mU => ∃ HU,
      (rcVi = 0#32 → vLam ≠ 0#64 ∧ ∃ vE, LiveExprIn HU vLam vE) ∧
      LiveLctxChainMemSafe HU lctxNL xsH ∧ LiveLctxChainMemSafe HU lctxNodes lh ∧
      LkHeapLeOn (HeapReach HVi (rcSupp (bagAdd ed0.bag Riter))) HVi HU ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HU extX ed0 tdX lctxNX
        (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) (bagAdd (v2BagOfOptPtr vLam) Riter))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mU)
    (fun _Ju _ mU ⟨HU, hrcUOk, hSavedXsU, hSavedLhU, hleViU, hTcU⟩ => by
      let xsN := List.replicate nxsX.toNat 0#64 ++ xsX.drop nxsX.toNat
      have hxsNL : xsN.length = 32 := by simp [xsN, hxsXL]; omega
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst ngPfx
          ngX
            nindices params taV (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV
              bu1 uv1 vvL xsN F))
          hDecArr (by omega) (by rw [hxsXL]; decide) hTcU
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            constructor <;> (intro hm; fperm hm))
          (fun H' mx hm => by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HU) (HB := H')) (by fperm hm)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HU) (HB := H')) (by fperm h1)
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
          (v2_rec_build_split_upd rfl rfl rfl rfl rfl rfl (by omega) hTcU.2.2.2.2.2.2.2.2.2.1)
          fun HD mD hleUD hTcD => ?_
        have hleUD_it : LkHeapLeOn (HeapReach HU (rcSupp (bagAdd ed0.bag Riter))) HU HD :=
          hleUD.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLhXNe := (v2_pos_lctx_live_info hTcD.2.2.2.2.2.2.2.1).1
        have hmD_l : (cell64 (st + 168#64) lhX ⋆ cell64 (st + 176#64) lnX ⋆
            (LkTwoZoneExtInv rt HD LkPersistMap.empty extX ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teX ⋆
             cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
               (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsN F) ⋆
             tdX.mem (HD, extX) stRaw rt pool envRaw ⋆ ed0.mem (HD, extX) envRaw)) mD := by
          have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
            simp only [BitVec.add_assoc] at hm; fperm hm
        sym => fsteps; ftactic =>
          rename_i _ _ mDs hmDs
          have hSavedXsD := v2_ct_lctx_mono_bag hleUD_it (fun q => by
            simp only [Riter, bagAdd]; omega) hSavedXsU
          have hInvDs : v2HeapInv HD (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
              (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr vLam) (bagAdd (v2BagOfOptPtr cur1)
                (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                  Rkeep)))))))) := by
            have hEq : bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
                (bagAdd (v2BagOfOptPtr vLam) Riter))) =
                bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
                  (bagAdd (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr vLam) (bagAdd (v2BagOfOptPtr
                    cur1)
                    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat
                      bu1) Rkeep))))))) := by
              funext q; simp only [Riter, bagAdd]; omega
            exact hEq ▸ hTcD.2.2.2.2.2.2.2.2.1
          have hTcDs := v2_rec_build_tcPre_upd (lh2 := xsH) (ln2 := xsNum) (e2 := teX)
            (ng2 := ngX) (tf2 := tmpFv) (ta2 := taV) (ti2 := ti0) (ui2 := uiV)
            (bu2 := bu1) (uv2 := uv1) (vv2 := vvL) (xs2 := xsN)
            rfl rfl rfl rfl rfl rfl rfl hTcD hSavedXsD hInvDs
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; simp only [BitVec.add_assoc];
              fperm hmDs)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hLhXNe hTcDs fun _ H1 m1 hleD1 hTc1 => ?_
          have hleD1_it : LkHeapLeOn (HeapReach HD (rcSupp (bagAdd ed0.bag Riter))) HD H1 :=
            hleD1.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp
          have hleL1_it : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag Riter))) HL H1 :=
            lkHeapLeOn_reach_trans hleLVi (lkHeapLeOn_reach_trans hleViU (lkHeapLeOn_reach_trans
              hleUD_it hleD1_it))
          have hleL1_k : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag Rkeep))) HL H1 :=
            hleL1_it.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, bagAdd] at hq ⊢; omega) hp
          have hle01 := lkHeapLeOn_reach_trans hle0L hleL1_k
          have hSavedLh1 := v2_ct_lctx_mono_bag hleL1_k (fun q => by
            simp only [Rkeep, bagAdd]; omega) hSavedL
          have hXsR : xsH ≠ 1#64 → HeapReach HL (rcSupp (bagAdd ed0.bag Riter)) xsH :=
            fun _ => TwoZoneReach.root (by
            have hne0 := (v2_pos_lctx_live_info hXsLctx).1
            simp only [rcSupp, Riter, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0];
              simp only [bagSingle, ↓reduceIte]; omega)
          have hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
              ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxNL fid := by
            intro k hk hkl
            obtain ⟨fid, hfk, hmemk⟩ := hbuLiveL k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            exact ⟨fid, liveExprIn_mono_on hleL1_it v2Step
              (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) hfk,
              v2FvarInLctx_mono hleL1_it hXsLctx hXsR hmemk⟩
          have hvvLive1 : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
              ∃ vE, LiveExprIn H1 (vvL[k]'hkl) vE := by
            intro k hk hkl
            obtain ⟨vE, hfk⟩ := hvvLiveL k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            exact ⟨vE, liveExprIn_mono_on hleL1_it v2Step
              (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) hfk⟩
          have ih2_b : Unit → _ := fun () => ih2; clear ih2
          by_cases hrcVi0 : rcVi = 0#32
          · subst hrcVi0
            obtain ⟨hvNe, vE, hvEU⟩ := hrcUOk rfl
            have hleU1_v : LkHeapLeOn (HeapReach HU (rcSupp (v2BagOfOptPtr vLam))) HU H1 :=
              lkHeapLeOn_reach_trans
                (hleUD.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hleD1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            have hvE1 := liveExprIn_mono_on hleU1_v v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hvNe]
                simp only [bagSingle, ↓reduceIte]; omega)) hvEU
            have hnv1 : (nv + 1#64).toNat = nv.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
                omega)]
            have hnvDiv : (nv * 8#64).toNat / 8 = nv.toNat := by
              rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
                omega)]; omega
            have hm1_vv : (array64 (st + 3632#64) vvL ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty extX ⋆ cell64 st rt ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                 cell (t := i32) (st + 164#64) teX ⋆ sfLocalCtxMem (st + 168#64) xsH xsNum pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                 cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
                 cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                 array64 (st + 2096#64) taV ⋆ cell64 (st + 96#64) levels ⋆
                 cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                 cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                 array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti0 ⋆
                 array64 (st + 2480#64) uiV ⋆ array64 (st + 2608#64) bu1 ⋆
                 array64 (st + 3120#64) uv1 ⋆ array64 (st + 4144#64) xsN ⋆
                 tdX.mem (H1, extX) stRaw rt pool envRaw ⋆ ed0.mem (H1, extX) envRaw ⋆ F)) m1 := by
              have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm;
                fperm hm
            sym => fsteps; ftactic =>
              rename_i m1s pk hpk _ hm1s
              rw [hnvDiv] at hpk; subst hpk
              let vvN := vvL.set nv.toNat vLam
              have hvvNL : vvN.length = 64 := by simp [vvN, hvvL]
              have hInv1s : v2HeapInv H1 (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
                  (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat vvN)
                    (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))))) := by
                have hEq : bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
                    (bagAdd (v2BagOfOptPtr vLam) (bagAdd (v2BagOfOptPtr cur1)
                      (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat
                        bu1) Rkeep)))))) =
                    bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
                      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat vvN)
                        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))) := by
                  funext q
                  have hSet := v2_bagOfArrPrefix_set_append (n := nv.toNat) (arr := vvL) (x :=
                    vLam) (by omega) q
                  rw [hnv1]; simp only [vvN, bagAdd] at hSet ⊢; omega
                exact hEq ▸ hTc1.2.2.2.2.2.2.2.2.1
              have hTc1s := v2_rec_build_tcPre_upd (lh2 := xsH) (ln2 := xsNum) (e2 := teX)
                (ng2 := ngX) (tf2 := tmpFv) (ta2 := taV) (ti2 := ti0) (ui2 := uiV)
                (bu2 := bu1) (uv2 := uv1) (vv2 := vvN) (xs2 := xsN)
                rfl rfl rfl rfl rfl (by omega) rfl hTc1 hTc1.2.2.2.2.2.2.2.1 hInv1s
                (by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  fperm hm1s)
              exact ih2_b () (nv + 1#64, 0#32, ui + 1#64, xsH, xsNum, ngX, teX, taV, uiV, vvN, xsN,
                lctxNL, H1, extX, tdX) m1s
                (by dsimp only; rw [hui1]; omega) trivial
                ⟨htaV, huiV, hvvNL, hxsNL, by rw [hui1]; omega, by rw [hnv1, hui1]; omega, by
                  rw [hui1]; omega,
                  hbuLive1,
                  fun k hk hkl => by
                    by_cases hke : k = nv.toNat
                    · subst hke; simp only [vvN, List.getElem_set_self]; exact ⟨vE, hvE1⟩
                    · rw [List.getElem_set_ne (by omega)]
                      exact hvvLive1 k (by rw [hnv1] at hk; omega) (by omega),
                  hSavedLh1, hle01, hKeepX, hTc1s⟩
          · have hv0 := hrcViErr hrcVi0; subst hv0
            have hTc1_n := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur1)
              (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                Rkeep)))
              (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc1
            sym => fsteps; ftactic =>
              exact ih2_b () (nv, rcVi, ui + 1#64, xsH, xsNum, ngX, teX, taV, uiV, vvL, xsN, lctxNL,
                H1, extX, tdX) m1
                (by dsimp only; rw [hui1]; omega) trivial
                ⟨htaV, huiV, hvvL, hxsNL, by rw [hui1]; omega, by rw [hui1]; omega, by
                  rw [hui1]; omega,
                  hbuLive1, hvvLive1, hSavedLh1, hle01, hKeepX, hTc1_n⟩)
    (fun _Ju _ => by
      by_cases huty0 : uTyX = 0#64
      · subst huty0; sym => fsteps; ftactic =>
          exact ⟨HVi, hrcViOk, hSavedXsVi, hSavedLhVi, LkHeapLeOn.refl _ HVi,
            v2_pos_tcPre_rebag (fun q => by
              simp [Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcVi⟩
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec huty0 hTcVi fun _ HU mU hleViU hTcU => ?_
          have hleViU_it : LkHeapLeOn (HeapReach HVi (rcSupp (bagAdd ed0.bag Riter))) HVi HU :=
            hleViU.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp
          sym => fsteps; ftactic =>
            exact ⟨HU, fun h => by
                obtain ⟨hvNe, vE, hvE⟩ := hrcViOk h
                exact ⟨hvNe, vE, liveExprIn_mono_on hleViU v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hvNe]
                    simp only [bagSingle, ↓reduceIte]; omega)) hvE⟩,
              v2_ct_lctx_mono_bag hleViU_it (fun q => by
                simp only [Riter, bagAdd]; omega) hSavedXsVi,
              v2_ct_lctx_mono_bag (R := Rkeep) (hleViU_it.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
                (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhVi,
              hleViU_it, hTcU⟩)


private def v2BrUviInnerExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64) (rcX rcV : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 L2 : Cont [i64, i32, i64])
    (Jxs : Cont [i32, i64, i64]) (Juv : Cont [i32]) : Expr Val Cont [i64] :=
  v2BrUviExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI uTy0 xsH xsNum
    uTyX nxsX rcX J1 J2 L2 Jxs |> v2KGrpB0 (ts := [i32]) Juv (rcV, ())

private abbrev v2BrUviPost (st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
    nindices levels recNm mC nMin tmpFv cur1 nbu1 nv xsH uTyX nxsX lhX lnX : BitVec 64)
    (teX : BitVec 32) (params taV minors ti0 uiV bu1 uv1 vvL xsX lctxNodes lctxNL
    lctxNX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap) (ed0 : LkDecodeEnvData)
    (tdX : LkDecodeTcStateData) (rest : Bag) (F : Mem 64 → Prop) :
    Tup Val [i32, i64] → Mem 64 → Prop :=
  fun (rcVi, vLam, _) mVi =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
      (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
    ∃ HVi,
      (rcVi = 0#32 → vLam ≠ 0#64 ∧ ∃ vE, LiveExprIn HVi vLam vE) ∧
      (rcVi ≠ 0#32 → vLam = 0#64) ∧
      LiveLctxChainMemSafe HVi lctxNL xsH ∧ LiveLctxChainMemSafe HVi lctxNodes lh ∧
      LkHeapLeOn (HeapReach HX (rcSupp (bagAdd ed0.bag Riter))) HX HVi ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HVi extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
          (bagAdd (v2BagOfOptPtr vLam) Riter)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F))
        mVi

private def v2BrUviBodyExpr (st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 : BitVec 32) (nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64) (rcX rcV : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i32]) (J2 L2 : Cont [i64, i32, i64])
    (Jxs : Cont [i32, i64, i64]) (Juv : Cont [i32]) (Jvi : Cont [i32, i64]) :
    Expr Val Cont [i64] :=
  v2BrUviInnerExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI uTy0
    xsH xsNum uTyX nxsX rcX rcV J1 J2 L2 Jxs Juv
    |> v2KGrpE (ts := [i32, i64]) Jvi

private theorem v2_br_u_vi_body_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx nindices levels recNm mC
      nMin tmpFv cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nv ui uI uTy0 xsH xsNum uTyX nxsX
      lhX lnX ngX : BitVec 64}
    {rc1 rcX rcV teX : BitVec 32}
    {params minors ti0 bu1 uv1 lctxNodes taV uiV vvL xsX lctxNL lctxNX : List (BitVec 64)}
    {H0 HL HX : LkHeapMap} {extX : AllocMap} {ed0 : LkDecodeEnvData} {tdX : LkDecodeTcStateData}
    {recNmV mCFid huIFid : LkName} {recLvlUs : List LkLevel} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 L2 : Cont [i64, i32, i64]}
    {Jxs : Cont [i32, i64, i64]} {Juv : Cont [i32]} {Jvi : Cont [i32, i64]} {mV : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLam : Γ.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hpL : params.length = 16) (hminL : minors.length = 64) (huiV : uiV.length = 16)
    (hxsXL : xsX.length = 32) (hnxsLe : nxsX.toNat ≤ 32)
    (huIL : LiveExprIn HL uI (.fvar huIFid)) (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest)) recNm)
    (hRecLvls0 : LiveLevelsIn H0 recLvls recLvlUs) (hRecLvlDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hRecLvlsR0 : HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest)) recLvls)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest)) mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest)) (params[k]'hkl))
    (hMin0 : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest)) (minors[k]'hkl))
    (hle0X : LkHeapLeOn (HeapReach H0 (rcSupp (v2BrRkeep lh ngPfx rest))) H0 HX)
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hSavedXsX : LiveLctxChainMemSafe HX lctxNL xsH)
    (hSavedLhX : LiveLctxChainMemSafe HX lctxNodes lh)
    (hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag
      (v2BrRiter lh ngPfx cur1 nbu1 nv xsH bu1 vvL rest)))) HL HX)
    (huiLive : rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length), ∃ ie,
      LiveExprIn HX (uiV[k]'hkl) ie ∧ HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd
        (v2BagOfOptPtr lhX) (v2BrRx lh ngPfx cur1 nbu1 nv xsH uTyX nxsX bu1 vvL xsX rest)))))
        (uiV[k]'hkl))
    (hTcV : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (v2BrRx lh ngPfx cur1 nbu1 nv xsH uTyX nxsX bu1 vvL xsX rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
      (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mV)
    (hJvi : ∀ v m, v2BrUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
      nindices levels recNm mC nMin tmpFv cur1 nbu1 nv xsH uTyX nxsX lhX lnX teX params taV minors
      ti0 uiV bu1 uv1 vvL xsX lctxNodes lctxNL lctxNX HX extX ed0 tdX rest F v m → Jvi v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrUviBodyExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI
        uTy0 xsH xsNum uTyX nxsX rcX rcV J1 J2 L2 Jxs Juv Jvi) mV := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
  let Rx := bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter)
  have hle0X : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HX := hle0X
  have hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag Riter))) HL HX := hleLX
  have hTcV : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX Rx
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mV :=
    hTcV
  let Pstep (r : BitVec 64) (m : Mem 64) : Prop :=
    ∃ H, (r ≠ 0#64 → ∃ e, LiveExprIn H r e) ∧
      LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd
        (v2BagOfOptPtr lhX) Rx))))) HX H ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX H extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr r) Rx)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) m
  conv => arg 4; whnf
  by_cases hrcV0 : rcV = 0#32
  · subst hrcV0
    have hrecNmX := liveNameIn_mono_on hle0X v2Step hRecNmR0 hRecNm0
    have hrecNmRX := v2RMono hle0X hRecNmR0
    have hrecNmNe := v2_pos_liveName_ne_zero hrecNmX
    have hrecLvlsX := liveLevelsIn_mono_on hle0X v2Step hRecLvlsR0 hRecLvls0
    have hrecLvlsRX := v2RMono hle0X hRecLvlsR0
    have ⟨hrlNe, hrlObj⟩ := v2_liveLevels_liveObj hrecLvlsX
    obtain ⟨_, hmV_rn⟩ := (v2_br_cell_frames hTcV).1
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hrecNmNe hTcV (v2_liveName_liveObj hrecNmX)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hrecNmRX)))
        fun m1 _ hTc1 => ?_
      let H1 := LkHeapMap.incAtN HX recNm 1
      have hleX1 : HX ⊆_heap H1 := lkHeapLe_of_incAtN HX recNm 1
      have hrecLvls1 := liveLevelsIn_mono_on hleX1 (fun _ _ _ _ => trivial) trivial hrecLvlsX
      have hrecLvlsR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (hleX1.anti fun _ _ =>
        trivial) (fun _ h => TwoZoneReach.root h) _ hrecLvlsRX
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hrlNe hTc1 (v2_liveLevels_liveObj hrecLvls1).2
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hrecLvlsR1)))
        fun m2 _ hTc2 => ?_
      let H2 := LkHeapMap.incAtN H1 recLvls 1
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_incAtN H1 recLvls 1
      have hleX2 : HX ⊆_heap H2 := fun p o _ ho =>
        let ⟨o1, h1, a1, b1, c1, d1⟩ := hleX1 p o trivial ho
        let ⟨o2, h2, a2, b2, c2, d2⟩ := hle12 p o1 trivial h1
        ⟨o2, h2, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩
      have hrecNm2 := liveNameIn_mono_on hleX2 (fun _ _ _ _ => trivial) trivial hrecNmX
      have hrecLvls2 := liveLevelsIn_mono_on hleX2 (fun _ _ _ _ => trivial) trivial hrecLvlsX
      obtain ⟨_, hm2_rn⟩ := (v2_br_cell_frames hTc2).1
      have hTc2_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr recNm) (bagAdd
        (v2BagOfOptPtr recLvls) Rx)) (fun q => by simp only [bagAdd]; omega) hTc2
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_expr_mk_const_step hMkConst hrecNmNe hrlNe hTc2_c hrecNm2 hrecLvls2
          hRecLvlDb fun r0 H3 m3 hle23 hr0E hTc3 => ?_
        have hleX3 : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd
          (v2BagOfOptPtr lhX) Rx))))) HX H3 :=
          lkHeapLeOn_reach_trans (hleX2.anti fun _ _ => trivial) hle23
        refine wp_join_group (ts := [i64]) (fun (r1, _) m4 => Pstep r1 m4)
          (fun _Jr1 (r1, ()) m4 ⟨H4, hr1E, hleX4, hTc4⟩ => ?_)
          (fun _Jr1 _ => by
            by_cases hr0Z : r0 = 0#64
            · subst hr0Z; sym => fsteps; ftactic =>
                exact ⟨H3, (fun h => absurd rfl h), hleX3, hTc3⟩
            · have hr0L3 := hr0E hr0Z
              have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H3 :=
                lkHeapLeOn_reach_trans hle0X (hleX3.anti fun p hp =>
                  heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hp)
              obtain ⟨_, hm3_np⟩ := (v2_br_cell_frames hTc3).2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_mk_app_n_step (argPtrs := params)
                  (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                    cell (t := i32) (st + 164#64) teX ⋆ sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
                    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
                    cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) taV ⋆
                    v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL
                      xsX F ⋆ tdX.mem (H3, extX) stRaw rt pool envRaw ⋆ ed0.mem (H3, extX) envRaw)
                  hMkAppN hr0Z (by omega) (by omega) hTc3 hr0L3
                  (v2_br_reach_expr_args hle03
                    (fun q => by simp only [Rx, Riter, bagAdd]; omega) hPar0)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                    constructor <;> (intro h; fperm h))
                  fun r1 H4 m4 hle34 hr1E hTc4 => ?_
                sym => fsteps; ftactic =>
                  exact ⟨H4, hr1E, lkHeapLeOn_reach_trans hleX3 hle34, hTc4⟩)
        refine wp_join_group (ts := [i64]) (fun (r2, _) m5 => Pstep r2 m5)
          (fun _Jr2 (r2, ()) m5 ⟨H5, hr2E, hleX5, hTc5⟩ => ?_)
          (fun _Jr2 _ => by
            by_cases hr1Z : r1 = 0#64
            · subst hr1Z; sym => fsteps; ftactic =>
                exact ⟨H4, (fun h => absurd rfl h), hleX4, hTc4⟩
            · obtain ⟨r1E, hr1L4⟩ := hr1E hr1Z
              have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H4 :=
                lkHeapLeOn_reach_trans hle0X (hleX4.anti fun p hp =>
                  heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hp)
              have hmC4 := liveExprIn_mono_on hle04 v2Step hmCR0 hmC0
              have hmCR4 := v2RMono hle04 hmCR0
              have hmCNe := (v2_pos_expr_info (rt := rt) hmC4).1
              obtain ⟨_, hm4_mC⟩ := (v2_br_cell_frames hTc4).2.2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_inc_step hInc hmCNe hTc4 (v2_pos_liveExpr_liveObj hmC4)
                  (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hmCR4)))
                  fun m4a _ hTc4a => ?_
                let H4a := LkHeapMap.incAtN H4 mC 1
                have hle44a : H4 ⊆_heap H4a := lkHeapLe_of_incAtN H4 mC 1
                have hr1L4a := liveExprIn_mono_on hle44a (fun _ _ _ _ => trivial) trivial hr1L4
                have hmC4a := liveExprIn_mono_on hle44a (fun _ _ _ _ => trivial) trivial hmC4
                obtain ⟨_, hm4a_mC⟩ := (v2_br_cell_frames hTc4a).2.2.1
                have hTc4a_r := v2_pos_tcPre_rebag (R2 :=
                  bagAdd (v2BagOfOptPtr r1) (bagAdd (v2BagOfOptPtr mC) Rx))
                  (fun q => by simp only [bagAdd]; omega) hTc4a
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_rec_expr_mk_app_step hMkApp hr1Z hmCNe hTc4a_r hr1L4a hmC4a
                    fun r2 H5 m5 hle4a5 hr2L hTc5 => ?_
                  sym => fsteps; ftactic =>
                    exact ⟨H5, fun hne => ⟨_, hr2L hne⟩,
                      lkHeapLeOn_reach_trans hleX4 (lkHeapLeOn_reach_trans
                        (hle44a.anti fun _ _ => trivial) hle4a5), hTc5⟩)
        refine wp_join_group (ts := [i64]) (fun (r3, _) m6 => Pstep r3 m6)
          (fun _Jr3 (r3, ()) m6 ⟨H6, hr3E, hleX6, hTc6⟩ => ?_)
          (fun _Jr3 _ => by
            by_cases hr2Z : r2 = 0#64
            · subst hr2Z; sym => fsteps; ftactic =>
                exact ⟨H5, (fun h => absurd rfl h), hleX5, hTc5⟩
            · obtain ⟨r2E, hr2L5⟩ := hr2E hr2Z
              have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H5 :=
                lkHeapLeOn_reach_trans hle0X (hleX5.anti fun p hp =>
                  heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hp)
              obtain ⟨_, hm5_nm⟩ := (v2_br_cell_frames hTc5).2.2.2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_mk_app_n_step (argPtrs := minors)
                  (Frest := sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
                    cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                    array64 (st + 2480#64) uiV ⋆ array64 (st + 2608#64) bu1 ⋆
                    array64 (st + 3632#64) vvL ⋆ array64 (st + 4144#64) xsX ⋆
                    v2BrCoreF st rt pool envRaw stRaw teX nparams indName indConst ngPfx ngX
                      nindices levels recNm mC nMin taV ti0 uv1 H5 extX ed0 tdX F)
                  hMkAppN hr2Z (by omega) (by omega) hTc5 hr2L5
                  (v2_br_reach_expr_args hle05
                    (fun q => by simp only [Rx, Riter, bagAdd]; omega) hMin0)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2BrCoreF
                    constructor <;> (intro h; fperm h))
                  fun r3 H6 m6 hle56 hr3E hTc6 => ?_
                sym => fsteps; ftactic =>
                  exact ⟨H6, hr3E, lkHeapLeOn_reach_trans hleX5 hle56, hTc6⟩)
        refine wp_join_group (ts := [i64]) (fun (r4, _) m7 => Pstep r4 m7)
          (fun _Jr4 (r4, ()) m7 ⟨H7, hr4E, hleX7, hTc7⟩ => ?_)
          (fun _Jr4 _ => by
            by_cases hr3Z : r3 = 0#64
            · subst hr3Z; sym => fsteps; ftactic =>
                exact ⟨H6, (fun h => absurd rfl h), hleX6, hTc6⟩
            · obtain ⟨r3E, hr3L6⟩ := hr3E hr3Z
              obtain ⟨_, hm6_ni⟩ := (v2_br_cell_frames hTc6).2.2.2.2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_mk_app_n_step (argPtrs := uiV)
                  (Frest := sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
                    cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                    array64 (st + 528#64) minors ⋆ array64 (st + 2608#64) bu1 ⋆
                    array64 (st + 3632#64) vvL ⋆ array64 (st + 4144#64) xsX ⋆
                    v2BrCoreF st rt pool envRaw stRaw teX nparams indName indConst ngPfx ngX
                      nindices levels recNm mC nMin taV ti0 uv1 H6 extX ed0 tdX F)
                  hMkAppN hr3Z (by omega) (by omega) hTc6 hr3L6
                  (fun k hk hkl => by
                    obtain ⟨ie, hie, hieR⟩ := huiLive rfl k hk hkl
                    exact ⟨ie, liveExprIn_mono_on hleX6 v2Step hieR hie, v2RMono hleX6 hieR⟩)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2BrCoreF
                    constructor <;> (intro h; fperm h))
                  fun r4 H7 m7 hle67 hr4E hTc7 => ?_
                sym => fsteps; ftactic =>
                  exact ⟨H7, hr4E, lkHeapLeOn_reach_trans hleX6 hle67, hTc7⟩)
        have huI7 := liveExprIn_mono_on (lkHeapLeOn_reach_trans hleLX (hleX7.anti fun p hp =>
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rx, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp))
          v2Step (TwoZoneReach.root (by simp only [rcSupp, Riter, bagAdd]; omega)) huIL
        have huINe := (v2_pos_expr_info (rt := rt) huI7).1
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc huINe hTc7 (v2_pos_liveExpr_liveObj huI7)
            (Or.inr (Or.inr (TwoZoneReach.root (by simp only [rcSupp, Rx, Riter, bagAdd]; omega))))
            fun m8 _ hTc8 => ?_
          let H8 := LkHeapMap.incAtN H7 uI 1
          have hle78 : H7 ⊆_heap H8 := lkHeapLe_of_incAtN H7 uI 1
          have hleX8 := lkHeapLeOn_reach_trans hleX7 (hle78.anti fun _ _ => trivial)
          have huI8 := liveExprIn_mono_on hle78 (fun _ _ _ _ => trivial) trivial huI7
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_rec_mk_app_n_step (argPtrs := xsX)
              (Frest := sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆ cell64 (st + 264#64) tmpFv ⋆
                array64 (st + 272#64) params ⋆ array64 (st + 528#64) minors ⋆
                array64 (st + 2480#64) uiV ⋆ array64 (st + 2608#64) bu1 ⋆
                array64 (st + 3632#64) vvL ⋆ v2BrCoreF st rt pool envRaw stRaw teX nparams indName
                  indConst ngPfx ngX nindices levels recNm mC nMin taV ti0 uv1 H8 extX ed0 tdX F)
              hMkAppN huINe (by omega) (by omega) hTc8 huI8
              (v2_br_arr_expr_args hleX8 (fun q => by simp only [Rx, bagAdd]; omega)
                (fun q => by simp only [Rx, bagAdd]; omega)
                (fun k hk hkl => let ⟨f, h⟩ := hxsLive k hk hkl; ⟨.fvar f, h⟩))
              (fun mx => by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2BrCoreF
                constructor <;> (intro h; fperm h))
              fun ua H9 m9 hle89 huaE hTc9 => ?_
            have hleX9 := lkHeapLeOn_reach_trans hleX8 (hle89.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            let Rrf (rf : BitVec 64) : Bag :=
              if rf ≠ 0#64 then v2BagOfOptPtr rf
              else if r4 ≠ 0#64 ∧ ua = 0#64 then v2BagOfOptPtr r4
              else if r4 = 0#64 ∧ ua ≠ 0#64 then v2BagOfOptPtr ua
              else bagEmpty
            refine wp_join_group (ts := [i64])
              (fun (rf, _) m10 => ∃ H10, (rf ≠ 0#64 → ∃ rfE, LiveExprIn H10 rf rfE) ∧
                LkHeapLeOn (HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag
                  (bagAdd (v2BagOfOptPtr lhX) Rx))))) HX H10 ∧
                v2IndTcPre st rt pool envRaw stRaw lhX lnX teX H10 extX ed0 tdX
                  lctxNX (bagAdd (Rrf rf) Rx)
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
                    (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX
                      F)) m10)
              (fun _Jrf (rf, ()) m10 ⟨H10, hrfE, hleX10, hTc10⟩ => ?_)
              (fun _Jrf _ => by
                by_cases hr4Z : r4 = 0#64
                · subst hr4Z; sym => fsteps; ftactic =>
                    exact ⟨H9, (fun h => absurd rfl h), hleX9,
                      v2_pos_tcPre_rebag (fun q => by
                        by_cases huaZ : ua = 0#64
                        · subst huaZ; simp [Rrf, v2BagOfOptPtr, bagEmpty, bagAdd]
                        · simp [Rrf, huaZ, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc9⟩
                · by_cases huaZ : ua = 0#64
                  · subst huaZ; sym => fsteps; ftactic =>
                      exact ⟨H9, (fun h => absurd rfl h), hleX9,
                        v2_pos_tcPre_rebag (fun q => by
                          simp [Rrf, hr4Z, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc9⟩
                  · obtain ⟨r4E, hr4L7⟩ := hr4E hr4Z
                    obtain ⟨uaE, huaL9⟩ := huaE huaZ
                    have hle79_r : LkHeapLeOn (HeapReach H7 (rcSupp (v2BagOfOptPtr r4))) H7 H9 :=
                      lkHeapLeOn_reach_trans (hle78.anti fun _ _ => trivial)
                        (hle89.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    have hr4L9 := liveExprIn_mono_on hle79_r v2Step
                      (v2_br_opt_reach hr4Z fun _ => Nat.le_refl _) hr4L7
                    have hTc9_a := v2_pos_tcPre_rebag (R2 :=
                      bagAdd (v2BagOfOptPtr r4) (bagAdd (v2BagOfOptPtr ua) Rx))
                      (fun q => by simp only [bagAdd]; omega) hTc9
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_rec_expr_mk_app_step hMkApp hr4Z huaZ hTc9_a hr4L9 huaL9
                        fun rf H10 m10 hle910 hrfL hTc10 => ?_
                      sym => fsteps; ftactic =>
                        exact ⟨H10, fun hne => ⟨_, hrfL hne⟩,
                          lkHeapLeOn_reach_trans hleX9 hle910,
                          v2_pos_tcPre_rebag (fun q => by
                            by_cases h2z : rf = 0#64
                            · subst h2z; simp [Rrf, hr4Z, huaZ, v2BagOfOptPtr, bagEmpty, bagAdd]
                            · simp [Rrf, h2z, bagAdd]) hTc10⟩)
            by_cases hrfZ : rf = 0#64
            · subst hrfZ
              have hleX10_it : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd ed0.bag Riter))) HX H10 :=
                hleX10.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rx, bagAdd] at hq ⊢; omega) hp
              have mkRet := fun (HF : LkHeapMap) (mF : Mem 64)
                  (hleXF : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd ed0.bag Riter))) HX HF)
                  (hTcF : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HF extX ed0 tdX lctxNX Rx
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params
                      taV (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1
                        vvL xsX F)) mF) =>
                (⟨HF, (fun h => by cases h), (fun _ => rfl),
                  v2_ct_lctx_mono_bag hleXF
                    (fun q => by simp only [Riter, bagAdd]; omega) hSavedXsX,
                  v2_ct_lctx_mono_bag (R := Rkeep) (hleXF.anti fun p hp =>
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
                    (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhX,
                  hleXF, v2_pos_tcPre_rebag (fun q => by
                    simp [Rx, Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcF⟩ :
                  v2BrUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX
                    nindices levels recNm mC nMin tmpFv cur1 nbu1 nv xsH uTyX nxsX lhX lnX teX
                    params taV minors ti0 uiV bu1 uv1 vvL xsX lctxNodes lctxNL lctxNX HX extX ed0
                    tdX rest F (15#32, 0#64, ()) mF)
              by_cases hr4Z : r4 = 0#64
              · subst hr4Z
                by_cases huaZ : ua = 0#64
                · subst huaZ; sym => fsteps; ftactic =>
                    exact mkRet H10 m10 hleX10_it (v2_pos_tcPre_rebag (fun q => by
                      simp [Rrf, bagAdd, bagEmpty]) hTc10)
                · have hTc10_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ua) Rx)
                    (fun q => by simp [Rrf, huaZ, bagAdd]) hTc10
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec huaZ hTc10_d fun _ HF mF hleF hTcF => ?_
                    sym => fsteps; ftactic =>
                      exact mkRet HF mF (lkHeapLeOn_reach_trans hleX10_it (hleF.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rx, bagAdd] at hq ⊢; omega) hp)) hTcF
              · by_cases huaZ : ua = 0#64
                · subst huaZ
                  have hTc10_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr r4) Rx)
                    (fun q => by simp [Rrf, hr4Z, bagAdd]) hTc10
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hr4Z hTc10_d fun _ HF mF hleF hTcF => ?_
                    sym => fsteps; ftactic =>
                      exact mkRet HF mF (lkHeapLeOn_reach_trans hleX10_it (hleF.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rx, bagAdd] at hq ⊢; omega) hp)) hTcF
                · sym => fsteps; ftactic =>
                    exact mkRet H10 m10 hleX10_it (v2_pos_tcPre_rebag (fun q => by
                      simp [Rrf, hr4Z, huaZ, bagAdd, bagEmpty]) hTc10)
            · obtain ⟨rfE, hrfL10⟩ := hrfE hrfZ
              have hTc10_p := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rf) Rx)
                (fun q => by simp [Rrf, hrfZ, bagAdd]) hTc10
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lctx_mk_bind_step (fvPtrs := xsX)
                  (Frest := cell64 (st + 264#64) tmpFv ⋆ array64 (st + 272#64) params ⋆
                    array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) uiV ⋆
                    array64 (st + 2608#64) bu1 ⋆ array64 (st + 3632#64) vvL ⋆
                    v2BrCoreF st rt pool envRaw stRaw teX nparams indName indConst ngPfx ngX
                      nindices levels recNm mC nMin taV ti0 uv1 H10 extX ed0 tdX F)
                  hMkLam (by omega) (by omega) hTc10_p hrfL10
                  (v2_br_opt_reach hrfZ fun q => by simp only [bagAdd]; omega)
                  (v2_br_arr_fvar_args hleX10 (fun q => by simp only [Rx, bagAdd]; omega)
                    (fun q => by simp only [Rx, bagAdd]; omega) hxsLive)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2BrCoreF
                    constructor <;> (intro h; fperm h))
                  fun vLam H11 m11 hle1011 hvE hTc11 => ?_
                have hTc11_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rf)
                  (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
                    (bagAdd (v2BagOfOptPtr vLam) Riter))))
                  (fun q => by simp only [Rx, bagAdd]; omega) hTc11
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hrfZ hTc11_d fun _ H12 m12 hle1112 hTc12 => ?_
                  have hleX12_it : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd ed0.bag Riter))) HX
                      H12 :=
                    lkHeapLeOn_reach_trans (hleX10.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, Rx, bagAdd] at hq ⊢; omega) hp)
                      (lkHeapLeOn_reach_trans (hle1011.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, Rx, bagAdd] at hq ⊢; omega) hp)
                        (hle1112.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                  have hSX12 := v2_ct_lctx_mono_bag hleX12_it (fun q => by
                    simp only [Riter, bagAdd]; omega) hSavedXsX
                  have hSL12 := v2_ct_lctx_mono_bag (R := Rkeep) (hleX12_it.anti fun p hp =>
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
                    (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedLhX
                  by_cases hv0 : vLam = 0#64
                  · subst hv0; sym => fsteps; ftactic =>
                      exact ⟨H12, (fun h => by cases h), (fun _ => rfl), hSX12, hSL12,
                        hleX12_it, hTc12⟩
                  · obtain ⟨vE, hvL11⟩ := hvE hv0
                    have hvL12 := liveExprIn_mono_on hle1112 v2Step
                      (v2_br_opt_reach hv0 fun q => by simp only [bagAdd]; omega) hvL11
                    sym => fsteps; ftactic =>
                      exact ⟨H12, (fun _ => ⟨hv0, vE, hvL12⟩), (fun h => absurd rfl h),
                        hSX12, hSL12, hleX12_it, hTc12⟩
  · sym => fsteps; ftactic =>
      exact hJvi _ _ ⟨HX, (fun h => absurd h hrcV0), (fun _ => rfl), hSavedXsX, hSavedLhX,
        LkHeapLeOn.refl _ HX,
        v2_pos_tcPre_rebag (fun q => by
          simp [Rx, Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcV⟩

private theorem v2_br_u_vi_inner_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nv ui uI uTy0 xsH xsNum uTyX nxsX
      lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcX rcV teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes taV uiV vvL xsX
      lctxNL lctxNX : List (BitVec 64)}
    {H0 HL HX : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData}
    {recNmV mCFid huIFid : LkName} {recLvlUs : List LkLevel}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 L2 : Cont [i64, i32, i64]}
    {Jxs : Cont [i32, i64, i64]} {Juv : Cont [i32]} {mV : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec) (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n"
      lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec) (hMkApp : Γ.Has "lk_expr_mk_app"
      lkExprMkAppExtSpec)
    (hMkLam : Γ.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hpL : params.length = 16) (hminL : minors.length = 64) (htaV : taV.length =
      32) (huiV : uiV.length = 16)
    (hvvL : vvL.length = 64) (hxsXL : xsX.length = 32) (hnbuLe : nbu1.toNat ≤
      64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat) (hnxsLe : nxsX.toNat ≤ 32)
    (hngXLe : ngX.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 + 32)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length), ∃ fid,
      LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length), ∃ vE,
      LiveExprIn HL (vvL[k]'hkl) vE)
    (huIL : LiveExprIn HL uI (.fvar huIFid)) (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hRecNm0 : LiveNameIn H0 recNm recNmV) (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr
      lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) recNm)
    (hRecLvls0 : LiveLevelsIn H0 recLvls recLvlUs) (hRecLvlDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hRecLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) recLvls)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid)) (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hMin0 : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (minors[k]'hkl))
    (hXsLctx : LiveLctxChainMemSafe HL lctxNL xsH) (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 HL)
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hSavedXsX : LiveLctxChainMemSafe HX lctxNL xsH) (hSavedLhX : LiveLctxChainMemSafe HX lctxNodes
      lh)
    (hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HX)
    (hKeepX : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0 (v2IndPosExtraMem
      st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0 (v2RecBuildExtraMem st
      levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY → q ∈ mY) → q ≠ 0#64 ∧
      16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c)
    (huiLive : rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length), ∃ ie,
      LiveExprIn HX (uiV[k]'hkl) ie ∧ HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd
      (v2BagOfOptPtr lhX) (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
      (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat
      vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest)))))))))))) (uiV[k]'hkl))
    (hTcV : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX (bagAdd
      (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix
      nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
      (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mV)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BrLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv cur1 nbu1 nu1 tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1
      uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrUviInnerExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI
        uTy0 xsH xsNum uTyX nxsX rcX rcV J1 J2 L2 Jxs Juv) mV := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hle0X : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HX :=
    lkHeapLeOn_reach_trans
      (hle0L.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
      (hleLX.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32, i64])
    (v2BrUviPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngX nindices levels recNm
      mC nMin tmpFv cur1 nbu1 nv xsH uTyX nxsX lhX lnX teX params taV minors ti0 uiV bu1 uv1 vvL
      xsX lctxNodes lctxNL lctxNX HX extX ed0 tdX rest F)
    (fun Jvi (rcVi, vLam, ()) mVi ⟨HVi, hrcViOk, hrcViErr, hSXVi, hSLVi, hleXVi, hTcVi⟩ => by
      exact v2_br_u_post_wp (Q := Q) (cnstr := cnstr) (cidx := cidx) (recLvls := recLvls)
        (cnmP := cnmP) (cur0 := cur0) (i1 := i1) (rc1 := rc1) (uI := uI) (uTy0 := uTy0)
        (xsNum := xsNum) (rcX := rcX) (rcV := rcV) (J1 := J1) (J2 := J2) (L2 := L2)
        (Jxs := Jxs) (Juv := Juv) (Jvi := Jvi)
        hDec hDecArr htaV huiV hvvL hxsXL hnbuLe hnuLe hnxsLe huiLt hnvLe hngXLe
        hXsLctx hbuLiveL hvvLiveL hSavedL hle0L hrcViOk hrcViErr hSXVi hSLVi
        (lkHeapLeOn_reach_trans hleLX hleXVi) hKeepX hTcVi ih2)
    (fun Jvi hJvi => by
      exact v2_br_u_vi_body_wp (Q := Q) (cnstr := cnstr) (cidx := cidx) (cnmP := cnmP) (ln := ln)
        (cur0 := cur0) (nu1 := nu1) (i1 := i1) (rc1 := rc1) (ui := ui) (uTy0 := uTy0)
        (xsNum := xsNum) (rcX := rcX) (J1 := J1) (J2 := J2) (L2 := L2) (Jxs := Jxs)
        (Juv := Juv) (Jvi := Jvi)
        hDec hInc hMkAppN hMkConst hMkApp hMkLam hnpLe hniLe hnMinLe hpL hminL huiV hxsXL hnxsLe
        huIL huInBu hRecNm0 hRecNmR0 hRecLvls0 hRecLvlDb hRecLvlsR0 hmC0 hmCR0 hPar0 hMin0 hle0X
        hxsLive hSavedXsX hSavedLhX hleLX huiLive hTcV hJvi)

theorem v2_br_u_vi_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr cidx recLvls cnmP cur0 cur1 nbu1 nu1 i1 nv ui uI uTy0 xsH xsNum uTyX nxsX
      lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcX teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes taX uiL vvL xsX
      lctxNL lctxNX : List (BitVec 64)}
    {H0 HL HX : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData}
    {indNm recNmV mCFid huIFid : LkName} {indConstE : LkExpr} {recLvlUs : List LkLevel}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {J2 L2 : Cont [i64, i32, i64]}
    {Jxs : Cont [i32, i64, i64]} {mX : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLam : Γ.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hpL : params.length = 16) (hminL : minors.length = 64)
    (htaX : taX.length = 32) (huiL : uiL.length = 16)
    (hvvL : vvL.length = 64) (hxsXL : xsX.length = 32)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat) (hnxsLe : nxsX.toNat ≤ 32)
    (hngXLe : ngX.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40 + 32)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
      ∃ vE, LiveExprIn HL (vvL[k]'hkl) vE)
    (huIL : LiveExprIn HL uI (.fvar huIFid))
    (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) recNm)
    (hRecLvls0 : LiveLevelsIn H0 recLvls recLvlUs) (hRecLvlDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hRecLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) recLvls)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hMin0 : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (minors[k]'hkl))
    (hXsLctx : LiveLctxChainMemSafe HL lctxNL xsH) (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 HL)
    (hrcXOk : rcX = 0#32 → uTyX ≠ 0#64 ∧ ∃ uTyE, LiveExprIn HX uTyX uTyE)
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hSavedXsX : LiveLctxChainMemSafe HX lctxNL xsH) (hSavedLhX : LiveLctxChainMemSafe HX lctxNodes
      lh)
    (hleLX : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) HL HX)
    (hKeepX : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c)
    (hTcX : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
          (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiL bu1 uv1 vvL xsX F)) mX)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BrLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 nu1 tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
        vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BrUviExpr st cnstr cidx recLvls rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 nv ui uI
        uTy0 xsH xsNum uTyX nxsX rcX J1 J2 L2 Jxs) mX := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)))
  let Rx := bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter)
  have hle0X : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HX :=
    lkHeapLeOn_reach_trans
      (hle0L.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
      (hleLX.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
  have hTcX_r : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX Rx
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiL bu1 uv1 vvL xsX F)) mX :=
          hTcX
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32])
    (fun (rcV, _) mV => ∃ (taV uiV : List (BitVec 64)),
      taV.length = 32 ∧ uiV.length = 16 ∧
      (rcV = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < uiV.length),
        ∃ ie, LiveExprIn HX (uiV[k]'hkl) ie ∧
          HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX) Rx))))
            (uiV[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX Rx
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 uiV bu1 uv1 vvL xsX F)) mV)
    (fun Juv (rcV, ()) mV ⟨taV, uiV, htaV, huiV, huiLive, hTcV⟩ => by
      exact v2_br_u_vi_inner_wp (Q := Q) (cnstr := cnstr) (cidx := cidx) (recLvls := recLvls)
        (cnmP := cnmP) (cur0 := cur0) (i1 := i1) (rc1 := rc1) (uTy0 := uTy0) (xsNum := xsNum)
        (rcX := rcX) (J1 := J1) (J2 := J2) (L2 := L2) (Jxs := Jxs) (Juv := Juv)
        hDec hInc hDecArr hMkAppN hMkConst hMkApp hMkLam hnpLe hniLe hnMinLe hpL hminL htaV huiV
        hvvL hxsXL hnbuLe hnuLe huiLt hnvLe hnxsLe hngXLe hbuLiveL hvvLiveL huIL huInBu
        hRecNm0 hRecNmR0 hRecLvls0 hRecLvlDb hRecLvlsR0 hmC0 hmCR0 hPar0 hMin0 hXsLctx hSavedL
        hle0L hxsLive hSavedXsX hSavedLhX hleLX hKeepX huiLive hTcV ih2)
    (fun _Juv _ => by
      by_cases hrcX0 : rcX = 0#32
      · subst hrcX0
        obtain ⟨huTyNe, uTyE, huTyE⟩ := hrcXOk rfl
        have hIndC_X := liveExprIn_mono_on hle0X v2Step hIndCR0 hIndC0
        have hIndCR_X := v2RMono hle0X hIndCR0
        have hIndNm_X := liveNameIn_mono_on hle0X v2Step hIndNmR0 hIndNm0
        have hIndNmR_X := v2RMono hle0X hIndNmR0
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_valid_app_out_step (outInit := uiL)
            (Frest := cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
              cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti0 ⋆
                array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
              array64 (st + 3632#64) vvL ⋆ array64 (st + 4144#64) xsX ⋆ F)
            hValApp hUiNe hnpLe hniLe hpL htaX (by omega) (by omega) hTcX_r huTyE
            (TwoZoneReach.root (by
              simp only [rcSupp, Rx, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTyNe]
              simp only [bagSingle, ↓reduceIte]; omega))
            hIndC_X (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hIndCR_X)
            hIndNm_X (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega) hIndNmR_X)
            (fun k hk hkl => by
              obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
              exact ⟨.fvar fid, liveExprIn_mono_on hle0X v2Step hfkR hfk,
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rx, Riter, bagAdd] at hq ⊢; omega)
                  (v2RMono hle0X hfkR)⟩)
            (fun mx => by unfold v2RecBuildExtraMem; constructor <;> (intro h; fperm h))
            fun vid taV uiV mV htaV huiV huiLive hmV => ?_
          have hTcV := v2_rec_build_tcPre_upd (lh2 := lhX) (ln2 := lnX) (e2 := teX)
            (ng2 := ngX) (tf2 := tmpFv) (ta2 := taV) (ti2 := ti0) (ui2 := uiV)
            (bu2 := bu1) (uv2 := uv1) (vv2 := vvL) (xs2 := xsX)
            (by omega) rfl (by omega) rfl rfl rfl rfl hTcX_r hTcX_r.2.2.2.2.2.2.2.1
              hTcX_r.2.2.2.2.2.2.2.2.1
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmV ⊢
              unfold v2RecBuildExtraMem; fperm hmV)
          by_cases hvid1 : vid = 1#32
          · subst hvid1; sym => fsteps; ftactic => exact ⟨taV, uiV, htaV, huiV.trans huiL, fun _ =>
              huiLive rfl, hTcV⟩
          · by_cases hvid2 : vid = 2#32
            · subst hvid2; sym => fsteps; ftactic => exact ⟨taV, uiV, htaV, huiV.trans huiL,
                (fun h => by cases h), hTcV⟩
            · sym => fsteps; ftactic => exact ⟨taV, uiV, htaV, huiV.trans huiL, (fun h => by
                cases h), hTcV⟩
      · sym => fsteps; ftactic => exact ⟨taX, uiL, htaX, huiL, fun h => absurd h hrcX0, hTcX_r⟩)

end

#assert_std3 lkV2IndBuildRuleSpec
#assert_std3 v2BrSkipToCall
#assert_std3 v2BrLoop1GroupExpr
#assert_std3 v2BrLoop1Expr
#assert_std3 v2BrLoop2Expr
#assert_std3 v2BrEpilogueExpr
#assert_std3 v2BrCleanupExpr
#assert_std3 v2BrUxsExpr
#assert_std3 v2BrUviExpr
#assert_std3 v2BrUpostExpr
#assert_std3 v2BrPostQ
#assert_std3 v2BrLoop1Exit
#assert_std3 v2BrLoop2Exit
#assert_std3 v2BrLoop2Inv
#assert_std3 v2_br_u_vi_wp
#assert_std3 v2_br_cleanup_wp
#assert_std3 v2_br_epilogue_wp
#assert_std3 v2_br_u_post_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRuleBase
