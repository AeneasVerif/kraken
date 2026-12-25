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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRecBase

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
    throwError "SingleFile.UnivV2SimpleIndSafeCheckRecBase leaked arch imports: {arch.toList}"

public section

/-- Exact WP spec of `lk_v2_ind_check_rec(st)` (`31/32`, `0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndCheckRecSpec (rt pool : BitVec 64) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin
        tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd : BitVec 64)
      (tmpErr0 isK hasLE : BitVec 32)
      (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr
        lctxNodes : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (rest : Bag) (indNm recNmV pfxNm mCFid : LkName) (indConstE : LkExpr)
      (lvlUs : List LkLevel) (ctorList : List LkConstructor) (F : Mem 64 → Prop),
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ nMin.toNat ≤ 64 ∧ ctorList.length ≤ 64 ∧
      params.length = 16 ∧ ta0.length = 32 ∧ minors.length = 64 ∧
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧ indices.length = 16 ∧
      added.length = 68 ∧ rulesArr.length = 64 ∧
      ngIdx0.toNat + 5000 ≤ 0xFFFFFFFF ∧
      (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        ctorList ctors ∧ HeapReach H0 (rcSupp Rkeep) ctors ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rkeep) indName ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rkeep) indConst ∧
      LiveNameIn H0 recNm recNmV ∧ HeapReach H0 (rcSupp Rkeep) recNm ∧
      LiveLevelsIn H0 levels lvlUs ∧ (∀ u ∈ lvlUs, u.DepthBounded) ∧
      HeapReach H0 (rcSupp Rkeep) levels ∧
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
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) m ∧
      ∀ (rc te' : BitVec 32) (ng' : BitVec 64) (ta' ti' bu' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ti'.length = 16 → bu'.length = 64 →
        ng'.toNat ≤ ngIdx0.toNat + 5000 →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                indices added rulesArr F))) mX → q ∈ mX) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed0 td' lctxNodes
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui0 bu' uv0 vv0 xs0
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                indices added rulesArr F))) m' →
        Q (rc, ()) m'

theorem v2_cr_cinfo_fields {rt ci : BitVec 64} {H : LkHeapMap} {ciV : LkConstInfo}
    {S : BitVec 64 → Prop} (hci : LiveCInfoIn H ci ciV) (hciR : HeapReach H S ci) :
    ∃ (lpP tyP : BitVec 64) (lps : List LkName) (tyE : LkExpr),
      LiveLpsIn H lpP lps ∧ HeapReach H S lpP ∧
      LiveExprIn H tyP tyE ∧ HeapReach H S tyP ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (lpP, ()) m → lkCinfoCValFieldSpec 1 (ci, ()) m Q X) ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (tyP, ()) m → lkCinfoCValFieldSpec 2 (ci,
        ()) m Q X) := by
  have hOf : ∀ {tg : Nat} {vp cv : BitVec 64} {objs : List (BitVec 64)} {sc : List UInt8}
      {cvV : LkConstantVal}, (objs.length + 1) * 8 < 2 ^ 64 →
      LkTwoZoneCtor H LkPersistMap.empty ci tg [vp] [] →
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cv :: objs) sc →
      LkConstantVal.Realizes H LkPersistMap.empty cvV cv →
      ∃ (lpP tyP : BitVec 64) (lps : List LkName) (tyE : LkExpr),
        LiveLpsIn H lpP lps ∧ HeapReach H S lpP ∧
        LiveExprIn H tyP tyE ∧ HeapReach H S tyP ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (lpP, ()) m → lkCinfoCValFieldSpec 1 (ci, ()) m Q X) ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (tyP, ()) m → lkCinfoCValFieldSpec 2 (ci,
          ()) m Q X) := by
    intro tg vp cv objs sc cvV hLen hCi hVp hCv
    rcases cvV with ⟨nmV, lps, tyE⟩
    rcases hCv with ⟨nmP, lpP, tyP, hCvC, _, hlpL, htyL⟩
    have ⟨ed1, h1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hCi (k := 0) (by simp) (by simp)
    have ⟨ed2, h2, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hVp (k := 0) (by simp) (by
      simpa using hLen)
    have ⟨ed3, h3, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hCvC (k := 1) (by simp) (by simp)
    have ⟨ed4, h4, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hCvC (k := 2) (by simp) (by simp)
    have hvpR := TwoZoneReach.step hciR ed1
    have hcvR := TwoZoneReach.step hvpR ed2
    refine ⟨lpP, tyP, lps, tyE, hlpL, TwoZoneReach.step hcvR ed3, htyL, TwoZoneReach.step hcvR ed4,
      fun m hLh Q X hq => ?_, fun m hLh Q X hq => ?_⟩
    · obtain ⟨R1, hm1⟩ := h1 m hLh; obtain ⟨R2, hm2⟩ := h2 m hLh; obtain ⟨R3, hm3⟩ := h3 m hLh
      exact ⟨vp, cv, lpP, R1, R2, R3, hm1, hm2, hm3, hq⟩
    · obtain ⟨R1, hm1⟩ := h1 m hLh; obtain ⟨R2, hm2⟩ := h2 m hLh; obtain ⟨R3, hm3⟩ := h4 m hLh
      exact ⟨vp, cv, tyP, R1, R2, R3, hm1, hm2, hm3, hq⟩
  cases ciV with
  | axInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _⟩; rcases hV with ⟨cvP, hVp, hCv⟩;
      exact hOf (by simp) hCi hVp hCv
  | defnInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _, _, _⟩;
      rcases hV with ⟨cvP, _, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv
  | thmInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _⟩;
      rcases hV with ⟨cvP, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv
  | opaqueInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _, _⟩;
      rcases hV with ⟨cvP, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv
  | quotInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _⟩; rcases hV with ⟨cvP, hVp, hCv⟩;
      exact hOf (by simp) hCi hVp hCv
  | inductInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩;
      rcases hV with ⟨_, cvP, _, _, _, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv
  | ctorInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _, _, _, _⟩;
      rcases hV with ⟨cvP, _, _, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv
  | recInfo v =>
      rcases hci with ⟨vp, hCi, hV⟩; rcases v with ⟨cv, _, _, _, _, _, _, _, _⟩;
      rcases hV with ⟨cvP, _, _, _, _, _, _, hVp, hCv, _⟩; exact hOf (by simp) hCi hVp hCv

@[expose] def v2CrLoopGroupExpr (st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors : BitVec 64) :
    Expr Val Cont [i32] :=
  lk_v2_ind_check_rec_body Val Cont (st, ())
    |> v2KLoad (t := i64) rt
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64
    |> v2KCall (bs := [i64]) (recCi, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KCall (bs := [i64]) (recLps, ())
    |> v2KCall (bs := [i64]) (0#64, ())
    |> v2KCall (bs := [i64]) (1#64, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i32) 1#32
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KCall (bs := [i64]) (recLvls, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ctors
    |> v2KCall (bs := []) ()
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64
    |> v2KCall (bs := [i64]) (rp0, ())
    |> v2KGrpB0 (ts := [i64]) (fun _ _ => True) (rp1, ())
    |> v2KGrpB0 (ts := [i64]) (fun _ _ => True) (rp2, ())
    |> v2KGrpB0 (ts := [i64]) (fun _ _ => True) (recPre, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ctors

@[expose] def v2CrCtorPostExpr (st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh
  ln cur0
    cur1 nbu1 i1 : BitVec 64) (rc1 : BitVec 32)
    (Lcs : Cont [i32, i64]) (Jcs : Cont []) (Jbu : Cont [i32, i64, i64, i64]) :
    Expr Val Cont [i32] :=
  v2CrLoopGroupExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors
    |> v2KGrpB0 (ts := [i32, i64]) Lcs (0#32, cs, ())
    |> v2KGrpE (ts := []) Jcs
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KCall (bs := [i64]) (cnstr, ())
    |> v2KCall (bs := [i64]) (cnm, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) lh
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ln
    |> v2KCall (bs := []) ()
    |> v2KCall (bs := [i64]) (cur0, ())
    |> v2KCall (bs := []) ()
    |> v2KGrpB0 (ts := [i32, i64, i64, i64]) Jbu (rc1, cur1, nbu1, i1, ())

@[expose] def v2CrCtorLhsExpr (st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh
  ln cur0
    cur1 nbu1 i1 : BitVec 64) (rc1 rcVa : BitVec 32)
    (Lcs : Cont [i32, i64]) (Jcs : Cont []) (Jbu : Cont [i32, i64, i64, i64])
    (Jva : Cont [i32]) : Expr Val Cont [i32] :=
  v2CrCtorPostExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh ln cur0 cur1
    nbu1
    i1 rc1 Lcs Jcs Jbu
    |> v2KGrpB0 (ts := [i32]) Jva (rcVa, ())

@[expose] def v2CrCtorCleanupExpr (st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm
    lh ln cur0 cur1 nbu1 i1 : BitVec 64) (rc1 rcVa rcL : BitVec 32)
    (Lcs : Cont [i32, i64]) (Jcs : Cont []) (Jbu : Cont [i32, i64, i64, i64])
    (Jva Jlhs : Cont [i32]) : Expr Val Cont [i32] :=
  v2CrCtorLhsExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh ln cur0 cur1
    nbu1 i1 rc1 rcVa Lcs Jcs Jbu Jva
    |> v2KGrpB0 (ts := [i32]) Jlhs (rcL, ())

@[expose] def v2CrBuLoopExpr (st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm
    lh ln cur0 : BitVec 64) (Lcs : Cont [i32, i64]) (Jcs : Cont [])
    (Jbu : Cont [i32, i64, i64, i64]) : Expr Val Cont [i32] :=
  v2CrLoopGroupExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors
    |> v2KGrpB0 (ts := [i32, i64]) Lcs (0#32, cs, ())
    |> v2KGrpE (ts := []) Jcs
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KCall (bs := [i64]) (cnstr, ())
    |> v2KCall (bs := [i64]) (cnm, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) lh
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ln
    |> v2KCall (bs := []) ()
    |> v2KCall (bs := [i64]) (cur0, ())
    |> v2KCall (bs := []) ()
    |> v2KGrpE (ts := [i32, i64, i64, i64]) Jbu

@[expose] def v2CrLoopInv (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd
    recPre : BitVec 64) (tmpErr0 isK hasLE : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 32 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData) → Mem 64 → Prop :=
  fun ⟨_rc, cs, remC, ngI, teI, taI, tiI, buI, HI, extI, tdI⟩ mI =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taI.length = 32 ∧ tiI.length = 16 ∧ buI.length = 64 ∧
    remC.length ≤ 64 ∧ ngI.toNat ≤ ngIdx0.toNat + (64 - remC.length) * 64 ∧
    (∀ c ∈ remC, nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64) ∧
    LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty) remC cs ∧
    HeapReach HI (rcSupp Rkeep) cs ∧
    recPre ≠ 0#64 ∧ (∃ rpE, LiveExprIn HI recPre rpE) ∧
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lh ln teI HI extI ed0 tdI lctxNodes
      (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiI ui0 buI uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mI


private theorem v2_cr_ctor_cleanup_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recCi recLps recLvls rp0 rp1 rp2
      recPre cs tlP cnstr cnm lh1 ln1 ng1 cur0 cur1 nbu1 i1 : BitVec 64}
    {tmpErr0 isK hasLE rc1 rcVa rcL teL : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes
      taVa tiVa bu1 lctxN1 : List (BitVec 64)}
    {H0 H1 HL : LkHeapMap} {ext0 extL : AllocMap} {ed0 : LkDecodeEnvData} {tdL :
      LkDecodeTcStateData}
    {restC : List LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Lcs : Cont [i32, i64]} {Jcs : Cont []} {Jbu : Cont [i32, i64, i64, i64]}
    {Jva Jlhs : Cont [i32]} {mL : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (htaVa : taVa.length = 32) (htiVa : tiVa.length = 16) (hbu1 : bu1.length = 64)
    (hnbuLe : nbu1.toNat ≤ 64) (hrestCLen : restC.length < 64)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + (64 - restC.length) * 64)
    (hArRest : ∀ c ∈ restC, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hcsCons1 : LkTwoZoneCtor H1 LkPersistMap.empty cs 1 [cnstr, tlP] [])
    (htlL1 : LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      restC tlP)
    (hcsR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hrecPreNe : recPre ≠ 0#64) (hrecPreL1 : ∃ rpE, LiveExprIn H1 recPre rpE)
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest))))) H0 H1)
    (hle1L : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre) (bagAdd
      (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H1 HL)
    (hKeepL : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extL q = some c)
    (hTcL : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teL HL extL ed0 tdL lctxN1
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mL)
    (ihCs : ∀ s m, s.2.2.1.length < restC.length + 1 → True →
      (v2CrLoopInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre tmpErr0
        isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes H0 ext0
        ed0 rest F s ⋆ emp) m → Lcs (s.1, s.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CrCtorCleanupExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm
        lh ln cur0 cur1 nbu1 i1 rc1 rcVa rcL Lcs Jcs Jbu Jva Jlhs) mL := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
    (bagAdd (v2BagOfOptPtr recPre) Rkeep))
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun _ mCur => ∃ HC,
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre) Rkeep)))) H1
        HC ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teL HC extL ed0 tdL lctxN1
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr recPre) Rkeep))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) mCur)
    (fun _Jdc _ mCur ⟨HC, hle1C, hTcC⟩ => by
      let buN := List.replicate nbu1.toNat 0#64 ++ bu1.drop nbu1.toNat
      have hbuNL : buN.length = 64 := by simp [buN, hbu1]; omega
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst
            ngPfx ng1 nindices params taVa (v2RecBuildExtraMem st levels recNm mC nMin tmpFv
              minors tiVa ui0 buN uv0 vv0 xs0 (v2RecFullExtraMem st lparams origTy ctors
                elimLvl isK hasLE nIdxInit mMaj nAdd indices added rulesArr F)))
          hDecArr (by omega) (by rw [hbu1]; decide) hTcC
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem;
            constructor <;> (intro hm; fperm hm))
          (fun H' mx hm => by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HC) (HB := H')) (by fperm hm)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HC) (HB := H')) (by fperm h1)
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm h2)
          (v2_rec_full_split_upd rfl rfl rfl rfl (by omega) rfl rfl rfl rfl rfl rfl
            hTcC.2.2.2.2.2.2.2.2.2.1)
          fun HD mD hleCD hTcD => ?_
        have hle1D : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre)
          Rkeep)))) H1 HD :=
          lkHeapLeOn_reach_trans hle1C (hleCD.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        have hSavedD := v2_ct_lctx_mono_bag (hle1D.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved1
        have hLh1Ne := (v2_pos_lctx_live_info hTcD.2.2.2.2.2.2.2.1).1
        have hmD_l : (cell64 (st + 168#64) lh1 ⋆ cell64 (st + 176#64) ln1 ⋆
            (LkTwoZoneExtInv rt HD LkPersistMap.empty extL ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teL ⋆
             cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
               (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 buN uv0 vv0 xs0
                 (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                   indices added rulesArr F)) ⋆
             tdL.mem (HD, extL) stRaw rt pool envRaw ⋆ ed0.mem (HD, extL) envRaw)) mD := by
          have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
            simp only [BitVec.add_assoc] at hm; fperm hm
        sym => fsteps; ftactic =>
          rename_i _ _ mDs hmDs
          have hInvDs : v2HeapInv HD (bagAdd tdL.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr
                ngPfx) rest)))))) := by
            have hEq : bagAdd tdL.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                (bagAdd (v2BagOfOptPtr recPre) Rkeep))) =
                bagAdd tdL.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr
                    ngPfx) rest))))) := by
              funext q; simp only [Rkeep, bagAdd]; omega
            exact hEq ▸ hTcD.2.2.2.2.2.2.2.2.1
          have hTcDs := v2_rec_full_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := teL)
            (ng2 := ng1) (tf2 := tmpFv) (mC2 := mC) (nMin2 := nMin) (nIdx2 := nIdxInit)
            (mMaj2 := mMaj) (nAdd2 := nAdd) (ta2 := taVa) (ti2 := tiVa) (ui2 := ui0)
            (bu2 := buN) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0) (min2 := minors)
            (idx2 := indices) (add2 := added) (rul2 := rulesArr)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hTcD hSavedD hInvDs
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; simp only [BitVec.add_assoc];
              fperm hmDs)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hLh1Ne hTcDs fun _ HF mF hleDF hTcF => ?_
          have hle1F : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
            recPre) Rkeep)))) H1 HF :=
            lkHeapLeOn_reach_trans hle1D (hleDF.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
          have hle0F : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 HF :=
            lkHeapLeOn_reach_trans hle01 (hle1F.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          have hcsConsF := lkTwoZoneCtor_monoOn hle1F.to_lkHeapMonoOn
            (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcsR1) hcsCons1
          have ⟨hedTlF, _, _, hGetTlF⟩ := v2_ctor_obj_cell64 (rt := rt) hcsConsF (k := 1) (by
            simp) (by simp)
          have hLhF : LkLiveHeapInv rt HF mF :=
            lkTwoZoneExt_to_liveHeapInv (by have hm := hTcF.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
              (LkTwoZoneExtInv rt HF LkPersistMap.empty extL ⋆
                _) mF) hTcF.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
          have hcsRF : HeapReach HF (rcSupp Rkeep) cs :=
            UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
              (hle1F.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (fun _ h => TwoZoneReach.root h) _ hcsR1
          have htlRF : HeapReach HF (rcSupp Rkeep) tlP := TwoZoneReach.step hcsRF hedTlF
          have hle1F_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 HF :=
            hle1F.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
          have ⟨hedTl1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCons1 (k := 1) (by simp) (by
            simp)
          have htlLF : LkListRealizes HF LkPersistMap.empty (LkConstructor.Realizes HF
            LkPersistMap.empty) restC tlP :=
            lkListRealizes_monoOn hle1F_k.to_lkHeapMonoOn v2Step
              (fun _ _ hp hc => by
                rcases hc with ⟨np, tp, hcc, hn, ht⟩
                exact ⟨np, tp, lkTwoZoneCtor_monoOn hle1F_k.to_lkHeapMonoOn hp hcc,
                  liveNameIn_mono_on hle1F_k v2Step
                    (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
                  liveExprIn_mono_on hle1F_k v2Step
                    (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
              (TwoZoneReach.step hcsR1 hedTl1) htlL1
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine hGetTlF (by decide) mF hLhF _ _ ?_
            sym => fsteps; ftactic =>
              exact ihCs (rcL, tlP, restC, ng1, teL, taVa, tiVa, buN, HF, extL, tdL) mF
                (by dsimp only; omega) trivial
                (by
                  rw [sep_emp];
                  exact ⟨htaVa, htiVa, hbuNL, by omega, hng1Le, hArRest, htlLF, htlRF, hrecPreNe,
                    by
                      obtain ⟨rpE, hrp1⟩ := hrecPreL1;
                      exact ⟨rpE,
                        liveExprIn_mono_on hle1F v2Step (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrecPreNe];
                          simp only [bagSingle, ↓reduceIte]; omega)) hrp1⟩, hle0F, hKeepL, hTcF⟩))
    (fun _Jdc _ => by
      by_cases hcur0 : cur1 = 0#64
      · subst hcur0; sym => fsteps; ftactic =>
          exact ⟨HL, hle1L, v2_pos_tcPre_rebag (fun q => by
            simp [Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcL⟩
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hcur0 (v2_pos_tcPre_rebag (R2 :=
            bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) (bagAdd
            (v2BagOfOptPtr recPre) Rkeep))) (fun q => by simp only [Rkeep, bagAdd]) hTcL)
            fun _ HC mCur hleLC hTcC => ?_
          sym => fsteps; ftactic =>
            exact ⟨HC, lkHeapLeOn_reach_trans hle1L
              (hleLC.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp), hTcC⟩)

private abbrev v2CrRkeep (lh ngPfx : BitVec 64) (rest : Bag) : Bag :=
  bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)

private abbrev v2CrFextra (st pool nparams indName indConst ngPfx ng nindices levels recNm mC
    nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd : BitVec 64)
    (isK hasLE : BitVec 32) (params ta minors ti ui bu uv vv xs indices added rulesArr :
    List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
    (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
        indices added rulesArr F))

private abbrev v2CrExtKeep (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd :
    BitVec 64) (tmpErr0 isK hasLE : BitVec 32) (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices
    added rulesArr : List (BitVec 64)) (ext0 ext1 : AllocMap) (F : Mem 64 → Prop) : Prop :=
  ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
    (v2CrFextra st pool nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 indices added rulesArr F) mX → q ∈ mX) →
    q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c

private theorem v2_cr_reach_ptr {H : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hp : p ≠ 0#64) (hin : ∀ q, v2BagOfOptPtr p q ≤ R q) : HeapReach H (fun q => 0 < R q) p :=
  TwoZoneReach.root (by
    have h := hin p; simp only [v2BagOfOptPtr] at h; rw [ite_eq_right hp] at h
    simp only [bagSingle, ↓reduceIte] at h; omega)

private theorem v2_cr_reach_mono {H : LkHeapMap} {R1 R2 : Bag} {p : BitVec 64}
    (hsub : ∀ q, R1 q ≤ R2 q) (hp : HeapReach H (fun q => 0 < R1 q) p) :
    HeapReach H (fun q => 0 < R2 q) p :=
  heapReach_mono_roots (fun q hq => by have := hsub q; omega) hp

private theorem v2_cr_anti_bag {H H' : LkHeapMap} {R1 R2 : Bag}
    (hle : LkHeapLeOn (HeapReach H (fun q => 0 < R2 q)) H H') (hsub : ∀ q, R1 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H (fun q => 0 < R1 q)) H H' :=
  hle.anti fun _ hp => v2_cr_reach_mono hsub hp

private theorem v2_cr_frame_cells {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd :
    BitVec 64} {te isK hasLE : BitVec 32}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) m) :
    (∃ R, (cell64 (st + 96#64) levels ⋆ R) m) ∧
    (∃ R, (cell64 (st + 216#64) nindices ⋆ R) m) ∧
    (∃ R, (cell (t := i32) (st + 164#64) te ⋆ R) m) ∧
    (∃ R, (cell64 (st + 48#64) nparams ⋆ R) m) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2
  unfold v2CrFextra v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩

private theorem v2_cr_arr_split_ti {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx
    ng nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd :
    BitVec 64} {te isK hasLE : BitVec 32}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (_ : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) m) :
    ∃ Frest, ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) mx ↔ (array64 (st + 2352#64) ti ⋆ Frest) mx :=
  ⟨cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆
    cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
    array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui ⋆
    array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
    array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
    v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd indices added
      rulesArr F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw,
  fun _ => by
    unfold v2CrFextra v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem;
    constructor <;> (intro h; fperm h)⟩

private theorem v2_cr_arr_split_bu {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx
    ng nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd :
    BitVec 64} {te isK hasLE : BitVec 32}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (_ : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) m) :
    ∃ Frest, ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) mx ↔ (array64 (st + 2608#64) bu ⋆ Frest) mx :=
  ⟨cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆
    cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
    array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
    array64 (st + 2480#64) ui ⋆ array64 (st + 3120#64) uv ⋆
    array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
    v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd indices added
      rulesArr F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw,
  fun _ => by
    unfold v2CrFextra v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem;
    constructor <;> (intro h; fperm h)⟩

private theorem v2_cr_arr_split_par {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx
    ng nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd :
    BitVec 64} {te isK hasLE : BitVec 32}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (_ : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) m) :
    ∃ Frest, ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
      (v2CrFextra st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params ta minors ti ui bu uv vv
        xs indices added rulesArr F) mx ↔ (array64 (st + 272#64) params ⋆ Frest) mx :=
  ⟨cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
    v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd indices
        added rulesArr F) ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw,
  fun _ => by
    unfold v2CrFextra v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem;
    constructor <;> (intro h; fperm h)⟩

private theorem v2_cr_heapLe_trans {H1 H2 H3 : LkHeapMap}
    (h12 : H1 ⊆_heap H2) (h23 : H2 ⊆_heap H3) : H1 ⊆_heap H3 :=
  fun p o _ ho => by
    obtain ⟨o1, h1, a1, b1, c1, d1⟩ := h12 p o trivial ho
    obtain ⟨o2, h2, a2, b2, c2, d2⟩ := h23 p o1 trivial h1
    exact ⟨o2, h2, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩

private theorem v2_cr_rebag_zero {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R F m) :
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr 0#64) R) F m :=
  v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) h

private theorem v2_cr_unbag_zero {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr 0#64) R) F m) :
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R F m :=
  v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) h

private theorem v2_cr_ctor_lhs_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recCi recLps recLvls rp0 rp1 rp2
      recPre cs tlP cnstr cnm cur0 cur1 nbu1 i1 lh1 ln1 ng1 : BitVec 64}
    {tmpErr0 isK hasLE rc1 rcVa te1 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes
      taVa tiVa bu1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lvlUs : List LkLevel} {c0 : LkConstructor} {restC : List LkConstructor}
    {rest : Bag} {F : Mem 64 → Prop}
    {Lcs : Cont [i32, i64]} {Jcs : Cont []} {Jbu : Cont [i32, i64, i64, i64]}
    {Jva : Cont [i32]} {mVa : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hDeq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (_hmin0 : minors.length = 64) (hti0 : ti0.length = 16)
    (_hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (_huv0 : uv0.length = 64)
    (_hvv0 : vv0.length = 64) (_hxs0 : xs0.length = 32) (_hidx0 : indices.length = 16)
    (_hadd0 : added.length = 68) (_hrul0 : rulesArr.length = 64) (htaVa : taVa.length = 32)
    (htiVa : tiVa.length = 16) (hbu1 : bu1.length = 64) (hnbuLe : nbu1.toNat ≤ 64)
    (hrestCLen : restC.length < 64) (hng1Le : ng1.toNat ≤ ngIdx0.toNat + (64 - restC.length) * 64)
    (hArRest : ∀ c ∈ restC, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length), ∃ fid,
      LiveExprIn H1 (bu1[k]'hkl) (.fvar fid))
    (hcsCons1 : LkTwoZoneCtor H1 LkPersistMap.empty cs 1 [cnstr, tlP] [])
    (htlL1 : LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      restC tlP)
    (hcsR1 : HeapReach H1 (rcSupp (v2CrRkeep lh ngPfx rest)) cs)
    (hcnm1 : LiveNameIn H1 cnm c0.name)
    (hcnmR1 : HeapReach H1 (rcSupp (v2CrRkeep lh ngPfx rest)) cnm)
    (hrecPreNe : recPre ≠ 0#64) (hrecPreL1 : ∃ rpE, LiveExprIn H1 recPre rpE)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (v2CrRkeep lh ngPfx rest)) levels)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (v2CrRkeep lh ngPfx rest)) (params[k]'hkl))
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (v2CrRkeep lh ngPfx rest)))) H0 H1)
    (hKeep1 : v2CrExtKeep st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd tmpErr0
      isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr ext0 ext1 F)
    (htiLive : rcVa = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < tiVa.length), ∃ ie,
      LiveExprIn H1 (tiVa[k]'hkl) ie ∧ HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix
          nbu1.toNat bu1) (bagAdd (v2BagOfOptPtr recPre) (v2CrRkeep lh ngPfx rest))))))))
        (tiVa[k]'hkl))
    (hTcVa : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr recPre) (v2CrRkeep lh ngPfx rest))))
      (v2CrFextra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params taVa minors tiVa ui0 bu1
        uv0 vv0 xs0 indices added rulesArr F) mVa)
    (ihCs : ∀ s m, s.2.2.1.length < restC.length + 1 → True →
      (v2CrLoopInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre tmpErr0
        isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes H0 ext0
        ed0 rest F s ⋆ emp) m → Lcs (s.1, s.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CrCtorLhsExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm
        lh ln cur0 cur1 nbu1 i1 rc1 rcVa Lcs Jcs Jbu Jva) mVa := by
  let Fextra := v2CrFextra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC
    nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd isK hasLE params taVa minors tiVa
    ui0 bu1 uv0 vv0 xs0 indices added rulesArr F
  let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
    (bagAdd (v2BagOfOptPtr recPre) (v2CrRkeep lh ngPfx rest)))
  let Rfull := bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1))
  let Rret := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre) (v2CrRkeep lh ngPfx rest))
  let LOpt (H : LkHeapMap) (p : BitVec 64) : Prop := p ≠ 0#64 → ∃ e, LiveExprIn H p e
  let KeepExt (ext : AllocMap) : Prop := v2CrExtKeep st rt pool envRaw stRaw lh ln nparams
    indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl
    nIdxInit mMaj nAdd tmpErr0 isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added
    rulesArr ext0 ext F
  let PtrPost (p : BitVec 64) (m : Mem 64) : Prop :=
    ∃ H, LOpt H p ∧ LkHeapLeOn (HeapReach H1 (rcSupp Rfull)) H1 H ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr p) R1) Fextra m
  let StepPost (P : LkHeapMap → Prop) (R : Bag) (m : Mem 64) : Prop :=
    ∃ te H ext td, P H ∧ LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 H ∧ KeepExt ext ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H ext ed0 td lctxN1 R Fextra m
  let DecPost (te : BitVec 32) (ext : AllocMap) (td : LkDecodeTcStateData) (R : Bag)
      (m : Mem 64) : Prop :=
    ∃ H, LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 H ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H ext ed0 td lctxN1 R Fextra m
  have hle01_k : LkHeapLeOn (HeapReach H0 (rcSupp (v2CrRkeep lh ngPfx rest))) H0 H1 :=
    v2_cr_anti_bag hle01 (fun q => by simp only [bagAdd]; omega)
  have hKeepStep : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {teB : BitVec 32} {R : Bag},
      KeepExt extA →
      LkDecodePreservesReach (HA, extA) (HB, extB) R
        (fun q => q = stRaw ∨ q = envRaw ∨ (ed0.es ≠ 0#64 ∧ q = ed0.es) ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 teB Fextra mX → q ∈ mX) →
      KeepExt extB :=
    fun hK hP => v2_rec_full_pres_extKeep (by omega) rfl (by omega) rfl (by omega) rfl rfl rfl
      rfl rfl rfl hK hP
  have hleRet : ∀ {HA HB : LkHeapMap} {R : Bag},
      LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 HA →
      LkHeapLeOn (HeapReach HA (fun q => 0 < R q)) HA HB →
      (∀ q, Rret q ≤ R q) → LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 HB :=
    fun h1 h2 hs => lkHeapLeOn_reach_trans h1 (v2_cr_anti_bag h2 hs)
  have hTcVa : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1 R1 Fextra
      mVa := hTcVa
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32])
    (fun (_, _) mL => ∃ teL HL extL tdL, LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 HL ∧
      KeepExt extL ∧ v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teL HL extL ed0 tdL lctxN1 R1
        Fextra mL)
    (fun Jlhs (rcL, ()) mL ⟨teL, HL, extL, tdL, hle1L, hKeepL, hTcL⟩ =>
      v2_cr_ctor_cleanup_wp (Q := Q) (recCi := recCi) (recLps := recLps) (recLvls := recLvls)
        (rp0 := rp0) (rp1 := rp1) (rp2 := rp2) (cnm := cnm) (cur0 := cur0) (i1 := i1) (rc1 := rc1)
        (rcVa := rcVa) (Lcs := Lcs) (Jcs := Jcs) (Jbu := Jbu) (Jva := Jva) (Jlhs := Jlhs)
        hDec hDecArr hGet htaVa htiVa hbu1 hnbuLe hrestCLen hng1Le hArRest hcsCons1 htlL1 hcsR1
        hrecPreNe hrecPreL1 hSaved1 hle01 hle1L hKeepL hTcL ihCs) ?_
  intro _Jlhs _
  by_cases hrcVa0 : rcVa = 0#32
  rotate_left
  · sym => fsteps; ftactic => exact ⟨te1, H1, ext1, td1, LkHeapLeOn.refl _ H1, hKeep1, hTcVa⟩
  subst hrcVa0
  have hcnmNe := v2_pos_liveName_ne_zero hcnm1
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hcnmNe hTcVa (v2_liveName_liveObj hcnm1)
      (Or.inr (Or.inr (v2_cr_reach_mono (fun q => by simp only [R1, bagAdd]; omega) hcnmR1)))
      fun m2 _ hTc2 => ?_
    let H2 := LkHeapMap.incAtN H1 cnm 1
    have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_incAtN H1 cnm 1
    have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (v2CrRkeep lh ngPfx rest))) H0 H2 :=
      lkHeapLeOn_reach_trans hle01_k (hle12.anti fun _ _ => trivial)
    have hlvls2 := liveLevelsIn_mono_on hle02 v2Step hLvlsR0 hLvls0
    have hlvlsR2 := v2RMono hle02 hLvlsR0
    have ⟨hlvlsNe, hlvlsObj⟩ := v2_liveLevels_liveObj hlvls2
    obtain ⟨_, hm2_lv⟩ := (v2_cr_frame_cells hTc2).1
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hlvlsNe hTc2 hlvlsObj
        (Or.inr (Or.inr (v2_cr_reach_mono (fun q => by simp only [R1, bagAdd]; omega) hlvlsR2)))
        fun m3 _ hTc3 => ?_
      let H3 := LkHeapMap.incAtN H2 levels 1
      have hle23 : H2 ⊆_heap H3 := lkHeapLe_of_incAtN H2 levels 1
      have hle13 : H1 ⊆_heap H3 := v2_cr_heapLe_trans hle12 hle23
      have hcnm3 := liveNameIn_mono_on hle13 (fun _ _ _ _ => trivial) trivial hcnm1
      have hlvls3 := liveLevelsIn_mono_on hle23 (fun _ _ _ _ => trivial) trivial hlvls2
      obtain ⟨_, hm3_lv⟩ := (v2_cr_frame_cells hTc3).1
      have hTc3_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cnm)
        (bagAdd (v2BagOfOptPtr levels) R1)) (fun q => by simp only [bagAdd]; omega) hTc3
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_expr_mk_const_step hMkConst hcnmNe hlvlsNe hTc3_c hcnm3 hlvls3 hLvlDb
          fun in0 H4 m4 hle34 hin0E hTc4 => ?_
        have hle14 : LkHeapLeOn (HeapReach H1 (rcSupp Rfull)) H1 H4 :=
          lkHeapLeOn_reach_trans (hle13.anti fun _ _ => trivial) hle34
        refine wp_join_group (ts := [i64]) (fun (in1, _) m5 => PtrPost in1 m5) ?_ ?_
        rotate_left
        · intro _Jin1 _
          by_cases hin0Z : in0 = 0#64
          · subst hin0Z; sym => fsteps; ftactic =>
              exact ⟨H4, (fun h => absurd rfl h), hle14, hTc4⟩
          have hin0L4 := hin0E hin0Z
          have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp (v2CrRkeep lh ngPfx rest))) H0 H4 :=
            lkHeapLeOn_reach_trans hle01_k
              (v2_cr_anti_bag hle14 (fun q => by simp only [Rfull, R1, bagAdd]; omega))
          obtain ⟨_, hm4_np⟩ := (v2_cr_frame_cells hTc4).2.2.2
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            obtain ⟨_, hSp⟩ := v2_cr_arr_split_par hTc4
            refine v2_rec_mk_app_n_step (argPtrs := params) hMkAppN hin0Z (by omega) (by omega)
              hTc4 hin0L4
              (fun k hk hkl => by
                obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
                exact ⟨.fvar fid, liveExprIn_mono_on hle04 v2Step hfkR hfk,
                  v2_cr_reach_mono (fun q => by simp only [R1, bagAdd]; omega)
                    (v2RMono hle04 hfkR)⟩)
              hSp fun in1 H5 m5 hle45 hin1E hTc5 => ?_
            sym => fsteps; ftactic => exact ⟨H5, hin1E, lkHeapLeOn_reach_trans hle14 hle45, hTc5⟩
        rintro _Jin1 ⟨in1, ⟨⟩⟩ m5 ⟨H5, hin1E, hle15, hTc5⟩
        refine wp_join_group (ts := [i64]) (fun (intro, _) m6 => PtrPost intro m6) ?_ ?_
        rotate_left
        · intro _Jintro _
          by_cases hin1Z : in1 = 0#64
          · subst hin1Z; sym => fsteps; ftactic =>
              exact ⟨H5, (fun h => absurd rfl h), hle15, hTc5⟩
          obtain ⟨in1E, hin1L5⟩ := hin1E hin1Z
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            obtain ⟨_, hSp⟩ := v2_cr_arr_split_bu hTc5
            refine v2_rec_mk_app_n_step (argPtrs := bu1) hMkAppN hin1Z (by omega) (by omega)
              hTc5 hin1L5
              (fun k hk hkl => by
                obtain ⟨fid, hfk⟩ := hbuLive1 k hk hkl
                have hne := (v2_pos_expr_info (rt := rt) hfk).1
                have hin := v2_rec_arr_in_bag hk hkl hne
                exact ⟨.fvar fid, liveExprIn_mono_on hle15 v2Step (TwoZoneReach.root (by
                  simp only [rcSupp, Rfull, R1, bagAdd]; omega)) hfk,
                  TwoZoneReach.root (by simp only [rcSupp, R1, bagAdd]; omega)⟩)
              hSp fun intro H6 m6 hle56 hintroE hTc6 => ?_
            sym => fsteps; ftactic => exact ⟨H6, hintroE, lkHeapLeOn_reach_trans hle15 hle56, hTc6⟩
        rintro _Jintro ⟨intro, ⟨⟩⟩ m6 ⟨H6, hintroE, hle16, hTc6⟩
        obtain ⟨rpE, hrp1⟩ := hrecPreL1
        have hrp6 := liveExprIn_mono_on hle16 v2Step
          (v2_cr_reach_ptr hrecPreNe (fun q => by simp only [Rfull, R1, bagAdd]; omega)) hrp1
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hrecPreNe hTc6 (v2_pos_liveExpr_liveObj hrp6)
            (Or.inr (Or.inr (v2_cr_reach_ptr hrecPreNe
              (fun q => by simp only [R1, bagAdd]; omega))))
            fun m7 _ hTc7 => ?_
          let H7 := LkHeapMap.incAtN H6 recPre 1
          have hle67 : H6 ⊆_heap H7 := lkHeapLe_of_incAtN H6 recPre 1
          have hle17 : LkHeapLeOn (HeapReach H1 (rcSupp Rfull)) H1 H7 :=
            lkHeapLeOn_reach_trans hle16 (hle67.anti fun _ _ => trivial)
          have hrp7 := liveExprIn_mono_on hle67 (fun _ _ _ _ => trivial) trivial hrp6
          obtain ⟨_, hm7_ni⟩ := (v2_cr_frame_cells hTc7).2.1
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            obtain ⟨_, hSp⟩ := v2_cr_arr_split_ti hTc7
            refine v2_rec_mk_app_n_step (argPtrs := tiVa) hMkAppN hrecPreNe (by omega) (by omega)
              hTc7 hrp7
              (fun k hk hkl => by
                obtain ⟨ie, hie, hieR⟩ := htiLive rfl k hk hkl
                exact ⟨ie, liveExprIn_mono_on hle17 v2Step hieR hie,
                  v2_cr_reach_mono (fun q => by simp only [Rfull, bagAdd]; omega)
                    (v2RMono hle17 hieR)⟩)
              hSp fun l0 H8 m8 hle78 hl0E hTc8 => ?_
            have hle18 : LkHeapLeOn (HeapReach H1 (rcSupp Rfull)) H1 H8 :=
              lkHeapLeOn_reach_trans hle17
                (v2_cr_anti_bag hle78 (fun q => by simp only [Rfull, bagAdd]; omega))
            have hle18_r : LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 H8 :=
              v2_cr_anti_bag hle18 (fun q => by simp only [Rret, Rfull, R1, bagAdd]; omega)
            let Rlhs (lhs : BitVec 64) : Bag :=
              if lhs ≠ 0#64 then v2BagOfOptPtr lhs
              else if l0 ≠ 0#64 ∧ intro = 0#64 then v2BagOfOptPtr l0
              else if l0 = 0#64 ∧ intro ≠ 0#64 then v2BagOfOptPtr intro else bagEmpty
            refine wp_join_group (ts := [i64])
              (fun (lhs, _) m9 => ∃ H9, LOpt H9 lhs ∧
                LkHeapLeOn (HeapReach H1 (rcSupp Rret)) H1 H9 ∧
                v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H9 ext1 ed0 td1 lctxN1
                  (bagAdd (Rlhs lhs) R1) Fextra m9) ?_ ?_
            rotate_left
            · intro _Jl _
              by_cases hl0Z : l0 = 0#64
              · subst hl0Z; sym => fsteps; ftactic =>
                  exact ⟨H8, (fun h => absurd rfl h), hle18_r,
                    v2_pos_tcPre_rebag (fun q => by
                      by_cases hintZ : intro = 0#64
                      · subst hintZ; simp [Rlhs, v2BagOfOptPtr, bagEmpty, bagAdd]
                      · simp [Rlhs, hintZ, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc8⟩
              by_cases hintZ : intro = 0#64
              · subst hintZ; sym => fsteps; ftactic =>
                  exact ⟨H8, (fun h => absurd rfl h), hle18_r, v2_pos_tcPre_rebag
                    (fun q => by simp [Rlhs, hl0Z, v2BagOfOptPtr, bagEmpty, bagAdd]) hTc8⟩
              obtain ⟨l0E, hl0L8⟩ := hl0E hl0Z; obtain ⟨introE, hintL6⟩ := hintroE hintZ
              have hle68_i : LkHeapLeOn (HeapReach H6 (rcSupp (v2BagOfOptPtr intro))) H6 H8 :=
                lkHeapLeOn_reach_trans (hle67.anti fun _ _ => trivial)
                  (v2_cr_anti_bag hle78 (fun q => by simp only [bagAdd]; omega))
              have hintL8 := liveExprIn_mono_on hle68_i v2Step
                (v2_cr_reach_ptr hintZ (fun _ => Nat.le_refl _)) hintL6
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_expr_mk_app_step hMkApp hl0Z hintZ hTc8 hl0L8 hintL8
                  fun lhs H9 m9 hle89 hlhsL hTc9 => ?_
                sym => fsteps; ftactic =>
                  exact ⟨H9, fun hne => ⟨_, hlhsL hne⟩,
                    hleRet hle18_r hle89 (fun q => by simp only [Rret, R1, bagAdd]; omega),
                    v2_pos_tcPre_rebag (fun q => by
                      by_cases h2z : lhs = 0#64
                      · subst h2z; simp [Rlhs, hl0Z, hintZ, v2BagOfOptPtr, bagEmpty, bagAdd]
                      · simp [Rlhs, h2z, bagAdd]) hTc9⟩
            rintro _Jl ⟨lhs, ⟨⟩⟩ m9 ⟨H9, hlhsE, hle19, hTc9⟩
            by_cases hlhsZ : lhs = 0#64
            · subst hlhsZ
              by_cases hl0Z : l0 = 0#64
              · subst hl0Z
                by_cases hintZ : intro = 0#64
                · subst hintZ; sym => fsteps; ftactic => exact ⟨te1, H9, ext1, td1, hle19, hKeep1,
                    v2_pos_tcPre_rebag (fun q => by simp [Rlhs, bagAdd, bagEmpty]) hTc9⟩
                have hTc9_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr intro) R1)
                  (fun q => by simp [Rlhs, hintZ, bagAdd]) hTc9
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hintZ hTc9_d fun _ HF mF hleF hTcF => ?_
                  sym => fsteps; ftactic => exact ⟨te1, HF, ext1, td1,
                    hleRet hle19 hleF (fun q => by simp only [Rret, R1, bagAdd]; omega),
                    hKeep1, hTcF⟩
              by_cases hintZ : intro = 0#64
              · subst hintZ
                have hTc9_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr l0) R1)
                  (fun q => by simp [Rlhs, hl0Z, bagAdd]) hTc9
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hl0Z hTc9_d fun _ HF mF hleF hTcF => ?_
                  sym => fsteps; ftactic => exact ⟨te1, HF, ext1, td1,
                    hleRet hle19 hleF (fun q => by simp only [Rret, R1, bagAdd]; omega),
                    hKeep1, hTcF⟩
              sym => fsteps; ftactic => exact ⟨te1, H9, ext1, td1, hle19, hKeep1,
                v2_pos_tcPre_rebag (fun q => by simp [Rlhs, hl0Z, hintZ, bagAdd, bagEmpty]) hTc9⟩
            obtain ⟨lhsE, hlhsL9⟩ := hlhsE hlhsZ
            have hTc9_l := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr lhs) R1)
              (fun q => by simp [Rlhs, hlhsZ, bagAdd]) hTc9
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_st_tc_infer_step hInfer hTc9_l hlhsL9
                (v2_cr_reach_ptr hlhsZ (fun q => by simp only [bagAdd]; omega))
                fun expTy teA HA extA tdA mA hPres9A _ hexp1 hTcA => ?_
              have hKeepA := hKeepStep hKeep1 hPres9A
              have hle1A := hleRet hle19 hPres9A.2 (fun q => by simp only [Rret, R1, bagAdd]; omega)
              have hlhsLA := liveExprIn_mono_on hPres9A.2 v2Step
                (v2_cr_reach_ptr hlhsZ (fun q => by simp only [bagAdd]; omega)) hlhsL9
              let b0 := bagAdd (v2BagOfOptPtr lhs) R1
              let b1 := bagAdd (v2BagOfOptPtr expTy) b0
              refine wp_join_group (ts := [i64]) (fun (red, _) mB => StepPost
                (fun HB => LOpt HB expTy ∧ LOpt HB red) (bagAdd (v2BagOfOptPtr red) b1) mB) ?_ ?_
              rotate_left
              · intro _Jred _
                by_cases hexpZ : expTy = 0#64
                · subst hexpZ; sym => fsteps; ftactic =>
                    exact ⟨teA, HA, extA, tdA, ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩,
                      hle1A, hKeepA, v2_cr_rebag_zero hTcA⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_whnf_step hWhnf hTcA hlhsLA
                    (v2_cr_reach_ptr hlhsZ (fun q => by simp only [bagAdd]; omega))
                    fun red teB HB extB tdB mB hPresAB _ hred1 hTcB => ?_
                  sym => fsteps; ftactic =>
                    exact ⟨teB, HB, extB, tdB, ⟨fun _ => by
                        obtain ⟨_, e, he⟩ := hexp1 hexpZ
                        exact ⟨e, liveExprIn_mono_on hPresAB.2 v2Step
                          (v2_cr_reach_ptr hexpZ (fun q => by simp only [bagAdd]; omega)) he⟩,
                      fun h => (hred1 h).2⟩,
                      hleRet hle1A hPresAB.2 (fun q => by simp only [Rret, R1, bagAdd]; omega),
                      hKeepStep hKeepA hPresAB, hTcB⟩
              rintro _Jred ⟨red, ⟨⟩⟩ mB ⟨teB, HB, extB, tdB, ⟨hexpB, hredB⟩, hle1B, hKeepB, hTcB⟩
              let b2 := bagAdd (v2BagOfOptPtr red) b1
              refine wp_join_group (ts := [i64]) (fun (actTy, _) mAct => StepPost
                (fun HC => LOpt HC expTy ∧ LOpt HC actTy)
                (bagAdd (v2BagOfOptPtr actTy) b2) mAct) ?_ ?_
              rotate_left
              · intro _Jact _
                by_cases hredZ : red = 0#64
                · subst hredZ; sym => fsteps; ftactic =>
                    exact ⟨teB, HB, extB, tdB, ⟨hexpB, fun h => absurd rfl h⟩, hle1B, hKeepB,
                      v2_cr_rebag_zero hTcB⟩
                obtain ⟨redE, hredLB⟩ := hredB hredZ
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_st_tc_infer_step hInfer hTcB hredLB
                    (v2_cr_reach_ptr hredZ (fun q => by simp only [bagAdd]; omega))
                    fun actTy teC HC extC tdC mAct hPresBC _ hact1 hTcC => ?_
                  sym => fsteps; ftactic =>
                    exact ⟨teC, HC, extC, tdC, ⟨fun h => by
                        obtain ⟨e, he⟩ := hexpB h
                        exact ⟨e, liveExprIn_mono_on hPresBC.2 v2Step
                          (v2_cr_reach_ptr h (fun q => by simp only [b1, bagAdd]; omega)) he⟩,
                      fun h => (hact1 h).2⟩,
                      hleRet hle1B hPresBC.2
                        (fun q => by simp only [Rret, b1, b0, R1, bagAdd]; omega),
                      hKeepStep hKeepB hPresBC, hTcC⟩
              rintro _Jact ⟨actTy, ⟨⟩⟩ mAct
                ⟨teC, HC, extC, tdC, ⟨hexpC, hactC⟩, hle1C, hKeepC, hTcC⟩
              let b3 := bagAdd (v2BagOfOptPtr actTy) b2
              refine wp_join_group (ts := [i32])
                (fun (_, _) mD => StepPost (fun _ => True) b3 mD) ?_ ?_
              rotate_left
              · intro _Jdeq _
                by_cases hall : expTy ≠ 0#64 ∧ red ≠ 0#64 ∧ actTy ≠ 0#64
                · obtain ⟨hexpZ, hredZ, hactZ⟩ := hall
                  obtain ⟨expE, hexpLC⟩ := hexpC hexpZ; obtain ⟨actE, hactLC⟩ := hactC hactZ
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_st_tc_is_def_eq_step hDeq hTcC hactLC
                      (v2_cr_reach_ptr hactZ (fun q => by simp only [bagAdd]; omega)) hexpLC
                      (v2_cr_reach_ptr hexpZ (fun q => by simp only [b2, b1, bagAdd]; omega))
                      fun eqR teD HD extD tdD mD hPresCD _ hTcD => ?_
                    have hD : StepPost (fun _ => True) b3 mD :=
                      ⟨teD, HD, extD, tdD, trivial,
                        hleRet hle1C hPresCD.2
                          (fun q => by simp only [Rret, b2, b1, b0, R1, bagAdd]; omega),
                        hKeepStep hKeepC hPresCD, hTcD⟩
                    obtain ⟨_, hmD_te⟩ := (v2_cr_frame_cells hTcD).2.2.1
                    by_cases hteDZ : teD = 0#32
                    · subst hteDZ
                      by_cases heqZ : eqR = 0#32
                      · subst heqZ; sym => fsteps
                      · sym => fsteps
                    · sym => fsteps
                · have hC : StepPost (fun _ => True) b3 mAct :=
                    ⟨teC, HC, extC, tdC, trivial, hle1C, hKeepC, hTcC⟩
                  obtain ⟨_, hmC_te⟩ := (v2_cr_frame_cells hTcC).2.2.1
                  by_cases hexpZ : expTy = 0#64
                  · subst hexpZ; sym => fsteps
                  by_cases hredZ : red = 0#64
                  · subst hredZ; sym => fsteps
                  have hactZ : actTy = 0#64 := by
                    by_cases h : actTy = 0#64; exact h; exact absurd ⟨hexpZ, hredZ, h⟩ hall
                  subst hactZ; sym => fsteps
              rintro _Jdeq ⟨_rcE, ⟨⟩⟩ mD ⟨teD, HD, extD, tdD, _, hle1D, hKeepD, hTcD⟩
              refine wp_join_group (ts := []) (fun _ m1d => DecPost teD extD tdD b2 m1d) ?_ ?_
              rotate_left
              · intro _Jd1 _
                by_cases hactZ : actTy = 0#64
                · subst hactZ; sym => fsteps; ftactic => exact ⟨HD, hle1D, v2_cr_unbag_zero hTcD⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hactZ hTcD fun _ H1d m1d hleD1d hTc1d => ?_
                  sym => fsteps; ftactic => exact ⟨H1d, hleRet hle1D hleD1d
                    (fun q => by simp only [Rret, b2, b1, b0, R1, bagAdd]; omega), hTc1d⟩
              rintro _Jd1 _ m1d ⟨H1d, hle11d, hTc1d⟩
              refine wp_join_group (ts := []) (fun _ m2d => DecPost teD extD tdD b1 m2d) ?_ ?_
              rotate_left
              · intro _Jd2 _
                by_cases hredZ : red = 0#64
                · subst hredZ; sym => fsteps; ftactic => exact ⟨H1d, hle11d, v2_cr_unbag_zero hTc1d⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hredZ hTc1d fun _ H2d m2d hle12d hTc2d => ?_
                  sym => fsteps; ftactic => exact ⟨H2d, hleRet hle11d hle12d
                    (fun q => by simp only [Rret, b1, b0, R1, bagAdd]; omega), hTc2d⟩
              rintro _Jd2 _ m2d ⟨H2d, hle12d, hTc2d⟩
              refine wp_join_group (ts := []) (fun _ m3d => DecPost teD extD tdD b0 m3d) ?_ ?_
              rotate_left
              · intro _Jd3 _
                by_cases hexpZ : expTy = 0#64
                · subst hexpZ; sym => fsteps; ftactic => exact ⟨H2d, hle12d, v2_cr_unbag_zero hTc2d⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hexpZ hTc2d fun _ H3d m3d hle23d hTc3d => ?_
                  sym => fsteps; ftactic => exact ⟨H3d, hleRet hle12d hle23d
                    (fun q => by simp only [Rret, b0, R1, bagAdd]; omega), hTc3d⟩
              rintro _Jd3 _ m3d ⟨H3d, hle13d, hTc3d⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hlhsZ hTc3d fun _ H4d m4d hle34d hTc4d => ?_
                sym => fsteps; ftactic => exact ⟨teD, H4d, extD, tdD,
                  hleRet hle13d hle34d (fun q => by simp only [Rret, R1, bagAdd]; omega),
                  hKeepD, hTc4d⟩

theorem v2_cr_ctor_post_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recCi recLps recLvls rp0 rp1 rp2
      recPre cs tlP cnstr cnm cur0 cur1 nbu1 i1 lh1 ln1 ng1 : BitVec 64}
    {tmpErr0 isK hasLE rc1 te1 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes
      ta1 ti1 bu1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {indNm _pfxNm : LkName} {indConstE : LkExpr} {lvlUs : List LkLevel}
    {c0 : LkConstructor} {restC : List LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Lcs : Cont [i32, i64]} {Jcs : Cont []} {Jbu : Cont [i32, i64, i64, i64]} {m1 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hDeq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hTiNe : st + 2352#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hmin0 : minors.length = 64)
    (hti0 : ti0.length = 16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64)
    (huv0 : uv0.length = 64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hidx0 : indices.length = 16) (hadd0 : added.length = 68) (hrul0 : rulesArr.length = 64)
    (hta1 : ta1.length = 32) (hti1 : ti1.length = 16) (hbu1 : bu1.length = 64)
    (hnbuLe : nbu1.toNat ≤ 64) (hrestCLen : restC.length < 64)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + (64 - restC.length) * 64)
    (hArRest : ∀ c ∈ restC, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hrc1Ok : rc1 = 0#32 → cur1 ≠ 0#64 ∧ ∃ cur1E, LiveExprIn H1 cur1 cur1E)
    (hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid))
    (hcsCons1 : LkTwoZoneCtor H1 LkPersistMap.empty cs 1 [cnstr, tlP] [])
    (htlL1 : LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      restC tlP)
    (hcsR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hcnm1 : LiveNameIn H1 cnm c0.name)
    (hcnmR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnm)
    (hrecPreNe : recPre ≠ 0#64) (hrecPreL1 : ∃ rpE, LiveExprIn H1 recPre rpE)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      levels)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest))))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti1 ui0 bu1 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m1)
    (ihCs : ∀ s m, s.2.2.1.length < restC.length + 1 → True →
      (v2CrLoopInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre tmpErr0
        isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes H0 ext0
        ed0 rest F s ⋆ emp) m → Lcs (s.1, s.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CrCtorPostExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh ln cur0
        cur1 nbu1 i1 rc1 Lcs Jcs Jbu) m1 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
    (bagAdd (v2BagOfOptPtr recPre) Rkeep))
  have hle01_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H1 :=
    hle01.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
  have hTc1_r : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1 R1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti1 ui0 bu1 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m1 :=
    v2_pos_tcPre_rebag (fun q => by simp only [R1, Rkeep, bagAdd]; omega) hTc1
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32])
    (fun (rcVa, _) mVa => ∃ (taVa tiVa : List (BitVec 64)),
      taVa.length = 32 ∧ tiVa.length = 16 ∧
      (rcVa = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < tiVa.length),
        ∃ ie, LiveExprIn H1 (tiVa[k]'hkl) ie ∧
          HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1))))
            (tiVa[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1 R1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) mVa)
    (fun Jva (rcVa, ()) mVa ⟨taVa, tiVa, htaVa, htiVa, htiLive, hTcVa⟩ => by
      exact v2_cr_ctor_lhs_wp (Q := Q) (c0 := c0) (recCi := recCi) (recLps := recLps)
        (recLvls := recLvls) (rp0 := rp0) (rp1 := rp1) (rp2 := rp2) (cur0 := cur0) (i1 := i1)
        (rc1 := rc1) (Lcs := Lcs) (Jcs := Jcs) (Jbu := Jbu) (Jva := Jva)
        hDec hInc hDecArr hMkAppN hMkConst hMkApp hGet hInfer hWhnf hDeq hnpLe hniLe hpL hta0 hmin0
        hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0 htaVa htiVa hbu1 hnbuLe hrestCLen hng1Le
        hArRest hbuLive1 hcsCons1 htlL1 hcsR1 hcnm1 hcnmR1 hrecPreNe hrecPreL1 hLvls0 hLvlDb
        hLvlsR0 hPar0 hSaved1 hle01 hKeep1 htiLive hTcVa ihCs)
    (fun _Jva _ => by
      by_cases hrc10 : rc1 = 0#32
      · subst hrc10
        obtain ⟨hcur1Ne, cur1E, hcur1E⟩ := hrc1Ok rfl
        have hIndC1 := liveExprIn_mono_on hle01_k v2Step hIndCR0 hIndC0
        have hIndCR1 := v2RMono hle01_k hIndCR0
        have hIndNm1 := liveNameIn_mono_on hle01_k v2Step hIndNmR0 hIndNm0
        have hIndNmR1 := v2RMono hle01_k hIndNmR0
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_valid_app_out_step (outInit := ti1)
            (Frest := cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
              cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
              array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui0 ⋆
              array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv0 ⋆
              array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
              v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd indices
                added rulesArr F)
            hValApp hTiNe hnpLe hniLe hpL hta1 (by omega) (by omega) hTc1_r hcur1E
            (TwoZoneReach.root (by
              simp only [rcSupp, R1, Rkeep, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcur1Ne];
              simp only [bagSingle, ↓reduceIte]; omega))
            hIndC1 (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hIndCR1)
            hIndNm1 (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hIndNmR1)
            (fun k hk hkl => by
              obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
              exact ⟨.fvar fid, liveExprIn_mono_on hle01_k v2Step hfkR hfk,
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega)
                  (v2RMono hle01_k hfkR)⟩)
            (fun mx => by unfold v2RecBuildExtraMem; constructor <;> (intro h; fperm h))
            fun vid taVa tiVa mVa htaVa htiVa htiLive hmVa => ?_
          have hTcVa := v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (e2 := te1)
            (ng2 := ng1) (tf2 := tmpFv) (mC2 := mC) (nMin2 := nMin) (nIdx2 := nIdxInit)
            (mMaj2 := mMaj) (nAdd2 := nAdd) (ta2 := taVa) (ti2 := tiVa) (ui2 := ui0)
            (bu2 := bu1) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0) (min2 := minors)
            (idx2 := indices) (add2 := added) (rul2 := rulesArr)
            (by omega) rfl (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
            hTc1_r hTc1_r.2.2.2.2.2.2.2.1 hTc1_r.2.2.2.2.2.2.2.2.1
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmVa ⊢;
              unfold v2RecBuildExtraMem; fperm hmVa)
          by_cases hvid1 : vid = 1#32
          · subst hvid1; sym => fsteps; ftactic => exact ⟨taVa, tiVa, htaVa, htiVa.trans hti1,
              fun _ => htiLive rfl, hTcVa⟩
          · by_cases hvid2 : vid = 2#32
            · subst hvid2; sym => fsteps; ftactic => exact ⟨taVa, tiVa, htaVa, htiVa.trans hti1,
                (fun h => by cases h), hTcVa⟩
            · sym => fsteps; ftactic => exact ⟨taVa, tiVa, htaVa, htiVa.trans hti1, (fun h => by
                cases h), hTcVa⟩
      · sym => fsteps; ftactic => exact ⟨ta1, ti1, hta1, hti1, fun h => absurd h hrc10, hTc1_r⟩)



end

#assert_std3 lkV2IndCheckRecSpec
#assert_std3 v2CrLoopGroupExpr
#assert_std3 v2CrCtorPostExpr
#assert_std3 v2CrCtorLhsExpr
#assert_std3 v2CrCtorCleanupExpr
#assert_std3 v2CrBuLoopExpr
#assert_std3 v2CrLoopInv
#assert_std3 v2_cr_cinfo_fields
#assert_std3 v2_cr_ctor_post_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRecBase
