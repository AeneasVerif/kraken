/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinor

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
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase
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
    throwError "SingleFile.UnivV2SimpleIndSafeBuildMinor leaked arch imports: {arch.toList}"


private def v2BmUxsExit (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL : BitVec 64)
    (tmpErr0 : BitVec 32) (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL
    lctxNodes lctxNL : List (BitVec 64)) (_H0 HL : LkHeapMap) (ext0 : AllocMap)
    (ed0 : LkDecodeEnvData) (rest : Bag) (F : Mem 64 → Prop) :
    Tup Val [i32, i64, i64] → Mem 64 → Prop :=
  fun (rcX, uTyX, nxsX, _) mX =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr
      cur1)
      (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
    ∃ (lhX lnX ngX : BitVec 64) (teX : BitVec 32) (taX xsX lctxNX : List (BitVec 64))
      (HX : LkHeapMap) (extX : AllocMap) (tdX : LkDecodeTcStateData),
      taX.length = 32 ∧ xsX.length = 32 ∧ nxsX.toNat ≤ 32 ∧
      ngX.toNat ≤ ngL.toNat + 32 ∧
      (rcX = 0#32 → uTyX ≠ 0#64 ∧ ∃ uTyE, LiveExprIn HX uTyX uTyE) ∧
      (∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
        ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid)) ∧
      LiveLctxChainMemSafe HX lctxNL xsH ∧ LiveLctxChainMemSafe HX lctxNodes lh ∧
      LkHeapLeOn (HeapReach HL (rcSupp Riter)) HL HX ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
        q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiL bu1 uv1 vvL xsX F)) mX

private def v2BmUxsInv (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL : BitVec 64)
    (tmpErr0 : BitVec 32) (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL
    lctxNodes lctxNL : List (BitVec 64)) (_H0 HL : LkHeapMap) (ext0 : AllocMap)
    (ed0 : LkDecodeEnvData) (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData) → Mem 64 → Prop :=
  fun ⟨rcX, uTyX, nxsX, lhX, lnX, ngX, teX, taX, xsX, lctxNX, HX, extX, tdX⟩ mX =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr
      cur1)
      (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
    taX.length = 32 ∧ xsX.length = 32 ∧ nxsX.toNat ≤ 32 ∧
    ngX.toNat ≤ ngL.toNat + nxsX.toNat ∧
    (rcX = 0#32 → uTyX ≠ 0#64 ∧ ∃ uTyE, LiveExprIn HX uTyX uTyE) ∧
    (∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid)) ∧
    LiveLctxChainMemSafe HX lctxNL xsH ∧ LiveLctxChainMemSafe HX lctxNodes lh ∧
    LkHeapLeOn (HeapReach HL (rcSupp Riter)) HL HX ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extX q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices params taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiL bu1 uv1 vvL xsX F)) mX

private def v2BmUxsStepExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa rcCa : BitVec 32) (cApp nv ui uI uTy0 xsH xsNum uTyX nxsX : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (Jva : Cont [i32]) (Jca : Cont [i32, i64])
    (J2 L2 : Cont [i64, i32, i64]) (Jxs : Cont [i32, i64, i64]) (Lx : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  v2BmUxsExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI uTy0
    xsH xsNum J1 Jva Jca J2 L2
    |> v2KGrpE (ts := [i32, i64, i64]) Jxs
    |> v2KGrpB0 (ts := [i64, i64]) Lx (uTyX, nxsX, ())
    |> v2KCall (bs := [i32]) (7#32, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE

private theorem v2_bm_u_xs_step_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nv ui uI uTy0 xsH xsNum ngL
      uTyX nxsX lhX lnX ngX : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa teX : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes taX tiL uiL vvL xsX
      lctxNL lctxNX : List (BitVec 64)}
    {H0 HL HX : LkHeapMap} {ext0 extX : AllocMap} {ed0 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData} {pfxNm un : LkName} {dom body : LkExpr} {bi : LkBinderInfo}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {J2 L2 : Cont [i64, i32, i64]} {Jxs : Cont [i32, i64, i64]} {Lx : Cont [i64, i64]}
    {mX : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64)
    (hta0 : ta0.length = 32) (hti0 : ti0.length = 16) (hui0 : ui0.length = 16)
    (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length =
      32)
    (htaX : taX.length = 32) (htiL : tiL.length = 16) (huiL : uiL.length = 16)
    (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64) (hvvL : vvL.length = 64)
    (hxsXL : xsX.length = 32)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (huiLt : ui.toNat < nu1.toNat) (hnxsLt : nxsX.toNat < 32)
    (hngLLe : ngL.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40)
    (hngXLe : ngX.toNat ≤ ngL.toNat + nxsX.toNat)
    (huTyNe : uTyX ≠ 0#64) (huTyE : LiveExprIn HX uTyX (.forallE un dom body bi))
    (hxsLive : ∀ k (_hk : k < nxsX.toNat) (hkl : k < xsX.length),
      ∃ fid, LiveExprIn HX (xsX[k]'hkl) (.fvar fid))
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hSXX : LiveLctxChainMemSafe HX lctxNL xsH) (hSLX : LiveLctxChainMemSafe HX lctxNodes lh)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HL)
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
    (hJxs : ∀ v m, v2BmUxsExit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL tmpErr0 params ta0 minors ti0
      ui0 bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL lctxNodes lctxNL H0 HL ext0 ed0 rest F v m → Jxs v m)
    (ihX : ∀ s m, 32 - s.2.2.1.toNat < 32 - nxsX.toNat → s.1 = 0#32 →
      (v2BmUxsInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL tmpErr0 params ta0 minors ti0 ui0
        bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL lctxNodes lctxNL H0 HL ext0 ed0 rest F s ⋆ emp) m →
      Lx (s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmUxsStepExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui
        uI uTy0 xsH xsNum uTyX nxsX J1 Jva Jca J2 L2 Jxs Lx) mX := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
  have hJxs_b : Unit → _ := fun () => hJxs; clear hJxs
  have ihX_b : Unit → _ := fun () => ihX; clear ihX
  have hle0X : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HX :=
    lkHeapLeOn_reach_trans hle0L (hleLX.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
  have hpfxX := liveNameIn_mono_on hle0X v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, Rkeep, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)]; simp only [bagSingle, ↓reduceIte]
      omega)) hPfx0
  have hTcX_m := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
    (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
      (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp)
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) rest)))))))))
    (fun q => by simp only [bagAdd]; omega) hTcX
  conv => arg 4; whnf
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfxX huTyE
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTyNe]
      simp only [bagSingle, ↓reduceIte]; omega))
    hTcX_m fun xfv H1 lh1 ln1 ng1 lctxN1 m1 hleX1 hng1 hxfv0 hxfvOk hTc1 => ?_
  have hng1Le : ng1.toNat ≤ ngL.toNat + nxsX.toNat + 1 := by
    rcases hng1 with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
  have hleX1_it : LkHeapLeOn (HeapReach HX (rcSupp Riter)) HX H1 :=
    hleX1.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp
  have hleL1 := lkHeapLeOn_reach_trans hleLX hleX1_it
  have hSX1 := v2_ct_lctx_mono_bag hleX1_it (fun q => by simp only [Riter, bagAdd]; omega) hSXX
  have hSL1 := v2_ct_lctx_mono_bag (R := Rkeep) (hleX1_it.anti fun p hp =>
    heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
    (fun q => by simp only [Rkeep, bagAdd]; omega) hSLX
  by_cases hxfvZ : xfv = 0#64
  · subst hxfvZ
    have hTc1_r := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTyX)
      (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX) Riter))
      (fun q => by simp [Riter, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]; omega) hTc1
    sym => fsteps; ftactic =>
      exact hJxs_b () (15#32, uTyX, nxsX, ()) m1
        ⟨lh1, ln1, ng1, teX, taX, xsX, lctxN1, H1, extX, tdX,
          htaX, hxsXL, by omega, by omega, (fun h => by cases h),
          fun k hk hkl => by
            obtain ⟨fid, hfk⟩ := hxsLive k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            exact ⟨fid, liveExprIn_mono_on hleX1 v2Step (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd]; omega)) hfk⟩,
          hSX1, hSL1, hleL1, hKeepX, hTc1_r⟩
  · obtain ⟨fidX, hxfvE1, _, _⟩ := hxfvOk hxfvZ
    have hnxs1 : (nxsX + 1#64).toNat = nxsX.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hnxsDiv : (nxsX * 8#64).toNat / 8 = nxsX.toNat := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
    have hm1_xs : (array64 (st + 4144#64) xsX ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty extX ⋆ cell64 st rt ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) teX ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
         cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
         array64 (st + 2096#64) taX ⋆ cell64 (st + 96#64) levels ⋆
         cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
         cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
         array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiL ⋆
         array64 (st + 2480#64) uiL ⋆ array64 (st + 2608#64) bu1 ⋆
         array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vvL ⋆
         tdX.mem (H1, extX) stRaw rt pool envRaw ⋆ ed0.mem (H1, extX) envRaw ⋆ F)) m1 := by
      have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; fperm hm
    sym => fsteps; ftactic =>
      rename_i m1s pk hpk _ hm1s
      rw [hnxsDiv] at hpk; subst hpk
      let xsN := xsX.set nxsX.toNat xfv
      have hxsNL : xsN.length = 32 := by simp [xsN, hxsXL]
      have hInv1s : v2HeapInv H1 (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix (nxsX +
            1#64).toNat xsN) Riter))))) := by
        have hEq : bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr xfv) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nxsX.toNat xsX)
                (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp)
                  (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
                    (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                      (bagAdd (v2BagOfOptPtr lh) rest)))))))))))) =
            bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix (nxsX +
                1#64).toNat xsN) Riter)))) := by
          funext q
          have hSet := v2_bagOfArrPrefix_set_append (n := nxsX.toNat) (arr := xsX) (x := xfv) (by
            omega) q
          rw [hnxs1]; simp only [xsN, Riter, Rkeep, bagAdd] at hSet ⊢; omega
        exact hEq ▸ hTc1.2.2.2.2.2.2.2.2.1
      have hTc1s := v2_rec_build_tcPre_upd (lh2 := lh1) (ln2 := ln1) (e2 := teX)
        (ng2 := ng1) (tf2 := tmpFv) (ta2 := taX) (ti2 := tiL) (ui2 := uiL)
        (bu2 := bu1) (uv2 := uv1) (vv2 := vvL) (xs2 := xsN)
        rfl rfl rfl rfl rfl rfl (by omega) hTc1 hTc1.2.2.2.2.2.2.2.1 hInv1s
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm1s)
      have hxsLive1 : ∀ k (_hk : k < (nxsX + 1#64).toNat) (hkl : k < xsN.length),
          ∃ fid, LiveExprIn H1 (xsN[k]'hkl) (.fvar fid) := by
        intro k hk hkl
        by_cases hke : k = nxsX.toNat
        · subst hke; simp only [xsN, List.getElem_set_self]; exact ⟨fidX, hxfvE1⟩
        · rw [List.getElem_set_ne (by omega)]
          obtain ⟨fid, hfk⟩ := hxsLive k (by rw [hnxs1] at hk; omega) (by omega)
          have hne := (v2_pos_expr_info (rt := rt) hfk).1
          have hin := v2_rec_arr_in_bag (n := nxsX.toNat) (by rw [hnxs1] at hk; omega) (by
            omega) hne
          exact ⟨fid, liveExprIn_mono_on hleX1 v2Step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd]; omega)) hfk⟩
      have huTy1 := liveExprIn_mono_on hleX1 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTyNe]
          simp only [bagSingle, ↓reduceIte]; omega)) huTyE
      have hLh1 : LkLiveHeapInv rt H1 m1s :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTc1s.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty extX ⋆ _) m1s)
            hTc1s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      obtain ⟨bP1, hbE1, hedB1, hGetB1⟩ := v2_pos_forall_body_get (rt := rt) huTy1
      have hxfvIn1 : 0 < v2BagOfArrPrefix (nxsX + 1#64).toNat xsN xfv := by
        have h := v2_rec_arr_in_bag (n := (nxsX + 1#64).toNat) (j := nxsX.toNat) (xs := xsN)
          (by rw [hnxs1]; omega) (by omega) (by simp [xsN, hxfvZ])
        rwa [show xsN[nxsX.toNat]'(by omega) = xfv from List.getElem_set_self (by omega)] at h
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetB1 m1s hLh1 _ _ ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inst1_step hInst hbE1
        (TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTyNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hedB1)
        hxfvE1 (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
        hTc1s fun inst H2 m2 hle12 hinstE hTc2 => ?_
      have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTyX)
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfArrPrefix (nxsX + 1#64).toNat xsN) Riter)))
        (fun q => by simp only [bagAdd]; omega) hTc2
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_dec_extra_step hDec huTyNe hTc2_d fun _ H3 m3 hle23 hTc3 => ?_
        have hle13_xs : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfArrPrefix (nxsX +
          1#64).toNat xsN) Riter))) H1 H3 :=
          lkHeapLeOn_reach_trans (hle12.anti fun _ _ => trivial)
            (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        have hleL3 := lkHeapLeOn_reach_trans hleL1 (hle13_xs.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
        have hSX3 := v2_ct_lctx_mono_bag (hle13_xs.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun q => by simp only [Riter, bagAdd]; omega) hSX1
        have hSL3 := v2_ct_lctx_mono_bag (R := Rkeep) (hle13_xs.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
          (fun q => by simp only [Rkeep, bagAdd]; omega) hSL1
        have hxsLive3 : ∀ k (_hk : k < (nxsX + 1#64).toNat) (hkl : k < xsN.length),
            ∃ fid, LiveExprIn H3 (xsN[k]'hkl) (.fvar fid) := by
          intro k hk hkl
          obtain ⟨fid, hfk⟩ := hxsLive1 k hk hkl
          have hne := (v2_pos_expr_info (rt := rt) hfk).1
          have hin := v2_rec_arr_in_bag hk hkl hne
          exact ⟨fid, liveExprIn_mono_on hle13_xs v2Step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd]; omega)) hfk⟩
        by_cases hinstZ : inst = 0#64
        · subst hinstZ; sym => fsteps; ftactic =>
            exact hJxs_b () (15#32, 0#64, nxsX + 1#64, ()) m3
              ⟨lh1, ln1, ng1, teX, taX, xsN, lctxN1, H3, extX, tdX,
                htaX, hxsNL, by rw [hnxs1]; omega, by omega,
                (fun h => by cases h), hxsLive3, hSX3, hSL3, hleL3, hKeepX, hTc3⟩
        · have hinstE3 := liveExprIn_mono_on hle23 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinstZ]
              simp only [bagSingle, ↓reduceIte]; omega)) (hinstE hinstZ)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_whnf_step hWhnf hTc3 hinstE3
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinstZ]
                simp only [bagSingle, ↓reduceIte]; omega))
              fun uTyN te4 H4 ext4 td4 m4 hPres34 hu0 hu1 hTc4 => ?_
            have hKeep4 := v2_rec_build_pres_extKeep (by omega) (by omega) (by omega) (by omega) (by
              omega) (by omega) (by omega) hKeepX hPres34
            have hle34_xs : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfArrPrefix (nxsX +
              1#64).toNat xsN) Riter))) H3 H4 :=
              hPres34.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
            have hTc4_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
              (bagAdd (v2BagOfOptPtr uTyN) (bagAdd (v2BagOfArrPrefix (nxsX +
                1#64).toNat xsN) Riter)))
              (fun q => by simp only [bagAdd]; omega) hTc4
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_dec_extra_step hDec hinstZ hTc4_d fun _ H5 m5 hle45 hTc5 => ?_
              have hle35_xs : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfArrPrefix (nxsX +
                1#64).toNat xsN) Riter))) H3 H5 :=
                lkHeapLeOn_reach_trans hle34_xs
                  (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              have hleL5 := lkHeapLeOn_reach_trans hleL3 (hle35_xs.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
              have hSX5 := v2_ct_lctx_mono_bag (hle35_xs.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (fun q => by simp only [Riter, bagAdd]; omega) hSX3
              have hSL5 := v2_ct_lctx_mono_bag (R := Rkeep) (hle35_xs.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Riter, Rkeep, bagAdd] at hq ⊢; omega) hp)
                (fun q => by simp only [Rkeep, bagAdd]; omega) hSL3
              have hxsLive5 : ∀ k (_hk : k < (nxsX + 1#64).toNat) (hkl : k < xsN.length),
                  ∃ fid, LiveExprIn H5 (xsN[k]'hkl) (.fvar fid) := by
                intro k hk hkl
                obtain ⟨fid, hfk⟩ := hxsLive3 k hk hkl
                have hne := (v2_pos_expr_info (rt := rt) hfk).1
                have hin := v2_rec_arr_in_bag hk hkl hne
                exact ⟨fid, liveExprIn_mono_on hle35_xs v2Step (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd]; omega)) hfk⟩
              by_cases huN0 : uTyN = 0#64
              · subst huN0
                have hte4Ne := hu0 rfl
                have hm5_te : ∃ R, (cell (t := i32) (st + 164#64) te4 ⋆ R) m5 := by
                  have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem
                    v2IndTcOuterMem at hm; exact ⟨_, by fperm hm⟩
                obtain ⟨_, hm5_te⟩ := hm5_te
                sym => fsteps; ftactic =>
                  exact hJxs_b () (te4, 0#64, nxsX + 1#64, ()) m5
                    ⟨lh1, ln1, ng1, te4, taX, xsN, lctxN1, H5, ext4, td4,
                      htaX, hxsNL, by rw [hnxs1]; omega, by omega,
                      fun h => absurd h hte4Ne, hxsLive5, hSX5, hSL5, hleL5, hKeep4, hTc5⟩
              · obtain ⟨_, uNE, huNE4⟩ := hu1 huN0
                have huNE5 := liveExprIn_mono_on hle45 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huN0]
                    simp only [bagSingle, ↓reduceIte]; omega)) huNE4
                sym => fsteps; ftactic =>
                  exact ihX_b () (0#32, uTyN, nxsX + 1#64, lh1, ln1, ng1, te4, taX, xsN, lctxN1, H5,
                    ext4, td4) m5
                    (by dsimp only; rw [hnxs1]; omega) rfl
                    (by
                      rw [sep_emp]
                      exact ⟨htaX, hxsNL, by rw [hnxs1]; omega, by rw [hnxs1]; omega,
                        fun _ => ⟨huN0, uNE, huNE5⟩, hxsLive5, hSX5, hSL5, hleL5, hKeep4, hTc5⟩)

private theorem v2_bm_u_xs_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp nv ui uI uTy0 xsH xsNum
      ngL : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa teL : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes taL tiL uiL vvL xsL
      lctxNL : List (BitVec 64)}
    {H0 HL : LkHeapMap} {ext0 extL : AllocMap} {ed0 : LkDecodeEnvData}
    {tdL : LkDecodeTcStateData}
    {indNm pfxNm mCFid huIFid : LkName} {indConstE uTy0E : LkExpr} {ihBs : List UInt8}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {J2 L2 : Cont [i64, i32, i64]} {mL : Mem 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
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
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hti0 : ti0.length =
      16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length =
      64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (htaL : taL.length = 32) (htiL : tiL.length = 16)
    (huiL : uiL.length = 16) (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64)
    (hvvL : vvL.length = 64) (hxsLL : xsL.length = 32)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (huiLt : ui.toNat < nu1.toNat) (hnvLe : nv.toNat ≤ ui.toNat)
    (hngLLe : ngL.toNat ≤ ngIdx0.toNat + 16500 + ui.toNat * 40)
    (hcAppNe : cApp ≠ 0#64) (hcAppL : ∃ cAppE, LiveExprIn HL cApp cAppE)
    (hbuLiveL : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn HL (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HL lctxNL fid)
    (hvvLiveL : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
      ∃ fid, LiveExprIn HL (vvL[k]'hkl) (.fvar fid))
    (huIL : LiveExprIn HL uI (.fvar huIFid))
    (huIMem : v2FvarInLctx HL lctxNL huIFid)
    (huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 uI)
    (huTy0Ne : uTy0 ≠ 0#64) (huTy0E : LiveExprIn HL uTy0 uTy0E)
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
    (hKeepL : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extL q = some c)
    (hTcL : v2IndTcPre st rt pool envRaw stRaw xsH xsNum teL HL extL ed0 tdL lctxNL
      (bagAdd (v2BagOfOptPtr uTy0) (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp)
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nv.toNat vvL)
          (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngL nindices params taL
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiL uiL bu1 uv1 vvL xsL F)) mL)
    (hJ2 : ∀ v m, v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F v m → J2 v m)
    (ih2 : ∀ s m, nu1.toNat - s.2.2.1.toNat < nu1.toNat - ui.toNat → True →
      v2BmLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
        levels recNm mC nMin tmpFv cur1 nbu1 nu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
        vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F s m → L2 (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmUxsExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp nv ui uI
        uTy0 xsH xsNum J1 Jva Jca J2 L2) mL := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
    (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep))))
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32, i64, i64])
    (v2BmUxsExit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL tmpErr0 params ta0 minors ti0 ui0
      bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL lctxNodes lctxNL H0 HL ext0 ed0 rest F)
    (fun Jxs (rcX, uTyX, nxsX, ()) mX
        ⟨lhX, lnX, ngX, teX, taX, xsX, lctxNX, HX, extX, tdX,
          htaX, hxsXL, hnxsLe, hngXLe, hrcXOk, hxsLive, hSXX, hSLX, hleLX, hKeepX, hTcX⟩ => by
      exact v2_bm_u_vi_wp (Q := Q) (ihBs := ihBs) (cnstr := cnstr) (cnmP := cnmP)
        (cur0 := cur0) (i1 := i1) (rc1 := rc1) (rcVa := rcVa) (rcCa := rcCa)
        (uTy0 := uTy0) (xsNum := xsNum) (J1 := J1) (Jva := Jva) (Jca := Jca)
        (J2 := J2) (L2 := L2) (Jxs := Jxs)
        hDec hInc hDecArr hValApp hMkAppN hMkApp hMkPi hGet hFindD hUserNm hAppAft hMkCd
        hNgNe hUiNe hnpLe hniLe hpL htaX htiL huiL hbu1L huv1L hvvL hxsXL hNgBud hnbuLe hnuLe
        huiLt hnvLe hnxsLe (by omega) hcAppNe hcAppL hbuLiveL hvvLiveL huIFid huIL huIMem huInBu
        hih0 hihR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hmC0 hmCR0 hPar0 hPfx0 hXsLctx hSavedL hle0L
        hrcXOk hxsLive hSXX hSLX hleLX hKeepX hTcX hJ2 ih2)
    (fun Jxs hJxs => by
      refine wp_while_record (Γ := Γ) (ts := [i64, i64])
        (fun s => (s.2.1, s.2.2.1, ()))
        (fun s => 32 - s.2.2.1.toNat) (fun s => s.1 = 0#32)
        (v2BmUxsInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
          levels recNm mC nMin tmpFv cur1 nbu1 cApp nv xsH ngL tmpErr0 params ta0 minors ti0 ui0
          bu0 uv0 vv0 xs0 tiL uiL bu1 uv1 vvL lctxNodes lctxNL H0 HL ext0 ed0 rest F) emp
        (fun _L hL => by
          sym => fsteps; ftactic =>
          exact hL (0#32, uTy0, 0#64, xsH, xsNum, ngL, teL, taL, xsL, lctxNL, HL, extL, tdL) mL
            rfl
            (by rw [sep_emp]
                exact ⟨htaL, hxsLL, by decide, by simp, fun _ => ⟨huTy0Ne, uTy0E, huTy0E⟩,
                  fun _ hk _ => by simp at hk, hXsLctx, hSavedL, LkHeapLeOn.refl _ HL, hKeepL,
                  v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfArrPrefix, bagEmpty]) hTcL⟩))
        (fun Lx ⟨rcX, uTyX, nxsX, lhX, lnX, ngX, teX, taX, xsX, lctxNX, HX, extX,
          tdX⟩ mX hrcZ hInvX ihX => by
          dsimp only at hrcZ; subst hrcZ
          rw [sep_emp] at hInvX
          obtain ⟨htaX, hxsXL, hnxsLe, hngXLe, hrcXOk, hxsLive, hSXX, hSLX, hleLX, hKeepX, hTcX⟩ :=
            hInvX
          have hJxs_b : Unit → _ := fun () => hJxs; clear hJxs
          have ihX_b : Unit → _ := fun () => ihX; clear ihX
          obtain ⟨huTyNe, uTyE, huTyE⟩ := hrcXOk rfl
          obtain ⟨_, _, tag, _, hTagSpec, _, hForall⟩ := v2_pos_expr_info (rt := rt) huTyE
          have hLhX : LkLiveHeapInv rt HX mX :=
            lkTwoZoneExt_to_liveHeapInv (by have hm := hTcX.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
              (LkTwoZoneExtInv rt HX LkPersistMap.empty extX ⋆
                _) mX) hTcX.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine hTagSpec mX hLhX _ _ ?_
            by_cases htag7 : BitVec.ofNat 32 tag = 7#32
            · have htag7N : tag = 7 := by
                have h := congrArg BitVec.toNat htag7; simp at h; omega
              obtain ⟨un, dom, body, bi, _, _, _, hEqE, _, _, _, _, _, _, _, _⟩ := hForall htag7N
              rw [htag7]
              by_cases hge32 : nxsX.toNat ≥ 32
              · have hgeB : (32#64 ≤ nxsX) = true := by simp [BitVec.le_def]; omega
                sym => fsteps; ftactic =>
                  exact hJxs_b () (13#32, uTyX, nxsX, ()) mX
                    ⟨lhX, lnX, ngX, teX, taX, xsX, lctxNX, HX, extX, tdX,
                      htaX, hxsXL, hnxsLe, by omega, (fun h => by cases h), hxsLive, hSXX, hSLX,
                      hleLX, hKeepX, hTcX⟩
              · have hltB : (nxsX < 32#64) = true := by simp [BitVec.lt_def]; omega
                sym => fsteps; ftactic =>
                  exact v2_bm_u_xs_step_wp (Q := Q) (uI := uI) (cnstr := cnstr) (ihStr := ihStr)
                    (cnmP := cnmP) (cur0 := cur0) (i1 := i1) (rc1 := rc1) (rcVa := rcVa)
                    (rcCa := rcCa) (uTy0 := uTy0) (xsNum := xsNum) (J1 := J1) (Jva := Jva)
                    (Jca := Jca) (J2 := J2) (L2 := L2) (Jxs := Jxs) (Lx := Lx)
                    hDec hGet hMkLoc hInst hWhnf hNgNe hta0 hti0 hui0 hbu0 huv0 hvv0 hxs0
                    htaX htiL huiL hbu1L huv1L hvvL hxsXL hNgBud hnbuLe hnuLe huiLt (by omega)
                    hngLLe hngXLe huTyNe (hEqE ▸ huTyE) hxsLive hPfx0 hSXX hSLX hle0L hleLX
                    hKeepX hTcX (fun v m hv => hJxs_b () v m hv) (fun s m hlt hP hInv =>
                      ihX_b () s m hlt hP hInv)
            · sym => fsteps; ftactic =>
                exact hJxs_b () (0#32, uTyX, nxsX, ()) mX
                  ⟨lhX, lnX, ngX, teX, taX, xsX, lctxNX, HX, extX, tdX,
                    htaX, hxsXL, hnxsLe, by omega, hrcXOk, hxsLive, hSXX, hSLX, hleLX, hKeepX,
                      hTcX⟩))


private theorem v2_bm_loop2_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 cApp lh1 ln1 ng1 : BitVec 64}
    {tmpErr0 rc1 rcVa rcCa te1 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 ta1 ti1 bu1 uv1 lctxNodes lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {indNm pfxNm mCFid : LkName} {indConstE : LkExpr} {ihBs : List UInt8}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {J2 : Cont [i64, i32, i64]} {m1 : Mem 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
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
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hti0 : ti0.length =
      16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length =
      64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hta1 : ta1.length = 32) (hti1 : ti1.length = 16) (hbu1L : bu1.length =
      64) (huv1L : uv1.length = 64)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + 16500)
    (hrcCaOk : rcCa = 0#32 → cApp ≠ 0#64 ∧ ∃ cAppE, LiveExprIn H1 cApp cAppE)
    (hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid)
    (huvInBu : ∀ k (_hk : k < nu1.toNat) (hkl : k < uv1.length),
      ∃ j, j < nbu1.toNat ∧ ∃ (hjl : j < bu1.length), uv1[k]'hkl = bu1[j]'hjl)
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
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
        (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti1 ui0 bu1 uv1 vv0 xs0 F)) m1)
    (hJ2 : ∀ v m, v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F v m → J2 v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmLoop2Expr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa rcCa cApp
        J1 Jva Jca J2) m1 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_while_record (Γ := Γ) (ts := [i64, i32, i64])
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => nu1.toNat - s.2.2.1.toNat) (fun _ => True)
    (v2BmLoop2Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv cur1 nbu1 nu1 cApp tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
      vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F) emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
      exact hL (0#64, rcCa, 0#64, lh1, ln1, ng1, te1, ta1, ti1, ui0, vv0, xs0, lctxN1, H1, ext1,
        td1) m1
        trivial
        (by rw [sep_emp]
            exact ⟨hta1, hti1, hui0, hvv0, hxs0, by simp, by simp, by
              simp [hng1Le], hrcCaOk, hbuLive1,
              fun _ hk _ => by simp at hk, hSaved1, hle01, hKeep1,
              v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfArrPrefix, bagEmpty]) hTc1⟩))
    (fun L2 ⟨nv, rc, ui, lhL, lnL, ngL, teL, taL, tiL, uiL, vvL, xsL, lctxNL, HL, extL, tdL⟩
        mL _ hInvL ih2 => by
      rw [sep_emp] at hInvL
      obtain ⟨htaL, htiL, huiL, hvvL, hxsLL, huiLe, hnvLe, hngLLe, hrcOk, hbuLiveL, hvvLiveL,
        hSavedL, hle0L, hKeepL, hTcL⟩ := hInvL
      have hJ2_b : Unit → _ := fun () => hJ2; clear hJ2
      by_cases hcond : ui.toNat < nu1.toNat ∧ rc = 0#32
      · obtain ⟨huiLt, rfl⟩ := hcond
        have huiLtB : (ui < nu1) = true := by simp [BitVec.lt_def]; omega
        obtain ⟨hcAppNe, hcAppL⟩ := hrcOk rfl
        have huiDiv : (ui * 8#64).toNat / 8 = ui.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
            omega)]; omega
        have hmL_uv : ∃ R, (array64 (st + 3120#64) uv1 ⋆ R) mL := by
          have hm := hTcL.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm;
            exact ⟨_, by fperm hm⟩
        obtain ⟨_, hmL_uv⟩ := hmL_uv
        sym => fsteps; ftactic =>
          simp only [huiDiv]
          obtain ⟨j, hj, hjl, huvEq⟩ := huvInBu ui.toNat huiLt (by omega)
          obtain ⟨uFid, huIL, huIMem⟩ := hbuLiveL j hj hjl
          rw [← huvEq] at huIL
          have huINe := (v2_pos_expr_info (rt := rt) huIL).1
          have huInBu : 0 < v2BagOfArrPrefix nbu1.toNat bu1 (uv1[ui.toNat]'(by omega)) := by
            rw [huvEq]; exact v2_rec_arr_in_bag hj hjl (by rwa [← huvEq])
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_st_tc_infer_step hInfer hTcL huIL
            (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
            fun uInf te2 H2 ext2 td2 m2 hPresL2 huInf0 huInf1 hTc2 => ?_
          have hKeep2 := v2_rec_build_pres_extKeep (by omega) (by omega) (by omega) (by omega) (by
            omega) (by omega) (by omega) hKeepL hPresL2
          have hleL2 := hPresL2.2
          have hleL2_k : LkHeapLeOn (HeapReach HL (rcSupp Rkeep)) HL H2 :=
            hleL2.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
          have hle02 := lkHeapLeOn_reach_trans hle0L hleL2_k
          have hSaved2 := v2_ct_lctx_mono_bag hleL2_k (fun q => by
            simp only [Rkeep, bagAdd]; omega) hSavedL
          have hbuLive2 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
              ∃ fid, LiveExprIn H2 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxNL fid := by
            intro k hk hkl
            obtain ⟨fid, hfk, hmemk⟩ := hbuLiveL k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            have hLhR : lhL ≠ 1#64 → HeapReach HL (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
              lhL)
                (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                  (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                    Rkeep))))))) lhL := fun _ =>
              TwoZoneReach.root (by
                have hne0 := (v2_pos_lctx_live_info hTcL.2.2.2.2.2.2.2.1).1
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
                simp only [bagSingle, ↓reduceIte]; omega)
            exact ⟨fid, liveExprIn_mono_on hleL2 v2Step (TwoZoneReach.root (by
              simp only [bagAdd]; omega)) hfk,
              v2FvarInLctx_mono hleL2 hTcL.2.2.2.2.2.2.2.1 hLhR hmemk⟩
          have hvvLive2 : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
              ∃ fid, LiveExprIn H2 (vvL[k]'hkl) (.fvar fid) := by
            intro k hk hkl
            obtain ⟨fid, hfk⟩ := hvvLiveL k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            exact ⟨fid, liveExprIn_mono_on hleL2 v2Step (TwoZoneReach.root (by
              simp only [bagAdd]; omega)) hfk⟩
          by_cases huInfZ : uInf = 0#64
          · subst huInfZ
            have hte2Ne := huInf0 rfl
            have hm2_te : ∃ R, (cell (t := i32) (st + 164#64) te2 ⋆ R) m2 := by
              have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm;
                exact ⟨_, by fperm hm⟩
            obtain ⟨_, hm2_te⟩ := hm2_te
            sym => fsteps; ftactic =>
              exact hJ2_b () (nv, te2, ui, ()) m2
                ⟨lhL, lnL, ngL, te2, taL, tiL, uiL, vvL, xsL, lctxNL, H2, ext2, td2,
                  htaL, htiL, huiL, hvvL, hxsLL, by omega, by omega, fun h => absurd h hte2Ne,
                  fun k hk hkl => by obtain ⟨fid, hfk, _⟩ := hbuLive2 k hk hkl; exact ⟨fid, hfk⟩,
                  hvvLive2, hSaved2, hle02, hKeep2,
                  v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc2⟩
          · obtain ⟨_, uInfE, huInfE2⟩ := huInf1 huInfZ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_whnf_step hWhnf hTc2 huInfE2
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huInfZ]
                  simp only [bagSingle, ↓reduceIte]; omega))
                fun uTy0 te3 H3 ext3 td3 m3 hPres23 huTy0_0 huTy0_1 hTc3 => ?_
              have hKeep3 := v2_rec_build_pres_extKeep (by omega) (by omega) (by omega) (by
                omega) (by omega) (by omega) (by omega) hKeep2 hPres23
              have hle23 := hPres23.2
              have hTc3_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uInf)
                (bagAdd (v2BagOfOptPtr uTy0) (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr
                  cur1)
                  (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
                    Rkeep))))))
                (fun q => by simp only [Rkeep, bagAdd]; omega) hTc3
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec huInfZ hTc3_d fun _ H4 m4 hle34 hTc4 => ?_
                have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
                  lhL)
                    (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                      (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat
                        bu1) Rkeep)))))))) H2 H4 :=
                  lkHeapLeOn_reach_trans
                    (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                    (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                have hle24_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H4 :=
                  hle24.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                have hle04 := lkHeapLeOn_reach_trans hle02 hle24_k
                have hSaved4 := v2_ct_lctx_mono_bag hle24_k (fun q => by
                  simp only [Rkeep, bagAdd]; omega) hSaved2
                have hbuLive4 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
                    ∃ fid, LiveExprIn H4 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H4 lctxNL fid := by
                  intro k hk hkl
                  obtain ⟨fid, hfk, hmemk⟩ := hbuLive2 k hk hkl
                  have hne := (v2_pos_expr_info (rt := rt) hfk).1
                  have hin := v2_rec_arr_in_bag hk hkl hne
                  have hLhR2 : lhL ≠ 1#64 → HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd
                    (v2BagOfOptPtr lhL)
                      (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                        (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix nbu1.toNat
                          bu1) Rkeep))))))) lhL := fun _ =>
                    TwoZoneReach.root (by
                      have hne0 := (v2_pos_lctx_live_info hTc2.2.2.2.2.2.2.2.1).1
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
                      simp only [bagSingle, ↓reduceIte]; omega)
                  exact ⟨fid, liveExprIn_mono_on hle24 v2Step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd]; omega)) hfk,
                    v2FvarInLctx_mono hle24 hTc2.2.2.2.2.2.2.2.1 hLhR2 hmemk⟩
                have hvvLive4 : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
                    ∃ fid, LiveExprIn H4 (vvL[k]'hkl) (.fvar fid) := by
                  intro k hk hkl
                  obtain ⟨fid, hfk⟩ := hvvLive2 k hk hkl
                  have hne := (v2_pos_expr_info (rt := rt) hfk).1
                  have hin := v2_rec_arr_in_bag hk hkl hne
                  exact ⟨fid, liveExprIn_mono_on hle24 v2Step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd]; omega)) hfk⟩
                by_cases huTy0Z : uTy0 = 0#64
                · subst huTy0Z
                  have hte3Ne := huTy0_0 rfl
                  have hm4_te : ∃ R, (cell (t := i32) (st + 164#64) te3 ⋆ R) m4 := by
                    have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem
                      v2IndTcOuterMem at hm; exact ⟨_, by fperm hm⟩
                  obtain ⟨_, hm4_te⟩ := hm4_te
                  sym => fsteps; ftactic =>
                    exact hJ2_b () (nv, te3, ui, ()) m4
                      ⟨lhL, lnL, ngL, te3, taL, tiL, uiL, vvL, xsL, lctxNL, H4, ext3, td3,
                        htaL, htiL, huiL, hvvL, hxsLL, by omega, by omega, fun h => absurd h hte3Ne,
                        fun k hk hkl => by
                          obtain ⟨fid, hfk, _⟩ := hbuLive4 k hk hkl; exact ⟨fid, hfk⟩,
                        hvvLive4, hSaved4, hle04, hKeep3,
                        v2_pos_tcPre_rebag (fun q => by
                          simp [Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc4⟩
                · obtain ⟨_, uTy0E, huTy0E3⟩ := huTy0_1 huTy0Z
                  have huTy0E4 := liveExprIn_mono_on hle34 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huTy0Z]
                      simp only [bagSingle, ↓reduceIte]; omega)) huTy0E3
                  have ⟨hLhNe, hLhObj, hLhReach⟩ := v2_pos_lctx_live_info hTc4.2.2.2.2.2.2.2.1
                  have hm4_lh : ∃ R, (cell64 (st + 168#64) lhL ⋆ cell64 (st + 176#64) lnL ⋆
                    R) m4 := by
                    have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
                      simp only [BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩
                  obtain ⟨R4, hm4_lh⟩ := hm4_lh
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hLhNe hTc4 hLhObj
                      (by rcases hLhReach with h | h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (h _ fun q => by simp only [bagAdd]; omega)))
                      fun m5 _ hTc5 => ?_
                    let H5 := LkHeapMap.incAtN H4 lhL 1
                    have hle45 : H4 ⊆_heap H5 := lkHeapLe_of_incAtN H4 lhL 1
                    have hleL5_all : LkHeapLeOn (HeapReach HL (rcSupp (bagAdd ed0.bag (bagAdd
                      (v2BagOfOptPtr lhL)
                        (bagAdd (v2BagOfOptPtr cApp) (bagAdd (v2BagOfOptPtr cur1)
                          (bagAdd (v2BagOfArrPrefix nv.toNat vvL) (bagAdd (v2BagOfArrPrefix
                            nbu1.toNat bu1) Rkeep)))))))) HL H5 :=
                      lkHeapLeOn_reach_trans hleL2 (lkHeapLeOn_reach_trans hle24 (hle45.anti fun _
                        _ => trivial))
                    have hcAppL5 : ∃ cAppE, LiveExprIn H5 cApp cAppE := by
                      obtain ⟨e, he⟩ := hcAppL
                      exact ⟨e, liveExprIn_mono_on hleL5_all v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcAppNe]
                          simp only [bagSingle, ↓reduceIte]; omega)) he⟩
                    have hbuLive5 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
                        ∃ fid, LiveExprIn H5 (bu1[k]'hkl) (.fvar fid) ∧
                          v2FvarInLctx H5 lctxNL fid := by
                      intro k hk hkl
                      obtain ⟨fid, hfk, hmemk⟩ := hbuLive4 k hk hkl
                      exact ⟨fid, liveExprIn_mono_on hle45 (fun _ _ _ _ => trivial) trivial hfk,
                        v2FvarInLctx_mono (hle45.anti fun _ _ =>
                          trivial) hTc4.2.2.2.2.2.2.2.1 (fun _ => TwoZoneReach.root (R := fun _ =>
                          True) trivial) hmemk⟩
                    have hvvLive5 : ∀ k (_hk : k < nv.toNat) (hkl : k < vvL.length),
                        ∃ fid, LiveExprIn H5 (vvL[k]'hkl) (.fvar fid) := by
                      intro k hk hkl
                      obtain ⟨fid, hfk⟩ := hvvLive4 k hk hkl
                      exact ⟨fid, liveExprIn_mono_on hle45 (fun _ _ _ _ => trivial) trivial hfk⟩
                    obtain ⟨fidU5, huIL5, huIMem5⟩ := hbuLive5 j hj hjl
                    rw [← huvEq] at huIL5
                    exact v2_bm_u_xs_wp (Q := Q) (ihBs := ihBs) (cnstr := cnstr) (cnmP := cnmP)
                      (cur0 := cur0) (i1 := i1) (rc1 := rc1) (rcVa := rcVa) (rcCa := rcCa)
                      (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2) (L2 := L2)
                      hTag hDec hInc hDecArr hValApp hMkAppN hMkApp hMkPi hGet hFindD hUserNm
                      hAppAft hMkCd hMkLoc hInst hWhnf hNgNe hUiNe hnpLe hniLe hpL hta0 hti0 hui0
                        hbu0 huv0 hvv0 hxs0 htaL htiL huiL
                      hbu1L huv1L hvvL hxsLL hNgBud hnbuLe hnuLe huiLt hnvLe hngLLe hcAppNe hcAppL5
                      hbuLive5 hvvLive5 huIL5 huIMem5 huInBu huTy0Z
                      (liveExprIn_mono_on hle45 (fun _ _ _ _ => trivial) trivial huTy0E4)
                      hih0 hihR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hmC0 hmCR0 hPar0 hPfx0
                      hTc5.2.2.2.2.2.2.2.1
                      (v2_ct_lctx_mono_bag (hle45.anti fun _ _ => trivial) (fun _ =>
                        Nat.le_refl _) hSaved4)
                      (lkHeapLeOn_reach_trans hle04 (hle45.anti fun _ _ => trivial)) hKeep3
                      (v2_pos_tcPre_rebag (fun q => by simp only [Rkeep, bagAdd]; omega) hTc5)
                      (fun v m hv => hJ2_b () v m hv) (fun s m hlt hP hInv => ih2 s m hlt hP (by
                        rw [sep_emp]; exact hInv))
      · by_cases huiLt : ui.toNat < nu1.toNat
        · have hrcNe : rc ≠ 0#32 := fun h => hcond ⟨huiLt, h⟩
          have huiLtB : (ui < nu1) = true := by simp [BitVec.lt_def]; omega
          sym => fsteps; ftactic =>
            exact hJ2_b () (nv, rc, ui, ()) mL
              ⟨lhL, lnL, ngL, teL, taL, tiL, uiL, vvL, xsL, lctxNL, HL, extL, tdL,
                htaL, htiL, huiL, hvvL, hxsLL, by omega, by omega, hrcOk,
                fun k hk hkl => by obtain ⟨fid, hfk, _⟩ := hbuLiveL k hk hkl; exact ⟨fid, hfk⟩,
                hvvLiveL, hSavedL, hle0L, hKeepL, hTcL⟩
        · have hgeB : (ui < nu1) = false := by simp [BitVec.lt_def]; omega
          sym => fsteps; ftactic =>
            exact hJ2_b () (nv, rc, ui, ()) mL
              ⟨lhL, lnL, ngL, teL, taL, tiL, uiL, vvL, xsL, lctxNL, HL, extL, tdL,
                htaL, htiL, huiL, hvvL, hxsLL, by omega, by omega, hrcOk,
                fun k hk hkl => by obtain ⟨fid, hfk, _⟩ := hbuLiveL k hk hkl; exact ⟨fid, hfk⟩,
                hvvLiveL, hSavedL, hle0L, hKeepL, hTcL⟩)


private abbrev v2BmMidCaPost (st rt pool envRaw stRaw lh nparams indName indConst ngPfx ng1
    nindices levels recNm mC nMin tmpFv cur1 nbu1 lh1 ln1 : BitVec 64) (te1 : BitVec 32)
    (params taVa minors tiVa ui0 bu1 uv1 vv0 xs0 lctxNodes lctxN1 : List (BitVec 64))
    (H0 : LkHeapMap) (ext1 : AllocMap) (ed0 : LkDecodeEnvData) (td1 : LkDecodeTcStateData)
    (rest : Bag) (F : Mem 64 → Prop) : Tup Val [i32, i64] → Mem 64 → Prop :=
  fun (rcCa, cApp, _) mCa =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)
    ∃ HCa,
      (rcCa = 0#32 → cApp ≠ 0#64 ∧ ∃ cAppE, LiveExprIn HCa cApp cAppE) ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
        ∃ fid, LiveExprIn HCa (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HCa lctxN1 fid) ∧
      LiveLctxChainMemSafe HCa lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HCa ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 HCa ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr cApp) R1)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv1 vv0 xs0 F))
        mCa

private def v2BmMidCaExpr (st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 : BitVec 64)
    (rc1 rcVa : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i32])
    (Jva : Cont [i32]) (Jca : Cont [i32, i64]) : Expr Val Cont [i64] :=
  v2BmMidExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 J1
    |> v2KGrpB0 (ts := [i32]) Jva (rcVa, ())
    |> v2KGrpE (ts := [i32, i64]) Jca

private theorem v2_bm_mid_ca_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 lh1 ln1 ng1 : BitVec 64}
    {rc1 rcVa te1 : BitVec 32}
    {params minors ui0 vv0 xs0 taVa tiVa bu1 uv1 lctxNodes lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {mCFid : LkName} {lvlUs : List LkLevel} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {Jva : Cont [i32]} {Jca : Cont [i32, i64]}
    {mVa : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htiVa : tiVa.length = 16)
    (hbu1L : bu1.length = 64) (hnbuLe : nbu1.toNat ≤ 64)
    (hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      levels)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 H1)
    (htiLive : rcVa = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < tiVa.length),
      ∃ ie, LiveExprIn H1 (tiVa[k]'hkl) ie ∧
        HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))
          (tiVa[k]'hkl))
    (hTcVa : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv1 vv0 xs0 F)) mVa)
    (hJca : ∀ v m, v2BmMidCaPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ng1
      nindices levels recNm mC nMin tmpFv cur1 nbu1 lh1 ln1 te1 params taVa minors tiVa ui0 bu1
      uv1 vv0 xs0 lctxNodes lctxN1 H0 ext1 ed0 td1 rest F v m → Jca v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmMidCaExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 rcVa J1 Jva Jca)
      mVa := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)
  have hmCR0 : HeapReach H0 (rcSupp Rkeep) mC := hmCR0
  have hLvlsR0 : HeapReach H0 (rcSupp Rkeep) levels := hLvlsR0
  have hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp Rkeep) (params[k]'hkl) := hPar0
  have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H1 := hle01
  have htiLive : rcVa = 0#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < tiVa.length),
      ∃ ie, LiveExprIn H1 (tiVa[k]'hkl) ie ∧
        HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh1) R1)))) (tiVa[k]'hkl) := htiLive
  have hTcVa : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1 R1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taVa
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv1 vv0 xs0 F))
      mVa := hTcVa
  conv => arg 4; whnf
  by_cases hrcVa0 : rcVa = 0#32
  · subst hrcVa0
    have hmC1 := liveExprIn_mono_on hle01 v2Step hmCR0 hmC0
    have hmCR1 := v2RMono hle01 hmCR0
    have hmCNe := (v2_pos_expr_info (rt := rt) hmC1).1
    have hmVa_mC : ∃ R, (cell64 (st + 240#64) mC ⋆ R) mVa := by
      have hm := hTcVa.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
        v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
    obtain ⟨_, hmVa_mC⟩ := hmVa_mC
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hmCNe hTcVa (v2_pos_liveExpr_liveObj hmC1)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hmCR1)))
        fun m2 _ hTc2 => ?_
      let H2 := LkHeapMap.incAtN H1 mC 1
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_incAtN H1 mC 1
      have hmC2 := liveExprIn_mono_on hle12 (fun _ _ _ _ => trivial) trivial hmC1
      have hm2_ld : ∃ R, (cell64 (st + 240#64) mC ⋆ cell64 (st + 216#64) nindices ⋆ R) m2 := by
        have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
          v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
      obtain ⟨_, hm2_ld⟩ := hm2_ld
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_rec_mk_app_n_step (argPtrs := tiVa)
          (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
            cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
            array64 (st + 2096#64) taVa ⋆ cell64 (st + 96#64) levels ⋆
            cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
            cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
            array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui0 ⋆
            array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
            array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
            td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext1) envRaw ⋆ F)
          hMkAppN hmCNe (by omega) (by omega) hTc2 hmC2
          (fun k hk hkl => by
            obtain ⟨ie, hie, hieR⟩ := htiLive rfl k hk hkl
            exact ⟨ie, liveExprIn_mono_on hle12 (fun _ _ _ _ => trivial) trivial hie,
              UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
                (hle12.anti fun _ _ => trivial) (fun _ h => TwoZoneReach.root h) _ hieR⟩)
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            constructor <;> (intro h; fperm h))
          fun ca0 H3 m3 hle23 hca0E hTc3 => ?_
        have hle13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh1) R1))))) H1 H3 :=
          lkHeapLeOn_reach_trans (hle12.anti fun _ _ => trivial) hle23
        have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H3 :=
          lkHeapLeOn_reach_trans hle01 (hle13.anti fun p hp =>
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hp)
        have hcnm3 := liveNameIn_mono_on hle03 v2Step hcnmR0 hcnm0
        have hcnmR3 := v2RMono hle03 hcnmR0
        have hcnmNe := v2_pos_liveName_ne_zero hcnm3
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hcnmNe hTc3 (v2_liveName_liveObj hcnm3)
            (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hcnmR3)))
            fun m4 _ hTc4 => ?_
          let H4 := LkHeapMap.incAtN H3 cnmP 1
          have hle34 : H3 ⊆_heap H4 := lkHeapLe_of_incAtN H3 cnmP 1
          have hle04 := lkHeapLeOn_reach_trans hle03 (hle34.anti fun _ _ => trivial)
          have hlvls4 := liveLevelsIn_mono_on hle04 v2Step hLvlsR0 hLvls0
          have hlvlsR4 := v2RMono hle04 hLvlsR0
          have ⟨hlvlsNe, hlvlsObj⟩ := v2_liveLevels_liveObj hlvls4
          have hm4_lv : ∃ R, (cell64 (st + 96#64) levels ⋆ R) m4 := by
            have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
              v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
          obtain ⟨_, hm4_lv⟩ := hm4_lv
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_inc_step hInc hlvlsNe hTc4 hlvlsObj
              (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hlvlsR4)))
              fun m5 _ hTc5 => ?_
            let H5 := LkHeapMap.incAtN H4 levels 1
            have hle45 : H4 ⊆_heap H5 := lkHeapLe_of_incAtN H4 levels 1
            have hcnm5 := liveNameIn_mono_on hle45 (fun _ _ _ _ => trivial) trivial
              (liveNameIn_mono_on hle34 (fun _ _ _ _ => trivial) trivial hcnm3)
            have hlvls5 := liveLevelsIn_mono_on hle45 (fun _ _ _ _ => trivial) trivial hlvls4
            have hm5_lv : ∃ R, (cell64 (st + 96#64) levels ⋆ R) m5 := by
              have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
            obtain ⟨_, hm5_lv⟩ := hm5_lv
            have hTc5_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cnmP) (bagAdd
              (v2BagOfOptPtr levels) (bagAdd (v2BagOfOptPtr ca0) R1)))
              (fun q => by simp only [bagAdd]; omega) hTc5
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_rec_expr_mk_const_step hMkConst hcnmNe hlvlsNe hTc5_c hcnm5 hlvls5 hLvlDb
                fun in0 H6 m6 hle56 hin0E hTc6 => ?_
              have hle16 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lh1) R1))))) H1 H6 :=
                lkHeapLeOn_reach_trans hle13 (lkHeapLeOn_reach_trans (hle34.anti fun _ _ =>
                  trivial)
                  (lkHeapLeOn_reach_trans (hle45.anti fun _ _ => trivial)
                    (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)))
              have hle36_ca : LkHeapLeOn (HeapReach H3 (rcSupp (v2BagOfOptPtr ca0))) H3 H6 :=
                lkHeapLeOn_reach_trans (hle34.anti fun _ _ => trivial)
                  (lkHeapLeOn_reach_trans (hle45.anti fun _ _ => trivial)
                    (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
              refine wp_join_group (ts := [i64])
                (fun (in1, _) m7 => ∃ H7,
                  (in1 ≠ 0#64 → ∃ in1E, LiveExprIn H7 in1 in1E) ∧
                  LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
                    (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ca0) R1)))))) H6 H7 ∧
                  v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H7 ext1 ed0 td1 lctxN1
                    (bagAdd (v2BagOfOptPtr in1) (bagAdd (v2BagOfOptPtr ca0) R1))
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices
                      params taVa (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors
                        tiVa ui0 bu1 uv1 vv0 xs0 F)) m7)
                (fun _Jin1 (in1, ()) m7 ⟨H7, hin1E, hle67, hTc7⟩ => by
                  refine wp_join_group (ts := [i64])
                    (fun (intro, _) m8 => ∃ H8,
                      (intro ≠ 0#64 → ∃ introE, LiveExprIn H8 intro introE) ∧
                      LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag
                        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ca0) R1)))))) H7 H8 ∧
                      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H8 ext1 ed0 td1 lctxN1
                        (bagAdd (v2BagOfOptPtr intro) (bagAdd (v2BagOfOptPtr ca0) R1))
                        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices
                          params taVa (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors
                            tiVa ui0 bu1 uv1 vv0 xs0 F)) m8)
                    (fun _Jintro (intro, ()) m8 ⟨H8, hintroE, hle78, hTc8⟩ => by
                      have hle18 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd
                        ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1))))) H1 H8 :=
                        lkHeapLeOn_reach_trans hle16 (lkHeapLeOn_reach_trans
                          (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                      have mkJca := fun (rcF : BitVec 32) (cAppF : BitVec 64) (HF : LkHeapMap)
                          (mF : Mem 64)
                          (hle8F : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td1.bag (bagAdd
                            ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1))))) H8 HF)
                          (hOk : rcF = 0#32 → cAppF ≠ 0#64 ∧ ∃ cAppE,
                            LiveExprIn HF cAppF cAppE)
                          (hTcF : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 HF ext1 ed0 td1
                            lctxN1 (bagAdd (v2BagOfOptPtr cAppF) R1)
                            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices
                              params taVa (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors
                                tiVa ui0 bu1 uv1 vv0 xs0 F)) mF) =>
                        have hle1F := lkHeapLeOn_reach_trans hle18 hle8F
                        have hle1F_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 HF :=
                          hle1F.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hp
                        have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd td1.bag
                          (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1)))) lh1 := fun _ =>
                          TwoZoneReach.root (by
                            have hne0 := (v2_pos_lctx_live_info hTcVa.2.2.2.2.2.2.2.1).1
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
                            simp only [bagSingle, ↓reduceIte]; omega)
                        (⟨HF, hOk,
                          fun k hk hkl => by
                            obtain ⟨fid, hfk, hmemk⟩ := hbuLive1 k hk hkl
                            have hne := (v2_pos_expr_info (rt := rt) hfk).1
                            have hin := v2_rec_arr_in_bag hk hkl hne
                            exact ⟨fid, liveExprIn_mono_on hle1F v2Step (TwoZoneReach.root
                              (by simp only [rcSupp, R1, Rkeep, bagAdd]; omega)) hfk,
                              v2FvarInLctx_mono hle1F hTcVa.2.2.2.2.2.2.2.1 hLhR1 hmemk⟩,
                          v2_ct_lctx_mono_bag hle1F_k (fun q => by
                            simp only [Rkeep, bagAdd]; omega) hSaved1,
                          lkHeapLeOn_reach_trans hle01 hle1F_k, hTcF⟩ :
                          v2BmMidCaPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx
                            ng1 nindices levels recNm mC nMin tmpFv cur1 nbu1 lh1 ln1 te1 params
                            taVa minors tiVa ui0 bu1 uv1 vv0 xs0 lctxNodes lctxN1 H0 ext1 ed0 td1
                            rest F (rcF, cAppF, ()) mF)
                      by_cases hca0Z : ca0 = 0#64
                      · subst hca0Z
                        by_cases hintroZ : intro = 0#64
                        · subst hintroZ; sym => fsteps; ftactic =>
                            exact mkJca 15#32 0#64 H8 m8 (LkHeapLeOn.refl _ H8) (fun h => by
                              cases h)
                              (v2_pos_tcPre_rebag (fun q => by
                                simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8)
                        · have hTc8_d := v2_pos_tcPre_rebag (R2 :=
                            bagAdd (v2BagOfOptPtr intro) R1)
                            (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_pos_dec_extra_step hDec hintroZ hTc8_d fun _ H9 m9 hle89
                              hTc9 => ?_
                            sym => fsteps; ftactic =>
                              exact mkJca 15#32 0#64 H9 m9 hle89 (fun h => by cases h)
                                (v2_pos_tcPre_rebag (fun q => by
                                  simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc9)
                      · by_cases hintroZ : intro = 0#64
                        · subst hintroZ
                          have hTc8_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ca0) R1)
                            (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_pos_dec_extra_step hDec hca0Z hTc8_d fun _ H9 m9 hle89
                              hTc9 => ?_
                            sym => fsteps; ftactic =>
                              exact mkJca 15#32 0#64 H9 m9 hle89 (fun h => by cases h)
                                (v2_pos_tcPre_rebag (fun q => by
                                  simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc9)
                        · obtain ⟨ca0E, hca0L3⟩ := hca0E hca0Z
                          obtain ⟨introE, hintroL8⟩ := hintroE hintroZ
                          have hle38_ca : LkHeapLeOn (HeapReach H3 (rcSupp (v2BagOfOptPtr ca0)))
                              H3 H8 :=
                            lkHeapLeOn_reach_trans hle36_ca (lkHeapLeOn_reach_trans
                              (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                              (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                          have hca0L8 := liveExprIn_mono_on hle38_ca v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hca0Z]
                              simp only [bagSingle, ↓reduceIte]; omega))
                            hca0L3
                          have hTc8_a := v2_pos_tcPre_rebag (R2 :=
                            bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr intro) R1))
                            (fun q => by simp only [bagAdd]; omega) hTc8
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_rec_expr_mk_app_step hMkApp hca0Z hintroZ hTc8_a
                              hca0L8 hintroL8 fun cApp H9 m9 hle89 hcAppL hTc9 => ?_
                            by_cases hcAppZ : cApp = 0#64
                            · subst hcAppZ; sym => fsteps; ftactic =>
                                exact mkJca 15#32 0#64 H9 m9 hle89 (fun h => by cases h) hTc9
                            · sym => fsteps; ftactic =>
                                exact mkJca 0#32 cApp H9 m9 hle89 (fun _ => ⟨hcAppZ, _,
                                  hcAppL hcAppZ⟩) hTc9)
                    (fun _Jintro _ => by
                      by_cases hin1Z : in1 = 0#64
                      · subst hin1Z; sym => fsteps; ftactic =>
                          exact ⟨H7, (fun h => absurd rfl h), LkHeapLeOn.refl _ H7, hTc7⟩
                      · obtain ⟨in1E, hin1L7⟩ := hin1E hin1Z
                        have hle17 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag
                          (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1) R1))))) H1 H7 :=
                          lkHeapLeOn_reach_trans hle16 (hle67.anti fun p hp =>
                            heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_rec_mk_app_n_step (argPtrs := bu1)
                            (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                              cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                              sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
                              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                              cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
                              cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                              array64 (st + 2096#64) taVa ⋆ cell64 (st + 96#64) levels ⋆
                              cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                              cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                              array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiVa ⋆
                              array64 (st + 2480#64) ui0 ⋆ array64 (st + 3120#64) uv1 ⋆
                              array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
                              td1.mem (H7, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H7, ext1) envRaw ⋆
                                F)
                            hMkAppN hin1Z (by omega) (by omega) hTc7 hin1L7
                            (fun k hk hkl => by
                              obtain ⟨fid, hfk, _⟩ := hbuLive1 k hk hkl
                              have hne := (v2_pos_expr_info (rt := rt) hfk).1
                              have hin := v2_rec_arr_in_bag hk hkl hne
                              exact ⟨.fvar fid, liveExprIn_mono_on hle17 v2Step
                                (TwoZoneReach.root (by
                                simp only [rcSupp, R1, Rkeep, bagAdd]; omega)) hfk,
                                TwoZoneReach.root (by
                                  simp only [rcSupp, R1, Rkeep, bagAdd]; omega)⟩)
                            (fun mx => by
                              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                v2RecBuildExtraMem
                              constructor <;> (intro h; fperm h))
                            fun intro H8 m8 hle78 hintroE hTc8 => ?_
                          sym => fsteps; ftactic => exact ⟨H8, hintroE, hle78, hTc8⟩))
                (fun _Jin1 _ => by
                  by_cases hin0Z : in0 = 0#64
                  · subst hin0Z; sym => fsteps; ftactic =>
                      exact ⟨H6, (fun h => absurd rfl h), LkHeapLeOn.refl _ H6, hTc6⟩
                  · have hin0L6 := hin0E hin0Z
                    have hle06 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H6 :=
                      lkHeapLeOn_reach_trans hle01 (hle16.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega) hp)
                    have hm6_np : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) m6 := by
                      have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2;
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm;
                        exact ⟨_, by fperm hm⟩
                    obtain ⟨_, hm6_np⟩ := hm6_np
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_rec_mk_app_n_step (argPtrs := params)
                        (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                          sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
                          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                          cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
                          cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) taVa ⋆
                          v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0
                            bu1 uv1 vv0 xs0 F ⋆
                          td1.mem (H6, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H6, ext1) envRaw)
                        hMkAppN hin0Z (by omega) (by omega) hTc6 hin0L6
                        (fun k hk hkl => by
                          obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
                          exact ⟨.fvar fid, liveExprIn_mono_on hle06 v2Step hfkR hfk,
                            heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, R1, Rkeep, bagAdd] at hq ⊢; omega)
                              (v2RMono hle06 hfkR)⟩)
                        (fun mx => by
                          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                          constructor <;> (intro h; fperm h))
                        fun in1 H7 m7 hle67 hin1E hTc7 => ?_
                      sym => fsteps; ftactic => exact ⟨H7, hin1E, hle67, hTc7⟩)
  · sym => fsteps; ftactic =>
      exact hJca _ _ ⟨H1, fun h => absurd h hrcVa0, hbuLive1, hSaved1, hle01,
        v2_pos_tcPre_rebag (fun q => by simp [R1, Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]) hTcVa⟩


private theorem v2_bm_mid_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur1 nbu1 nu1 i1 lh1 ln1 ng1 : BitVec 64}
    {tmpErr0 rc1 te1 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 ta1 bu1 uv1 lctxNodes lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {indNm pfxNm mCFid : LkName} {indConstE : LkExpr} {lvlUs : List LkLevel}
    {c0 : LkConstructor} {ihBs : List UInt8}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {m1 : Mem 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFindD : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γ.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γ.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hTiNe : st + 2352#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hti0 : ti0.length =
      16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length =
      64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hta1 : ta1.length = 32) (hbu1L : bu1.length = 64) (huv1L : uv1.length = 64)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hnbuLe : nbu1.toNat ≤ 64) (hnuLe : nu1.toNat ≤ nbu1.toNat)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + 16500)
    (hrc1Ok : rc1 = 0#32 → cur1 ≠ 0#64 ∧ ∃ cur1E, LiveExprIn H1 cur1 cur1E)
    (hbuLive1 : ∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length),
      ∃ fid, LiveExprIn H1 (bu1[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid)
    (huvInBu : ∀ k (_hk : k < nu1.toNat) (hkl : k < uv1.length),
      ∃ j, j < nbu1.toNat ∧ ∃ (hjl : j < bu1.length), uv1[k]'hkl = bu1[j]'hjl)
    (hcnm0 : LiveNameIn H0 cnmP c0.name)
    (hcnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (hih0 : LiveStrIn H0 ihStr ihBs)
    (hihR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ihStr)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      levels)
    (hmC0 : LiveExprIn H0 mC (.fvar mCFid))
    (hmCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hSaved1 : LiveLctxChainMemSafe H1 lctxNodes lh)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mY, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mY →
      q ∈ mY) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu1 uv1 vv0 xs0 F)) m1)
    (hQ : v2BmPostQ st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 rest F Q) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmMidExpr st cnstr ihStr rt cnmP lh ln cur0 cur1 nbu1 nu1 i1 rc1 J1) m1 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let R1 := bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1) Rkeep)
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
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiVa ui0 bu1 uv1 vv0 xs0 F)) mVa)
    (fun Jva (rcVa, ()) mVa ⟨taVa, tiVa, htaVa, htiVa, htiLive, hTcVa⟩ => by
      refine wp_join_group (ts := [i32, i64])
        (v2BmMidCaPost st rt pool envRaw stRaw lh nparams indName indConst ngPfx ng1 nindices
          levels recNm mC nMin tmpFv cur1 nbu1 lh1 ln1 te1 params taVa minors tiVa ui0 bu1 uv1 vv0
          xs0 lctxNodes lctxN1 H0 ext1 ed0 td1 rest F)
        (fun Jca (rcCa, cApp, ()) mCa ⟨HCa, hrcCaOk, hbuLiveCa, hSavedCa, hle0Ca, hTcCa⟩ => by
          refine wp_join_group (ts := [i64, i32, i64])
            (v2BmLoop2Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
              nindices levels recNm mC nMin tmpFv cur1 nbu1 cApp tmpErr0 params ta0 minors ti0 ui0
              bu0 uv0 vv0 xs0 bu1 uv1 lctxNodes H0 ext0 ed0 rest F)
            (fun J2 (nvF, rc2, uiF, ()) m2 hExit2 => by
              exact v2_bm_epilogue_wp (Q := Q) (cnstr := cnstr) (ihStr := ihStr) (cnmP := cnmP)
                (cur0 := cur0) (nu1 := nu1) (i1 := i1) (rc1 := rc1) (rcVa := rcVa) (rcCa := rcCa)
                (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2)
                hDec hDecArr hMkPi hAnon hRepPfx hMkCd hNgNe hNgBud hbu1L huv1L hnbuLe
                hIndNm0 hIndNmR0 hcnm0 hcnmR0 hPfx0 hExit2 hQ)
            (fun J2 hJ2 => by
              exact v2_bm_loop2_wp (Q := Q) (ihBs := ihBs) (cnstr := cnstr) (cnmP := cnmP)
                (cur0 := cur0) (i1 := i1) (rc1 := rc1) (rcVa := rcVa) (rcCa := rcCa)
                (J1 := J1) (Jva := Jva) (Jca := Jca) (J2 := J2)
                hTag hDec hInc hDecArr hValApp hMkAppN hMkApp hMkPi hGet hFindD hUserNm hAppAft
                hMkCd hMkLoc hInst hInfer hWhnf hNgNe hUiNe hnpLe hniLe hpL hta0 hti0 hui0 hbu0 huv0
                  hvv0 hxs0 htaVa htiVa hbu1L huv1L hNgBud hnbuLe hnuLe hng1Le hrcCaOk hbuLiveCa
                  huvInBu
                hih0 hihR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hmC0 hmCR0 hPar0 hPfx0 hSavedCa hle0Ca
                hKeep1 hTcCa hJ2))
        (fun Jca hJca => by
          exact v2_bm_mid_ca_wp (Q := Q) (c0 := c0) (cnstr := cnstr) (ihStr := ihStr)
            (ln := ln) (cur0 := cur0) (nu1 := nu1) (i1 := i1) (rc1 := rc1)
            (J1 := J1) (Jva := Jva) (Jca := Jca)
            hDec hInc hMkAppN hMkConst hMkApp hnpLe hniLe hpL htiVa hbu1L hnbuLe hbuLive1
            hcnm0 hcnmR0 hLvls0 hLvlDb hLvlsR0 hmC0 hmCR0 hPar0 hSaved1 hle01 htiLive hTcVa hJca))
    (fun Jva hJva => by
      by_cases hrc10 : rc1 = 0#32
      · subst hrc10
        obtain ⟨hcur1Ne, cur1E, hcur1E⟩ := hrc1Ok rfl
        have hIndC1 := liveExprIn_mono_on hle01 v2Step hIndCR0 hIndC0
        have hIndCR1 := v2RMono hle01 hIndCR0
        have hIndNm1 := liveNameIn_mono_on hle01 v2Step hIndNmR0 hIndNm0
        have hIndNmR1 := v2RMono hle01 hIndNmR0
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_valid_app_out_step (outInit := ti0)
            (Frest := cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
              cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
              array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui0 ⋆
              array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
              array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆ F)
            hValApp hTiNe hnpLe hniLe hpL hta1 (by omega) (by omega) hTc1 hcur1E
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcur1Ne]
              simp only [bagSingle, ↓reduceIte]; omega))
            hIndC1 (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndCR1)
            hIndNm1 (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR1)
            (fun k hk hkl => by
              obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
              exact ⟨.fvar fid, liveExprIn_mono_on hle01 v2Step hfkR hfk,
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (v2RMono hle01 hfkR)⟩)
            (fun mx => by unfold v2RecBuildExtraMem; constructor <;> (intro h; fperm h))
            fun vid taVa tiVa mVa htaVa htiVa htiLive hmVa => ?_
          have hTcVa := v2_rec_build_tcPre_upd (lh2 := lh1) (ln2 := ln1) (e2 := te1)
            (ng2 := ng1) (tf2 := tmpFv) (ta2 := taVa) (ti2 := tiVa) (ui2 := ui0)
            (bu2 := bu1) (uv2 := uv1) (vv2 := vv0) (xs2 := xs0)
            (by omega) (by omega) rfl rfl rfl rfl rfl hTc1 hTc1.2.2.2.2.2.2.2.1
              hTc1.2.2.2.2.2.2.2.2.1
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmVa ⊢
              unfold v2RecBuildExtraMem; fperm hmVa)
          by_cases hvid1 : vid = 1#32
          · subst hvid1; sym => fsteps; ftactic =>
              exact ⟨taVa, tiVa, htaVa, htiVa.trans hti0, fun _ => htiLive rfl, hTcVa⟩
          · by_cases hvid2 : vid = 2#32
            · subst hvid2; sym => fsteps; ftactic =>
                exact ⟨taVa, tiVa, htaVa, htiVa.trans hti0, (fun h => by cases h), hTcVa⟩
            · sym => fsteps; ftactic =>
                exact ⟨taVa, tiVa, htaVa, htiVa.trans hti0, (fun h => by cases h), hTcVa⟩
      · sym => fsteps; ftactic =>
          exact ⟨ta1, ti0, hta1, hti0, fun h => absurd h hrc10, hTc1⟩)

private def v2BmLoop1Inv (st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
    nindices levels recNm mC nMin tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
    (params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (c0 : LkConstructor)
    (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      BitVec 64 × BitVec 32 × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData × LkExpr) →
    Mem 64 → Prop :=
  fun ⟨cur, nbu, nu, i, lhI, lnI, ngI, teI, taI, buI, uvI, lctxNI, HI, extI, tdI, curE⟩ mI =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taI.length = 32 ∧ buI.length = 64 ∧ uvI.length = 64 ∧
    (i.toNat ≤ nparams.toNat → nbu.toNat = 0) ∧
    (nparams.toNat ≤ i.toNat → nbu.toNat = i.toNat - nparams.toNat) ∧
    i.toNat + v2ForallArity curE = v2ForallArity c0.type ∧
    nu.toNat ≤ nbu.toNat ∧
    ngI.toNat ≤ ngIdx0.toNat + nbu.toNat * 257 ∧
    cur ≠ 0#64 ∧ LiveExprIn HI cur curE ∧
    (∀ k (_hk : k < nbu.toNat) (hkl : k < buI.length),
      ∃ fid, LiveExprIn HI (buI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∧
    (∀ k (_hk : k < nu.toNat) (hkl : k < uvI.length),
      ∃ j, j < nbu.toNat ∧ ∃ (hjl : j < buI.length), uvI[k]'hkl = buI[j]'hjl) ∧
    LiveLctxChainMemSafe HI lctxNodes lh ∧
    LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buI) Rkeep))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 buI uvI vv0 xs0 F)) mI

private def v2BmLoop1FieldExpr (st cnstr ihStr rt cnmP lh ln cur0 cur nbu nu i nparams : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i32]) (L1 : Cont [i64, i64, i64, i64])
    (Js1 : Cont [i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  v2BmLoop1Expr st cnstr ihStr rt cnmP lh ln cur0 J1
    |> v2KGrpB0 (ts := [i64, i64, i64, i64]) L1 (cur, nbu, nu, i, ())
    |> v2KCall (bs := [i32]) (7#32, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KGrpE (ts := [i64, i64, i64, i32]) Js1
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) nparams
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE

private theorem v2_bm_loop1_field_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 cur nbu nu i lhI lnI ngI : BitVec 64}
    {tmpErr0 teI : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes taI buI uvI lctxNI : List (BitVec 64)}
    {H0 HI : LkHeapMap} {ext0 extI : AllocMap} {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {indNm pfxNm un : LkName} {indConstE dom body : LkExpr} {bi : LkBinderInfo}
    {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {L1 : Cont [i64, i64, i64, i64]}
    {Js1 : Cont [i64, i64, i64, i32]} {mI : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hRecArg : Γ.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (_hti0 : ti0.length = 16)
    (_hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (_hvv0 : vv0.length = 64) (_hxs0 : xs0.length = 32)
    (htaI : taI.length = 32) (hbuI : buI.length = 64) (huvI : uvI.length = 64)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hArHi : v2ForallArity c0.type ≤ nparams.toNat + 64)
    (hip : nparams.toNat ≤ i.toNat) (hnbuEq : nbu.toNat = i.toNat - nparams.toNat)
    (hArSum : i.toNat + (v2ForallArity body + 1) = v2ForallArity c0.type)
    (hnuLe : nu.toNat ≤ nbu.toNat) (hngILe : ngI.toNat ≤ ngIdx0.toNat + nbu.toNat * 257)
    (hcurNe : cur ≠ 0#64) (hcurE : LiveExprIn HI cur (.forallE un dom body bi))
    (hbuLiveI : ∀ k (_hk : k < nbu.toNat) (hkl : k < buI.length),
      ∃ fid, LiveExprIn HI (buI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid)
    (huvInBuI : ∀ k (_hk : k < nu.toNat) (hkl : k < uvI.length),
      ∃ j, j < nbu.toNat ∧ ∃ (hjl : j < buI.length), uvI[k]'hkl = buI[j]'hjl)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hSavedI : LiveLctxChainMemSafe HI lctxNodes lh)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HI)
    (hKeepI : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c)
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buI)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 buI uvI vv0 xs0 F)) mI)
    (hJ1 : ∀ v m, v2BmLoop1Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0
      lctxNodes H0 ext0 ed0 rest F v m → J1 v m)
    (hJs1 : ∀ curN nbuN nuN mN,
      (∃ lhN lnN ngN teN taN buN uvN lctxNN HN extN tdN curEN,
        v2ForallArity curEN < v2ForallArity body + 1 ∧
        v2BmLoop1Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
          levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
          H0 ext0 ed0 c0 rest F
          (curN, nbuN, nuN, i + 1#64, lhN, lnN, ngN, teN, taN, buN, uvN, lctxNN, HN, extN, tdN,
            curEN) mN) →
      Js1 (curN, nbuN, nuN, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2BmLoop1FieldExpr st cnstr ihStr rt cnmP lh ln cur0 cur nbu nu i nparams J1 L1 Js1) mI := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hJ1_b : Unit → _ := fun () => hJ1; clear hJ1
  have hJs1_b : Unit → _ := fun () => hJs1; clear hJs1
  have hnbuLt64 : nbu.toNat < 64 := by omega
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hpfxI := liveNameIn_mono_on hle0I v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)]
      simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
  have hTcI_m := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buI) (bagAdd (v2BagOfOptPtr lh)
      rest))))
    (fun q => by simp only [bagAdd]; omega) hTcI
  conv => arg 4; whnf
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfxI hcurE
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
      simp only [bagSingle, ↓reduceIte]; omega))
    hTcI_m fun loc H1 lh1 ln1 ng1 lctxN1 m1 hleI1 hng1 hloc0 hlocOk hTc1 => ?_
  have hng1Le : ng1.toNat ≤ ngIdx0.toNat + nbu.toNat * 257 + 1 := by
    rcases hng1 with rfl | rfl; · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
  have hleI1_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI H1 :=
    hleI1.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
  have hle01 := lkHeapLeOn_reach_trans hle0I hleI1_k
  have hSaved1 := v2_ct_lctx_mono_bag hleI1_k (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedI
  by_cases hlocZ : loc = 0#64
  · subst hlocZ
    have hEqN1 := (hloc0 rfl).2
    have hTc1_r := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix
      nbu.toNat buI) Rkeep))
      (fun q => by simp [Rkeep, bagAdd, v2BagOfOptPtr, bagEmpty]; omega) hTc1
    sym => fsteps; ftactic =>
      exact hJ1_b () (cur, nbu, nu, i, 15#32, ()) m1
        ⟨lh1, ln1, ng1, teI, taI, buI, uvI, lctxN1, H1, extI, tdI,
          htaI, hbuI, huvI, by omega, hnuLe, by omega, (fun h => by cases h),
          fun k hk hkl => by
            obtain ⟨fid, hfk, hmemk⟩ := hbuLiveI k hk hkl
            have hne := (v2_pos_expr_info (rt := rt) hfk).1
            have hin := v2_rec_arr_in_bag hk hkl hne
            have hLhRI : lhI ≠ 1#64 → HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lhI) (bagAdd
              (v2BagOfOptPtr ngPfx) (bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nbu.toNat buI) (bagAdd (v2BagOfOptPtr lh) rest))))))))
              lhI := fun _ =>
              TwoZoneReach.root (by
                have hne0 := (v2_pos_lctx_live_info hTcI.2.2.2.2.2.2.2.1).1
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
                simp only [bagSingle, ↓reduceIte]; omega)
            exact ⟨fid, liveExprIn_mono_on hleI1 v2Step (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd]; omega)) hfk,
              hEqN1 ▸ v2FvarInLctx_mono hleI1 hTcI.2.2.2.2.2.2.2.1 hLhRI hmemk⟩,
          huvInBuI, hSaved1, hle01, hKeepI, hTc1_r⟩
  · obtain ⟨fidL, hlocE1, hEqN1, hfidMem1⟩ := hlocOk hlocZ
    have hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hnbuDiv : (nbu * 8#64).toNat / 8 = nbu.toNat := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
    have hm1_bu : (array64 (st + 2608#64) buI ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty extI ⋆ cell64 st rt ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) teI ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
         cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
         array64 (st + 2096#64) taI ⋆ cell64 (st + 96#64) levels ⋆
         cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
         cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
         array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti0 ⋆
         array64 (st + 2480#64) ui0 ⋆ array64 (st + 3120#64) uvI ⋆
         array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
         tdI.mem (H1, extI) stRaw rt pool envRaw ⋆ ed0.mem (H1, extI) envRaw ⋆ F)) m1 := by
      have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; fperm hm
    sym => fsteps; ftactic =>
      rename_i m1s pk hpk _ hm1s
      rw [hnbuDiv] at hpk; subst hpk
      let buN := buI.set nbu.toNat loc
      have hbuNL : buN.length = 64 := by simp [buN, hbuI]
      have hInv1s : v2HeapInv H1 (bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat buN) (bagAdd (v2BagOfOptPtr lh)
              rest))))))) := by
        have hEq : bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buI)
                (bagAdd (v2BagOfOptPtr lh) rest))))))) =
            bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat buN) (bagAdd (v2BagOfOptPtr lh)
                  rest)))))) := by
          funext q
          have hSet := v2_bagOfArrPrefix_set_append (n := nbu.toNat) (arr := buI) (x := loc) (by
            omega) q
          rw [hnbu1]; simp only [buN, bagAdd] at hSet ⊢; omega
        exact hEq ▸ hTc1.2.2.2.2.2.2.2.2.1
      have hTc1s := v2_rec_build_tcPre_upd (lh2 := lh1) (ln2 := ln1) (e2 := teI)
        (ng2 := ng1) (tf2 := tmpFv) (ta2 := taI) (ti2 := ti0) (ui2 := ui0)
        (bu2 := buN) (uv2 := uvI) (vv2 := vv0) (xs2 := xs0)
        rfl rfl rfl (by omega) rfl rfl rfl hTc1 hTc1.2.2.2.2.2.2.2.1 hInv1s
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm1s)
      have hbuLive1 : ∀ k (_hk : k < (nbu + 1#64).toNat) (hkl : k < buN.length),
          ∃ fid, LiveExprIn H1 (buN[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H1 lctxN1 fid := by
        intro k hk hkl
        by_cases hke : k = nbu.toNat
        · subst hke; simp only [buN, List.getElem_set_self]; exact ⟨fidL, hlocE1, hfidMem1⟩
        · rw [List.getElem_set_ne (by omega)]
          obtain ⟨fid, hfk, hmemk⟩ := hbuLiveI k (by rw [hnbu1] at hk; omega) (by omega)
          have hne := (v2_pos_expr_info (rt := rt) hfk).1
          have hin := v2_rec_arr_in_bag (n := nbu.toNat) (by rw [hnbu1] at hk; omega) (by omega) hne
          have hLhRI : lhI ≠ 1#64 → HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lhI) (bagAdd
            (v2BagOfOptPtr ngPfx) (bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nbu.toNat buI) (bagAdd (v2BagOfOptPtr lh) rest)))))))) lhI :=
            fun _ =>
            TwoZoneReach.root (by
              have hne0 := (v2_pos_lctx_live_info hTcI.2.2.2.2.2.2.2.1).1
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
              simp only [bagSingle, ↓reduceIte]; omega)
          have hmem1 := v2FvarInLctx_mono hleI1 hTcI.2.2.2.2.2.2.2.1 hLhRI hmemk
          exact ⟨fid, liveExprIn_mono_on hleI1 v2Step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd]; omega)) hfk,
            by
              obtain ⟨p, dp, np, hpIn, hc, hent⟩ := hmem1
              exact ⟨p, dp, np, by rw [hEqN1]; exact List.mem_cons_of_mem _ hpIn, hc, hent⟩⟩
      have huvInBu1 : ∀ k (_hk : k < nu.toNat) (hkl : k < uvI.length),
          ∃ j, j < (nbu + 1#64).toNat ∧ ∃ (hjl : j < buN.length),
            uvI[k]'hkl = buN[j]'hjl := by
        intro k hk hkl
        obtain ⟨j, hj, hjl, hEq⟩ := huvInBuI k hk hkl
        exact ⟨j, by rw [hnbu1]; omega, by omega, by
          simp only [buN]; rw [List.getElem_set_ne (by omega)]; exact hEq⟩
      have hcur1 := liveExprIn_mono_on hleI1 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hcurE
      rcases hcur1 with ⟨uP1, dP1, bP1, hc1, _, hdE1, _⟩
      have ⟨hedD1, _, _, hGetD1⟩ := v2_ctor_obj_cell64 (rt := rt) hc1 (k := 1) (by simp) (by simp)
      have hLh1 : LkLiveHeapInv rt H1 m1s :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTc1s.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty extI ⋆ _) m1s)
            hTc1s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hIndC1 := liveExprIn_mono_on hle01 v2Step hIndCR0 hIndC0
      have hIndCR1 := v2RMono hle01 hIndCR0
      have hIndNm1 := liveNameIn_mono_on hle01 v2Step hIndNmR0 hIndNm0
      have hIndNmR1 := v2RMono hle01 hIndNmR0
      have hpfx1 := liveNameIn_mono_on hle01 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)]; simp only [bagSingle, ↓reduceIte]
          omega)) hPfx0
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetD1 (by decide) m1s hLh1 _ _ ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_is_rec_arg_step hRecArg hNgNe hnpLe hniLe hpL htaI (by omega) hTc1s hdE1
        (TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hedD1)
        hIndC1 (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndCR1)
        hIndNm1 (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR1)
        hpfx1
        (fun k hk hkl => by
          obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
          exact ⟨.fvar fid, liveExprIn_mono_on hle01 v2Step hfkR hfk,
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (v2RMono hle01 hfkR)⟩)
        fun isR te2 ng2 ta2 H2 ext2 td2 m2 hta2 hng2 hPres12 hTc2 => ?_
      have hKeep2 := v2_rec_build_pres_extKeep (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega) (by omega) hKeepI hPres12
      have hle12 := hPres12.2
      have hle12_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H2 :=
        hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
      have hle02 := lkHeapLeOn_reach_trans hle01 hle12_k
      have hSaved2 := v2_ct_lctx_mono_bag hle12_k (fun q => by
        simp only [Rkeep, bagAdd]; omega) hSaved1
      have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu +
        1#64).toNat buN) (bagAdd (v2BagOfOptPtr lh) rest))))))) lh1 := fun _ =>
        TwoZoneReach.root (by
          have hne0 := (v2_pos_lctx_live_info hTc1s.2.2.2.2.2.2.2.1).1
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
          simp only [bagSingle, ↓reduceIte]; omega)
      have hbuLive2 : ∀ k (_hk : k < (nbu + 1#64).toNat) (hkl : k < buN.length),
          ∃ fid, LiveExprIn H2 (buN[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxN1 fid := by
        intro k hk hkl
        obtain ⟨fid, hfk, hmemk⟩ := hbuLive1 k hk hkl
        have hne := (v2_pos_expr_info (rt := rt) hfk).1
        have hin := v2_rec_arr_in_bag hk hkl hne
        exact ⟨fid, liveExprIn_mono_on hle12 v2Step (TwoZoneReach.root (by
          simp only [bagAdd]; omega)) hfk,
          v2FvarInLctx_mono hle12 hTc1s.2.2.2.2.2.2.2.1 hLhR1 hmemk⟩
      have hm2_te : ∃ R, (cell (t := i32) (st + 164#64) te2 ⋆ R) m2 := by
        have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm;
          exact ⟨_, by fperm hm⟩
      obtain ⟨_, hm2_te⟩ := hm2_te
      by_cases hte2Z : te2 = 0#32
      · subst hte2Z
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (ts := [i64])
          (fun (nuN, _) m2u => ∃ uvN,
            uvN.length = 64 ∧ nuN.toNat ≤ (nbu + 1#64).toNat ∧
            (∀ k (_hk : k < nuN.toNat) (hkl : k < uvN.length),
              ∃ j, j < (nbu + 1#64).toNat ∧ ∃ (hjl : j < buN.length),
                uvN[k]'hkl = buN[j]'hjl) ∧
            v2IndTcPre st rt pool envRaw stRaw lh1 ln1 0#32 H2 ext2 ed0 td2 lctxN1
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat buN) Rkeep))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 buN uvN vv0 xs0 F))
                  m2u)
          (fun _Jisr (nuN, ()) m2u ⟨uvN, huvNL, hnuNLe, huvInBuN, hTc2u⟩ => by
            have hleI2_c : LkHeapLeOn (HeapReach HI (rcSupp (v2BagOfOptPtr cur))) HI H2 :=
              lkHeapLeOn_reach_trans
                (hleI1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            have hcur2 := liveExprIn_mono_on hleI2_c v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
                simp only [bagSingle, ↓reduceIte]; omega)) hcurE
            obtain ⟨bP2, hbE2, hedB2, hGetB2⟩ := v2_pos_forall_body_get (rt := rt) hcur2
            have hlocIn2 : 0 < v2BagOfArrPrefix (nbu + 1#64).toNat buN loc := by
              have h := v2_rec_arr_in_bag (n := (nbu + 1#64).toNat) (j := nbu.toNat) (xs := buN) (by
                rw [hnbu1]; omega) (by omega) (by simp [buN, hlocZ])
              rwa [show buN[nbu.toNat]'(by omega) = loc from List.getElem_set_self (by omega)] at h
            have hloc2 := liveExprIn_mono_on hle12 v2Step
              (TwoZoneReach.root (by simp only [bagAdd]; omega)) hlocE1
            have hLh2 : LkLiveHeapInv rt H2 m2u :=
              lkTwoZoneExt_to_liveHeapInv (by have hm := hTc2u.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
                  _) m2u) hTc2u.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetB2 m2u hLh2 _ _ ?_
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_inst1_step hInst hbE2
                (TwoZoneReach.step (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
                  simp only [bagSingle, ↓reduceIte]; omega)) hedB2)
                hloc2 (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
                hTc2u fun nxt H3 m3 hle23 hnxtE hTc3 => ?_
              have hTc3_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfArrPrefix (nbu +
                  1#64).toNat buN) Rkeep)))
                (fun q => by simp only [bagAdd]; omega) hTc3
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hcurNe hTc3_d fun _ H4 m4 hle34 hTc4 => ?_
                have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag
                  (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu +
                  1#64).toNat buN) Rkeep)))))) H2 H4 :=
                  lkHeapLeOn_reach_trans (hle23.anti fun _ _ => trivial)
                    (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                have hle24_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H4 :=
                  hle24.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                have hle04 := lkHeapLeOn_reach_trans hle02 hle24_k
                have hSaved4 := v2_ct_lctx_mono_bag hle24_k (fun q => by
                  simp only [Rkeep, bagAdd]; omega) hSaved2
                have hLhR2 : lh1 ≠ 1#64 → HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed0.bag
                  (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu +
                  1#64).toNat buN) Rkeep))))) lh1 := fun _ =>
                  TwoZoneReach.root (by
                    have hne0 := (v2_pos_lctx_live_info hTc2u.2.2.2.2.2.2.2.1).1
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
                    simp only [bagSingle, ↓reduceIte]; omega)
                have hbuLive4 : ∀ k (_hk : k < (nbu + 1#64).toNat) (hkl : k < buN.length),
                    ∃ fid, LiveExprIn H4 (buN[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H4 lctxN1 fid := by
                  intro k hk hkl
                  obtain ⟨fid, hfk, hmemk⟩ := hbuLive2 k hk hkl
                  have hne := (v2_pos_expr_info (rt := rt) hfk).1
                  have hin := v2_rec_arr_in_bag hk hkl hne
                  exact ⟨fid, liveExprIn_mono_on hle24 v2Step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd]; omega)) hfk,
                    v2FvarInLctx_mono hle24 hTc2u.2.2.2.2.2.2.2.1 hLhR2 hmemk⟩
                by_cases hnxtZ : nxt = 0#64
                · subst hnxtZ; sym => fsteps; ftactic =>
                    exact hJ1_b () (0#64, nbu + 1#64, nuN, i, 15#32, ()) m4
                      ⟨lh1, ln1, ng2, 0#32, ta2, buN, uvN, lctxN1, H4, ext2, td2,
                        hta2, hbuNL, huvNL, by rw [hnbu1]; omega, hnuNLe, by omega,
                        (fun h => by cases h), hbuLive4, huvInBuN, hSaved4, hle04, hKeep2, hTc4⟩
                · have hnxtE4 := liveExprIn_mono_on hle34 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnxtZ]
                      simp only [bagSingle, ↓reduceIte]; omega)) (hnxtE hnxtZ)
                  have hArNxt := v2ForallArity_instPure body 0 fidL
                  sym => fsteps; ftactic =>
                    exact hJs1_b () nxt (nbu + 1#64) nuN m4
                      ⟨lh1, ln1, ng2, 0#32, ta2, buN, uvN, lctxN1, H4, ext2, td2,
                        body.instantiatePure 0 [.fvar fidL] false,
                        by rw [hArNxt]; omega,
                        hta2, hbuNL, huvNL, fun h => by rw [hi1] at h; omega,
                        fun _ => by rw [hi1, hnbu1, hnbuEq]; omega,
                        by rw [hi1, hArNxt]; omega,
                        hnuNLe, by rw [hnbu1]; omega, hnxtZ, hnxtE4, hbuLive4, huvInBuN, hSaved4,
                          hle04, hKeep2, hTc4⟩)
          (fun _Jisr _ => by
            have hTc2_r := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd
              (v2BagOfArrPrefix (nbu + 1#64).toNat buN) Rkeep))
              (fun q => by simp only [Rkeep, bagAdd]; omega) hTc2
            by_cases hisR0 : isR = 0#32
            · subst hisR0; sym => fsteps; ftactic =>
                exact ⟨uvI, huvI, by rw [hnbu1]; omega, huvInBu1, hTc2_r⟩
            · have hnu1 : (nu + 1#64).toNat = nu.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hnuDiv : (nu * 8#64).toNat / 8 = nu.toNat := by
                rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hm2_uv : (array64 (st + 3120#64) uvI ⋆
                  (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 st rt ⋆
                   cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                   cell (t := i32) (st + 164#64) 0#32 ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
                   sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                   cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                   cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng2 ⋆
                   cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                   array64 (st + 2096#64) ta2 ⋆ cell64 (st + 96#64) levels ⋆
                   cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                   cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                   array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti0 ⋆
                   array64 (st + 2480#64) ui0 ⋆ array64 (st + 2608#64) buN ⋆
                   array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
                   td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext2) envRaw ⋆
                     F)) m2 := by
                have hm := hTc2_r.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm;
                  fperm hm
              sym => fsteps; ftactic =>
                rename_i m2u pk hpk _ hm2u
                rw [hnuDiv] at hpk; subst hpk
                let uvN := uvI.set nu.toNat loc
                have huvNL : uvN.length = 64 := by simp [uvN, huvI]
                have hTc2u := v2_rec_build_tcPre_upd (lh2 := lh1) (ln2 := ln1) (e2 := 0#32)
                  (ng2 := ng2) (tf2 := tmpFv) (ta2 := ta2) (ti2 := ti0) (ui2 := ui0)
                  (bu2 := buN) (uv2 := uvN) (vv2 := vv0) (xs2 := xs0)
                  rfl rfl rfl rfl (by omega) rfl rfl hTc2_r hTc2_r.2.2.2.2.2.2.2.1
                    hTc2_r.2.2.2.2.2.2.2.2.1
                  (by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    fperm hm2u)
                exact ⟨uvN, huvNL, by change (nu + 1#64).toNat ≤ _; rw [hnu1, hnbu1]; omega,
                  fun k hk hkl => by
                    by_cases hke : k = nu.toNat
                    · subst hke; exact ⟨nbu.toNat, by rw [hnbu1]; omega, by omega, by
                        simp [uvN, buN]⟩
                    · rw [show uvN[k]'hkl = uvI[k]'(by omega) from List.getElem_set_ne (by
                        omega) hkl]
                      exact huvInBu1 k (by
                        change k < (nu + 1#64).toNat at hk; rw [hnu1] at hk; omega) (by omega),
                  hTc2u⟩)
      · sym => fsteps; ftactic =>
          exact hJ1_b () (cur, nbu + 1#64, nu, i, te2, ()) m2
            ⟨lh1, ln1, ng2, te2, ta2, buN, uvI, lctxN1, H2, ext2, td2,
              hta2, hbuNL, huvI, by rw [hnbu1]; omega, by rw [hnbu1]; omega, by omega,
              fun h => absurd h hte2Z, hbuLive2, huvInBu1, hSaved2, hle02, hKeep2,
              v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega) hTc2⟩

private theorem v2_bm_loop1_wp {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv cnstr ihStr cnmP cur0 : BitVec 64} {tmpErr0 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64)}
    {H0 H0b : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {indNm pfxNm : LkName} {indConstE : LkExpr} {c0 : LkConstructor}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i32]} {m0b : Mem 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hRecArg : Γ.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hNgBud : ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hArHi : v2ForallArity c0.type ≤ nparams.toNat + 64)
    (hcur0Ne : cur0 ≠ 0#64) (hcur0b : LiveExprIn H0b cur0 c0.type)
    (hle00b : H0 ⊆_heap H0b)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hTc0b : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0b ext0 ed0 td0 lctxNodes
      (bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m0b)
    (hJ1 : ∀ v m, v2BmLoop1Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
      nindices levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0
      lctxNodes H0 ext0 ed0 rest F v m → J1 v m) :
    wp Γ Q (fun _ _ _ _ => False) (v2BmLoop1Expr st cnstr ihStr rt cnmP lh ln cur0 J1) m0b := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_while_record (Γ := Γ) (ts := [i64, i64, i64, i64])
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
    (fun s => v2ForallArity s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (fun _ => True)
    (v2BmLoop1Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes
      H0 ext0 ed0 c0 rest F) emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
      exact hL (cur0, 0#64, 0#64, 0#64, lh, ln, ngIdx0, 0#32, ta0, bu0, uv0, lctxNodes, H0b, ext0,
        td0, c0.type) m0b
        trivial
        (by rw [sep_emp]
            exact ⟨hta0, hbu0, huv0, fun _ => rfl, fun h => by simp at h; omega,
              by simp, by decide, by simp, hcur0Ne, hcur0b, fun _ hk _ => by simp at hk,
              fun _ hk _ => by simp at hk, hTc0b.2.2.2.2.2.2.2.1, hle00b.anti fun _ _ => trivial,
              fun _ _ _ _ h => h,
              v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfArrPrefix, bagEmpty]) hTc0b⟩))
    (fun L1 ⟨cur, nbu, nu, i, lhI, lnI, ngI, teI, taI, buI, uvI, lctxNI, HI, extI, tdI, curE⟩
        mI _ hInvI ih1 => by
      rw [sep_emp] at hInvI
      obtain ⟨htaI, hbuI, huvI, hnbu0, hnbuGe, hArSum, hnuLe, hngILe, hcurNe, hcurE,
        hbuLiveI, huvInBuI, hSavedI, hle0I, hKeepI, hTcI⟩ := hInvI
      have hJ1_b : Unit → _ := fun () => hJ1; clear hJ1
      have ih1_b : Unit → _ := fun () => ih1; clear ih1
      have hnbuLe64 : nbu.toNat ≤ 64 := by
        by_cases h : i.toNat ≤ nparams.toNat
        · rw [hnbu0 h]; omega
        · rw [hnbuGe (by omega)]; omega
      obtain ⟨_, _, tag, _, hTagSpec, _, hForall⟩ := v2_pos_expr_info (rt := rt) hcurE
      have hLhI : LkLiveHeapInv rt HI mI :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
            hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine hTagSpec mI hLhI _ _ ?_
        by_cases htag7 : BitVec.ofNat 32 tag = 7#32
        · have htag7N : tag = 7 := by have h := congrArg BitVec.toNat htag7; simp at h; omega
          obtain ⟨un, dom, body, bi, _, _, bP, hEqE, _, _, hbE, _, _, hedB, _, hGetB⟩ :=
            hForall htag7N
          rw [htag7]
          have hArPos : 1 ≤ v2ForallArity curE := by rw [hEqE]; simp [v2ForallArity]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
              omega)]
          have hmI_np : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) mI := by
            have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
              v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
          obtain ⟨_, hmI_np⟩ := hmI_np
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := [i64, i64, i64, i32])
              (fun (curN, nbuN, nuN, _rcN, _) mN =>
                ∃ lhN lnN ngN teN taN buN uvN lctxNN HN extN tdN curEN,
                  v2ForallArity curEN < v2ForallArity curE ∧
                  v2BmLoop1Inv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
                    nindices levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0
                      vv0
                    xs0 lctxNodes H0 ext0 ed0 c0 rest F
                    (curN, nbuN, nuN, i + 1#64, lhN, lnN, ngN, teN, taN, buN, uvN, lctxNN, HN, extN,
                      tdN, curEN) mN)
              (fun _Js1 (curN, nbuN, nuN, _rcN, ()) mN ⟨lhN, lnN, ngN, teN, taN, buN, uvN, lctxNN,
                HN, extN, tdN, curEN, hltN, hInvN⟩ => by
                sym => fsteps; ftactic =>
                  exact ih1_b () (curN, nbuN, nuN, i + 1#64, lhN, lnN, ngN, teN, taN, buN, uvN,
                    lctxNN, HN, extN, tdN, curEN) mN
                    hltN trivial (by rw [sep_emp]; exact hInvN))
              (fun Js1 hJs1 => by
            by_cases hip : i.toNat < nparams.toNat
            · have hipB : (i < nparams) = true := by simp [BitVec.lt_def]; omega
              have hiDiv : (i * 8#64).toNat / 8 = i.toNat := by
                rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hmI_par : ∃ R, (array64 (st + 272#64) params ⋆ R) mI := by
                have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                  v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
              obtain ⟨_, hmI_par⟩ := hmI_par
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine hGetB mI hLhI _ _ ?_
                sym => fsteps; ftactic =>
                  simp only [hiDiv]
                  obtain ⟨fidP, hparE0, hparR0⟩ := hPar0 i.toNat hip (by omega)
                  have hparEI := liveExprIn_mono_on hle0I v2Step hparR0 hparE0
                  have hparRI := v2RMono hle0I hparR0
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_inst1_step hInst hbE
                    (TwoZoneReach.step (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
                      simp only [bagSingle, ↓reduceIte]; omega)) hedB)
                    hparEI (heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hparRI)
                    hTcI fun nxt H1 m1 hleI1 hnxtE hTc1 => ?_
                  have hTc1_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfArrPrefix nbu.toNat buI) Rkeep)))
                    (fun q => by simp only [Rkeep, bagAdd]; omega) hTc1
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hcurNe hTc1_d fun _ H2 m2 hle12 hTc2 => ?_
                    have hleI2 : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd tdI.bag (bagAdd ed0.bag
                      (bagAdd (v2BagOfOptPtr lhI) (bagAdd (v2BagOfArrPrefix nbu.toNat buI)
                      Rkeep)))))) HI H2 :=
                      lkHeapLeOn_reach_trans (hleI1.anti fun _ _ => trivial) (hle12.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    have hleI2_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI H2 :=
                      hleI2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                    have hle02 := lkHeapLeOn_reach_trans hle0I hleI2_k
                    have hSaved2 := v2_ct_lctx_mono_bag hleI2_k (fun q => by
                      simp only [Rkeep, bagAdd]; omega) hSavedI
                    have hbuLive2 : ∀ k (_hk : k < nbu.toNat) (hkl : k < buI.length), ∃ fid,
                      LiveExprIn H2 (buI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H2 lctxNI fid := by
                      intro k hk hkl; rw [hnbu0 (by omega)] at hk; omega
                    by_cases hnxtZ : nxt = 0#64
                    · subst hnxtZ; sym => fsteps; ftactic =>
                        exact hJ1_b () (0#64, nbu, nu, i, 15#32, ()) m2
                          ⟨lhI, lnI, ngI, teI, taI, buI, uvI, lctxNI, H2, extI, tdI,
                            htaI, hbuI, huvI, hnbuLe64, hnuLe, by omega, (fun h => by cases h),
                            hbuLive2, huvInBuI, hSaved2, hle02, hKeepI, hTc2⟩
                    · have hnxtE2 := liveExprIn_mono_on hle12 v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnxtZ]
                          simp only [bagSingle, ↓reduceIte]; omega)) (hnxtE hnxtZ)
                      have hArNxt : v2ForallArity (body.instantiatePure 0 [.fvar fidP] false) =
                        v2ForallArity body :=
                        v2ForallArity_instPure body 0 fidP
                      sym => fsteps; ftactic =>
                        exact ⟨lhI, lnI, ngI, teI, taI, buI, uvI, lctxNI, H2, extI, tdI,
                          body.instantiatePure 0 [.fvar fidP] false,
                          by rw [hArNxt, hEqE]; simp [v2ForallArity],
                          htaI, hbuI, huvI, fun _ => hnbu0 (by omega),
                          fun h => by rw [hi1] at h; have := hnbu0 (by omega); omega,
                          by
                            rw [hi1, hArNxt]; rw [hEqE] at hArSum
                            simp [v2ForallArity] at hArSum; omega,
                          hnuLe, hngILe, hnxtZ, hnxtE2, hbuLive2, huvInBuI, hSaved2, hle02, hKeepI,
                            hTc2⟩
            · have hipB : (i < nparams) = false := by simp [BitVec.lt_def]; omega
              sym => fsteps; ftactic =>
                exact v2_bm_loop1_field_wp (Q := Q) (cnstr := cnstr) (ihStr := ihStr) (cnmP := cnmP)
                  (cur0 := cur0) (J1 := J1) (L1 := L1) (Js1 := Js1)
                  hDec hRecArg hGet hMkLoc hInst hNgNe hnpLe hniLe hpL hta0 hti0 hui0 hbu0 huv0
                  hvv0 hxs0 htaI hbuI huvI hNgBud hArHi (by omega) (hnbuGe (by omega))
                  (by rw [hEqE] at hArSum; simp [v2ForallArity] at hArSum; omega) hnuLe hngILe
                    hcurNe
                  (hEqE ▸ hcurE) hbuLiveI huvInBuI hIndNm0 hIndNmR0 hIndC0 hIndCR0 hPfx0 hPar0
                  hSavedI hle0I hKeepI hTcI (fun v m hv => hJ1_b () v m hv)
                  (fun curN nbuN nuN mN ⟨lhN, lnN, ngN, teN, taN, buN, uvN, lctxNN, HN, extN, tdN,
                    curEN, hltN, hInvN⟩ =>
                    hJs1 (curN, nbuN, nuN, 0#32, ()) mN ⟨lhN, lnN, ngN, teN, taN, buN, uvN, lctxNN,
                      HN, extN, tdN, curEN,
                      by rw [hEqE]; simp [v2ForallArity]; omega, hInvN⟩))
        · sym => fsteps; ftactic =>
            exact hJ1_b () (cur, nbu, nu, i, 0#32, ()) mI
              ⟨lhI, lnI, ngI, teI, taI, buI, uvI, lctxNI, HI, extI, tdI,
                htaI, hbuI, huvI, hnbuLe64, hnuLe, by omega, fun _ => ⟨hcurNe, curE, hcurE⟩,
                hbuLiveI, huvInBuI, hSavedI, hle0I, hKeepI, hTcI⟩)

public section

/-- `lk_v2_ind_build_minor(st, cnstr, ih_str)` (`28/32`) satisfies `lkV2IndBuildMinorSpec`
(`0` leaks, `XPost := False`, `M = 0`, `fuel = 128`). -/
theorem lk_v2_ind_build_minor_wp {Γ : Env} {rt pool : BitVec 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hRecArg : Γ.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool))
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hFindD : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γ.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γ.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool)) :
    ∀ xs m Q X, lkV2IndBuildMinorSpec rt pool xs m Q X →
      wp Γ Q X (lk_v2_ind_build_minor.body Val Cont xs) m := by
  intro ⟨st, cnstr, ihStr, ()⟩ m0 Q X hSpec
  obtain ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels,
    recNm, mC, nMin, tmpFv, tmpErr0, params, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, lctxNodes,
    H0, ext0, ed0, td0, rest, indNm, pfxNm, mCFid, indConstE, lvlUs, c0, ihBs, F,
    hNgNe, hTiNe, hUiNe, hnpLe, hniLe, hpL, hta0, hmin0, hti0, hui0, hbu0, huv0, hvv0, hxs0,
    hNgBud, hArLo, hArHi, hc0, hc0R, hih0, hihR0, hIndNm0, hIndNmR0, hIndC0, hIndCR0,
    hLvls0, hLvlDb, hLvlsR0, hmC0, hmCR0, hPfx0, hPar0, hTc0, hQ⟩ := hSpec
  refine wp_mono (Q := Q) (X := fun _ _ _ _ => False) (fun _ _ h => h) (fun _ _ _ _ h =>
    h.elim) _ _ ?_
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  rcases hc0 with ⟨cnmP, cur0, hcCtor, hcnm0, hcur0⟩
  have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by simp)
  have ⟨hedCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by simp)
  have hcnmR0 : HeapReach H0 (rcSupp Rkeep) cnmP := TwoZoneReach.step hc0R hedCnm
  have hcur0R0 : HeapReach H0 (rcSupp Rkeep) cur0 := TwoZoneReach.step hc0R hedCty
  have hm0_te : (cell (t := i32) (st + 164#64) tmpErr0 ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
         (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F) ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw)) m0 := by
    have hm := hTc0.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
  dsimp only [lk_v2_ind_build_minor, lk_v2_ind_build_minor_body]
  sym => fsteps; ftactic =>
    rename_i m0s hm0s
    have hTc0s := v2_rec_build_tcPre_upd (lh2 := lh) (ln2 := ln) (e2 := 0#32)
      (ng2 := ngIdx0) (tf2 := tmpFv) (ta2 := ta0) (ti2 := ti0) (ui2 := ui0)
      (bu2 := bu0) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0)
      rfl rfl rfl rfl rfl rfl rfl hTc0 hTc0.2.2.2.2.2.2.2.1 hTc0.2.2.2.2.2.2.2.2.1
      (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0s)
    have hLh0 : LkLiveHeapInv rt H0 m0s :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hTc0s.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ _) m0s)
          hTc0s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    apply wp_call_of_spec; apply hCnm; dsimp only [vals, Arg.val]
    refine hGetCnm m0s hLh0 _ _ ?_
    have hm0s_lh : ∃ R, (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ R) m0s := by
      have hm := hTc0s.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
        simp only [BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩
    obtain ⟨_, hm0s_lh⟩ := hm0s_lh
    have ⟨hLhNe, hLhObj, hLhReach⟩ := v2_pos_lctx_live_info hTc0s.2.2.2.2.2.2.2.1
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hLhNe hTc0s hLhObj
        (by rcases hLhReach with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h _ fun q => by simp only [bagAdd]; omega)))
        fun m0a _ hTc0a => ?_
      let H0a := LkHeapMap.incAtN H0 lh 1
      have hle00a : H0 ⊆_heap H0a := lkHeapLe_of_incAtN H0 lh 1
      have hc0a := lkTwoZoneCtor_monoOn hle00a.to_lkHeapMonoOn trivial hcCtor
      have ⟨_, _, hGetCtyA, _⟩ := v2_ctor_obj_cell64 (rt := rt) hc0a (k := 1) (by simp) (by simp)
      have hcur0a := liveExprIn_mono_on hle00a (fun _ _ _ _ => trivial) trivial hcur0
      have hcur0Ne := (v2_pos_expr_info (rt := rt) hcur0a).1
      have hcur0Ra := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (hle00a.anti fun _ _ =>
        trivial) (fun _ h => TwoZoneReach.root h) _ hcur0R0
      have hLh0a : LkLiveHeapInv rt H0a m0a :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTc0a.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H0a LkPersistMap.empty ext0 ⋆ _) m0a)
            hTc0a.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
      refine hGetCtyA m0a hLh0a _ _ ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hcur0Ne hTc0a (v2_pos_liveExpr_liveObj hcur0a)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcur0Ra)))
        fun m0b _ hTc0b => ?_
      let H0b := LkHeapMap.incAtN H0a cur0 1
      have hle00b : H0 ⊆_heap H0b := fun p o _ ho => by
        obtain ⟨o1, h1, a1, b1, c1, d1⟩ := hle00a p o trivial ho
        obtain ⟨o2, h2, a2, b2, c2, d2⟩ := lkHeapLe_of_incAtN H0a cur0 1 p o1 trivial h1
        exact ⟨o2, h2, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩
      have hcur0b := liveExprIn_mono_on hle00b (fun _ _ _ _ => trivial) trivial hcur0
      refine wp_join_group (ts := [i64, i64, i64, i64, i32])
        (v2BmLoop1Exit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0
          nindices levels recNm mC nMin tmpFv tmpErr0 params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0
          lctxNodes H0 ext0 ed0 rest F)
        (fun J1 (cur1, nbu1, nu1, i1, rc1, ()) m1
            ⟨lh1, ln1, ng1, te1, ta1, bu1, uv1, lctxN1, H1, ext1, td1,
              hta1, hbu1L, huv1L, hnbuLe, hnuLe, hng1Le, hrc1Ok, hbuLive1, huvInBu,
              hSaved1, hle01, hKeep1, hTc1⟩ => by
          exact v2_bm_mid_wp (Q := Q) (c0 := c0) (ihBs := ihBs) (cnstr := cnstr) (cnmP := cnmP)
            (cur0 := cur0) (i1 := i1) (J1 := J1)
            hTag hDec hInc hDecArr hValApp hMkAppN hMkConst hMkApp hMkPi hGet hFindD hUserNm
            hAppAft hAnon hRepPfx hMkCd hMkLoc hInst hInfer hWhnf hNgNe hTiNe hUiNe hnpLe hniLe
            hpL hta0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hta1 hbu1L huv1L hNgBud hnbuLe hnuLe hng1Le
              hrc1Ok hbuLive1
            huvInBu hcnm0 hcnmR0 hih0 hihR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hLvls0 hLvlDb hLvlsR0
            hmC0 hmCR0 hPar0 hPfx0 hSaved1 hle01 hKeep1 hTc1 hQ)
        (fun J1 hJ1 => by
          exact v2_bm_loop1_wp (Q := Q) (cnstr := cnstr) (ihStr := ihStr) (cnmP := cnmP)
            (J1 := J1) hTag hDec hRecArg hGet hMkLoc hInst hNgNe hnpLe hniLe hpL hta0 hti0 hui0
            hbu0 huv0 hvv0 hxs0 hNgBud hArHi hcur0Ne hcur0b hle00b hIndNm0 hIndNmR0 hIndC0 hIndCR0
            hPfx0 hPar0 hTc0b hJ1)

end

#assert_std3 lk_v2_ind_build_minor_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinor
