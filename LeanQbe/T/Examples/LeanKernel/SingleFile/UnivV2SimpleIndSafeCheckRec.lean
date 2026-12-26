/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRecBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRec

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
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeCheckRecBase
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
    throwError "SingleFile.UnivV2SimpleIndSafeCheckRec leaked arch imports: {arch.toList}"

private def v2CrBuExit (st rt pool envRaw stRaw lh _ln nparams indName indConst ngPfx nindices
    levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre ngI : BitVec
      64)
    (teI isK hasLE : BitVec 32)
    (params taI minors tiI ui0 uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64))
    (HI : LkHeapMap) (extI : AllocMap) (ed0 : LkDecodeEnvData) (tdI : LkDecodeTcStateData)
    (rest : Bag) (F : Mem 64 → Prop) : Tup Val [i32, i64, i64, i64] → Mem 64 → Prop :=
  fun (rc1, cur1, nbu1, _i1, _) m1 =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ lh1 ln1 ng1 bu1 lctxN1 HB1,
      bu1.length = 64 ∧ nbu1.toNat ≤ 64 ∧ ng1.toNat ≤ ngI.toNat + 64 ∧
      (rc1 = 0#32 → cur1 ≠ 0#64 ∧ ∃ cur1E, LiveExprIn HB1 cur1 cur1E) ∧
      (∀ k (_hk : k < nbu1.toNat) (hkl : k < bu1.length), ∃ fid,
        LiveExprIn HB1 (bu1[k]'hkl) (.fvar fid)) ∧
      LiveLctxChainMemSafe HB1 lctxNodes lh ∧
      LkHeapLeOn (HeapReach HI (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre) Rkeep)))) HI
        HB1 ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HB1 extI ed0 tdI lctxN1
        (bagAdd (v2BagOfOptPtr cur1) (bagAdd (v2BagOfArrPrefix nbu1.toNat bu1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params taI
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiI ui0 bu1 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) m1

private def v2CrBuInv (st rt pool envRaw stRaw lh _ln nparams indName indConst ngPfx nindices
    levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre ngI : BitVec
      64)
    (teI isK hasLE : BitVec 32)
    (params taI minors tiI ui0 uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64))
    (HI : LkHeapMap) (extI : AllocMap) (ed0 : LkDecodeEnvData) (tdI : LkDecodeTcStateData)
    (c0 : LkConstructor) (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      BitVec 64 × List (BitVec 64) × List (BitVec 64) × LkHeapMap × LkExpr) → Mem 64 → Prop :=
  fun ⟨cur, nbu, i, lhB, lnB, ngB, buB, lctxNB, HB, curE⟩ mB =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    buB.length = 64 ∧
    (i.toNat ≤ nparams.toNat → nbu.toNat = 0) ∧
    (nparams.toNat ≤ i.toNat → nbu.toNat = i.toNat - nparams.toNat) ∧
    i.toNat + v2ForallArity curE = v2ForallArity c0.type ∧
    ngB.toNat ≤ ngI.toNat + nbu.toNat ∧
    cur ≠ 0#64 ∧ LiveExprIn HB cur curE ∧
    (∀ k (_hk : k < nbu.toNat) (hkl : k < buB.length), ∃ fid, LiveExprIn HB (buB[k]'hkl) (.fvar
      fid)) ∧
    LiveLctxChainMemSafe HB lctxNodes lh ∧
    LkHeapLeOn (HeapReach HI (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr recPre) Rkeep)))) HI HB
      ∧
    v2IndTcPre st rt pool envRaw stRaw lhB lnB teI HB extI ed0 tdI lctxNB
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buB)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngB nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiI ui0 buB uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mB

private theorem v2_cr_bu_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recCi recLps recLvls rp0 rp1 rp2
      recPre cs cnstr cnm cur0 ngI : BitVec 64} {teI isK hasLE : BitVec 32}
    {params taI minors tiI ui0 buI uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64)}
    {H0 HI HIb : LkHeapMap} {extI : AllocMap} {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {pfxNm : LkName} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Lcs : Cont [i32, i64]} {Jcs : Cont []} {Jbu : Cont [i32, i64, i64, i64]} {mIb : Mem 64}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for"
      lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hpL : params.length = 16)
    (hbuI : buI.length = 64) (hNgBud : ngIdx0.toNat + 5000 ≤ 0xFFFFFFFF)
    (hngILe : ngI.toNat ≤ ngIdx0.toNat + 4096) (hArHi : v2ForallArity c0.type ≤ nparams.toNat + 64)
    (hcur0Ne : cur0 ≠ 0#64) (hcur0B : LiveExprIn HIb cur0 c0.type) (hleIb : HI ⊆_heap HIb)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest))))) H0 HI)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hTcIb : v2IndTcPre st rt pool envRaw stRaw lh ln teI HIb extI ed0 tdI lctxNodes
      (bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd
        (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tiI ui0 buI uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mIb)
    (hJbu : ∀ v m, v2CrBuExit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx nindices
      levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre ngI teI isK
      hasLE params taI minors tiI ui0 uv0 vv0 xs0 indices added rulesArr lctxNodes HI extI ed0 tdI
      rest F v m → Jbu v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CrBuLoopExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors cs cnstr cnm lh ln cur0
        Lcs Jcs Jbu) mIb := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_while_record (Γ := Γ) (ts := [i64, i64, i64])
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => v2ForallArity s.2.2.2.2.2.2.2.2.2) (fun _ => True) (v2CrBuInv st rt pool envRaw stRaw
      lh ln nparams indName indConst ngPfx nindices levels recNm
      mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre ngI teI isK hasLE params
      taI minors tiI ui0 uv0 vv0 xs0 indices added rulesArr lctxNodes HI extI ed0 tdI c0 rest F) emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
      exact hL (cur0, 0#64, 0#64, lh, ln, ngI, buI, lctxNodes, HIb, c0.type) mIb trivial
        (by
          rw [sep_emp]; exact ⟨hbuI, fun _ => rfl, fun h => by simp at h; omega,
            by simp, by simp, hcur0Ne, hcur0B, fun _ hk _ => by simp at hk,
          hTcIb.2.2.2.2.2.2.2.1, hleIb.anti fun _ _ => trivial,
          v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfArrPrefix, bagEmpty]) hTcIb⟩))
    (fun _Lbu ⟨cur, nbu, i, lhB, lnB, ngB, buB, lctxNB, HB, curE⟩ mB _ hInvB ihB => by
      rw [sep_emp] at hInvB
      obtain ⟨hbuB, hnbu0, hnbuGe, hArSum, hngB, hcurNe, hcurE, hbuLiveB, hSavedB, hleIB, hTcB⟩ :=
        hInvB
      have hJbu_b : Unit → _ := fun () => hJbu; clear hJbu
      have ihB_b : Unit → _ := fun () => ihB; clear ihB
      have hnbuLe64 : nbu.toNat ≤ 64 := by
        by_cases h : i.toNat ≤ nparams.toNat; · rw [hnbu0 h]; omega
        · rw [hnbuGe (by omega)]; omega
      obtain ⟨_, _, tag, _, hTagSpec, _, hForall⟩ := v2_pos_expr_info (rt := rt) hcurE
      have hLhB : LkLiveHeapInv rt HB mB :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTcB.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt HB LkPersistMap.empty extI ⋆ _) mB)
            hTcB.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine hTagSpec mB hLhB _ _ ?_
        by_cases htag7 : BitVec.ofNat 32 tag = 7#32
        · have htag7N : tag = 7 := by have h := congrArg BitVec.toNat htag7; simp at h; omega
          obtain ⟨un, dom, body, bi, _, _, bP, hEqE, _, _, hbE, _, _, hedB, _, hGetB⟩ :=
            hForall htag7N
          rw [htag7]
          have hArPos : 1 ≤ v2ForallArity curE := by
            rw [hEqE]; simp [v2ForallArity]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
              omega)]
          have hle0B_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HB :=
            lkHeapLeOn_reach_trans (hle0I.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
              (hleIB.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
          have hmB_np : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) mB := by
            have hm := hTcB.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
              v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
          obtain ⟨_, hmB_np⟩ := hmB_np
          by_cases hip : i.toNat < nparams.toNat
          · have hipB : (i < nparams) = true := by
              simp [BitVec.lt_def]; omega
            have hiDiv : (i * 8#64).toNat / 8 = i.toNat := by
              rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
                omega)]; omega
            have hmB_par : ∃ R, (array64 (st + 272#64) params ⋆ R) mB := by
              have hm := hTcB.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
            obtain ⟨_, hmB_par⟩ := hmB_par
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetB mB hLhB _ _ ?_
              sym => fsteps; ftactic =>
                simp only [hiDiv]
                obtain ⟨fidP, hparE0, hparR0⟩ := hPar0 i.toNat hip (by omega)
                have hparEB := liveExprIn_mono_on hle0B_k v2Step hparR0 hparE0
                have hparRB := v2RMono hle0B_k hparR0
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_inst1_step hInst hbE
                  (TwoZoneReach.step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd,
                      v2BagOfOptPtr]; rw [ite_eq_right hcurNe]; simp only [bagSingle,
                    ↓reduceIte]; omega)) hedB)
                  hparEB (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hparRB)
                  hTcB fun nxt H2 m2 hleB2 hnxtE hTc2 => ?_
                have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfArrPrefix nbu.toNat buB)
                    (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr
                      ngPfx) rest))))))
                  (fun q => by simp only [bagAdd]; omega) hTc2
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hcurNe hTc2_d fun _ H3 m3 hle23 hTc3 => ?_
                  have hleB3 : LkHeapLeOn (HeapReach HB (rcSupp (bagAdd ed0.bag (bagAdd
                    (v2BagOfOptPtr recPre) Rkeep)))) HB H3 :=
                    lkHeapLeOn_reach_trans (hleB2.anti fun _ _ => trivial) (hle23.anti fun p hp =>
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                  have hleI3 := lkHeapLeOn_reach_trans hleIB hleB3
                  have hSaved3 := v2_ct_lctx_mono_bag (hleB3.anti fun p hp =>
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedB
                  have hbuLive3 : ∀ k (_hk : k < nbu.toNat) (hkl : k < buB.length), ∃ fid,
                    LiveExprIn H3 (buB[k]'hkl) (.fvar fid) := by
                    intro k hk hkl; rw [hnbu0 (by omega)] at hk; omega
                  by_cases hnxtZ : nxt = 0#64
                  · subst hnxtZ; sym => fsteps; ftactic =>
                      exact hJbu_b () (15#32, 0#64, nbu, i, ()) m3
                        ⟨lhB, lnB, ngB, buB, lctxNB, H3, hbuB, hnbuLe64, by omega, (fun h => by
                          cases h), hbuLive3, hSaved3, hleI3, hTc3⟩
                  · have hnxtE3 := liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd,
                          v2BagOfOptPtr]; rw [ite_eq_right hnxtZ]; simp only [bagSingle,
                        ↓reduceIte]; omega)) (hnxtE hnxtZ)
                    have hArNxt := v2ForallArity_instPure body 0 fidP
                    sym => fsteps; ftactic =>
                      exact ihB_b () (nxt, nbu, i + 1#64, lhB, lnB, ngB, buB, lctxNB, H3,
                        body.instantiatePure 0 [.fvar fidP] false) m3
                        (by dsimp only; rw [hArNxt, hEqE]; simp [v2ForallArity]) trivial
                        (by rw [sep_emp]; exact ⟨hbuB, fun _ => hnbu0 (by omega),
                          fun h => by rw [hi1] at h; have := hnbu0 (by omega); omega,
                          by
                            rw [hi1,
                              hArNxt]; rw [hEqE] at hArSum; simp [v2ForallArity] at hArSum; omega,
                          hngB, hnxtZ, hnxtE3, hbuLive3, hSaved3, hleI3, hTc3⟩)
          · have hipB : (i < nparams) = false := by
              simp [BitVec.lt_def]; omega
            have hnbuLt64 : nbu.toNat < 64 := by rw [hnbuGe (by omega)]; omega
            have hpfxB := liveNameIn_mono_on hle0B_k v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, Rkeep, bagAdd,
                  v2BagOfOptPtr]; rw [ite_eq_right (v2_pos_liveName_ne_zero hPfx0)];
                simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
            have hTcB_m := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buB)
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) rest)))))
              (fun q => by simp only [bagAdd]; omega) hTcB
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfxB (hEqE ▸ hcurE)
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd,
                    v2BagOfOptPtr]; rw [ite_eq_right hcurNe]; simp only [bagSingle,
                  ↓reduceIte]; omega))
                hTcB_m fun loc H2 lh2 ln2 ng2 lctxN2 m2 hleB2 hng2 hloc0 hlocOk hTc2 => ?_
              have hng2Le : ng2.toNat ≤ ngI.toNat + nbu.toNat + 1 := by
                rcases hng2 with rfl | rfl; · omega
                · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
              have hleB2_all : LkHeapLeOn (HeapReach HB (rcSupp (bagAdd ed0.bag (bagAdd
                (v2BagOfOptPtr recPre) Rkeep)))) HB H2 :=
                hleB2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
              have hleI2 := lkHeapLeOn_reach_trans hleIB hleB2_all
              have hSaved2 := v2_ct_lctx_mono_bag (hleB2_all.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (fun q => by simp only [Rkeep, bagAdd]; omega) hSavedB
              by_cases hlocZ : loc = 0#64
              · subst hlocZ
                have hTc2_r := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfArrPrefix nbu.toNat buB) (bagAdd (v2BagOfOptPtr lh) (bagAdd
                    (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
                  (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]; omega) hTc2
                sym => fsteps; ftactic =>
                  exact hJbu_b () (15#32, cur, nbu, i, ()) m2
                    ⟨lh2, ln2, ng2, buB, lctxN2, H2, hbuB, hnbuLe64, by omega, (fun h => by
                      cases h),
                      fun k hk hkl => by
                        obtain ⟨fid, hfk⟩ := hbuLiveB k hk hkl
                        have hne := (v2_pos_expr_info (rt := rt) hfk).1
                        have hin := v2_rec_arr_in_bag hk hkl hne
                        exact ⟨fid, liveExprIn_mono_on hleB2 v2Step (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd]; omega)) hfk⟩,
                      hSaved2, hleI2, hTc2_r⟩
              · obtain ⟨fidL, hlocE2, _, _⟩ := hlocOk hlocZ
                have hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hnbuDiv : (nbu * 8#64).toNat / 8 = nbu.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
                have hm2_bu : (array64 (st + 2608#64) buB ⋆
                    (LkTwoZoneExtInv rt H2 LkPersistMap.empty extI ⋆ cell64 st rt ⋆
                     cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                     cell (t := i32) (st + 164#64) teI ⋆ sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆
                     sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                     cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                     cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng2 ⋆
                     cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                     array64 (st + 2096#64) taI ⋆ cell64 (st + 96#64) levels ⋆
                     cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                     cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                     array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tiI ⋆
                     array64 (st + 2480#64) ui0 ⋆ array64 (st + 3120#64) uv0 ⋆
                     array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
                     v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                       indices added rulesArr F ⋆
                     tdI.mem (H2, extI) stRaw rt pool envRaw ⋆ ed0.mem (H2, extI) envRaw)) m2 := by
                  have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm;
                    fperm hm
                sym => fsteps; ftactic =>
                  rename_i m2s pk hpk _ hm2s
                  rw [hnbuDiv] at hpk; subst hpk
                  let buN := buB.set nbu.toNat loc
                  have hbuNL : buN.length = 64 := by simp [buN, hbuB]
                  have hInv2s : v2HeapInv H2 (bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
                    lh2)
                      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat buN)
                        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd
                          (v2BagOfOptPtr ngPfx) rest)))))))) := by
                    have hEq : bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
                        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx)
                          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat buB)
                            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) rest)))))))) =
                        bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
                          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu +
                            1#64).toNat buN)
                            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd
                              (v2BagOfOptPtr ngPfx) rest))))))) := by
                      funext q
                      have hSet := v2_bagOfArrPrefix_set_append (n := nbu.toNat) (arr := buB) (x :=
                        loc) (by omega) q
                      rw [hnbu1]; simp only [buN, bagAdd] at hSet ⊢; omega
                    exact hEq ▸ hTc2.2.2.2.2.2.2.2.2.1
                  have hTc2s := v2_rec_full_tcPre_upd (lh2 := lh2) (ln2 := ln2) (e2 := teI)
                    (ng2 := ng2) (tf2 := tmpFv) (mC2 := mC) (nMin2 := nMin) (nIdx2 := nIdxInit)
                    (mMaj2 := mMaj) (nAdd2 := nAdd) (ta2 := taI) (ti2 := tiI) (ui2 := ui0)
                    (bu2 := buN) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0) (min2 := minors)
                    (idx2 := indices) (add2 := added) (rul2 := rulesArr)
                    rfl rfl rfl rfl (by omega) rfl rfl rfl rfl rfl rfl hTc2 hTc2.2.2.2.2.2.2.2.1
                      hInv2s
                    (by
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      fperm hm2s)
                  have hbuLive2 : ∀ k (_hk : k < (nbu + 1#64).toNat) (hkl : k < buN.length), ∃ fid,
                    LiveExprIn H2 (buN[k]'hkl) (.fvar fid) := by
                    intro k hk hkl
                    by_cases hke : k = nbu.toNat
                    · subst hke; simp only [buN, List.getElem_set_self]; exact ⟨fidL, hlocE2⟩
                    · rw [List.getElem_set_ne (by omega)]
                      obtain ⟨fid, hfk⟩ := hbuLiveB k (by rw [hnbu1] at hk; omega) (by omega)
                      have hne := (v2_pos_expr_info (rt := rt) hfk).1
                      have hin := v2_rec_arr_in_bag (n := nbu.toNat) (by
                        rw [hnbu1] at hk; omega) (by omega) hne
                      exact ⟨fid, liveExprIn_mono_on hleB2 v2Step (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd]; omega)) hfk⟩
                  have hcur2 := liveExprIn_mono_on hleB2 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd,
                        v2BagOfOptPtr]; rw [ite_eq_right hcurNe]; simp only [bagSingle,
                      ↓reduceIte]; omega)) (hEqE ▸ hcurE)
                  obtain ⟨bP2, hbE2, hedB2, hGetB2⟩ := v2_pos_forall_body_get (rt := rt) hcur2
                  have hlocIn2 : 0 < v2BagOfArrPrefix (nbu + 1#64).toNat buN loc := by
                    have h := v2_rec_arr_in_bag (n := (nbu + 1#64).toNat) (j := nbu.toNat) (xs :=
                      buN) (by rw [hnbu1]; omega) (by omega) (by simp [buN, hlocZ])
                    rwa [show buN[nbu.toNat]'(by omega) = loc from List.getElem_set_self (by
                      omega)] at h
                  have hLh2 : LkLiveHeapInv rt H2 m2s :=
                    lkTwoZoneExt_to_liveHeapInv
                      ((by have hm := hTc2s.2.2.2.2.2.2.2.2.2.2.2; fperm hm) :
                        (LkTwoZoneExtInv rt H2 LkPersistMap.empty extI ⋆ _) m2s)
                      hTc2s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetB2 m2s hLh2 _ _ ?_
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_inst1_step hInst hbE2
                    (TwoZoneReach.step (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd,
                        v2BagOfOptPtr]; rw [ite_eq_right hcurNe]; simp only [bagSingle,
                      ↓reduceIte]; omega)) hedB2)
                    hlocE2 (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
                    hTc2s fun nxt H3 m3 hle23 hnxtE hTc3 => ?_
                  have hTc3_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat buN)
                      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre) (bagAdd
                        (v2BagOfOptPtr ngPfx) rest))))))
                    (fun q => by simp only [bagAdd]; omega) hTc3
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hcurNe hTc3_d fun _ H4 m4 hle34 hTc4 => ?_
                    have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd tdI.bag (bagAdd ed0.bag
                      (bagAdd (v2BagOfOptPtr lh2) (bagAdd (v2BagOfArrPrefix (nbu +
                      1#64).toNat buN) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recPre)
                      (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) H2 H4 :=
                      lkHeapLeOn_reach_trans (hle23.anti fun _ _ => trivial) (hle34.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    have hle24_all : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd
                      (v2BagOfOptPtr recPre) Rkeep)))) H2 H4 :=
                      hle24.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                    have hleI4 := lkHeapLeOn_reach_trans hleI2 hle24_all
                    have hSaved4 := v2_ct_lctx_mono_bag (hle24_all.anti fun p hp =>
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                      (fun q => by simp only [Rkeep, bagAdd]; omega) hSaved2
                    have hbuLive4 : ∀ k (_hk : k < (nbu + 1#64).toNat) (hkl : k < buN.length),
                      ∃ fid, LiveExprIn H4 (buN[k]'hkl) (.fvar fid) := by
                      intro k hk hkl
                      obtain ⟨fid, hfk⟩ := hbuLive2 k hk hkl
                      have hne := (v2_pos_expr_info (rt := rt) hfk).1
                      have hin := v2_rec_arr_in_bag hk hkl hne
                      exact ⟨fid, liveExprIn_mono_on hle24 v2Step (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd]; omega)) hfk⟩
                    by_cases hnxtZ : nxt = 0#64
                    · subst hnxtZ; sym => fsteps; ftactic =>
                        exact hJbu_b () (15#32, 0#64, nbu + 1#64, i, ()) m4
                          ⟨lh2, ln2, ng2, buN, lctxN2, H4, hbuNL, by
                            rw [hnbu1]; omega, by
                              omega, (fun h => by cases h), hbuLive4, hSaved4, hleI4, hTc4⟩
                    · have hnxtE4 := liveExprIn_mono_on hle34 v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd,
                            v2BagOfOptPtr]; rw [ite_eq_right hnxtZ]; simp only [bagSingle,
                          ↓reduceIte]; omega)) (hnxtE hnxtZ)
                      have hArNxt := v2ForallArity_instPure body 0 fidL
                      sym => fsteps; ftactic =>
                        exact ihB_b () (nxt, nbu + 1#64, i + 1#64, lh2, ln2, ng2, buN, lctxN2, H4,
                          body.instantiatePure 0 [.fvar fidL] false) m4
                          (by dsimp only; rw [hArNxt, hEqE]; simp [v2ForallArity]) trivial
                          (by
                            rw [sep_emp]; exact ⟨hbuNL, fun h => by rw [hi1] at h; omega,
                              fun _ => by rw [hi1, hnbu1, hnbuGe (by omega)]; omega,
                            by
                              rw [hi1,
                                hArNxt]; rw [hEqE] at hArSum; simp [v2ForallArity] at hArSum; omega,
                            by rw [hnbu1]; omega, hnxtZ, hnxtE4, hbuLive4, hSaved4, hleI4, hTc4⟩)
        · sym => fsteps; ftactic =>
            exact hJbu_b () (0#32, cur, nbu, i, ()) mB
              ⟨lhB, lnB, ngB, buB, lctxNB, HB, hbuB, hnbuLe64, by
                omega, fun _ => ⟨hcurNe, curE, hcurE⟩, hbuLiveB, hSavedB, hleIB, hTcB⟩)

private theorem v2_cr_ctors_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC
      nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recCi recLps recLvls rp0 rp1 rp2
      recPre : BitVec 64} {tmpErr0 isK hasLE te0 : BitVec 32}
    {params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {indNm pfxNm : LkName} {indConstE : LkExpr} {lvlUs : List LkLevel}
    {ctorList : List LkConstructor} {rest : Bag} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hDeq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hTiNe : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hctLen : ctorList.length ≤ 64)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hmin0 : minors.length = 64)
    (hti0 : ti0.length = 16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64)
    (huv0 : uv0.length = 64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hidx0 : indices.length = 16) (hadd0 : added.length = 68) (hrul0 : rulesArr.length = 64)
    (hNgBud : ngIdx0.toNat + 5000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hctL1 : LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      ctorList ctors)
    (hctR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ctors)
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
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest))))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh ln te0 H1 ext1 ed0 td1 lctxNodes
      (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m1)
    (hQ : ∀ (rc te' : BitVec 32) (ng' : BitVec 64) (ta' ti' bu' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ti'.length = 16 → bu'.length = 64 → ng'.toNat ≤ ngIdx0.toNat + 5000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
        (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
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
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CrLoopGroupExpr st rt recCi recLps recLvls rp0 rp1 rp2 recPre ctors) m1 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_while_record (Γ := Γ) (ts := [i32, i64])
    (fun s => (s.1, s.2.1, ()))
    (fun s => s.2.2.1.length) (fun _ => True)
    (v2CrLoopInv st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd recPre tmpErr0
      isK hasLE params ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 indices added rulesArr lctxNodes H0 ext0
      ed0 rest F) emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
      exact hL (0#32, ctors, ctorList, ngIdx0, te0, ta0, ti0, bu0, H1, ext1, td1) m1 trivial
        (by
          rw [sep_emp]; exact ⟨hta0, hti0, hbu0, hctLen, by omega, hArAll, hctL1, hctR1,
            hrecPreNe, hrecPreL1, hle01, hKeep1, hTc1⟩))
    (fun Lcs ⟨rc, cs, remC, ngI, teI, taI, tiI, buI, HI, extI, tdI⟩ mI _ hInvI ihCs => by
      rw [sep_emp] at hInvI
      obtain ⟨htaI, htiI, hbuI, hremLen, hngILe, hArRem, hcsLI, hcsRI, hrecPreNeI, hrpLI,
        hle0I, hKeepI, hTcI⟩ := hInvI
      have ihCs_b : Unit → _ := fun () => ihCs; clear ihCs
      refine wp_join_group (ts := [])
        (fun _ mE => mE = mI)
        (fun _Jcs _ mE hmE => by
          subst hmE
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_dec_extra_step hDec hrecPreNeI hTcI fun _ HF mF hleIF hTcF => ?_
            sym => fsteps; ftactic =>
              exact hQ rc teI ngI taI tiI buI HF extI tdI mF htaI htiI hbuI (by omega)
                (lkHeapLeOn_reach_trans hle0I (hleIF.anti fun p hp =>
                  heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                hKeepI hTcF)
        (fun Jcs hJcs => by
          have hJcs_b : Unit → _ := fun () => hJcs; clear hJcs
          cases remC with
          | nil =>
            have hcs1 : cs = 1#64 := hcsLI; subst hcs1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
              rw [ite_eq_left (by decide)]
              sym => fsteps; ftactic => exact hJcs_b () () mI rfl
          | cons c0 restC =>
            rcases hcsLI with ⟨cnstr, tlP, hcsCons, ⟨cnm, cur0, hcCtor, hcnmI, hcur0I⟩, htlLI⟩
            have hcsNs : isTaggedScalar cs = false := hcsCons.2.1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
              rw [ite_eq_right (by rw [hcsNs]; decide)]
              by_cases hrcZ : rc = 0#32
              · subst hrcZ
                have hArC0 := hArRem c0 List.mem_cons_self
                have hArRest : ∀ c ∈ restC, nparams.toNat ≤ v2ForallArity c.type ∧
                  v2ForallArity c.type ≤ nparams.toNat + 64 :=
                  fun c hc => hArRem c (List.mem_cons_of_mem _ hc)
                have hLhI : LkLiveHeapInv rt HI mI :=
                  lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                    (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆
                      _) mI) hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                have ⟨hedCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCons (k := 0) (by
                  simp) (by simp)
                have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by
                  simp) (by simp)
                have ⟨hedCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by
                  simp) (by simp)
                have hcnR := TwoZoneReach.step hcsRI hedCn
                have hcnmR := TwoZoneReach.step hcnR hedCnm
                have hcur0R := TwoZoneReach.step hcnR hedCty
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetCn (by decide) mI hLhI _ _ ?_
                  apply wp_call_of_spec; apply hCnm; dsimp only [vals, Arg.val]
                  refine hGetCnm mI hLhI _ _ ?_
                  have hmI_lh : ∃ R, (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
                    R) mI := by
                    have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
                      simp only [BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩
                  obtain ⟨_, hmI_lh⟩ := hmI_lh
                  have ⟨hLhNe, hLhObj, hLhReach⟩ := v2_pos_lctx_live_info hTcI.2.2.2.2.2.2.2.1
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hLhNe hTcI hLhObj
                      (by rcases hLhReach with h | h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (h _ fun q => by simp only [bagAdd]; omega)))
                      fun mIa _ hTcIa => ?_
                    let HIa := LkHeapMap.incAtN HI lh 1
                    have hleIa : HI ⊆_heap HIa := lkHeapLe_of_incAtN HI lh 1
                    have hcCtorA := lkTwoZoneCtor_monoOn hleIa.to_lkHeapMonoOn trivial hcCtor
                    have ⟨_, _, hGetCtyA, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtorA (k := 1) (by
                      simp) (by simp)
                    have hcur0A := liveExprIn_mono_on hleIa (fun _ _ _ _ => trivial) trivial hcur0I
                    have hcur0Ne := (v2_pos_expr_info (rt := rt) hcur0A).1
                    have hcur0Ra := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (hleIa.anti
                      fun _ _ => trivial) (fun _ h => TwoZoneReach.root h) _ hcur0R
                    have hLhIa : LkLiveHeapInv rt HIa mIa :=
                      lkTwoZoneExt_to_liveHeapInv
                        ((by have hm := hTcIa.2.2.2.2.2.2.2.2.2.2.2; fperm hm) :
                          (LkTwoZoneExtInv rt HIa LkPersistMap.empty extI ⋆ _) mIa)
                        hTcIa.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                    apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
                    refine hGetCtyA mIa hLhIa _ _ ?_
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hcur0Ne hTcIa (v2_pos_liveExpr_liveObj hcur0A)
                      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hcur0Ra)))
                      fun mIb _ hTcIb => ?_
                    let HIb := LkHeapMap.incAtN HIa cur0 1
                    have hleIb : HI ⊆_heap HIb := fun p o _ ho => by
                      obtain ⟨o1, h1, a1, b1, c1, d1⟩ := hleIa p o trivial ho
                      obtain ⟨o2, h2, a2, b2, c2, d2⟩ := lkHeapLe_of_incAtN HIa cur0 1 p o1 trivial
                        h1
                      exact ⟨o2, h2, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩
                    have hcur0B := liveExprIn_mono_on hleIb (fun _ _ _ _ => trivial) trivial hcur0I
                    refine wp_join_group (ts := [i32, i64, i64, i64])
                      (v2CrBuExit st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx
                        nindices levels recNm mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit
                        mMaj nAdd recPre ngI teI isK hasLE params taI minors tiI ui0 uv0 vv0 xs0
                        indices added rulesArr lctxNodes HI extI ed0 tdI rest F)
                      (fun Jbu (rc1, cur1, nbu1, i1, ()) m1 ⟨lh1, ln1, ng1, bu1, lctxN1, HB1, hbu1,
                        hnbu1, hng1, hrc1Ok, hbuLive1, hSaved1, hleI1, hTc1b⟩ => by
                        have hleI1_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HB1 :=
                          hleI1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                        have ⟨hedTlI, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCons (k := 1) (by
                          simp) (by simp)
                        exact v2_cr_ctor_post_wp (Q := Q) (c0 := c0) (_pfxNm := pfxNm) (recCi :=
                          recCi) (recLps := recLps)
                          (recLvls := recLvls) (rp0 := rp0) (rp1 := rp1) (rp2 := rp2) (cur0 := cur0)
                          (i1 := i1) (Lcs := Lcs) (Jcs := Jcs) (Jbu := Jbu)
                          hDec hInc hDecArr hValApp hMkAppN hMkConst hMkApp hGet hInfer hWhnf hDeq
                          hTiNe hnpLe hniLe hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0
                            hrul0
                          htaI htiI hbu1 hnbu1 (by simp only [List.length_cons] at hremLen; omega)
                            (by simp only [List.length_cons] at hngILe hremLen; omega)
                          hArRest hrc1Ok hbuLive1
                          (lkTwoZoneCtor_monoOn hleI1_k.to_lkHeapMonoOn hcsRI hcsCons)
                          (lkListRealizes_monoOn hleI1_k.to_lkHeapMonoOn v2Step
                            (fun _ _ hp hc => by
                              rcases hc with ⟨np, tp, hcc, hn, ht⟩
                              exact ⟨np, tp, lkTwoZoneCtor_monoOn hleI1_k.to_lkHeapMonoOn hp hcc,
                                liveNameIn_mono_on hleI1_k v2Step (TwoZoneReach.step hp (Or.inl ⟨0,
                                  [np, tp], [], hcc, by simp⟩)) hn,
                                liveExprIn_mono_on hleI1_k v2Step (TwoZoneReach.step hp (Or.inl ⟨0,
                                  [np, tp], [], hcc, by simp⟩)) ht⟩)
                            (TwoZoneReach.step hcsRI hedTlI) htlLI)
                          (v2RMono hleI1_k hcsRI)
                          (liveNameIn_mono_on hleI1_k v2Step hcnmR hcnmI)
                          (v2RMono hleI1_k hcnmR)
                          hrecPreNeI
                          (by obtain ⟨rpE, hrpI⟩ := hrpLI; exact ⟨rpE,
                            liveExprIn_mono_on hleI1 v2Step (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrecPreNeI];
                            simp only [bagSingle, ↓reduceIte]; omega)) hrpI⟩)
                          hIndNm0 hIndNmR0 hIndC0 hIndCR0 hLvls0 hLvlDb hLvlsR0 hPar0 hSaved1
                          (lkHeapLeOn_reach_trans hle0I (hleI1.anti fun p hp =>
                            heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                          hKeepI hTc1b (fun s m hlt hP hInv => ihCs_b () s m (by
                            simp; omega) hP hInv))
                      (fun Jbu hJbu => by
                        exact v2_cr_bu_loop_wp (Q := Q) (c0 := c0) (recCi := recCi) (recLps :=
                          recLps)
                          (recLvls := recLvls) (rp0 := rp0) (rp1 := rp1) (rp2 := rp2) (cs := cs)
                          (cnstr := cnstr) (cnm := cnm) (Lcs := Lcs) (Jcs := Jcs) (Jbu := Jbu)
                          hTag hDec hGet hMkLoc hInst hNgNe hnpLe hpL hbuI hNgBud (by omega) hArC0.2
                          hcur0Ne hcur0B hleIb hle0I hPfx0 hPar0 hTcIb hJbu)
              · sym => fsteps; ftactic => exact hJcs_b () () mI rfl))


public section

/-- `lk_v2_ind_check_rec(st)` (`31/32`) satisfies `lkV2IndCheckRecSpec`
(`0` leaks, `XPost := False`, `M = 0`, `fuel = 128`). -/
theorem lk_v2_ind_check_rec_wp {Γ : Env} {rt pool : BitVec 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hFindRt : Γ.Has "lk_env_find_rt" v2EnvFindRtSpec)
    (hCiLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hCiTy : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hLp2L : Γ.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hCheck : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hDeq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool)) :
    ∀ xs m Q X, lkV2IndCheckRecSpec rt pool xs m Q X →
      wp Γ Q X (lk_v2_ind_check_rec.body Val Cont xs) m := by
  intro ⟨st, ()⟩ m0 Q X hSpec
  obtain ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels,
    recNm, mC, nMin, tmpFv, lparams, origTy, ctors, elimLvl, nIdxInit, mMaj, nAdd, tmpErr0, isK,
    hasLE, params, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, indices, added, rulesArr, lctxNodes,
    H0, ext0, ed0, td0, rest, indNm, recNmV, pfxNm, mCFid, indConstE, lvlUs, ctorList, F,
    hNgNe, hTiNe, hnpLe, hniLe, hnMinLe, hctLen, hpL, hta0, hmin0, hti0, hui0, hbu0, huv0, hvv0,
    hxs0, hidx0, hadd0, hrul0, hNgBud, hArAll, hctL0, hctR0, hIndNm0, hIndNmR0, hIndC0, hIndCR0,
    hRecNm0, hRecNmR0, hLvls0, hLvlDb, hLvlsR0, hmC0, hmCR0, hPfx0, hPar0, hMin0, hTc0, hQ⟩ := hSpec
  refine wp_mono (Q := Q) (X := fun _ _ _ _ => False) (fun _ _ h => h) (fun _ _ _ _ h =>
    h.elim) _ _ ?_
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hm0_ld : ∃ R, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell64 (st + 128#64) recNm ⋆ R) m0 := by
    have hm := hTc0.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨_, hm0_ld⟩ := hm0_ld
  dsimp only [lk_v2_ind_check_rec, lk_v2_ind_check_rec_body]
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hFindRt; dsimp only [vals, Arg.val]
    refine ⟨H0, ext0, bagAdd td0.bag Rkeep, recNmV, ed0,
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd indices
              added rulesArr F))) ⋆
        td0.mem (H0, ext0) stRaw rt pool envRaw,
      hTc0.2.2.2.1, hRecNm0,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hRecNmR0,
      (by have hEq : bagAdd td0.bag (bagAdd ed0.bag Rkeep) = bagAdd ed0.bag (bagAdd td0.bag
        Rkeep) := by funext q; simp only [Rkeep, bagAdd]; omega
          exact hEq ▸ hTc0.2.2.2.2.2.2.2.2.1),
      (by have hm := hTc0.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm),
      fun recCi hCiRes => ?_⟩
    rcases hCiRes with rfl | ⟨ciV, hciL0, hciR0⟩
    · sym => fsteps; ftactic =>
        exact hQ 13#32 tmpErr0 ngIdx0 ta0 ti0 bu0 H0 ext0 td0 m0 hta0 hti0 hbu0 (by omega)
          (LkHeapLeOn.refl _ H0) (fun _ _ _ _ h => h) hTc0
    · have hciNe : recCi ≠ 0#64 := by
        cases ciV <;> (rcases hciL0 with ⟨_, hc, _⟩; exact hc.1)
      obtain ⟨lpP, tyP, lpsV, tyE, hlpL0, hlpR0, htyL0, htyR0, hGetLp0, hGetTy0⟩ :=
        v2_cr_cinfo_fields (rt := rt) hciL0 hciR0
      have hLh0 : LkLiveHeapInv rt H0 m0 :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTc0.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ _) m0)
            hTc0.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hCiLps; dsimp only [vals, Arg.val]
        refine hGetLp0 m0 hLh0 _ _ ?_
        apply wp_call_of_spec; apply hCiTy; dsimp only [vals, Arg.val]
        refine hGetTy0 m0 hLh0 _ _ ?_
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_st_tc_check_step hCheck hTc0 htyL0
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) htyR0)
          hlpL0 (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpR0)
          fun chk te1 H1 ext1 td1 m1 hPres01 _ _ hTc1 => ?_
        have hKeep1 := v2_rec_full_pres_extKeep (lh0 := lh) (ln0 := ln) (ng0 := ngIdx0)
          (mC0 := mC) (nMin0 := nMin) (tf0 := tmpFv) (nIdx0 := nIdxInit) (mMaj0 := mMaj)
          (nAdd0 := nAdd) (e0 := tmpErr0)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ _ h => h) hPres01
        have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H1 := hPres01.2
        by_cases hchkZ : chk = 0#64
        · subst hchkZ
          have hm1_te : ∃ R, (cell (t := i32) (st + 164#64) te1 ⋆ R) m1 := by
            have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm;
              exact ⟨_, by fperm hm⟩
          obtain ⟨_, hm1_te⟩ := hm1_te
          sym => fsteps; ftactic =>
            exact hQ te1 te1 ngIdx0 ta0 ti0 bu0 H1 ext1 td1 m1 hta0 hti0 hbu0 (by
              omega) hle01 hKeep1
              (v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc1)
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_dec_extra_step hDec hchkZ hTc1 fun _ H2 m2 hle12 hTc2 => ?_
            have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H2 :=
              lkHeapLeOn_reach_trans hle01 (hle12.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
            have hm2_le : ∃ R, (cell (t := i32) (st + 156#64) hasLE ⋆ R) m2 := by
              have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem at hm; exact ⟨_, by fperm hm⟩
            obtain ⟨_, hm2_le⟩ := hm2_le
            by_cases hleZ : hasLE = 0#32
            · subst hleZ; sym => fsteps; ftactic =>
                exact hQ 0#32 te1 ngIdx0 ta0 ti0 bu0 H2 ext1 td1 m2 hta0 hti0 hbu0 (by
                  omega) hle02 hKeep1 hTc2
            · have hlpL2 := liveLpsIn_mono_on hle02 v2Step
                (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpR0) hlpL0
              have hlpR2 := v2RMono hle02 (heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpR0)
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lparams_to_levels_step hLp2L hTc2 hlpL2
                  (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hlpR2)
                  fun recLvls H3 m3 hle23 hrlL3 hTc3 => ?_
                have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H3 :=
                  lkHeapLeOn_reach_trans hle02 (hle23.anti fun p hp =>
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                by_cases hrlZ : recLvls = 0#64
                · subst hrlZ; sym => fsteps; ftactic =>
                    exact hQ 15#32 te1 ngIdx0 ta0 ti0 bu0 H3 ext1 td1 m3 hta0 hti0 hbu0 (by
                      omega) hle03 hKeep1
                      (v2_pos_tcPre_rebag (fun q => by simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc3)
                · have hrecNm3 := liveNameIn_mono_on hle03 v2Step (heapReach_mono_roots (fun q
                    hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hRecNmR0) hRecNm0
                  have hrecNmR3 := v2RMono hle03 (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hRecNmR0)
                  have hrecNmNe := v2_pos_liveName_ne_zero hrecNm3
                  have hm3_rn : ∃ R, (cell64 (st + 128#64) recNm ⋆ R) m3 := by
                    have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                      v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
                  obtain ⟨_, hm3_rn⟩ := hm3_rn
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hrecNmNe hTc3 (v2_liveName_liveObj hrecNm3)
                      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hrecNmR3)))
                      fun m4 _ hTc4 => ?_
                    let H4 := LkHeapMap.incAtN H3 recNm 1
                    have hle34 : H3 ⊆_heap H4 := lkHeapLe_of_incAtN H3 recNm 1
                    have hle04 := lkHeapLeOn_reach_trans hle03 (hle34.anti fun _ _ => trivial)
                    have hrecNm4 := liveNameIn_mono_on hle34 (fun _ _ _ _ =>
                      trivial) trivial hrecNm3
                    have hrlL4 := liveLevelsIn_mono_on hle34 (fun _ _ _ _ =>
                      trivial) trivial (hrlL3 hrlZ)
                    have hm4_rn : ∃ R, (cell64 (st + 128#64) recNm ⋆ R) m4 := by
                      have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                        v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
                    obtain ⟨_, hm4_rn⟩ := hm4_rn
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_rec_expr_mk_const_step hMkConst hrecNmNe hrlZ hTc4 hrecNm4 hrlL4
                        (fun u hu => by
                          simp only [List.mem_map] at hu; rcases hu with ⟨_, _,
                            rfl⟩; simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth])
                        fun rp0 H5 m5 hle45 hrp0E hTc5 => ?_
                      have hle05 := lkHeapLeOn_reach_trans hle04 (hle45.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                      refine wp_join_group (ts := [i64])
                        (fun (rp1, _) m6 => ∃ H6, (rp1 ≠ 0#64 → ∃ e, LiveExprIn H6 rp1 e) ∧
                          LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H6 ∧
                          v2IndTcPre st rt pool envRaw stRaw lh ln te1 H6 ext1 ed0 td1 lctxNodes
                            (bagAdd (v2BagOfOptPtr rp1) (bagAdd (v2BagOfOptPtr ngPfx) rest))
                            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices
                              params ta0
                              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0
                                uv0 vv0 xs0
                                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE
                                  nIdxInit mMaj nAdd indices added rulesArr F))) m6)
                        (fun _Jrp1 (rp1, ()) m6 ⟨H6, hrp1E, hle06, hTc6⟩ => by
                          refine wp_join_group (ts := [i64])
                            (fun (rp2, _) m7 => ∃ H7, (rp2 ≠ 0#64 → ∃ e, LiveExprIn H7 rp2 e) ∧
                              LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H7 ∧
                              v2IndTcPre st rt pool envRaw stRaw lh ln te1 H7 ext1 ed0 td1 lctxNodes
                                (bagAdd (v2BagOfOptPtr rp2) (bagAdd (v2BagOfOptPtr ngPfx) rest))
                                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0
                                  nindices params ta0
                                  (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0
                                    bu0 uv0 vv0 xs0
                                    (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE
                                      nIdxInit mMaj nAdd indices added rulesArr F))) m7)
                            (fun _Jrp2 (rp2, ()) m7 ⟨H7, hrp2E, hle07, hTc7⟩ => by
                              refine wp_join_group (ts := [i64])
                                (fun (recPre, _) m8 => ∃ H8, (recPre ≠ 0#64 → ∃ e,
                                  LiveExprIn H8 recPre e) ∧
                                  LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H8 ∧
                                  v2IndTcPre st rt pool envRaw stRaw lh ln te1 H8 ext1 ed0 td1
                                    lctxNodes (bagAdd (v2BagOfOptPtr recPre) (bagAdd (v2BagOfOptPtr
                                    ngPfx) rest))
                                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0
                                      nindices params ta0
                                      (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0
                                        ui0 bu0 uv0 vv0 xs0
                                        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE
                                          nIdxInit mMaj nAdd indices added rulesArr F))) m8)
                                (fun _Jrp3 (recPre, ()) m8 ⟨H8, hrecPreE, hle08, hTc8⟩ => by
                                  by_cases hrpZ : recPre = 0#64
                                  · subst hrpZ; sym => fsteps; ftactic =>
                                      exact hQ 15#32 te1 ngIdx0 ta0 ti0 bu0 H8 ext1 td1 m8 hta0 hti0
                                        hbu0 (by omega) hle08 hKeep1
                                        (v2_pos_tcPre_rebag (fun q => by
                                          simp [bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8)
                                  · have hle08_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H8 :=
                                      hle08.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                                    have hm8_ct : ∃ R, (cell64 (st + 80#64) ctors ⋆ R) m8 := by
                                      have hm := hTc8.2.2.2.2.2.2.2.2.2.2.2;
                                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                        v2RecBuildExtraMem v2RecFullExtraMem at hm; exact ⟨_, by
                                        fperm hm⟩
                                    obtain ⟨_, hm8_ct⟩ := hm8_ct
                                    sym => fsteps_nogrp; ftactic =>
                                      exact v2_cr_ctors_loop_wp (Q := Q) (recCi := recCi) (recLps :=
                                        lpP)
                                        (recLvls := recLvls) (rp0 := rp0) (rp1 := rp1) (rp2 := rp2)
                                        hIsSc hTag hDec hInc hDecArr hValApp hMkAppN hMkConst hMkApp
                                        hGet hCnm hCty hMkLoc hInst hInfer hWhnf hDeq hNgNe hTiNe
                                        hnpLe hniLe hctLen hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0
                                        hxs0 hidx0 hadd0 hrul0 hNgBud hArAll
                                        (lkListRealizes_monoOn hle08_k.to_lkHeapMonoOn v2Step
                                          (fun _ _ hp hc => by
                                            rcases hc with ⟨np, tp, hcc, hn, ht⟩
                                            exact ⟨np, tp, lkTwoZoneCtor_monoOn
                                              hle08_k.to_lkHeapMonoOn hp hcc,
                                              liveNameIn_mono_on hle08_k v2Step (TwoZoneReach.step
                                                hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
                                              liveExprIn_mono_on hle08_k v2Step (TwoZoneReach.step
                                                hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
                                          hctR0 hctL0)
                                        (v2RMono hle08_k hctR0)
                                        hrpZ (hrecPreE hrpZ) hIndNm0 hIndNmR0 hIndC0 hIndCR0 hLvls0
                                        hLvlDb hLvlsR0 hPfx0 hPar0 hle08 hKeep1 hTc8 hQ)
                                (fun _Jrp3 _ => by
                                  by_cases hrp2Z : rp2 = 0#64
                                  · subst hrp2Z; sym => fsteps; ftactic =>
                                      exact ⟨H7, (fun h => absurd rfl h), hle07, hTc7⟩
                                  · obtain ⟨rp2E, hrp2L7⟩ := hrp2E hrp2Z
                                    have hle07_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H7 :=
                                      hle07.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                                    have hm7_nm : ∃ R, (cell64 (st + 248#64) nMin ⋆ R) m7 := by
                                      have hm := hTc7.2.2.2.2.2.2.2.2.2.2.2;
                                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                        v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
                                    obtain ⟨_, hm7_nm⟩ := hm7_nm
                                    sym => fsteps; ftactic =>
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      refine v2_rec_mk_app_n_step (argPtrs := minors)
                                        (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                          cell64 (st + 16#64) envRaw ⋆
                                          cell (t := i32) (st + 164#64) te1 ⋆
                                            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                                          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32
                                            ⋆
                                          cell64 (st + 48#64) nparams ⋆
                                            cell64 (st + 64#64) indName ⋆
                                          cell64 (st + 104#64) indConst ⋆
                                            sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆
                                          cell64 (st + 216#64) nindices ⋆
                                            array64 (st + 272#64) params ⋆
                                          array64 (st + 2096#64) ta0 ⋆ cell64 (st + 96#64) levels ⋆
                                          cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
                                          cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
                                          array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
                                          array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
                                          array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
                                          v2RecFullExtraMem st lparams origTy ctors elimLvl isK
                                            hasLE nIdxInit mMaj nAdd indices added rulesArr F ⋆
                                          td1.mem (H7, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H7,
                                            ext1) envRaw)
                                        hMkAppN hrp2Z (by omega) (by omega) hTc7 hrp2L7
                                        (fun k hk hkl => by
                                          obtain ⟨fid, hfk, hfkR⟩ := hMin0 k hk hkl
                                          exact ⟨.fvar fid, liveExprIn_mono_on hle07_k v2Step hfkR
                                            hfk,
                                            heapReach_mono_roots (fun q hq => by
                                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega)
                                              (v2RMono hle07_k hfkR)⟩)
                                        (fun mx => by
                                          unfold v2IndTcSliceMem v2IndTcOuterMem
                                            v2IndPosExtraMem v2RecBuildExtraMem
                                          constructor <;> (intro h; fperm h))
                                        fun recPre H8 m8 hle78 hrecPreE hTc8 => ?_
                                      sym => fsteps; ftactic =>
                                        exact ⟨H8, hrecPreE, lkHeapLeOn_reach_trans hle07
                                          (hle78.anti fun p hp =>
                                          heapReach_mono_roots (fun q hq => by
                                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp),
                                          hTc8⟩))
                            (fun _Jrp2 _ => by
                              by_cases hrp1Z : rp1 = 0#64
                              · subst hrp1Z; sym => fsteps; ftactic =>
                                  exact ⟨H6, (fun h => absurd rfl h), hle06, hTc6⟩
                              · obtain ⟨rp1E, hrp1L6⟩ := hrp1E hrp1Z
                                have hle06_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H6 :=
                                  hle06.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                                have hmC6 := liveExprIn_mono_on hle06_k v2Step hmCR0 hmC0
                                have hmCR6 := v2RMono hle06_k hmCR0
                                have hmCNe := (v2_pos_expr_info (rt := rt) hmC6).1
                                have hm6_mC : ∃ R, (cell64 (st + 240#64) mC ⋆ R) m6 := by
                                  have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2;
                                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                    v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
                                obtain ⟨_, hm6_mC⟩ := hm6_mC
                                sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                  refine v2_pos_inc_step hInc hmCNe hTc6 (v2_pos_liveExpr_liveObj
                                    hmC6)
                                    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hmCR6)))
                                    fun m6a _ hTc6a => ?_
                                  let H6a := LkHeapMap.incAtN H6 mC 1
                                  have hle66a : H6 ⊆_heap H6a := lkHeapLe_of_incAtN H6 mC 1
                                  have hrp1L6a := liveExprIn_mono_on hle66a (fun _ _ _ _ =>
                                    trivial) trivial hrp1L6
                                  have hmC6a := liveExprIn_mono_on hle66a (fun _ _ _ _ =>
                                    trivial) trivial hmC6
                                  have hm6a_mC : ∃ R, (cell64 (st + 240#64) mC ⋆ R) m6a := by
                                    have hm := hTc6a.2.2.2.2.2.2.2.2.2.2.2;
                                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                      v2RecBuildExtraMem at hm; exact ⟨_, by fperm hm⟩
                                  obtain ⟨_, hm6a_mC⟩ := hm6a_mC
                                  have hTc6a_r := v2_pos_tcPre_rebag (R2 :=
                                    bagAdd (v2BagOfOptPtr rp1) (bagAdd (v2BagOfOptPtr mC) (bagAdd
                                    (v2BagOfOptPtr ngPfx) rest)))
                                    (fun q => by simp only [bagAdd]; omega) hTc6a
                                  sym => fsteps; ftactic =>
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    refine v2_rec_expr_mk_app_step hMkApp hrp1Z hmCNe hTc6a_r
                                      hrp1L6a hmC6a
                                      fun rp2 H7 m7 hle6a7 hrp2L hTc7 => ?_
                                    sym => fsteps; ftactic =>
                                      exact ⟨H7, fun hne => ⟨_, hrp2L hne⟩,
                                        lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans
                                          (hle66a.anti fun _ _ => trivial) (hle6a7.anti fun p hp =>
                                          heapReach_mono_roots (fun q hq => by
                                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)),
                                          hTc7⟩))
                        (fun _Jrp1 _ => by
                          by_cases hrp0Z : rp0 = 0#64
                          · subst hrp0Z; sym => fsteps; ftactic =>
                              exact ⟨H5, (fun h => absurd rfl h), hle05, hTc5⟩
                          · have hrp0L5 := hrp0E hrp0Z
                            have hle05_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H5 :=
                              hle05.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                            have hm5_np : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) m5 := by
                              have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2;
                                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm;
                                exact ⟨_, by fperm hm⟩
                            obtain ⟨_, hm5_np⟩ := hm5_np
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_rec_mk_app_n_step (argPtrs := params)
                                (Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                  cell64 (st + 16#64) envRaw ⋆
                                  cell (t := i32) (st + 164#64) te1 ⋆
                                    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                                  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                                  cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                                  cell64 (st + 104#64) indConst ⋆
                                    sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆
                                  cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta0 ⋆
                                  v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0
                                    bu0 uv0 vv0 xs0
                                    (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE
                                      nIdxInit mMaj nAdd indices added rulesArr F) ⋆
                                  td1.mem (H5, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H5,
                                    ext1) envRaw)
                                hMkAppN hrp0Z (by omega) (by omega) hTc5 hrp0L5
                                (fun k hk hkl => by
                                  obtain ⟨fid, hfk, hfkR⟩ := hPar0 k hk hkl
                                  exact ⟨.fvar fid, liveExprIn_mono_on hle05_k v2Step hfkR hfk,
                                    heapReach_mono_roots (fun q hq => by
                                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega)
                                      (v2RMono hle05_k hfkR)⟩)
                                (fun mx => by
                                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                  constructor <;> (intro h; fperm h))
                                fun rp1 H6 m6 hle56 hrp1E hTc6 => ?_
                              sym => fsteps; ftactic =>
                                exact ⟨H6, hrp1E, lkHeapLeOn_reach_trans hle05 (hle56.anti fun p
                                  hp => heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp), hTc6⟩)

end

#assert_std3 lk_v2_ind_check_rec_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRec
