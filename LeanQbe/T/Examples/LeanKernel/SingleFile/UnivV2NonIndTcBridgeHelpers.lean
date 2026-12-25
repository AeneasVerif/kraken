/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Non-Inductive Bridge-Closed Shared Helpers (`SingleFile/UnivV2NonIndTcBridgeHelpers`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Shared zero-`LkMpzAllocClosedOn` two-zone helpers used by both Plain (`hooks = 0#64`) and Live
Mode-V Kissat (`hooks = blk + 400#64 ≠ 0#64`) bridge-closed `hAdSound` proofs:
1. `v2NonInd_twoZoneExt_scratchOwn_to_ext` & `v2NonInd_twoZoneExt_ext_to_scratchOwn`,
2. `v2NonInd_liveCtor_{objTag,fieldGet,ctorGet0,scalarU8}`,
3. `v2NonInd_checkNoMf`, `v2NonInd_checkNoLb_lc`, `v2NonInd_checkDupUnivParams_nodup`,
4. `v2NonInd_tcDataMem_to_initMem`,
5. `v2NonInd_freeTc_keepF_step` & `v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_keepF`
   (preserving arbitrary outer `(ext0, F_rest)` predicates across compiled `lk_sf_v2_ad_*`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsNameLevelCtors (lkStringMemAt)
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState (lkExprMapMem lkExprPsetMem lkTcStateMem)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain FullWpBadHdr
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (sfScratchOwn sfTcStateInitMem)
open UnivDeclStepTotalSafeBase (sfSafeTcInv multiHeapInv_live_bounds)
open UnivAddDeclCoreWpBase (sep_tighten_r multiHeapInv_det_split)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicClose
open UnivTcBudgetStepSoundBase (sfTcSound_kBudget_mono)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundTop (sfTcAll7CicIn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcClearErrExtCoreSpec
  sfV2AdBridge_tcMem_to_region120)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2NonIndTcBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 kBudget

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgeHelpers leaked arch imports: {arch.toList}"

private theorem h_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem h_mTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem h_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact h_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem h_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact h_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs

private theorem h_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γ xs m Q1 X1 Q2 X2, lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (fun xs m Q _ =>
      lkTcFullRecBelow Γext K fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
  intro xs m Q1 Q2 _ _ h himp
  obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mp h
  refine (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mpr ⟨j, hj, ?_⟩
  cases j with
  | zero => exact hrec.elim
  | succ _ =>
    exact lkTcFullRecEnv_core_intro hcore
      (hspec _ xs m Q1 _ Q2 _ ((lkTcFullStepEnv_core hcore).mp hrec) himp)

private theorem h_tcAll7_of_lower {Frame : Type} {bud env oc lkenv v okV rt pool st tc invH}
    {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ)) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV tc invH 128 Γrec := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hMem : ∀ {fn : Fn}, fn ∈ lkTcCoreRecFns → fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs},
      fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) →
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) := by
    intro fn rk k xs m Q _ hrk hk hrec
    refine (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mpr
      ⟨kBudget 0 k rk 0, ?_, hrec⟩
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
  refine ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
        hLift (fn := lk_tc_is_def_eq)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
            fun _ H' _ hbr hm' h =>
              ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
      fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
        let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx x' (.sort u')
        ⟨hLift (fn := lk_tc_ensure_sort_core) (rk := 4)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
            fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
              let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
              ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
         hLift (fn := lk_tc_ensure_sort) (rk := 5)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) (Nat.le_refl 128) (by
            have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' =>
              ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (ok = true → P H' r))
              hk hv hm hfp hSe hSs hd hBw heT
              fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
                let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
                ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
            have hpos := kBudget_pos 0 128 5 0
            rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
            refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
              (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
            dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
            have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
              have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk
              unfold kBudget at hm1 ⊢; omega
            exact fullWrapExpEH hs hLe lean__tc_ensure_sort
              (hMem (by dsimp only [lkTcCoreRecFns]
                        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
              _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

private theorem h_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem h_liveExpr_hdr_data {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
        cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
  have hgo : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc → tag ≤ 11 →
      sc.take 8 = Int.toBytes 8 eV.data.toInt → 8 ≤ sc.length →
      e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
        hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
          cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
    intro tag objs sc hc htagLe htake hlen8
    obtain ⟨hdr, R0, htg, hoth, hfit, hmC⟩ := liveCtor_sep hinv hc
    have hsp := bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
      (sc.take 8) (sc.drop 8) 8 (by simp [hlen8]) (by rw [List.take_append_drop]; omega)
    rw [List.take_append_drop, htake] at hsp
    have hcell : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (Int.toBytes 8 eV.data.toInt) =
        cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data := rfl
    rw [hcell] at hsp; rw [hsp] at hmC
    have hcsGe : 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨_, hinvS⟩ := hinv
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hinvS
        have hcs := (hwf e o ho).2.2.2.2.2.2.1; dsimp only [LkObjCsSzWf] at hcs; rw [hpay] at hcs
        have hEqO : o.hdr = hdr := by
          obtain ⟨Fo, hFo⟩ := lkLiveHeapInv_obj_sep ⟨_, hinvS⟩ ho
          obtain ⟨Fh, hFh⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep hFo
          exact upHdrAt_det ⟨Fh, hFh⟩ ⟨_, by fperm hmC⟩
        rw [← hEqO]
        have hcsEq := (hcs objs sc rfl).1
        have hothE : o.hdr.other.toNat = objs.length := by rw [hEqO]; exact hoth
        omega
      · cases hp
    exact ⟨hc.1, hc.2.1, hdr, array64 (e + 8#64) objs ⋆
      bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) (sc.drop 8) ⋆ R0,
      by omega, hcsGe, by rw [hoth]; fperm hmC⟩
  have hsb : ∀ d : BitVec 64, scalarToBytes i64 d = Int.toBytes 8 d.toInt := fun d => by
    change Int.toBytes 8 (BitVec.setWidth 64 d).toInt = Int.toBytes 8 d.toInt
    rw [BitVec.setWidth_eq]
  have htk : ∀ (d : BitVec 64) (tl : List UInt8),
      (scalarToBytes i64 d ++ tl).take 8 = Int.toBytes 8 d.toInt := fun d tl => by
    rw [hsb, List.take_append_of_le_length (by rw [Int.toBytes_length]; decide),
      List.take_of_length_le (by rw [Int.toBytes_length]; decide)]
  have hlenS : ∀ (d : BitVec 64) (tl : List UInt8), 8 ≤ (scalarToBytes i64 d ++ tl).length :=
    fun d tl => by rw [hsb, List.length_append, Int.toBytes_length]; omega
  cases eV with
  | bvar _ | sort _ | fvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hgo hc (by decide) (htk _ _) (hlenS _ _)

private theorem h_liveCtor_fieldCell {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨_, _, _, _, _, hm⟩ := liveCtor_sep hinv hc
  have hA := univ_array64_cell_at (xs := objs) (i := i) hi (by omega) (by fperm hm)
  have hEq : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [hEq] at hA; exact ⟨_, hA⟩

private theorem h_liveName_to_upNameAt {rt p : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m) :
    ∀ {nm : LkName}, HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → UpNameAt m p nm := by
  intro nm; induction nm generalizing p with
  | anonymous => intro _ h; rw [LiveNameIn, LkName.Realizes] at h; subst h; simp [UpNameAt]
  | str pre bs ih =>
    intro hR ⟨pp, sp, hc, hpre, hbs⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hR (Or.inl ⟨1, [pp, sp], _, hc, List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := h_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := h_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.str pre bs).hash := by
      have hsb : scalarToBytes i64 (LkName.str pre bs).hash =
          Int.toBytes 8 (LkName.str pre bs).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre bs).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.str pre bs).hash) =
          cell64 (p + 24#64) (LkName.str pre bs).hash := by rw [hsb]; rfl
      rw [show ([pp, sp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hstr : lkStringMemAt sp bs m := by
      rcases hbs with ⟨_, _, hszLt, ⟨o, sz, arrCap, ulen, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · obtain ⟨_, hFs⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hFs; rw [hpay] at hFs
        dsimp only [LkObjPayload.atPtr] at hFs
        have hspB := bytes_append_split (sp + 32#64) bs [0] bs.length rfl
          (by simp only [List.length_append, List.length_singleton]; omega)
        rw [hspB] at hFs; exact ⟨hszLt, _, by fperm hFs⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, sp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hstr⟩
  | num pre k ih =>
    intro hR ⟨pp, kp, hc, hpre, hk⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hR (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_self⟩)
    have hkpR : HeapReach H (rcSupp R_bag) kp := TwoZoneReach.step hR
      (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := h_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := h_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.num pre k).hash := by
      have hsb : scalarToBytes i64 (LkName.num pre k).hash =
          Int.toBytes 8 (LkName.num pre k).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre k).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.num pre k).hash) =
          cell64 (p + 24#64) (LkName.num pre k).hash := by rw [hsb]; rfl
      rw [show ([pp, kp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hnat : UpNatAt m kp k := by
      unfold UpNatAt
      rcases hk with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
          hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
      · rw [ite_eq_left hle]
      · rw [ite_eq_right (by omega)]
        have hlt := hInv.2.2 kp eo mpA mpS mpD limbs lcap hkpR ho hpay
        have hwf0 : kp ≠ 0#64 ∧ isTaggedScalar kp = false := hInv.1.1 kp eo ho
        obtain ⟨_, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
        dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
        have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlt; omega)]
        rw [hmpSEq] at hF
        have hArr : ∀ (base : BitVec 64) (ls : List (BitVec 64)) (Fa : Mem 64 → Prop),
            (array64 base ls ⋆ Fa) m → ∀ i (hi : i < ls.length),
              UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi) := by
          intro base ls; induction ls generalizing base with
          | nil => intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
          | cons x xs ihA =>
            intro Fa hma i hi; rw [array64_cons] at hma
            cases i with
            | zero => exact ⟨_, by simpa using (by fperm hma : (cell64 base x ⋆ _) m)⟩
            | succ i' =>
              have h1 := ihA (base + 8#64) (cell64 base x ⋆ Fa) (by fperm hma) i'
                (Nat.lt_of_succ_lt_succ hi)
              have hEq : base + BitVec.ofNat 64 ((i' + 1) * 8) =
                  base + 8#64 + BitVec.ofNat 64 (i' * 8) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
              rwa [hEq]
        refine ⟨hwf0.1, hwf0.2, limbs, mpD, hpos,
          Nat.lt_trans hlt (by unfold lkMaxMpzLimbs; decide), htop, hval,
          ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, hArr mpD limbs _ (by fperm hF)⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, kp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hnat⟩

public section

/-! ## 1. Zero-`LkMpzAllocClosedOn` Two-Zone Scratch Ownership & TC Init Helpers -/

/-- Extracts `ext p = some (allocCap sz.toNat) ∧ p.toNat % 16 = 0` directly from
`LkTwoZoneExtInv` + `sfScratchOwn` (ZERO `LkMpzAllocClosedOn`!). -/
theorem v2NonInd_twoZoneExt_scratchOwn_to_ext {rt p sz : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hOwn : sfScratchOwn rt sz p m)
    (hpInF : ∀ mF, F mF → p ∈ mF) :
    ext p = some (allocCap sz.toNat) ∧ p.toNat % 16 = 0 := by
  obtain ⟨mZ, mF, hu0, hd0, ⟨_, hZ0⟩, hF⟩ := sep_iff.mp hm
  rw [h_persistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdomH, _, _, _, _, _,
    _, hcapPos, hrawInLive, hobjWf, hliveDom, hmZ⟩
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn
  have hMhW : (MultiHeapInv rt regs live ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mF)) m := by
    have t := sep_iff.mpr ⟨mZ, mF, hu0, hd0, hmZ, rfl⟩; fperm t
  obtain ⟨_, hMhW0, _⟩ := sep_tighten_r hMhW
  obtain ⟨_, hMhA0, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hMhW0 hMhA0
  have hlvW : live p = some (allocCap sz.toNat) := by rwa [hlvEq]
  obtain ⟨mMh, hmMh⟩ : ∃ mMh, MultiHeapInv rt regs live mMh := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hMhW; exact ⟨m1, h1⟩
  have hAl16 := (multiHeapInv_live_bounds hmMh hlvW).2.1
  have hNotZ : p ∉ mZ := fun hIn => by
    have hI := mem_inter_iff.mpr ⟨hIn, hpInF mF hF⟩
    rw [← inter_eq, hd0] at hI; exact Std.ExtHashMap.not_mem_empty hI
  rcases (hliveDom p).mp ⟨allocCap sz.toNat, hlvW⟩ with
    hInA | hInQ | ⟨hCapPos, hEqDs⟩ | ⟨c, hc⟩ | ⟨q, o, lcap, hqo, hmb⟩
  · exfalso; obtain ⟨o, ho⟩ := (hdomH p).mpr hInA
    exact hNotZ (h_sep_mem_of_left (by fperm hmZ : (lkHeapObjsMem H addrs ⋆ _) mZ)
      fun _ hO => by
        rw [lkHeapObjsMem_split_mem H hnd hInA ho] at hO
        exact h_sep_mem_of_left hO fun _ ha => by
          obtain ⟨_, hFh⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep (F := emp)
            (by rwa [sep_emp])
          exact h_sep_mem_of_left hFh fun _ h => cell64_mem_base h)
  · cases hInQ
  · exfalso; subst hEqDs
    obtain ⟨_, _, _, _, hLenEq⟩ := hcapPos hCapPos
    simp only [List.length_nil, Nat.zero_add] at hLenEq
    exact hNotZ (h_sep_mem_of_left (by fperm hmZ :
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ _) mZ) fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
        simp only [List.nil_append] at hD
        exact h_sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
  · exact ⟨(Option.some.inj ((hrawInLive p c hc).symm.trans hlvW)) ▸ hc, hAl16⟩
  · exfalso; rcases hqo with hqH | hqQ
    · have hqA := (hdomH q).mp ⟨o, hqH⟩
      have hwfO := hobjWf q o (Or.inl hqH)
      have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
      exact hNotZ (h_sep_mem_of_left (by fperm hmZ : (lkHeapObjsMem H addrs ⋆ _) mZ)
        fun _ hO => by
          rw [lkHeapObjsMem_split_mem H hnd hqA hqH] at hO
          exact h_sep_mem_of_left hO fun _ ha => by
            cases hp : o.pay with
            | mpz ma ms md ls lc =>
              rw [hp] at hmb hwfO; dsimp only [LkObjPayload.mpzBuf?] at hmb
              by_cases hmd : md = 0#64
              · rw [ite_eq_left hmd] at hmb; cases hmb
              · rw [ite_eq_right hmd] at hmb; injection hmb with hE1; injection hE1 with h1 h2
                subst h1 h2; dsimp only [LkHeapObj.atPtr] at ha; rw [hp] at ha
                dsimp only [LkObjPayload.atPtr] at ha; rw [ite_eq_right hmd] at ha
                have hfit := hwfO.2.2.2.2.2.1.2.2.2.2 hmd
                have h1 := sep_mono (P := array64 md ls) (P' := region md (ls.length * 8))
                  (fun _ h => by have := array64_to_region (by omega : 8 * ls.length ≤ 2 ^ 64) h
                                 rwa [Nat.mul_comm] at this) (by fperm ha)
                have h2 := sf_region_merge (a := md) (n₁ := ls.length * 8)
                  (n₂ := lc - ls.length * 8) (by omega) (by fperm h1)
                rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2
                exact h_sep_mem_of_left (by fperm h2 : (region md lc ⋆ _) _) fun _ hr =>
                  region_mem_base (by omega) hr
            | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _
            | task _ _ | ref _ | external _ _ | promise _ => rw [hp] at hmb; cases hmb)
    · cases hqQ

/-- Builds `sfScratchOwn rt sz p m` directly from `LkTwoZoneExtInv` + `ext p = some (allocCap
sz.toNat)`. -/
theorem v2NonInd_twoZoneExt_ext_to_scratchOwn {rt p sz : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hext : ext p = some (allocCap sz.toNat)) : sfScratchOwn rt sz p m := by
  obtain ⟨mZ, mF, hu0, hd0, ⟨_, hZ0⟩, _⟩ := sep_iff.mp hm
  rw [h_persistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, _, _, _, _, _, _, _, _,
    hrawInLive, _, _, hmZ⟩
  have hMh : (MultiHeapInv rt regs live ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mF)) m := by
    have t := sep_iff.mpr ⟨mZ, mF, hu0, hd0, hmZ, rfl⟩; fperm t
  exact ⟨regs, live, _, hMh, hrawInLive p _ hext⟩

/-- Splits `td.mem` into `sfTcStateInitMem ⋆ Ftc`. -/
theorem v2NonInd_tcDataMem_to_initMem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envPtr : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envPtr mT) :
    ∃ Ftc, (sfTcStateInitMem stRaw rt pool envPtr ⋆ Ftc) mT := by
  have hEm : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {mx : Mem 64},
      d.mem (H, ext) mp mx → ∃ Fm, (lkExprMapMem mp d.es d.cap d.len ⋆ Fm) mx := by
    intro d mp mx h; unfold LkDecodeExprMapData.mem at h
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
    · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
  have hEp : ∀ {d : LkDecodeExprPsetData} {sp : BitVec 64} {mx : Mem 64},
      d.mem (H, ext) sp mx → ∃ Fm, (lkExprPsetMem sp d.es d.cap d.len ⋆ Fm) mx := by
    intro d sp mx h; unfold LkDecodeExprPsetData.mem at h
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
    · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨F0, hm0⟩ := sep_ex_l.mp (sep_mono (P := td.c0.mem (H, ext) (stRaw + 40#64))
    (fun _ => hEm) (by fperm hmT))
  obtain ⟨F1, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.c1.mem (H, ext) (stRaw + 64#64))
    (fun _ => hEm) (by fperm hm0))
  obtain ⟨F2, hm2⟩ := sep_ex_l.mp (sep_mono (P := td.c2.mem (H, ext) (stRaw + 88#64))
    (fun _ => hEm) (by fperm hm1))
  obtain ⟨F3, hm3⟩ := sep_ex_l.mp (sep_mono (P := td.c3.mem (H, ext) (stRaw + 112#64))
    (fun _ => hEm) (by fperm hm2))
  obtain ⟨F4, hm4⟩ := sep_ex_l.mp (sep_mono (P := td.c4.mem (H, ext) (stRaw + 136#64))
    (fun _ => hEm) (by fperm hm3))
  obtain ⟨F5, hm5⟩ := sep_ex_l.mp (sep_mono (P := td.s0.mem (H, ext) (stRaw + 160#64))
    (fun _ => hEp) (by fperm hm4))
  obtain ⟨F6, hm6⟩ := sep_ex_l.mp (sep_mono (P := td.s1.mem (H, ext) (stRaw + 184#64))
    (fun _ => hEp) (by fperm hm5))
  refine ⟨F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6, ?_⟩
  have hTc : (lkTcStateMem stRaw rt pool envPtr td.ngPfx td.ngIdx
      td.c0.es td.c0.cap td.c0.len td.c1.es td.c1.cap td.c1.len
      td.c2.es td.c2.cap td.c2.len td.c3.es td.c3.cap td.c3.len
      td.c4.es td.c4.cap td.c4.len td.s0.es td.s0.cap td.s0.len
      td.s1.es td.s1.cap td.s1.len td.envVer ⋆ (F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6)) mT := by
    unfold lkTcStateMem; fperm hm6
  exact sep_mono (fun _ hm' => ⟨td.ngPfx, td.ngIdx, td.c0.es, td.c0.cap, td.c0.len,
    td.c1.es, td.c1.cap, td.c1.len, td.c2.es, td.c2.cap, td.c2.len,
    td.c3.es, td.c3.cap, td.c3.len, td.c4.es, td.c4.cap, td.c4.len,
    td.s0.es, td.s0.cap, td.s0.len, td.s1.es, td.s1.cap, td.s1.len, td.envVer,
    LkHeapMap.empty, [], List.nodup_nil,
    (fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩),
    (fun _ _ h => nomatch h), by simp only [lkHeapObjsMem, sep_emp]; exact hm'⟩) hTc

/-! ## 2. Live Ctor Accessors & Structural Flag Checkers (`Nodup`, `lkExprLC`) -/

/-- Live constructor tag read (`lkObjTagSpec`). -/
theorem v2NonInd_liveCtor_objTag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htag : tag < 2 ^ 32) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  obtain ⟨hdr, _, ht, _, _, hm⟩ := liveCtor_sep hinv hc
  refine ⟨hdr, _, by fperm hm, ?_⟩
  have htw : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag]
  rwa [htw]

/-- Live constructor field read (`lkFieldGetSpec`). -/
theorem v2NonInd_liveCtor_fieldGet {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hR⟩ := h_liveCtor_fieldCell hinv hc i hi; exact ⟨objs[i]'hi, R, hR, hQ⟩

/-- Live constructor field-0 read (`lkCtorGetSpec`). -/
theorem v2NonInd_liveCtor_ctorGet0 {rt p x : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {xs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (x :: xs) sc)
    (hQ : Q (x, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hR⟩ := h_liveCtor_fieldCell hinv hc 0 (by simp)
  exact ⟨x, R, by simpa using hR, hQ⟩

/-- Live constructor scalar-byte-0 read (`lkScalarU8GetSpec`). -/
theorem v2NonInd_liveCtor_scalarU8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {tl : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: tl))
    (hQ : Q (b0.toBitVec.setWidth 32, ()) m) :
    lkScalarU8GetSpec (objs.length * 8) (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hB : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (b0 :: tl) =
      (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b0.toBitVec ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 1#64) tl) := by
    have hsp := bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b0] tl 1 rfl
      (by simp only [List.cons_append, List.nil_append]; omega)
    rw [show ([b0] : List UInt8) ++ tl = b0 :: tl from rfl] at hsp; rw [hsp]; congr 1
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]
    cases b0 with | ofBitVec v => simp
  rw [hB] at hmC; exact ⟨b0.toBitVec, _, by fperm hmC, hQ⟩

/-- Live `lkCheckNoMVarNoFVarSpec` step. -/
theorem v2NonInd_checkNoMf {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, htagLe, hcs, hF⟩ := h_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : hdr.tag.toNat < 256 := hdr.tag.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF; exact ⟨eV.data, _, by fperm hF, hQ _⟩

/-- Live `lkCheckNoLooseBVarsSpec` step delivering `rc = 0#32 → lkExprLC eV`! -/
theorem v2NonInd_checkNoLb_lc {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkExprLC eV) → Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, _, hcs, hF⟩ := h_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ 13#32 (fun h => absurd h (by decide))
  rw [ite_eq_right ht0, ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF
  refine ⟨eV.data, _, by fperm hF, hQ _ fun h0 => ?_⟩
  by_cases hlb : lkDataLooseBVarRange eV.data ≠ 0
  · rw [ite_eq_left hlb] at h0; exact absurd h0 (by decide)
  · exact lkExprLC_of_live_data_zero he (Classical.not_not.mp hlb)

/-- Live `lkCheckDupUnivParamsSpec` step delivering `rc = 0#32 → lps.Nodup`! -/
theorem v2NonInd_checkDupUnivParams_nodup {rt lp : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} {Q : Post [i32]} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m)
    {lps : List LkName} (hlpR : HeapReach H (rcSupp R_bag) lp) (hlp : LiveLpsIn H lp lps)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lps.Nodup) → Q (rc, ()) m) :
    lkCheckDupUnivParamsSpec (0#64, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hgo : ∀ (cur : BitVec 64) (xs : List LkName),
      HeapReach H (rcSupp R_bag) cur → LiveLpsIn H cur xs →
      cur ≠ 0#64 ∧ lkUpNameListAt m xs cur := by
    intro cur xs; induction xs generalizing cur with
    | nil =>
      intro _ h; rw [LiveLpsIn, LkListRealizes] at h; subst h
      exact ⟨by decide, by simp [lkUpNameListAt, isTaggedScalar]⟩
    | cons a as ih =>
      intro hcR h; rcases h with ⟨ap, tl, hc, ha, htl⟩
      have haR : HeapReach H (rcSupp R_bag) ap :=
        TwoZoneReach.step hcR (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_self⟩)
      have htlR : HeapReach H (rcSupp R_bag) tl := TwoZoneReach.step hcR
        (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      obtain ⟨_, htlU⟩ := ih tl htlR htl
      obtain ⟨R0, hR0⟩ := h_liveCtor_fieldCell hinv hc 0 (by simp)
      obtain ⟨R1, hR1⟩ := h_liveCtor_fieldCell hinv hc 1 (by simp)
      exact ⟨hc.1, hc.2.1, ap, tl, R0, R1, by simpa using hR0, by simpa using hR1,
        h_liveName_to_upNameAt hInv hinv haR ha, htlU⟩
  obtain ⟨hne, hUp⟩ := hgo lp lps hlpR hlp
  dsimp only [lkCheckDupUnivParamsSpec]; rw [ite_eq_right hne]
  refine ⟨lps, hUp, hQ _ fun h0 => ?_⟩
  by_cases hnd : lps.Nodup
  · exact hnd
  · rw [ite_eq_right hnd] at h0; exact absurd h0 (by decide)

/-! ## 3. Frame-Preserving `free_tc` & 4-Adapter Outer-Frame Preservation Walkers -/

/-- Frame-preserving `sfWriteOptU32` + `lk_sf_v2_free_tc` step: preserves `(ext0, F_rest)`
verbatim into `m4` (used to preserve `SfScratchOwned` in Plain mode AND `envPtr` table shape in
Live Kissat Mode-V!). -/
theorem v2NonInd_freeTc_keepF_step
    {rt stRaw hooks tc outErr r : BitVec 64} {errOut : BitVec 32} {H_tc : LkHeapMap}
    {lh ln lp lps rd mrd fl d1 d2 dn natMax : BitVec 64}
    {ds er te pad err0 : BitVec 32} {tcCap : Nat} {ext0 : AllocMap} {R_keep : Bag}
    {F_rest : Mem 64 → Prop} {m2 : Mem 64} {Q : Mem 64 → Prop}
    (htc0 : tc ≠ 0#64) (houtNe : outErr ≠ 0#64)
    (h120 : 120 ≤ tcCap) (hfitTc : tc.toNat + tcCap < 2 ^ 64) (hextNone : ext0 tc = none)
    (hlhSc : lh = 0#64 ∨ isTaggedScalar lh = true)
    (hV2 : v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep)))
    (hFr0 : LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hm2 : (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl te pad d1 d2 dn hooks natMax ⋆
      region (tc + 120#64) (tcCap - 120) ⋆
      cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest) m2)
    (hQ : ∀ (H_end : LkHeapMap) (m4 : Mem 64),
      (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆
        cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m4 → Q m4) :
    ∃ (te' : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te' ⋆ R) m2 ∧
      te' = te ∧
      sfWriteOptU32 outErr errOut m2 fun m3 =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tc, ())
          (fun () m4 => Q m4) m3 := by
  refine ⟨te, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, rfl, ?_⟩
  dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
  refine ⟨err0, _, by fperm hm2, fun m3 hm3 => ?_⟩
  have hFr0W : LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) := by
    have h1 := v2_extFramed_cell32_upd (a := outErr) (v1 := err0) (v2 := errOut)
      (F := cell64 stRaw rt ⋆ F_rest) (fun q c hqc mx hmx => hFr0 q c hqc mx (by fperm hmx))
    exact fun q c hqc mx hmx => h1 q c hqc mx (by fperm hmx)
  dsimp only [lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htc0]
  refine ⟨stRaw, rt, _, by unfold lkTypeCheckerMem at hm3; fperm hm3, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
  refine ⟨stRaw, rt, te, pad, d1, d2, dn, _, by unfold lkTypeCheckerMem at hm3; fperm hm3,
    fun m3a hm3a => ?_⟩
  let F_tcClr : Mem 64 → Prop :=
    lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl 0#32 pad 0#64 0#64 0#64 hooks natMax ⋆
    region (tc + 120#64) (tcCap - 120) ⋆
    cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest
  have hm3a' : (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m3a :=
    by dsimp only [F_tcClr]; unfold lkTypeCheckerMem; fperm hm3a
  have hFr1 : LkExtFramed (ext0.insert tc tcCap) F_tcClr := by
    intro q c hqc mx hmx
    by_cases hqt : q = tc
    · subst hqt
      exact h_sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        (lkTypeCheckerMem q stRaw lh ln lp ds er lps rd mrd fl 0#32 pad 0#64 0#64 0#64 hooks
          natMax ⋆ _) mx)
        fun _ hTcM => region_mem_base (by decide) (sfV2AdBridge_tcMem_to_region120 hTcM)
    · rw [AllocMap.insert_ne _ hqt] at hqc
      exact h_sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        ((cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) ⋆ _) mx)
        fun _ hR => hFr0W q c hqc _ hR
  have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
      (K0 : Mem 64 → Prop),
      LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m0 →
      (∀ H1 m1, LkAlgHeapInvLe 0 H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m1 → K0 m1) →
      (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 hSt0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
        funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
      exact lkAlgLe_dec hFr1 (hEqR ▸ hSt0) hm0 fun _ H1 m1 _ _ hSt1 hm1 => hk0 H1 m1 hSt1 hm1
    · rw [ite_eq_right hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
        funext p; simp [hx]
      exact hk0 H0 m0 (hEqR ▸ hSt0) hm0
  let R_base : BitVec 64 → Nat := bagAdd (v2BagOfOptPtr r) R_keep
  have hAlg0 : LkAlgHeapInvLe 0 H_tc (fun p =>
      ((R_base p + (if dn ≠ 0#64 ∧ p = dn then 1 else 0)) +
        (if d2 ≠ 0#64 ∧ p = d2 then 1 else 0)) +
      (if d1 ≠ 0#64 ∧ p = d1 then 1 else 0)) := by
    refine (v2HeapInv_weaken (fun p => ?_) hV2).1
    dsimp only [R_base, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty]
    have hOpt : ∀ (x : BitVec 64),
        (if x ≠ 0#64 ∧ p = x then 1 else 0) =
          (if x = 0#64 then bagEmpty else bagSingle x) p := fun x => by
      by_cases hx : x = 0#64 <;> by_cases hpx : p = x <;> simp [hx, hpx, bagEmpty, bagSingle]
    rw [hOpt dn, hOpt d2, hOpt d1]; omega
  refine hDecOpt d1 H_tc _ m3a _ hAlg0 hm3a' fun H1 m3b hAlg1 hm3b => ?_
  refine hDecOpt d2 H1 _ m3b _ hAlg1 hm3b fun H2 m3c hAlg2 hm3c => ?_
  refine hDecOpt dn H2 R_base m3c _ hAlg2 hm3c fun H3 m3d _ hm3d => ?_
  refine ⟨stRaw, rt, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d, ?_⟩
  dsimp only [lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
  refine ⟨lh, ln, lp, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d,
    fun m3e hm3e => ?_⟩
  refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hlhSc]
  refine ⟨lps, hooks, _, by fperm hm3e, fun m3f hm3f => ?_⟩
  have hReg120 : (region tc 120 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m3f := by
    have hTcM : (lkTypeCheckerMem tc stRaw 1#64 0#64 lp ds er 0#64 rd mrd fl 0#32 pad
        0#64 0#64 0#64 0#64 natMax ⋆
        (region (tc + 120#64) (tcCap - 120) ⋆
         LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest)) m3f := by
      unfold lkTypeCheckerMem; fperm hm3f
    have h1 := sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) hTcM
    fperm h1
  have hRegCap : (region tc tcCap ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m3f := by
    have h1 : ((region tc 120 ⋆ region (tc + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest)) m3f := by fperm hReg120
    rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at h1; fperm h1
  have hEraseEq : (ext0.insert tc tcCap).erase tc = ext0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqt : q = tc
    · subst hqt; simp [hextNone]
    · simp [hqt]
  refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext0 tc tcCap)
    (hEraseEq.symm ▸ hFr0W) (by fperm hRegCap) fun m4 hm4 => by
      rw [hEraseEq] at hm4; exact hQ H3 m4 (by fperm hm4)

/-- Frame-preserving `lk_sf_v2_ad_check` witness for an arbitrary post-`free_tc` property `Qout`
carried across `hExitInv`. -/
theorem v2NonInd_adCheck_keepF
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw e lp outErr : BitVec 64} {le err0 : BitVec 32}
    {eE : LkExpr} {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag}
    {td : LkDecodeTcStateData} {F_rest : Mem 64 → Prop} {m : Mem 64} {Qout : Mem 64 → Prop}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
      F_rest) m)
    (hOkV : okV lps)
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S e ∧ LiveExprIn H1 e eE ∧ LiveLpsIn H1 lp lps)
    (hExitInv : ∀ tc r H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn hooks natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) m2 ∧
        ∀ (H_end : LkHeapMap) (errOut : BitVec 32) (m4 : Mem 64),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆
            cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest0) m4 → Qout m4)
    (hLvlB : LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envPtr, 1#32, e, lp, outErr, ()) m
      (fun (raw, ()) m4 => raw ≠ 0#64 → Qout m4) (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSe, hdE, hdlp⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have hChk := (h_tcAll7_of_lower hmE hs hdI hdE').2.2.2.1 (X := fun _ _ _ _ => False)
    (Nat.le_refl 128) hOkV hInv1 hfp hSe hdE hdlp rfl hLvlB
  refine h_lkTcFullRecBelow_core_mono (fn := lk_tc_check)
    (by dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => h_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChk
    fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, _⟩ => ?_
  rcases hExitInv tc r H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2', hFin⟩
  obtain ⟨te1, R1, hTe1, hEqTe, hW1⟩ := v2NonInd_freeTc_keepF_step
    (errOut := if r = 0#64 ∧ lkSfTcErrToAdErr te0 = 0#32 then 13#32 else lkSfTcErrToAdErr te0)
    (Q := fun m4 => r ≠ 0#64 → Qout m4) htc0 houtNe h120 hfitTc hextNone hlhSc hV2' hFr0' hm2'
    fun H_end m4 hm4 _ => hFin H_end _ m4 hm4
  subst hEqTe; exact ⟨te1, R1, hTe1, hW1⟩

/-- Frame-preserving `lk_sf_v2_ad_ensure_sort` witness. -/
theorem v2NonInd_adEnsureSort_keepF
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw sortEPtr tyPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {sE : LkExpr} {x' sortE' : VExpr} {w : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Qout : Mem 64 → Prop}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
      F_rest) m)
    (hOkV : okV lps) (hlcS : lkExprLC sE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrS : TrExprS env lkenv lps .empty sE sortE') (hBw : w.eval v ≤ 8)
    (hx : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE')
    (hsT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧ LiveExprIn H1 sortEPtr sE)
    (hExitInv : ∀ tc r H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn hooks natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) m2 ∧
        ∀ (H_end : LkHeapMap) (errOut : BitVec 32) (m4 : Mem 64),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆
            cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest0) m4 → Qout m4) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envPtr, 1#32, sortEPtr, tyPtr, outErr, ()) m
      (fun (raw, ()) m4 => raw ≠ 0#64 → Qout m4) (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSsp, hSty, hdSE⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have hEs := ((h_tcAll7_of_lower hmE hs hdI hdE').2.2.2.2.1 (X := fun _ _ _ _ => False)
    (Nat.le_refl 128) hOkV hInv1 hfp hSsp hSty ⟨sE, hdSE, hlcS, hcohS, htrS⟩ hBw hx hsT).2
  dsimp only [t3, t1] at hEs
  refine h_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => h_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hEs
    fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, _⟩ => ?_
  rcases hExitInv tc r H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2', hFin⟩
  obtain ⟨te1, R1, hTe1, hEqTe, hW1⟩ := v2NonInd_freeTc_keepF_step
    (errOut := if r = 0#64 ∧ lkSfTcErrToAdErr te0 = 0#32 then 7#32 else lkSfTcErrToAdErr te0)
    (Q := fun m4 => r ≠ 0#64 → Qout m4) htc0 houtNe h120 hfitTc hextNone hlhSc hV2' hFr0' hm2'
    fun H_end m4 hm4 _ => hFin H_end _ m4 hm4
  subst hEqTe; exact ⟨te1, R1, hTe1, hW1⟩

/-- Frame-preserving `lk_sf_v2_ad_is_prop` witness. -/
theorem v2NonInd_adIsProp_keepF
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw tyPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Qout : Mem 64 → Prop}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
      F_rest) m)
    (hOkV : okV lps) (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hTySort : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S tyPtr ∧ LiveExprIn H1 tyPtr tyE)
    (hExitInv : ∀ tc H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr 0#64) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn hooks natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) m2 ∧
        ∀ (H_end : LkHeapMap) (errOut : BitVec 32) (m4 : Mem 64),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆
            cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest0) m4 → Qout m4) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envPtr, 1#32, tyPtr, outErr, ()) m
      (fun (r, ()) m4 => r ≠ 0#32 → Qout m4) (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.2.1 _ m _ _ ?_; dsimp only [lkSfAdIsPropSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSty, hdTy⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have hpre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty true tyE ∨
      ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
    by_cases hsrt : ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
    · exact Or.inr hsrt
    · exact Or.inl ⟨(fun hc => by cases hc), fun _ =>
        ⟨⟨ty', .sort u, htrTy, hTySort⟩, fun uE u' hst huL => False.elim (hsrt ⟨uE, u', hst, huL⟩)⟩⟩
  have hIp := (h_tcAll7_of_lower hmE hs hdI hdE').2.2.2.2.2 (X := fun _ _ _ _ => False)
    (Nat.le_refl 128) hOkV hInv1 hfp hSty hdTy hlcTy hpre
  refine h_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
    (by dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => h_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIp
    fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, _⟩ => ?_
  rcases hExitInv tc H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2', hFin⟩
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    obtain ⟨te1, R1, hTe1, hEqTe, hW1⟩ := v2NonInd_freeTc_keepF_step
      (errOut := if lkSfTcErrToAdErr te0 = 0#32 then 13#32 else lkSfTcErrToAdErr te0)
      (Q := fun m4 => (0#32 : BitVec 32) ≠ 0#32 → Qout m4) htc0 houtNe h120 hfitTc hextNone hlhSc
      hV2' hFr0' hm2' fun _ _ _ h => absurd rfl h
    subst hEqTe; exact ⟨te1, R1, hTe1, hW1⟩
  · rw [ite_eq_right h2]
    obtain ⟨_, _, _, _, hW1⟩ := v2NonInd_freeTc_keepF_step (errOut := 0#32)
      (Q := fun m4 => (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 → Qout m4) htc0 houtNe h120
      hfitTc hextNone hlhSc hV2' hFr0' hm2' fun H_end m4 hm4 _ => hFin H_end 0#32 m4 hm4
    exact hW1

/-- Frame-preserving `lk_sf_v2_ad_is_def_eq` witness. -/
theorem v2NonInd_adIsDefEq_keepF
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw tPtr sPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {tE sE : LkExpr} {t' s' : VExpr} {w u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Qout : Mem 64 → Prop}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
      F_rest) m)
    (hOkV : okV lps) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (htW : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w))
    (hsU : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S tPtr ∧ S sPtr ∧ LiveExprIn H1 tPtr tE ∧ LiveExprIn H1 sPtr sE)
    (hExitInv : ∀ tc H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr 0#64) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn hooks natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr err1 ⋆ F_rest0) m2 ∧
        ∀ (H_end : LkHeapMap) (errOut : BitVec 32) (m4 : Mem 64),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆
            cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest0) m4 → Qout m4) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] (ctxRaw, envPtr, 1#32, tPtr, sPtr, outErr, ()) m
      (fun (r, ()) m4 => r ≠ 0#32 → Qout m4) (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.2.2 _ m _ _ ?_; dsimp only [lkSfAdIsDefEqSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSt, hSs, hdt, hds⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have hPair : TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v .empty tE sE t' s' (.sort w) :=
    Or.inl ⟨htW, Or.inl ⟨.sort u, hsU⟩⟩
  have hDeq := (h_tcAll7_of_lower hmE hs hdI hdE').2.2.1 (X := fun _ _ _ _ => False)
    (Nat.le_refl 128) hOkV hInv1 hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hPair
  refine h_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
    (by dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => h_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDeq
    fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, _⟩ => ?_
  rcases hExitInv tc H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2', hFin⟩
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    obtain ⟨te1, R1, hTe1, hEqTe, hW1⟩ := v2NonInd_freeTc_keepF_step
      (errOut := if lkSfTcErrToAdErr te0 = 0#32 then 13#32 else lkSfTcErrToAdErr te0)
      (Q := fun m4 => (0#32 : BitVec 32) ≠ 0#32 → Qout m4) htc0 houtNe h120 hfitTc hextNone hlhSc
      hV2' hFr0' hm2' fun _ _ _ h => absurd rfl h
    subst hEqTe; exact ⟨te1, R1, hTe1, hW1⟩
  · rw [ite_eq_right h2]
    obtain ⟨_, _, _, _, hW1⟩ := v2NonInd_freeTc_keepF_step (errOut := 0#32)
      (Q := fun m4 => (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 → Qout m4) htc0 houtNe h120
      hfitTc hextNone hlhSc hV2' hFr0' hm2' fun H_end m4 hm4 _ => hFin H_end 0#32 m4 hm4
    exact hW1

end

#assert_std3 v2NonInd_twoZoneExt_scratchOwn_to_ext
#assert_std3 v2NonInd_twoZoneExt_ext_to_scratchOwn
#assert_std3 v2NonInd_tcDataMem_to_initMem
#assert_std3 v2NonInd_liveCtor_objTag
#assert_std3 v2NonInd_liveCtor_fieldGet
#assert_std3 v2NonInd_liveCtor_ctorGet0
#assert_std3 v2NonInd_liveCtor_scalarU8
#assert_std3 v2NonInd_checkNoMf
#assert_std3 v2NonInd_checkNoLb_lc
#assert_std3 v2NonInd_checkDupUnivParams_nodup
#assert_std3 v2NonInd_freeTc_keepF_step
#assert_std3 v2NonInd_adCheck_keepF
#assert_std3 v2NonInd_adEnsureSort_keepF
#assert_std3 v2NonInd_adIsProp_keepF
#assert_std3 v2NonInd_adIsDefEq_keepF

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
