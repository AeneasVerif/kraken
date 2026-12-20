/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 4 (`SingleFile/UnivTcMemSafeLowerPart4`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) complete discharge of ALL
`41/41` fields of Part 4/4 (`TcMsEnvOps`) directly inside closed zero-mock
`sfTcTotalTermCompiledEnv Ψ` -> `sfMsEnvOps_compiled`:
- `envFind_ok`, `isQuotInit_ok`
- `listLength_{lps,lvls}_ok`, `listHead_{lps,lvls}_ok`, `listTail_{lps,lvls}_ok`
- `cinfo{Lparams,Type,Name,Hints,IsUnsafe,IsDefn,IsInduct,IsCtor,IsRec,Val}_ok`, `defnValSafety_ok`
- `inductVal{Ctors,HasProj,Nparams,HasEta,HasLargeElim}_ok`, `ctorVal{Induct,Nparams,Nfields}_ok`,
  `ctorGet_inductCval_ok`, `cvalName_ok`
- `recVal{Rules,MajorInduct,MajorIdx,K,Nparams,Nmotives,Nminors}_ok`, `getRecRuleFor_ok`,
  `recRule{Nfields,Rhs}_ok`, `rh{Compare,IsRegular}_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart4

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
  (liveHeap_cinfoIsUnsafe_d liveHeap_ctor_sc_u8_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec (lkAlg_getRecRuleFor_live)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivTcMemSafeLowerPart4 must remain arch-free; found {bad}"
end

/-! ## 1. Compact Read-Only Projection Helpers -/

private theorem liveCtor_fieldGet_4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {idx : Nat} {Q : Post [i64]}
    {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hi : idx < objs.length) (_hfit : 8 + idx * 8 < 2 ^ 64)
    (hQ : Q (objs[idx]'hi, ()) m) :
    lkFieldGetSpec idx (p, ()) m Q X := by
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
  obtain ⟨R, hR⟩ := hfld idx hi
  have haddr : p + 8#64 + BitVec.ofNat 64 (8 * idx) = p + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr] at hR
  exact ⟨objs[idx]'hi, R, hR, hQ⟩

private theorem liveCtor_scalarU8Get_4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {k off : Nat} {Q : Post [i32]}
    {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hk : k < sc.length) (hoff : off = objs.length * 8 + k)
    (hfit : 8 + objs.length * 8 + sc.length < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkScalarU8GetSpec off (p, ()) m Q X := by
  obtain ⟨R, hR⟩ := liveHeap_ctor_sc_u8_d hinv hc hk hfit
  rw [← show 8 + off = 8 + objs.length * 8 + k by omega] at hR
  exact ⟨(sc[k]'hk).toBitVec, R, hR, hQ _⟩

private theorem liveCInfo_to_cval_4 {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {ci : BitVec 64} {cinfo : LkConstInfo}
    (hci : LiveCInfoIn H ci cinfo) (hRci : RcReachMs R_env R H ci) :
    ∃ (tag : Nat) (vp cvp np lpp typ : BitVec 64) (vobjs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vobjs) vsc ∧
      LkTwoZoneCtor H LkPersistMap.empty cvp 0 [np, lpp, typ] [] ∧
      LiveNameIn H np cinfo.toConstantVal.name ∧ RcReachMs R_env R H np ∧
      LiveLpsIn H lpp cinfo.toConstantVal.levelParams ∧ RcReachMs R_env R H lpp ∧
      LiveExprIn H typ cinfo.toConstantVal.type ∧ RcReachMs R_env R H typ := by
  have mk : ∀ {tag : Nat} {vp cvp : BitVec 64} {vobjs : List (BitVec 64)} {vsc : List UInt8}
      {cv : LkConstantVal},
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] →
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vobjs) vsc →
      cv.Realizes H LkPersistMap.empty cvp →
      ∃ (tag' : Nat) (vp' cvp' np lpp typ : BitVec 64) (vo : List (BitVec 64)) (vs : List UInt8),
        LkTwoZoneCtor H LkPersistMap.empty ci tag' [vp'] [] ∧
        LkTwoZoneCtor H LkPersistMap.empty vp' 0 (cvp' :: vo) vs ∧
        LkTwoZoneCtor H LkPersistMap.empty cvp' 0 [np, lpp, typ] [] ∧
        LiveNameIn H np cv.name ∧ RcReachMs R_env R H np ∧
        LiveLpsIn H lpp cv.levelParams ∧ RcReachMs R_env R H lpp ∧
        LiveExprIn H typ cv.type ∧ RcReachMs R_env R H typ := by
    intro tag vp cvp vobjs vsc cv hcCi hcVp hcv
    rcases hcv with ⟨np, lpp, typ, hcCv, hnm, hlps, hty⟩
    have hRvp : RcReachMs R_env R H vp := rcReachMs_child_ctor hRci hcCi (by simp)
    have hRcvp : RcReachMs R_env R H cvp := rcReachMs_child_ctor hRvp hcVp (by simp)
    exact ⟨tag, vp, cvp, np, lpp, typ, vobjs, vsc, hcCi, hcVp, hcCv,
      hnm, rcReachMs_child_ctor hRcvp hcCv (by simp),
      hlps, rcReachMs_child_ctor hRcvp hcCv (by simp),
      hty, rcReachMs_child_ctor hRcvp hcCv (by simp)⟩
  cases cinfo with
  | axInfo v => rcases hci with ⟨vp, hcCi, cvp, hcVp, hcv⟩; exact mk hcCi hcVp hcv
  | defnInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | thmInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | opaqueInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | quotInfo v => rcases hci with ⟨vp, hcCi, cvp, hcVp, hcv⟩; exact mk hcCi hcVp hcv
  | inductInfo v =>
    rcases hci with ⟨vp, hcCi, _, cvp, _, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | ctorInfo v =>
    rcases hci with ⟨vp, hcCi, cvp, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | recInfo v =>
    rcases hci with ⟨vp, hcCi, cvp, _, _, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv

private theorem liveCInfo_isKind_4 {rt : BitVec 64} {H : LkHeapMap} {ci : BitVec 64}
    {cinfo : LkConstInfo} {k : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ci cinfo)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → match k.toNat with
        | 1 => ∃ dv, cinfo = .defnInfo dv
        | 5 => ∃ iv, cinfo = .inductInfo iv
        | 6 => ∃ cv, cinfo = .ctorInfo cv
        | 7 => ∃ rv, cinfo = .recInfo rv
        | _ => True) → Q (r, ()) m) :
    lkCinfoIsKindSpec k (ci, ()) m Q X := by
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  have go : ∀ {tag : Nat} {vp : BitVec 64},
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] →
      (tag = k.toNat → match k.toNat with
        | 1 => ∃ dv, cinfo = .defnInfo dv
        | 5 => ∃ iv, cinfo = .inductInfo iv
        | 6 => ∃ cv, cinfo = .ctorInfo cv
        | 7 => ∃ rv, cinfo = .recInfo rv
        | _ => True) →
      if isTaggedScalar ci then Q (if (ci >>> 1#64).setWidth 32 == k then 1#32 else 0#32, ()) m
      else ∃ hdr R, (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
        Q (if hdr.tag.setWidth 32 == k then 1#32 else 0#32, ()) m := by
    intro tag vp hc hmatch
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by simp [hc.2.1])]
    refine ⟨hdr, _, by fperm hmC, hQ _ fun hr0 => ?_⟩
    by_cases heq : (hdr.tag.setWidth 32 == k) = true
    · have hEqBv : hdr.tag.setWidth 32 = k := beq_iff_eq.mp heq
      have hEqNat : tag = k.toNat := by
        rw [← htag, ← hEqBv, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]
      exact hmatch hEqNat
    · rw [ite_eq_right heq] at hr0; exact absurd rfl hr0
  cases cinfo with
  | axInfo _ =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; trivial
  | defnInfo dv =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; exact ⟨dv, rfl⟩
  | thmInfo _ =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; trivial
  | opaqueInfo _ =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; trivial
  | quotInfo _ =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; trivial
  | inductInfo iv =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; exact ⟨iv, rfl⟩
  | ctorInfo cv =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; exact ⟨cv, rfl⟩
  | recInfo rv =>
    rcases hci with ⟨vp, hc, _⟩
    exact go hc fun h => by rw [← h]; exact ⟨rv, rfl⟩

private theorem liveNatIn_to_lkNatSatValAt_4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {n : Nat} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n) :
    lkNatSatValAt p (lkNatToU64Sat n) m := by
  intro Q X hQ
  dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hle, rfl⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp', _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := isTaggedScalar_lkBox _
    rw [ite_eq_left hsc]
    have hMod : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
    have hUn : lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
      lkBox_unbox_small _ (by rw [hMod]; exact hle)
    have hSat : lkNatToU64Sat n = BitVec.ofNat 64 n := by
      unfold lkNatToU64Sat; rw [ite_eq_left (by unfold lkMaxSmallNat at hle; omega)]
    rw [hUn, ← hSat]; exact hQ
  · obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar p = false := by
      rcases hinv with ⟨F0, hsep⟩
      obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
      rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
      have ho := hobj p e hHp; exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
    rw [ite_eq_right (by simp [hns])]
    obtain ⟨R0, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
    exact ⟨e, mpA, mpS, mpD, ls, lc, R0, hpay, hpayWf, hmd, hms, hpos, htop, hmE, hval ▸ hQ⟩
  · cases hp'

private theorem heapReach_trans_eq_4 {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (ha : HeapReach H S a) (hb : HeapReach H (fun p => p = a) b) : HeapReach H S b := by
  induction hb with
  | root hr => subst hr; exact ha
  | step _ hedge ih => exact TwoZoneReach.step ih hedge

private theorem lkBinderPeelAt_of_liveExpr_4 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (k : Nat) (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ out : Option (BitVec 64), lkBinderPeelAt k p out m ∧
        (out = none ↔ lkPeelBindersPure k e = none) ∧
        ∀ ep, out = some ep → ∃ e', lkPeelBindersPure k e = some e' ∧
          LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep
  | 0, p, e, he =>
    ⟨some p, rfl, by simp [lkPeelBindersPure], fun ep h => by
      injection h with hEq; subst hEq; exact ⟨e, rfl, he, TwoZoneReach.root rfl⟩⟩
  | k + 1, p, e, he => by
    have hnon : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
        tag ≠ 7 → tag ≠ 6 → lkPeelBindersPure (k + 1) e = none →
        ∃ out : Option (BitVec 64), lkBinderPeelAt (k + 1) p out m ∧
          (out = none ↔ lkPeelBindersPure (k + 1) e = none) ∧
          ∀ ep, out = some ep → ∃ e', lkPeelBindersPure (k + 1) e = some e' ∧
            LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep := by
      intro tag objs sc hc h7 h6 hnone
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      refine ⟨none, ?_, by simp [hnone], fun _ h => by cases h⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun ha => h7 (by rw [← htag, ha]; rfl))
        (fun hb => h6 (by rw [← htag, hb]; rfl)))]
    cases e with
    | forallE _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_4 hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨7, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_eq_4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | lam _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_4 hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨6, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_eq_4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | bvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | sort _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | lit _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl

private theorem lkAppHeadConstAt_of_liveExpr_4 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k p out m ∧
        LiveNameIn H out (lkAppHeadConstNamePure e) ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = p) out) := by
  have go : ∀ {dom : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty dom tag objs sc → tag ≠ 5 → tag ≠ 4 →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k dom out m ∧
        LiveNameIn H out .anonymous ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = dom) out) := by
    intro dom tag objs sc hc h5 h4
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    refine ⟨0, 1#64, ?_, rfl, Or.inl (by decide)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, fun ha => h5 (by rw [← htag, ha]; rfl), ?_⟩
    rw [ite_eq_right (fun ha => h4 (by rw [← htag, ha]; rfl))]
  intro p e; induction e generalizing p with
  | app f _ ihf _ =>
    rintro ⟨fp, ap, hc, hf, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    obtain ⟨k, out, hat, hnm, hsc⟩ := ihf fp hf
    have hEdge : TwoZoneEdge H LkPersistMap.empty p fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    exact ⟨k + 1, out, ⟨h0, hns, hdr, fp, R0, R1, BitVec.eq_of_toNat_eq htag, hhdr,
      by simpa using h1, hat⟩,
      hnm, hsc.imp id (heapReach_trans_eq_4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge))⟩
  | const nm _ =>
    rintro ⟨nmp, usp, hc, hnm, _, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    have htag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq htag
    have hEdge : TwoZoneEdge H LkPersistMap.empty p nmp :=
      Or.inl ⟨4, [nmp, usp], _, hc, List.mem_cons_self⟩
    refine ⟨0, nmp, ?_, hnm, Or.inr (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, by rw [htag4]; decide, ?_⟩
    rw [ite_eq_left htag4]; exact ⟨nmp, R1, by simpa using h1, rfl⟩
  | bvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | fvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | sort _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | lam _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | forallE _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | letE _ _ _ _ _ => rintro ⟨_, _, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | lit _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mdata _ _ => rintro ⟨_, _, hc, _⟩; exact go hc (by decide) (by decide)
  | proj _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)

public section

/-! ## 2. Complete Part 4/4 (`TcMsEnvOps`) Discharge (`41/41` Fields) -/

/-- **Complete Part 4/4 (`TcMsEnvOps`) Discharge on Closed Zero-Mock
`sfTcTotalTermCompiledEnv Ψ`!** Discharges ALL `41/41` Env, List, ConstantInfo, Induct, Ctor,
Recursor, and ReducibilityHints ops over `SfTcMemSafeInvAtMem cfg Ψ` with `0` mocks and
`XPost := False`! -/
theorem sfMsEnvOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMsEnvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcTotalTermCompiledEnv Ψ) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hW := sfAssemblyCore_whnfRecCompiledSpecs Ψ
  have hE := sfAssemblyCore_extraCompiledSpecs Ψ
  have hNR := sfFullCompiledTcEnv_algNatRec Ψ
  refine
    { envFind_ok := fun hm henvP hnm hQ => by
        apply sfMs_lift_asm hE.has_envFindRt
        dsimp only [lkSfEnvFindRtLocalSpec]
        exact msMem_envFindLocal_spec hm henvP hnm fun ci hci => hQ ci fun hci0 =>
          let ⟨cinfo, hlive, hRci, _, hfind⟩ := hci hci0
          ⟨cinfo, hlive, hRci, fun rv hEq => cfg.recArityLt _ rv (hEq ▸ hfind)⟩
      isQuotInit_ok := fun {H R A F d k envP m Q} hm henvP hQ => by
        apply sfMs_lift_asm hC.hLower.hQuot
        rcases hm with ⟨mF, _, _, _, dyn, cs, _, ngPfx, ngIdx, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, hmem⟩
        obtain ⟨R4, hR4⟩ := henvP
        have henvEq : envP = cfg.envP :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
        subst henvEq
        obtain ⟨Fe, hCovM⟩ : ∃ Fe,
            (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
          ⟨_, by fperm hmem⟩
        have hEnvM : (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆ Fe) m :=
          sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
        exact lkEnvLiveMem_to_isQuotInit hEnvM fun qi _ => hQ qi
      listLength_lps_ok := fun hm hlps hQ =>
        sfMs_lift_asm hW.has_listLength _ _ _ _
          ⟨_, liveList_lkListChainAt (msMem_to_liveHeapInv hm) hlps, hQ _⟩
      listLength_lvls_ok := fun hm hlvls hQ =>
        sfMs_lift_asm hW.has_listLength _ _ _ _
          ⟨_, liveList_lkListChainAt (msMem_to_liveHeapInv hm) hlvls, hQ _⟩
      listHead_lps_ok := fun {H R A F d k p nm rest m Q} hm hcons hRp hQ => by
        apply sfMs_lift_asm hC.hRtCore.listHead_has
        rcases hcons with ⟨hp, tp, hc, hh, _⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msMem_to_liveHeapInv hm) hc
        obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
        exact ⟨hp, R0, by simpa using hR0, hQ hp hh (rcReachMs_child_ctor hRp hc (by simp))⟩
      listTail_lps_ok := fun {H R A F d k p nm rest m Q} hm hcons hRp hQ => by
        apply sfMs_lift_asm hC.hRtCore.listTail_has
        rcases hcons with ⟨hp, tp, hc, _, htl⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msMem_to_liveHeapInv hm) hc
        obtain ⟨R0, hR0⟩ := hfld 1 (by simp)
        have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨tp, R0, by simpa [h16] using hR0, hQ tp htl (rcReachMs_child_ctor hRp hc (by simp))⟩
      listHead_lvls_ok := fun {H R A F d k p u rest m Q} hm hcons hRp hQ => by
        apply sfMs_lift_asm hC.hRtCore.listHead_has
        rcases hcons with ⟨hp, tp, hc, hh, _⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msMem_to_liveHeapInv hm) hc
        obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
        exact ⟨hp, R0, by simpa using hR0, hQ hp hh (rcReachMs_child_ctor hRp hc (by simp))⟩
      listTail_lvls_ok := fun {H R A F d k p u rest m Q} hm hcons hRp hQ => by
        apply sfMs_lift_asm hC.hRtCore.listTail_has
        rcases hcons with ⟨hp, tp, hc, _, htl⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msMem_to_liveHeapInv hm) hc
        obtain ⟨R0, hR0⟩ := hfld 1 (by simp)
        have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨tp, R0, by simpa [h16] using hR0, hQ tp htl (rcReachMs_child_ctor hRp hc (by simp))⟩
      cinfoLparams_ok := fun hm hci hRci hQ => by
        apply sfMs_lift_asm hW.has_cinfoLparams
        have hinv := msMem_to_liveHeapInv hm
        obtain ⟨_, vp, cvp, _, lpp, _, _, _, hcCi, hcVp, hcCv, _, _, hlps, hRlps, _, _⟩ :=
          liveCInfo_to_cval_4 hci hRci
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 1 (by simp)
        have h16 : cvp + 8#64 + 8#64 = cvp + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨vp, cvp, lpp, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa [h16] using h3, hQ lpp hlps hRlps⟩
      cinfoType_ok := fun hm hci hRci hQ => by
        apply sfMs_lift_asm hE.has_cinfoType
        have hinv := msMem_to_liveHeapInv hm
        obtain ⟨_, vp, cvp, _, _, typ, _, _, hcCi, hcVp, hcCv, _, _, _, _, hty, hRty⟩ :=
          liveCInfo_to_cval_4 hci hRci
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 2 (by simp)
        have h24 : cvp + 8#64 + 16#64 = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨vp, cvp, typ, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa [h24] using h3, hQ typ hty hRty⟩
      cinfoName_ok := fun hm hci hRci hQ => by
        apply sfMs_lift_asm hE.has_cinfoName
        have hinv := msMem_to_liveHeapInv hm
        obtain ⟨_, vp, cvp, np, _, _, _, _, hcCi, hcVp, hcCv, hnm, hRnm, _, _, _, _⟩ :=
          liveCInfo_to_cval_4 hci hRci
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 0 (by simp)
        exact ⟨vp, cvp, np, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa using h3, hQ np hnm hRnm⟩
      cinfoHints_ok := fun {H R A F d k ci cinfo m Q} hm hci _ hQ => by
        apply sfMs_lift_asm hE.has_cinfoHints
        have hinv := msMem_to_liveHeapInv hm
        dsimp only [lkCinfoHintsSpec]
        cases cinfo with
        | defnInfo dv =>
          rcases hci with ⟨vp, hcCi, cvp, valp, hp, ap, hcDv, _, _, hhints, _⟩
          obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hinv hcCi
          obtain ⟨R1, h1⟩ := hfCi 0 (by simp)
          obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcDv).2.2.2 2 (by simp)
          have h24 : vp + 8#64 + 16#64 = vp + 24#64 := by rw [BitVec.add_assoc]; rfl
          refine ⟨hns, hdr, R0, hhdr, ?_⟩
          rw [ite_eq_left (BitVec.eq_of_toNat_eq htag)]
          exact ⟨vp, hp, R1, R2, by simpa using h1, by simpa [h24] using h2, hQ hp dv.hints hhints⟩
        | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _
        | recInfo _ =>
          rcases hci with ⟨vp, hcCi, _⟩
          obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hcCi
          refine ⟨hns, hdr, R0, hhdr, ?_⟩
          rw [ite_eq_right (fun h => by
            have htn := congrArg BitVec.toNat h; rw [htag] at htn; cases htn)]
          exact hQ 1#64 .opaqueHint rfl
      cinfoIsUnsafe_ok := fun hm hci hQ =>
        sfMs_lift_asm hE.has_cinfoIsUnsafe _ _ _ _
          (liveHeap_cinfoIsUnsafe_d (msMem_to_liveHeapInv hm) hci hQ)
      cinfoIsDefn_ok := fun hm hci hQ =>
        sfMs_lift_asm hE.has_cinfoIsDefn _ _ _ _
          (liveCInfo_isKind_4 (msMem_to_liveHeapInv hm) hci hQ)
      cinfoIsInduct_ok := fun hm hci hQ =>
        sfMs_lift_asm hW.has_cinfoIsInduct _ _ _ _
          (liveCInfo_isKind_4 (msMem_to_liveHeapInv hm) hci hQ)
      cinfoIsCtor_ok := fun hm hci hQ =>
        sfMs_lift_asm hW.has_cinfoIsCtor _ _ _ _
          (liveCInfo_isKind_4 (msMem_to_liveHeapInv hm) hci hQ)
      cinfoIsRec_ok := fun hm hci hQ =>
        sfMs_lift_asm hW.has_cinfoIsRec _ _ _ _
          (liveCInfo_isKind_4 (msMem_to_liveHeapInv hm) hci hQ)
      cinfoVal_ok := fun {H R A F d k ci cinfo m Q} hm hci hRci hQ => by
        apply sfMs_lift_asm hW.has_cinfoVal
        have hinv := msMem_to_liveHeapInv hm
        cases cinfo with
        | defnInfo dv =>
          rcases hci with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_child_ctor hRci hc (by simp))
              (fun _ h => by cases h; exact hv) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h))
        | inductInfo iv =>
          rcases hci with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_child_ctor hRci hc (by simp))
              (fun _ h => by cases h) (fun _ h => by cases h; exact hv)
              (fun _ h => by cases h) (fun _ h => by cases h))
        | ctorInfo cv =>
          rcases hci with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_child_ctor hRci hc (by simp))
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h; exact hv) (fun _ h => by cases h))
        | recInfo rv =>
          rcases hci with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_child_ctor hRci hc (by simp))
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h; exact hv))
        | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ =>
          rcases hci with ⟨vp, hc, _⟩
          exact liveCtor_fieldGet_4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_child_ctor hRci hc (by simp))
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h))
      defnValSafety_ok := fun hm hdv hQ => by
        apply sfMs_lift_asm hE.has_defnValSafety
        rcases hdv with ⟨_, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_4 (msMem_to_liveHeapInv hm) hc (k := 0) (by simp) (by simp)
          (by simp) hQ
      inductValCtors_ok := fun hm hiv hRiv hQ => by
        apply sfMs_lift_asm hW.has_inductValCtors
        rcases hiv with ⟨_, _, _, _, _, cp, _, hc, _, _, _, _, hctors, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 4) (by simp) (by decide)
          (hQ cp hctors (rcReachMs_child_ctor hRiv hc (by simp)))
      inductValHasProj_ok := fun hm hiv hQ => by
        apply sfMs_lift_asm hE.has_indHasProjs
        rcases hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_4 (msMem_to_liveHeapInv hm) hc (k := 4) (by simp) (by simp)
          (by simp) hQ
      inductValNparams_ok := fun hm hiv hRiv hQ => by
        apply sfMs_lift_asm hE.has_indNparams
        rcases hiv with ⟨_, _, npp, _, _, _, _, hc, _, hnp, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 1) (by simp) (by decide)
          (hQ npp hnp (rcReachMs_child_ctor hRiv hc (by simp)))
      inductValHasEta_ok := fun hm hiv hQ => by
        apply sfMs_lift_asm hW.has_inductValHasEta
        rcases hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_4 (msMem_to_liveHeapInv hm) hc (k := 5) (by simp) (by simp)
          (by simp) hQ
      inductValHasLargeElim_ok := fun hm hiv hQ => by
        apply sfMs_lift_asm hW.has_inductValHasLargeElim
        rcases hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_4 (msMem_to_liveHeapInv hm) hc (k := 6) (by simp) (by simp)
          (by simp) hQ
      ctorValInduct_ok := fun hm hcv hRcv hQ => by
        apply sfMs_lift_asm hW.has_ctorValInduct
        rcases hcv with ⟨_, ip, _, _, _, hc, _, hind, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 1) (by simp) (by decide)
          (hQ ip hind (rcReachMs_child_ctor hRcv hc (by simp)))
      ctorValNparams_ok := fun hm hcv hRcv hQ => by
        apply sfMs_lift_asm hW.has_ctorValNparams
        rcases hcv with ⟨_, _, _, npp, _, hc, _, _, _, hnp, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 3) (by simp) (by decide)
          (hQ npp hnp (rcReachMs_child_ctor hRcv hc (by simp)))
      ctorValNfields_ok := fun hm hcv hRcv hQ => by
        apply sfMs_lift_asm hW.has_ctorValNfields
        rcases hcv with ⟨_, _, _, _, nfp, hc, _, _, _, _, hnf⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 4) (by simp) (by decide)
          (hQ nfp hnf (rcReachMs_child_ctor hRcv hc (by simp)))
      ctorGet_inductCval_ok := fun hm hiv hRiv hQ => by
        apply sfMs_lift_asm hC.hRtCore.ctorGet_has
        rcases hiv with ⟨_, cvp, _, _, _, _, _, hc, hcv, _⟩
        exact liveCtor_ctorGetSpec (msMem_to_liveHeapInv hm) hc (i := 0) (by simp) (by decide)
          (hQ cvp hcv (rcReachMs_child_ctor hRiv hc (by simp)))
      cvalName_ok := fun hm hcv hRcv hQ => by
        apply sfMs_lift_asm hW.has_cvalName
        rcases hcv with ⟨np, _, _, hc, hnm, _, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 0) (by simp) (by decide)
          (hQ np hnm (rcReachMs_child_ctor hRcv hc (by simp)))
      recValRules_ok := fun hm hrv hRrv hQ => by
        apply sfMs_lift_asm hW.has_recValRules
        rcases hrv with ⟨_, _, _, _, _, _, rp, hc, _, _, _, _, _, _, hrs⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 6) (by simp) (by decide)
          (hQ rp hrs (rcReachMs_child_ctor hRrv hc (by simp)))
      recValMajorInduct_ok := fun {H R A F d k rvP rv m Q} hm hrv _ hQ => by
        apply sfMs_lift_asm hW.has_recValMajorInduct
        have hLH := msMem_to_liveHeapInv hm
        rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, hcv, _, hnpp, hnip, hnmp, hnminp, _⟩
        rcases hcv with ⟨cvNm, cvLp, tyP, hcCv, _, _, hty⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
        obtain ⟨_, _, _, hfldCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
        obtain ⟨Rc, hRc⟩ := hfld 0 (by simp)
        obtain ⟨R1, h1⟩ := hfld 2 (by simp)
        obtain ⟨R4, h4⟩ := hfld 3 (by simp)
        obtain ⟨R2, h2⟩ := hfld 4 (by simp)
        obtain ⟨R3, h3⟩ := hfld 5 (by simp)
        obtain ⟨Rt, hRt⟩ := hfldCv 2 (by simp)
        have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by
          rw [BitVec.add_assoc]; rfl
        have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by
          rw [BitVec.add_assoc]; rfl
        have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by
          rw [BitVec.add_assoc]; rfl
        have oCv24 : cvp + 8#64 + BitVec.ofNat 64 (8 * 2) = cvp + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        let u1 := lkNatToU64Sat rv.numParams
        let u2 := lkNatToU64Sat rv.numMotives
        let u3 := lkNatToU64Sat rv.numMinors
        let u4 := lkNatToU64Sat rv.numIndices
        obtain ⟨peeled, hpeel, _, hsome⟩ :=
          lkBinderPeelAt_of_liveExpr_4 hLH (u1 + u2 + u3 + u4).toNat tyP rv.toConstantVal.type hty
        refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cvp, tyP, R1, R2, R3, R4, Rc, Rt,
          by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
          by simpa [o32] using h4,
          liveNatIn_to_lkNatSatValAt_4 hLH hnpp, liveNatIn_to_lkNatSatValAt_4 hLH hnmp,
          liveNatIn_to_lkNatSatValAt_4 hLH hnminp, liveNatIn_to_lkNatSatValAt_4 hLH hnip,
          by simpa using hRc, by simpa [oCv24] using hRt, peeled, hpeel, ?_⟩
        cases peeled with
        | none => exact hQ 1#64 .anonymous rfl
        | some ep =>
          dsimp only
          obtain ⟨eE, _, hep, _⟩ := hsome ep rfl
          have hnonBind : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty ep tag objs sc →
              tag ≠ 7 → tag ≠ 6 →
              if ep = 0#64 ∨ isTaggedScalar ep = true then Q (1#64, ()) m
              else ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop),
                (LeanObjHdr.bytesRep.atPtr ep hdr ⋆ Re) m ∧
                if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
                  ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
                    (cell64 (ep + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧
                    Q (out, ()) m
                else Q (1#64, ()) m := by
            intro tag objs sc hce h7 h6
            obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
            rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
            refine ⟨hdr, Re, hhdr, ?_⟩
            rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
              (fun h' => h6 (by rw [← htag, h']; rfl)))]
            exact hQ 1#64 .anonymous rfl
          cases eE with
          | forallE _ dom _ _ =>
            rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
            obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
            obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
            obtain ⟨kH, out, hat, hnmOut, _⟩ := lkAppHeadConstAt_of_liveExpr_4 hLH dp dom hdp
            have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
            rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
            refine ⟨hdr, Re, hhdr, ?_⟩
            rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
            exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out _ hnmOut⟩
          | lam _ dom _ _ =>
            rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
            obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
            obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
            obtain ⟨kH, out, hat, hnmOut, _⟩ := lkAppHeadConstAt_of_liveExpr_4 hLH dp dom hdp
            have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
            rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
            refine ⟨hdr, Re, hhdr, ?_⟩
            rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
            exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out _ hnmOut⟩
          | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
            rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
          | const _ _ | app _ _ | mdata _ _ =>
            rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
          | proj _ _ _ =>
            rcases hep with ⟨_, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
          | letE _ _ _ _ _ =>
            rcases hep with ⟨_, _, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
      recValMajorIdx_ok := fun {H R A F d k rvP rv m Q} hm hrv hQ => by
        apply sfMs_lift_asm hW.has_recValMajorIdx
        have hLH := msMem_to_liveHeapInv hm
        rcases hrv with ⟨_, _, npp, nip, nmp, nminp, _, hc, _, _, hnpp, hnip, hnmp, hnminp, _⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
        obtain ⟨R1, h1⟩ := hfld 2 (by simp)
        obtain ⟨R2, h2⟩ := hfld 4 (by simp)
        obtain ⟨R3, h3⟩ := hfld 5 (by simp)
        obtain ⟨R4, h4⟩ := hfld 3 (by simp)
        have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by
          rw [BitVec.add_assoc]; rfl
        have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by
          rw [BitVec.add_assoc]; rfl
        have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by
          rw [BitVec.add_assoc]; rfl
        let u1 := lkNatToU64Sat rv.numParams
        let u2 := lkNatToU64Sat rv.numMotives
        let u3 := lkNatToU64Sat rv.numMinors
        let u4 := lkNatToU64Sat rv.numIndices
        refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4,
          by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
          by simpa [o32] using h4,
          liveNatIn_to_lkNatSatValAt_4 hLH hnpp, liveNatIn_to_lkNatSatValAt_4 hLH hnmp,
          liveNatIn_to_lkNatSatValAt_4 hLH hnminp, liveNatIn_to_lkNatSatValAt_4 hLH hnip,
          hQ (u1 + u2 + u3 + u4) fun hlt => ?_⟩
        have h1e : u1.toNat = rv.numParams := by
          dsimp only [u1, lkNatToU64Sat]
          rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h2e : u2.toNat = rv.numMotives := by
          dsimp only [u2, lkNatToU64Sat]
          rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h3e : u3.toNat = rv.numMinors := by
          dsimp only [u3, lkNatToU64Sat]
          rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h4e : u4.toNat = rv.numIndices := by
          dsimp only [u4, lkNatToU64Sat]
          rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
          rw [BitVec.toNat_add, h1e, h2e, Nat.mod_eq_of_lt (by omega)]
        have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
          rw [BitVec.toNat_add, h12, h3e, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, h123, h4e, Nat.mod_eq_of_lt (by omega)]
      recValK_ok := fun hm hrv hQ => by
        apply sfMs_lift_asm hW.has_recValK
        rcases hrv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_4 (msMem_to_liveHeapInv hm) hc (k := 0) (by simp) (by simp)
          (by simp) hQ
      recValNparams_ok := fun hm hrv hRrv hQ => by
        apply sfMs_lift_asm hW.has_recValNparams
        rcases hrv with ⟨_, _, npp, _, _, _, _, hc, _, _, hnp, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 2) (by simp) (by decide)
          (hQ npp hnp (rcReachMs_child_ctor hRrv hc (by simp)))
      recValNmotives_ok := fun hm hrv hRrv hQ => by
        apply sfMs_lift_asm hW.has_recValNmotives
        rcases hrv with ⟨_, _, _, _, nmp, _, _, hc, _, _, _, _, hnm, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 4) (by simp) (by decide)
          (hQ nmp hnm (rcReachMs_child_ctor hRrv hc (by simp)))
      recValNminors_ok := fun hm hrv hRrv hQ => by
        apply sfMs_lift_asm hW.has_recValNminors
        rcases hrv with ⟨_, _, _, _, _, nminp, _, hc, _, _, _, _, _, hnmin, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 5) (by simp) (by decide)
          (hQ nminp hnmin (rcReachMs_child_ctor hRrv hc (by simp)))
      getRecRuleFor_ok := fun {H R A F d k rvP rv major majorE m Q} hm hrv hRrv hmaj hQ => by
        apply sfMs_lift_full hNR.2.2.2.2.1
        have hTcPool : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
          rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, hmem⟩
          unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
        exact lkAlg_getRecRuleFor_live (msMem_to_liveHeapInv hm) (msMem_to_mpzBound hm) hTcPool
          hrv hmaj fun rP hrP _ => hQ rP fun hr0 =>
            let ⟨rV, _, _, hrl, _, hreach, _⟩ := hrP hr0
            ⟨rV, hrl, heapReach_trans_eq_4 hRrv hreach⟩
      recRuleNfields_ok := fun hm hrl hRrl hQ => by
        apply sfMs_lift_asm hW.has_recRuleNfields
        rcases hrl with ⟨_, nfp, _, hc, _, hnf, _⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 1) (by simp) (by decide)
          (hQ nfp hnf (rcReachMs_child_ctor hRrl hc (by simp)))
      recRuleRhs_ok := fun hm hrl hRrl hQ => by
        apply sfMs_lift_asm hW.has_recRuleRhs
        rcases hrl with ⟨_, _, rp, hc, _, _, hrhs⟩
        exact liveCtor_fieldGet_4 (msMem_to_liveHeapInv hm) hc (idx := 2) (by simp) (by decide)
          (hQ rp hrhs (rcReachMs_child_ctor hRrl hc (by simp)))
      rhCompare_ok := fun hm ha hb hQ => by
        apply sfMs_lift_asm hE.has_rhCompare
        have hinv := msMem_to_liveHeapInv hm
        exact ⟨_, _, liveRh_lkRhValAt hinv ha, liveRh_lkRhValAt hinv hb, hQ _⟩
      rhIsRegular_ok := fun {H R A F d k a rhA m Q} hm ha hQ => by
        apply sfMs_lift_asm hE.has_rhIsRegular
        have hinv := msMem_to_liveHeapInv hm
        dsimp only [lkRhIsTagSpec, lkObjTagSpec]
        match rhA, ha with
        | .opaqueHint, ha =>
          have ha1 : a = 1#64 := ha; subst ha1
          rw [ite_eq_left (by decide)]; exact hQ _
        | .abbrevHint, ha =>
          have ha3 : a = 3#64 := ha; subst ha3
          rw [ite_eq_left (by decide)]; exact hQ _
        | .regularHint _, hc =>
          obtain ⟨_, hns, ⟨hdr, Re, hhdr, _⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
          rw [ite_eq_right (by rw [hns]; decide)]
          exact ⟨hdr, Re, hhdr, hQ _⟩ }

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfMsEnvOps_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart4
