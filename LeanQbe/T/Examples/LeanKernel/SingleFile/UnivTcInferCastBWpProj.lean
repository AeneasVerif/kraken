/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` Polymorphic-`Frame` `infer_proj` Proof (`UnivTcInferCastBWpProj`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` proof of `leanTcInferProjSpec`,
`leanTcInferProjAfterArgs`, `leanTcInferProjParamsLoop`, and `leanTcInferProjFieldsLoop` directly
on 19-rule `IsDefEqCastB`, `TrProjCastB`, `TrExprCastB`, `TcCheckRuleCastB19`,
`LkExprLevelsBound`/`LkExprSortBound`, `TcInferCastBMeta`, `TcEnvProjCastBMeta`, polymorphic
`Frame : Type`, literal `LiveExprIn` (ZERO `toLevelEquivHeapDen` wrapper via
`trExprCastB_of_levelEquiv`!), and `SF-C2`-aligned RC ownership (`ConsumeToOwnedC`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpProj

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpProj leaked arch imports: {arch.toList}"

local macro "ecallJ" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem vLevel_eval_inst_eq (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_eq v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_eq v ls a, vLevel_eval_inst_eq v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vExpr_apps_head_hasType {InBound bud env oc lkenv dom}
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) {lps : List LkName} {v : Nat → Nat}
    {Δ : VLCtx} :
    ∀ (args : List VExpr) (hd : VExpr) {T : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps hd args) T →
      ∃ Thd, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx hd Thd
  | [], _, T, hT => ⟨T, hT⟩
  | a :: rest, hd, _, hT =>
    let ⟨_, hApp⟩ := vExpr_apps_head_hasType hmI rest (.app hd a) hT
    let ⟨A, B, hf, _⟩ := hmI.metaCast.app_inv hApp
    ⟨.forallE A B, hf⟩

private theorem inferProjFieldsLoop_castB
    {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv) (hext : ExtSub Γext Γc)
    {H0 Fr k Δ lps e sname pe idx sn peE iv cNm cv cci ls' params' pe' eTy uTy rFields tail}
    {S0 : BitVec 64 → Prop} {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hClean : ∀ H' r res (ret : Option (BitVec 64)) m',
      OwnedStateRetC S0 H0 H' (r :: tail) ret → (res.1 = true → ret = some res.2.1) →
      invH H' Fr Δ lps k m' →
      (∀ H'', LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' →
        res.1 = true →
        TcInferPostCastB19 InBound bud env oc lkenv lps v H'' Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hidxLt : idx.toNat < 2 ^ 63) (hpeBvr : peE.structLooseBVarRange = 0)
    (htrPe : TrExprCastB InBound bud env oc lkenv lps v Δ peE pe')
    (hpeT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hpLen : params'.length = iv.numParams) (hBuTy : InBound (uTy.eval v))
    (heTyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy))
    (hpeel : TrProjPeelParamsCastB InBound bud env oc lps.length v Δ.toVCtx
      (cci.type.instL ls') params' rFields) :
    ∀ (n : Nat) (H : LkHeapMap) (i r : BitVec 64) (rTarget' rCur' : VExpr) (uR : VLevel)
      (m : Mem 64),
      idx.toNat - i.toNat < n → i.toNat ≤ idx.toNat →
      OwnedStateC S0 H0 H (r :: tail) → (∀ x ∈ tail, LkLiveObjAtH H x) →
      invH H Fr Δ lps k m →
      LiveExprIn H e (.proj sn idx.toNat peE) → LiveNameIn H sname sn → LiveExprIn H pe peE →
      denVCastB InBound bud env oc lkenv lps v H Δ r rCur' →
      InBound (uR.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx rTarget' rCur' (.sort uR) →
      TrProjFieldPrefixCastB InBound bud env oc lps.length v Δ.toVCtx (lkNameToVName sn) ls'
        params' pe' iv.isRec cv.numFields uTy.IsZero rFields i.toNat rTarget' →
      leanTcInferProjFieldsLoop Γc rt tc e sname pe idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i r rTarget' rCur' uR m hlt hle hOS htailL hm hde hdSn hdPe hdr hBuR hdeqRC hpref
    dsimp only [leanTcInferProjFieldsLoop]
    have hrLive : LkLiveObjAtH H r := let ⟨_, hd, _, _⟩ := hdr; liveExprIn_liveObjAtH hd
    have hndH := (hl.invH_wf hm).2.1
    have hfpCur : LiveFootprint H (withRootsC H S0 (r :: tail)) :=
      liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ hrLive) (htailL x)
    have hrCurU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rCur' (.sort uR) :=
      IsDefEqCastB.refl_r hdeqRC
    by_cases hltI : i.ult idx = true
    · rw [ite_eq_left hltI]
      have hiLt : i.toNat < idx.toNat := BitVec.ult_iff_toNat_lt.mp hltI
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine castBWhnf hl hext hWhnf (S := withRootsC H S0 (r :: tail)) hfpCur
        (withRootsC_mem List.mem_cons_self) hm hdr hrCurU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) hm1 fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hdeqT : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx rTarget' wr' (.sort uR) :=
        hdeqRC.trans hdeq
      have hOS1 : OwnedStateC S0 H0 H1 (r :: wr :: tail) :=
        ownedStateC_push_fresh (loc1 := [r]) (loc2 := tail) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfWr
      have hde1 := liveExprIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSe) hde
      have hdSn1 :=
        liveNameIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSsn) hdSn
      have hdPe1 :=
        liveExprIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSpe) hdPe
      have htailL1 : ∀ x ∈ tail, LkLiveObjAtH H1 x := fun x hx =>
        lkLiveObjAtH_mono_on hfWr.1.1 (withRootsC_mem (List.mem_cons_of_mem _ hx)) (htailL x hx)
      refine castBDecOwned hl hext hfp0 hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hde2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSe) hde1
      have hdSn2 := liveNameIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSsn) hdSn1
      have hdPe2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSpe) hdPe1
      have hdWr2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _)
        (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      have htailL2 : ∀ x ∈ tail, LkLiveObjAtH H2 x := fun x hx =>
        lkLiveObjAtH_mono_on hle2
          (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL1 x hx)
      ecallJ hext hl.tag_ok H2 Fr Δ lps k wr wrE m2 _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact castBFail hl hext hm3 (liveExprIn_liveObjAtH hde2) (Or.inl rfl)
          (liveNameIn_liveObjAtH hdSn2) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetC_heapExt hOS2 hext4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        obtain ⟨hcurLt, s, projE, hBs, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT hBuTy heTyEq hpeel hpref hBuR hdeqT
        have hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx projE dom' :=
          isRecProjAppCastB_hasType hrec
        have htrProjCur : TrProjCastB InBound bud env oc lkenv lps.length v Δ.toVCtx
            sn i.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0], hBuTy,
            by simpa using heTyEq, hpeel,
            by simpa using trProjFieldPrefixCastB_to_fields hpref
                (.done hBuR hdeqT hBs hdomS hguard hrec)⟩
        have htrPE : TrExprCastB InBound bud env oc lkenv lps v Δ (.proj sn i.toNat peE) projE :=
          .proj htrPe hpeT htrProjCur
        obtain ⟨uD, hBuD, hdomU⟩ := hmI.metaCast.pi_inv (IsDefEqCastB.refl_r hdeqT)
        obtain ⟨uB, hBuB, hbodyU⟩ := hmI.metaCast.pi_inv_cod (IsDefEqCastB.refl_r hdeqT)
        have hinstU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (body'.inst projE 0) (.sort uB) := by
          have hb := IsDefEqCastB.beta hBuD hdomU hbodyU hprojT
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.refl_r hb
        have hstep : ∃ nextV,
            (∀ (eNext : LkExpr), TrExprCastB InBound bud env oc lkenv lps v Δ eNext
              (body'.inst projE 0) →
              TrExprCastB InBound bud env oc lkenv lps v Δ eNext nextV) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nextV (.sort uB) ∧
            TrProjFieldPrefixCastB InBound bud env oc lps.length v Δ.toVCtx (lkNameToVName sn) ls'
              params' pe' iv.isRec cv.numFields uTy.IsZero rFields (i.toNat + 1) nextV := by
          cases hb : body'.hasBVar 0
          · have heqI : body'.inst projE 0 = body'.inst (.sort .zero) 0 :=
              vExpr_inst_of_hasBVar_false projE (.sort .zero) hb
            exact ⟨body'.inst (.sort .zero) 0, fun _ h => heqI ▸ h, heqI ▸ hinstU,
              .stepNonDep hpref hBuR hdeqT hb⟩
          · exact ⟨body'.inst projE 0, fun _ h => h, hinstU,
              .stepDep hpref hBuR hdeqT hb hBs hdomS hguard hrec⟩
        obtain ⟨nextV, hcast, hnextU, hpref'⟩ := hstep
        have hbvrB : bodyE.structLooseBVarRange ≤ 1 := by
          have h0 : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 := hwrBvr
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
        ecallJ hext hl.ctorGet_ok H2 Fr Δ lps k wr (.forallE nm domE bodyE bi) 2#32 m3 _
          hm3 hdWr2 (Or.inr (Or.inr rfl))
          fun bodyP m4 hm4 hclBody _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        have hdBody2 : LiveExprIn H2 bodyP bodyE := hbp rfl nm domE bodyE bi rfl
        have hBodyIn2 : withRootsC H2 S0 (wr :: tail) bodyP :=
          hclBody (withRootsC H2 S0 (wr :: tail)) (withRootsC_closed H2 S0 _)
            (withRootsC_mem List.mem_cons_self)
        ecallJ hext hl.hasLooseBvars_ok H2 Fr Δ lps k bodyP bodyE m4 _ hm4 hdBody2
          fun hlb m5 hm5 hlb0 => ?_
        dsimp only
        by_cases hne0 : hlb ≠ 0#32
        · rw [ite_eq_left hne0]
          have hfp2 : LiveFootprint H2 (withRootsC H2 S0 (wr :: tail)) := by
            simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm5).2.1 hOS2
          ecallJ hext hl.inc_ok H2 (withRootsC H2 S0 (wr :: tail)) Fr Δ lps k sname m5 _ hm5 hfp2
            (liveNameIn_liveObjAtH hdSn2) fun H6 m6 hb6 hfrSn hm6 => ?_
          have hOS6 : OwnedStateC S0 H0 H6 (sname :: wr :: tail) :=
            ownedStateC_push_fresh (loc1 := []) (loc2 := wr :: tail) hOS2 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) hfrSn
          have hde6 :=
            liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _) (withRootsC_left hSe) hde2
          have hdSn6 := liveNameIn_mono_on hb6.1 (withRootsC_closed H2 S0 _)
            (withRootsC_left hSsn) hdSn2
          have hdPe6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _)
            (withRootsC_left hSpe) hdPe2
          have hdWr6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _)
            (withRootsC_mem List.mem_cons_self) hdWr2
          have hdBody6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _) hBodyIn2 hdBody2
          have htailL6 : ∀ x ∈ tail, LkLiveObjAtH H6 x := fun x hx =>
            lkLiveObjAtH_mono_on hb6.1 (withRootsC_mem (List.mem_cons_of_mem _ hx)) (htailL2 x hx)
          have hBodyIn6 : withRootsC H6 S0 (wr :: tail) bodyP :=
            heapReach_fwd_of_leOn hb6.1 (fun _ x => x) hBodyIn2
          ecallJ hext hl.box_ok H6 Fr Δ lps k i m6 _ hm6 (by omega)
            fun biP m7 hm7 hbi hbiSc => ?_
          have hOS6b : OwnedStateC S0 H0 H6 (sname :: biP :: wr :: tail) :=
            ownedStateC_push_scalar (loc1 := [sname]) (loc2 := wr :: tail) (o := biP)
              (Or.inr hbiSc) hOS6
          have hfp6b : LiveFootprint H6 (withRootsC H6 S0 (sname :: biP :: wr :: tail)) := by
            simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm7).2.1 hOS6b
          ecallJ hext hl.inc_ok H6 (withRootsC H6 S0 (sname :: biP :: wr :: tail))
            Fr Δ lps k pe m7 _ hm7 hfp6b (liveExprIn_liveObjAtH hdPe6) fun H8 m8 hb8 hfrPe hm8 => ?_
          have hde8 :=
            liveExprIn_mono_on hb8.1 (withRootsC_closed H6 S0 _) (withRootsC_left hSe) hde6
          have hdSn8 := liveNameIn_mono_on hb8.1 (withRootsC_closed H6 S0 _)
            (withRootsC_left hSsn) hdSn6
          have hdPe8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H6 S0 _)
            (withRootsC_left hSpe) hdPe6
          have hdWr8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H6 S0 _)
            (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            hdWr6
          have hdBody8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H6 S0 _)
            (heapReach_monoC (fun _ hr => hr.elim Or.inl fun h =>
              Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hBodyIn6) hdBody6
          have hbi8 := liveNatIn_mono_on hb8.1
            (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hbi
          have htailL8 : ∀ x ∈ tail, LkLiveObjAtH H8 x := fun x hx =>
            lkLiveObjAtH_mono_on hb8.1 (withRootsC_mem (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) (htailL6 x hx)
          have hBodyIn8 : withRootsC H8 S0 (wr :: tail) bodyP :=
            heapReach_fwd_of_leOn
              (hb8.1.anti fun _ hp => heapReach_monoC (fun _ hr => hr.elim Or.inl fun h =>
                Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hp)
              (fun _ x => x) hBodyIn6
          have hOS8 : OwnedStateC S0 H0 H8 ([sname, biP, pe] ++ wr :: tail) :=
            ownedStateC_push_fresh (loc1 := [sname, biP]) (loc2 := wr :: tail) hOS6b
              (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfrPe
          let S_proj := fun p => S0 p ∨ p ∈ wr :: tail
          have hSafeProj : LkHandlesSafe H8 S_proj [sname, biP, pe] := by
            simpa [S_proj] using ownedStateRetC_prefix_safe hfp0 hOS8
          ecallJ hext hl.mkProj_ok H8 S_proj Fr Δ lps k sname biP pe sn i.toNat peE m8 _
            hm8 hdSn8 hbi8 hdPe8 hSafeProj fun prRaw H9 m9 hm9 hoom9 hpr9 => ?_
          dsimp only [mAdoptExpr]
          by_cases hpr0 : prRaw = 0#64
          · rw [ite_eq_left hpr0]
            have hOS9 := ownedStateRetC_pop_prefix hOS8 (by simpa [S_proj] using hoom9 hpr0)
            exact castBFail hl hext hm9 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H10 m10 hext10 hm10 =>
                hClean H10 wr (false, 0#64, ec, ()) none m10 (ownedStateRetC_heapExt hOS9 hext10)
                  (fun hc => by cases hc) hm10 fun _ _ hc => by cases hc
          · rw [ite_eq_right hpr0]
            obtain ⟨hc9, hdPr9⟩ := hpr9 hpr0
            have hOS9_pr_wr : OwnedStateC S0 H0 H9 (prRaw :: wr :: tail) :=
              ownedStateC_consume_to_push_at (Scur := HeapReach H8 S_proj)
                (rest1 := []) (rest2 := wr :: tail) (by simpa [List.append_assoc] using hOS8)
                (fun _ hp => TwoZoneReach.root (Or.inl hp))
                (fun _ hx => TwoZoneReach.root (Or.inr hx)) hc9
            have hOS9_wr_pr : OwnedStateC S0 H0 H9 (wr :: prRaw :: tail) :=
              ownedStateC_consume_to_push_at (Scur := HeapReach H8 S_proj)
                (rest1 := [wr]) (rest2 := tail) (by simpa [List.append_assoc] using hOS8)
                (fun _ hp => TwoZoneReach.root (Or.inl hp))
                (fun _ hx => TwoZoneReach.root (Or.inr hx)) hc9
            have hle89 : LkHeapLeOn (withRootsC H8 S0 (wr :: tail)) H8 H9 := hc9.1
            have hde9 := liveExprIn_mono_on hle89 (withRootsC_closed H8 S0 _)
              (withRootsC_left hSe) hde8
            have hdSn9 := liveNameIn_mono_on hle89 (withRootsC_closed H8 S0 _)
              (withRootsC_left hSsn) hdSn8
            have hdPe9 := liveExprIn_mono_on hle89 (withRootsC_closed H8 S0 _)
              (withRootsC_left hSpe) hdPe8
            have hdWr9 := liveExprIn_mono_on hle89 (withRootsC_closed H8 S0 _)
              (withRootsC_mem List.mem_cons_self) hdWr8
            have hdBody9 := liveExprIn_mono_on hle89 (withRootsC_closed H8 S0 _) hBodyIn8 hdBody8
            have htailL9 : ∀ x ∈ tail, LkLiveObjAtH H9 x := fun x hx =>
              lkLiveObjAtH_mono_on hle89 (withRootsC_mem (List.mem_cons_of_mem _ hx)) (htailL8 x hx)
            have hnd9 := (hl.invH_wf hm9).2.1
            have hfpCur9 : LiveFootprint H9 (withRootsC H9 S0 (prRaw :: wr :: tail)) :=
              liveFootprint_withRootsC hfp0 hOS9_pr_wr.1 hnd9 fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact liveExprIn_liveObjAtH hdPr9
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact liveExprIn_liveObjAtH hdWr9
                  · exact htailL9 x hx
            ecallJ hext hl.inst1_ok H9 (withRootsC H9 S0 (prRaw :: wr :: tail)) Fr Δ lps k
              bodyP prRaw bodyE (.proj sn i.toNat peE) m9 _ hfpCur9 hm9 hdBody9 hdPr9
              fun nxtRaw H10 m10 hb10 hm10 hnxt => ?_
            have hOS10b := ownedStateRetC_borrow hOS9_pr_wr (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb10
            have hde10 := liveExprIn_mono_on hb10.1 (withRootsC_closed H9 S0 _)
              (withRootsC_left hSe) hde9
            have hdSn10 := liveNameIn_mono_on hb10.1 (withRootsC_closed H9 S0 _)
              (withRootsC_left hSsn) hdSn9
            have hdPe10 := liveExprIn_mono_on hb10.1 (withRootsC_closed H9 S0 _)
              (withRootsC_left hSpe) hdPe9
            have htailL10 : ∀ x ∈ tail, LkLiveObjAtH H10 x := fun x hx =>
              lkLiveObjAtH_mono_on hb10.1
                (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (htailL9 x hx)
            refine castBAdoptExpr hl hext hm10
              (fun ec H11 m11 hext11 hm11 =>
                castBDecOwned hl hext hfp0 hm11 (ownedStateRetC_heapExt hOS10b hext11)
                  fun H12 m12 _ hOS12 hm12 =>
                    hClean H12 wr (false, 0#64, ec, ()) none m12 hOS12 (fun hc => by cases hc)
                      hm12 fun _ _ hc => by cases hc) fun hnxt0 => ?_
            obtain ⟨hfNxt, hdNxt10⟩ := hnxt hnxt0
            have hOS10 : OwnedStateC S0 H0 H10 (wr :: prRaw :: nxtRaw :: tail) :=
              ownedStateC_push_fresh (loc1 := [wr, prRaw]) (loc2 := tail) hOS9_wr_pr
                (fun _ => withRootsC_left) (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact withRootsC_mem List.mem_cons_self
                    · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                hfNxt
            refine castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 hle11 hOS11 hm11 => ?_
            have hde11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
              (withRootsC_left hSe) hde10
            have hdSn11 := liveNameIn_mono_on hle11 (withRootsC_closed H10 S0 _)
              (withRootsC_left hSsn) hdSn10
            have hdPe11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
              (withRootsC_left hSpe) hdPe10
            have hdNxt11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              hdNxt10
            have htailL11 : ∀ x ∈ tail, LkLiveObjAtH H11 x := fun x hx =>
              lkLiveObjAtH_mono_on hle11 (withRootsC_mem (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) (htailL10 x hx)
            refine castBDecOwned hl hext hfp0 hm11 hOS11 fun H12 m12 hle12 hOS12 hm12 => ?_
            have hde12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
              (withRootsC_left hSe) hde11
            have hdSn12 := liveNameIn_mono_on hle12 (withRootsC_closed H11 S0 _)
              (withRootsC_left hSsn) hdSn11
            have hdPe12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
              (withRootsC_left hSpe) hdPe11
            have hdNxt12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
              (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdNxt11
            have htailL12 : ∀ x ∈ tail, LkLiveObjAtH H12 x := fun x hx =>
              lkLiveObjAtH_mono_on hle12 (withRootsC_mem (List.mem_append_left _
                (List.mem_cons_of_mem _ hx))) (htailL11 x hx)
            have hnxtBvr :
                lkExprLC (bodyE.instantiatePure 0 [.proj sn i.toNat peE] false) :=
              Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [.proj sn i.toNat peE])
                (rev := false) (fun x hx => by
                  rw [List.mem_singleton.mp hx]; exact hpeBvr) (off := 0) (by simpa using hbvrB))
            have htrNxt := hcast _ (trExprCastB_instantiate1_lam hmI.metaCast.closed hmI.curIdx_lt
              htrBody htrPE hprojT)
            exact ih H12 (i + 1#64) nxtRaw nextV nextV uB m12 (by omega) (by omega) hOS12 htailL12
              hm12 hde12 hdSn12 hdPe12 ⟨_, hdNxt12, hnxtBvr, htrNxt⟩ hBuB hnextU (hi1 ▸ hpref')
        · rw [ite_eq_right hne0]
          have hbvr0 : lkExprLC bodyE := hlb0 (Decidable.of_not_not hne0)
          have hfp2 : LiveFootprint H2 (withRootsC H2 S0 (wr :: tail)) := by
            simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm5).2.1 hOS2
          ecallJ hext hl.inc_ok H2 (withRootsC H2 S0 (wr :: tail)) Fr Δ lps k bodyP m5 _ hm5 hfp2
            (liveExprIn_liveObjAtH hdBody2) fun H6 m6 hb6 hfrB hm6 => ?_
          have hde6 :=
            liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _) (withRootsC_left hSe) hde2
          have hdSn6 := liveNameIn_mono_on hb6.1 (withRootsC_closed H2 S0 _)
            (withRootsC_left hSsn) hdSn2
          have hdPe6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _)
            (withRootsC_left hSpe) hdPe2
          have hdBody6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H2 S0 _) hBodyIn2 hdBody2
          have htailL6 : ∀ x ∈ tail, LkLiveObjAtH H6 x := fun x hx =>
            lkLiveObjAtH_mono_on hb6.1 (withRootsC_mem (List.mem_cons_of_mem _ hx)) (htailL2 x hx)
          have hOS6 : OwnedStateC S0 H0 H6 (wr :: bodyP :: tail) :=
            ownedStateC_push_fresh (loc1 := [wr]) (loc2 := tail) hOS2 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) hfrB
          refine castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 hle7 hOS7 hm7 => ?_
          have hde7 :=
            liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _) (withRootsC_left hSe) hde6
          have hdSn7 := liveNameIn_mono_on hle7 (withRootsC_closed H6 S0 _)
            (withRootsC_left hSsn) hdSn6
          have hdPe7 := liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _)
            (withRootsC_left hSpe) hdPe6
          have hdBody7 := liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _)
            (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdBody6
          have htailL7 : ∀ x ∈ tail, LkLiveObjAtH H7 x := fun x hx =>
            lkLiveObjAtH_mono_on hle7
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL6 x hx)
          have htrNxt := hcast _ (trExprCastB_noLooseBVar0_inst_eq hmI.metaCast.closed hmI.curIdx_lt
            hbvr0 htrBody htrPE hprojT)
          exact ih H7 (i + 1#64) bodyP nextV nextV uB m7 (by omega) (by omega) hOS7 htailL7
            hm7 hde7 hdSn7 hdPe7 ⟨bodyE, hdBody7, hbvr0, htrNxt⟩ hBuB hnextU (hi1 ▸ hpref')
    · rw [ite_eq_right hltI]
      have hiEq : i.toNat = idx.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltI))
        omega
      refine castBWhnf hl hext hWhnf (S := withRootsC H S0 (r :: tail)) hfpCur
        (withRootsC_mem List.mem_cons_self) hm hdr hrCurU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) hm1 fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hdeqT : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx rTarget' wr' (.sort uR) :=
        hdeqRC.trans hdeq
      have hOS1 : OwnedStateC S0 H0 H1 (r :: wr :: tail) :=
        ownedStateC_push_fresh (loc1 := [r]) (loc2 := tail) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfWr
      have hde1 := liveExprIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSe) hde
      have hdSn1 :=
        liveNameIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSsn) hdSn
      refine castBDecOwned hl hext hfp0 hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hde2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSe) hde1
      have hdSn2 := liveNameIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSsn) hdSn1
      have hdWr2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _)
        (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      ecallJ hext hl.tag_ok H2 Fr Δ lps k wr wrE m2 _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact castBFail hl hext hm3 (liveExprIn_liveObjAtH hde2) (Or.inl rfl)
          (liveNameIn_liveObjAtH hdSn2) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetC_heapExt hOS2 hext4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' htrDom _ =>
        have hdomBvr : lkExprLC domE := by
          have h0 : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 := hwrBvr
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; exact h0.1
        obtain ⟨hcurLt, s, projE, hBs, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT hBuTy heTyEq hpeel hpref hBuR hdeqT
        have hfields := trProjFieldPrefixCastB_to_fields hpref
          (.done hBuR hdeqT hBs hdomS hguard hrec)
        have htrProjIdx : TrProjCastB InBound bud env oc lkenv lps.length v Δ.toVCtx
            sn idx.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hiEq ▸ hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0], hBuTy,
            by simpa using heTyEq, hpeel, by simpa [hiEq] using hfields⟩
        ecallJ hext hl.ctorGet_ok H2 Fr Δ lps k wr (.forallE nm domE bodyE bi) 1#32 m3 _
          hm3 hdWr2 (Or.inr (Or.inl rfl))
          fun domP m4 hm4 hclDom _ _ _ _ _ _ _ hdp _ _ _ _ _ _ _ _ => ?_
        have hdDom2 : LiveExprIn H2 domP domE := hdp rfl nm domE bodyE bi rfl
        have hfp2 : LiveFootprint H2 (withRootsC H2 S0 (wr :: tail)) := by
          simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm4).2.1 hOS2
        ecallJ hext hl.inc_ok H2 (withRootsC H2 S0 (wr :: tail)) Fr Δ lps k domP m4 _ hm4 hfp2
          (liveExprIn_liveObjAtH hdDom2) fun H5 m5 hb5 hfrDom hm5 => ?_
        have hdDom5 := liveExprIn_mono_on hb5.1 (withRootsC_closed H2 S0 _)
          (hclDom _ (withRootsC_closed H2 S0 _) (withRootsC_mem List.mem_cons_self)) hdDom2
        have hOS5 : OwnedStateRetC S0 H0 H5 (wr :: tail) (some domP) :=
          ownedStateC_to_ret hOS2 (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfrDom
        exact hClean H5 wr (true, domP, 0#32, ()) (some domP) m5 hOS5 (fun _ => rfl) hm5
          fun H6 hle6 _ =>
            ⟨domE, projE, dom', s,
              liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 [domP])
                (withRootsC_mem List.mem_cons_self) hdDom5,
              hdomBvr, .proj htrPe hpeT htrProjIdx htrDom (isRecProjAppCastB_hasType hrec),
              .proj htrPe hpeT htrProjIdx, htrDom, isRecProjAppCastB_hasType hrec, hBs, hdomS⟩

private theorem inferProjParamsLoop_castB
    {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv) (hext : ExtSub Γext Γc)
    {H0 Fr k Δ lps e sname pe data nparams idx sn peE iv cNm cv cci ls' paramsE params'
      ptrs pe' eTy uTy type ty0} {capB : Nat}
    {S0 : BitVec 64 → Prop} {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hClean : ∀ H' r res (ret : Option (BitVec 64)) m',
      OwnedStateRetC S0 H0 H' [r, type, ty0] ret → (res.1 = true → ret = some res.2.1) →
      invH H' (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) data nparams capB) (hl.headOf Fr)
        (u64VecMem data nparams nparams capB ptrs ⋆ emp)) Δ lps k m' →
      (∀ H'', LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' →
        res.1 = true →
        TcInferPostCastB19 InBound bud env oc lkenv lps v H'' Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hidxLt : idx.toNat < 2 ^ 63) (hpeBvr : peE.structLooseBVarRange = 0)
    (hparamsBvr : ∀ p ∈ paramsE, p.structLooseBVarRange = 0)
    (htrPe : TrExprCastB InBound bud env oc lkenv lps v Δ peE pe')
    (hpeT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hnpEq : nparams.toNat = params'.length) (hpLen : params'.length = iv.numParams)
    (hrelT : ListRel (TrExprCastB InBound bud env oc lkenv lps v Δ) paramsE params')
    (hBuTy : InBound (uTy.eval v))
    (heTyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy)) :
    ∀ (n : Nat) (H : LkHeapMap) (i r : BitVec 64) (rTarget' rCur' : VExpr) (uR : VLevel)
      (m : Mem 64),
      nparams.toNat - i.toNat < n → i.toNat ≤ nparams.toNat →
      OwnedStateC S0 H0 H [r, type, ty0] →
      LkLiveObjAtH H type → LkLiveObjAtH H ty0 →
      (∀ p ∈ ptrs, withRootsC H S0 [type, ty0] p) →
      invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) data nparams capB) (hl.headOf Fr)
        (u64VecMem data nparams nparams capB ptrs ⋆ emp)) Δ lps k m →
      LiveExprIn H e (.proj sn idx.toNat peE) → LiveNameIn H sname sn → LiveExprIn H pe peE →
      ListRel (LiveExprIn H) ptrs paramsE →
      denVCastB InBound bud env oc lkenv lps v H Δ r rCur' →
      InBound (uR.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx rTarget' rCur' (.sort uR) →
      TrProjPeelPrefixCastB InBound bud env oc lps.length v Δ.toVCtx (cci.type.instL ls')
        (params'.take i.toNat) rTarget' →
      leanTcInferProjParamsLoop Γc rt tc e sname pe data nparams idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i r rTarget' rCur' uR m hlt hle hOS htyL hty0L hptrsIn hm hde hdSn hdPe hrelP hdr
      hBuR hdeqRC hpeel
    dsimp only [leanTcInferProjParamsLoop]
    have hlenT : paramsE.length = params'.length := listRel_length hrelT
    have hlenP : ptrs.length = paramsE.length := listRel_length hrelP
    have hrLive : LkLiveObjAtH H r := let ⟨_, hd, _, _⟩ := hdr; liveExprIn_liveObjAtH hd
    have htailL : ∀ x ∈ ([type, ty0] : List (BitVec 64)), LkLiveObjAtH H x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact htyL
      · rw [List.mem_singleton.mp hx]; exact hty0L
    have hrCurU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rCur' (.sort uR) :=
      IsDefEqCastB.refl_r hdeqRC
    by_cases hltP : i.ult nparams = true
    · rw [ite_eq_left hltP]
      have hiLt : i.toNat < nparams.toNat := BitVec.ult_iff_toNat_lt.mp hltP
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nparams.isLt; omega)]
      have hndH := (hl.invH_wf hm).2.1
      have hfpCur : LiveFootprint H (withRootsC H S0 [r, type, ty0]) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ hrLive) (htailL x)
      have hptrsSub : ∀ p ∈ ptrs, withRootsC H S0 [r, type, ty0] p := fun p hp =>
        heapReach_monoC (fun _ hr => hr.elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _))
          (hptrsIn p hp)
      refine castBWhnf hl hext hWhnf (S := withRootsC H S0 [r, type, ty0]) hfpCur
        (withRootsC_mem List.mem_cons_self) hm hdr hrCurU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) hm1 fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hdeqT : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx rTarget' wr' (.sort uR) :=
        hdeqRC.trans hdeq
      have hOS1 : OwnedStateC S0 H0 H1 [r, wr, type, ty0] :=
        ownedStateC_push_fresh (loc1 := [r]) (loc2 := [type, ty0]) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfWr
      have hle01 : LkHeapLeOn (withRootsC H S0 [type, ty0]) H H1 :=
        hfWr.1.1.anti fun _ hp =>
          heapReach_monoC (fun _ hr => hr.elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _)) hp
      have hde1 := liveExprIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSe) hde
      have hdSn1 :=
        liveNameIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSsn) hdSn
      have hdPe1 :=
        liveExprIn_mono_on hfWr.1.1 (withRootsC_closed H S0 _) (withRootsC_left hSpe) hdPe
      have hrelP1 := listRel_liveExpr_mono_on hfWr.1.1 (withRootsC_closed H S0 _) hptrsSub hrelP
      have htyL1 := lkLiveObjAtH_mono_on hfWr.1.1
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) htyL
      have hty0L1 := lkLiveObjAtH_mono_on hfWr.1.1
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hty0L
      have hptrsIn1 : ∀ p ∈ ptrs, withRootsC H1 S0 [type, ty0] p := fun p hp =>
        heapReach_fwd_of_leOn hle01 (fun _ x => x) (hptrsIn p hp)
      refine castBDecOwned hl hext hfp0 hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hle12 : LkHeapLeOn (withRootsC H1 S0 [type, ty0]) H1 H2 :=
        hle2.anti fun _ hp => heapReach_monoC (fun _ hr =>
          hr.elim Or.inl fun h2 => Or.inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))) hp
      have hde2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSe) hde1
      have hdSn2 := liveNameIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSsn) hdSn1
      have hdPe2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _) (withRootsC_left hSpe) hdPe1
      have hdWr2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 _)
        (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      have hrelP2 := listRel_liveExpr_mono_on hle12 (withRootsC_closed H1 S0 _) hptrsIn1 hrelP1
      have htyL2 := lkLiveObjAtH_mono_on hle12 (withRootsC_mem List.mem_cons_self) htyL1
      have hty0L2 := lkLiveObjAtH_mono_on hle12
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L1
      have hptrsIn2 : ∀ p ∈ ptrs, withRootsC H2 S0 [type, ty0] p := fun p hp =>
        heapReach_fwd_of_leOn hle12 (fun _ x => x) (hptrsIn1 p hp)
      ecallJ hext hl.tag_ok H2 _ Δ lps k wr wrE m2 _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact castBFail hl hext hm3 (liveExprIn_liveObjAtH hde2) (Or.inl rfl)
          (liveNameIn_liveObjAtH hdSn2) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetC_heapExt hOS2 hext4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        have happU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy) :=
          IsDefEqCastB.refl_r heTyEq
        have hpWT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (params'[i.toNat]'(by omega)) dom' :=
          heP.hasProj_param_wellTyped hfindI hprojs hpLen hBuTy happU hctors hfindC hcci hlsLen
            hlsWf i.toNat (by omega) rTarget' dom' body' uR
            (trProjPeelPrefixCastB_to_peelParams hpeel) hBuR hdeqT
        obtain ⟨uD, hBuD, hdomU⟩ := hmI.metaCast.pi_inv (IsDefEqCastB.refl_r hdeqT)
        obtain ⟨uB, hBuB, hbodyU⟩ := hmI.metaCast.pi_inv_cod (IsDefEqCastB.refl_r hdeqT)
        have hinstU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (body'.inst (params'[i.toNat]'(by omega)) 0) (.sort uB) := by
          have hb := IsDefEqCastB.beta hBuD hdomU hbodyU hpWT
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.refl_r hb
        have hdPi2 : LiveExprIn H2 (ptrs[i.toNat]'(by omega)) (paramsE[i.toNat]'(by omega)) :=
          listRel_getElem hrelP2 (by omega) (by omega)
        have htrPi : TrExprCastB InBound bud env oc lkenv lps v Δ (paramsE[i.toNat]'(by omega))
            (params'[i.toNat]'(by omega)) := listRel_getElem hrelT (by omega) (by omega)
        have hbvrB : bodyE.structLooseBVarRange ≤ 1 := by
          have h0 : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 := hwrBvr
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
        have hnxtBvr :
            lkExprLC (bodyE.instantiatePure 0 [paramsE[i.toNat]'(by omega)] false) :=
          Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [paramsE[i.toNat]'(by omega)])
            (rev := false) (fun x hx => by
              rw [List.mem_singleton.mp hx]; exact hparamsBvr _ (List.getElem_mem _))
            (off := 0) (by simpa using hbvrB))
        ecallJ hext hl.ctorGet_ok H2 _ Δ lps k wr (.forallE nm domE bodyE bi) 2#32 m3 _
          hm3 hdWr2 (Or.inr (Or.inr rfl))
          fun bodyP m4 hm4 _ _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        refine castB_vec_rd64 hl hm4 (by omega) ?_
        have hnd2 := (hl.invH_wf hm4).2.1
        have hfpCur2 : LiveFootprint H2 (withRootsC H2 S0 [wr, type, ty0]) :=
          liveFootprint_withRootsC hfp0 hOS2.1 hnd2 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdWr2
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact htyL2
              · rw [List.mem_singleton.mp hx]; exact hty0L2
        ecallJ hext hl.inst1_ok H2 (withRootsC H2 S0 [wr, type, ty0]) _ Δ lps k bodyP
          (ptrs[i.toNat]'(by omega)) bodyE (paramsE[i.toNat]'(by omega)) m4 _
          hfpCur2 hm4 (hbp rfl nm domE bodyE bi rfl) hdPi2
          fun nxtRaw H5 m5 hb5 hm5 hnxt => ?_
        have hOS5b := ownedStateRetC_borrow hOS2 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5
        have hle25 : LkHeapLeOn (withRootsC H2 S0 [type, ty0]) H2 H5 :=
          hb5.1.anti fun _ hp =>
            heapReach_monoC (fun _ hr => hr.elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _)) hp
        have hde5 := liveExprIn_mono_on hb5.1 (withRootsC_closed H2 S0 _) (withRootsC_left hSe) hde2
        have hdSn5 := liveNameIn_mono_on hb5.1 (withRootsC_closed H2 S0 _)
          (withRootsC_left hSsn) hdSn2
        have hdPe5 := liveExprIn_mono_on hb5.1 (withRootsC_closed H2 S0 _)
          (withRootsC_left hSpe) hdPe2
        have hrelP5 := listRel_liveExpr_mono_on hle25 (withRootsC_closed H2 S0 _) hptrsIn2 hrelP2
        have htyL5 := lkLiveObjAtH_mono_on hle25 (withRootsC_mem List.mem_cons_self) htyL2
        have hty0L5 := lkLiveObjAtH_mono_on hle25
          (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L2
        have hptrsIn5 : ∀ p ∈ ptrs, withRootsC H5 S0 [type, ty0] p := fun p hp =>
          heapReach_fwd_of_leOn hle25 (fun _ x => x) (hptrsIn2 p hp)
        refine castBAdoptExpr hl hext hm5
          (fun ec H6 m6 hext6 hm6 =>
            hClean H6 wr (false, 0#64, ec, ()) none m6 (ownedStateRetC_heapExt hOS5b hext6)
              (fun hc => by cases hc) hm6 fun _ _ hc => by cases hc)
          fun hnxt0 => ?_
        obtain ⟨hfNxt, hdNxt5⟩ := hnxt hnxt0
        have hOS5 : OwnedStateC S0 H0 H5 [wr, nxtRaw, type, ty0] :=
          ownedStateC_push_fresh (loc1 := [wr]) (loc2 := [type, ty0]) hOS2
            (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfNxt
        refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 hle6 hOS6 hm6 => ?_
        have hle56 : LkHeapLeOn (withRootsC H5 S0 [type, ty0]) H5 H6 :=
          hle6.anti fun _ hp => heapReach_monoC (fun _ hr =>
            hr.elim Or.inl fun h2 => Or.inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))) hp
        have hde6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _) (withRootsC_left hSe) hde5
        have hdSn6 := liveNameIn_mono_on hle6 (withRootsC_closed H5 S0 _)
          (withRootsC_left hSsn) hdSn5
        have hdPe6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _)
          (withRootsC_left hSpe) hdPe5
        have hdNxt6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _)
          (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdNxt5
        have hrelP6 := listRel_liveExpr_mono_on hle56 (withRootsC_closed H5 S0 _) hptrsIn5 hrelP5
        have htyL6 := lkLiveObjAtH_mono_on hle56 (withRootsC_mem List.mem_cons_self) htyL5
        have hty0L6 := lkLiveObjAtH_mono_on hle56
          (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L5
        have hptrsIn6 : ∀ p ∈ ptrs, withRootsC H6 S0 [type, ty0] p := fun p hp =>
          heapReach_fwd_of_leOn hle56 (fun _ x => x) (hptrsIn5 p hp)
        have hpeel' : TrProjPeelPrefixCastB InBound bud env oc lps.length v Δ.toVCtx
            (cci.type.instL ls') (params'.take (i + 1#64).toNat)
            (body'.inst (params'[i.toNat]'(by omega)) 0) := by
          rw [hi1, List.take_succ_eq_append_getElem (by omega)]
          exact .snoc hpeel hBuR hdeqT hpWT
        exact ih H6 (i + 1#64) nxtRaw (body'.inst (params'[i.toNat]'(by omega)) 0)
          (body'.inst (params'[i.toNat]'(by omega)) 0) uB m6
          (by omega) (by omega) hOS6 htyL6 hty0L6 hptrsIn6 hm6 hde6 hdSn6 hdPe6 hrelP6
          ⟨_, hdNxt6, hnxtBvr, trExprCastB_instantiate1_lam hmI.metaCast.closed hmI.curIdx_lt
            htrBody htrPi hpWT⟩ hBuB hinstU hpeel'
    · rw [ite_eq_right hltP]
      have hiEq : i.toNat = nparams.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltP))
        omega
      have htakeAll : params'.take i.toNat = params' := by
        rw [hiEq, hnpEq]; exact List.take_length
      rw [htakeAll] at hpeel
      exact ⟨idx.toNat + 1,
        inferProjFieldsLoop_castB hl hmI heP hext hfp0 hSe hSsn hSpe hWhnf hClean
          hidxLt hpeBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC hcvInd hcvNp hcci hlsLen hlsWf
          hpLen hBuTy heTyEq (trProjPeelPrefixCastB_to_peelParams hpeel) (idx.toNat + 1) H 0#64 r
          rTarget' rCur' uR m (by simp) (Nat.zero_le _) hOS htailL hm hde hdSn hdPe hdr
          hBuR hdeqRC .zero⟩

private theorem inferProjAfterArgs_castB
    {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv) (hext : ExtSub Γext Γc)
    {H0 H6 Fr k Δ lps e sname pe ty0 type idx data sz ind ptrs
      sn idxN peE ty0E typeE hdE args pe' ty0' type' uTy m7} {capB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m')
    (hOS6 : OwnedStateC S0 H0 H6 [type, ty0])
    (hnone : sz ≠ 0#64 → hl.extOf Fr data = none)
    (hm7 : invH H6 (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) data sz capB) (hl.headOf Fr)
      (u64VecMem data sz sz capB ptrs ⋆ emp)) Δ lps k m7)
    (hclP : ∀ S', HeapClosed H6 S' → S' type → S' ind ∧ ∀ p ∈ ptrs, S' p)
    (hde6 : LiveExprIn H6 e (.proj sn idxN peE))
    (hdSn6 : LiveNameIn H6 sname sn) (hdPe6 : LiveExprIn H6 pe peE)
    (hdTy06 : LiveExprIn H6 ty0 ty0E) (hdType6 : LiveExprIn H6 type typeE)
    (hdInd6 : LiveExprIn H6 ind hdE) (hrelP6 : ListRel (LiveExprIn H6) ptrs args)
    (hidxEq : idx.toNat = idxN) (hidxLt : idx.toNat < 2 ^ 63)
    (hpeBvr : peE.structLooseBVarRange = 0) (htypeBvr : typeE.structLooseBVarRange = 0)
    (hsp : typeE = lkApps hdE args) (hsz : sz.toNat = args.length)
    (htrPe : TrExprCastB InBound bud env oc lkenv lps v Δ peE pe')
    (hpeT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pe' ty0')
    (htrType : TrExprCastB InBound bud env oc lkenv lps v Δ typeE type')
    (hBuTy : InBound (uTy.eval v))
    (hdeqTy : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty0' type' (.sort uTy)) :
    leanTcInferProjAfterArgs Γc rt tc pool e sname pe ty0 type idx data sz ind Q m7 := by
  let ext0 := hl.extOf Fr; let head0 := hl.headOf Fr
  dsimp only [leanTcInferProjAfterArgs]
  have hCleanA : ∀ H' res (ret : Option (BitVec 64)) m',
      OwnedStateRetC S0 H0 H' [type, ty0] ret → (res.1 = true → ret = some res.2.1) →
      invH H' (hl.frUpd Fr (allocMapAdd ext0 data sz capB) head0
        (u64VecMem data sz sz capB ptrs ⋆ emp)) Δ lps k m' →
      (∀ H'', LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' →
        res.1 = true →
        TcInferPostCastB19 InBound bud env oc lkenv lps v H'' Δ (.proj sn idxN peE) res.2.1) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q res m''))) m' :=
    fun H' ⟨ok, rv, err, ⟨⟩⟩ ret m' hOS' hretEq hm' hok => by
      ecallJ hext hl.u64VecFree_ok H' Fr ext0 head0 emp Δ lps k data sz sz capB ptrs m' _ hnone hm'
        fun m8 hm8 => ?_
      refine castBDecOwned hl hext hfp0 hm8 hOS' fun H9 m9 hle9 hOS9 hm9 => ?_
      refine castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 hle10 hOS10 hm10 => ?_
      have hle9r : LkHeapLeOn (withRootsC H' S0 ret.toList) H' H9 :=
        hle9.anti fun _ hp => heapReach_monoC (fun _ hr =>
          hr.elim Or.inl fun h2 => Or.inr (List.mem_append_right _ h2)) hp
      have hleAll : LkHeapLeOn (withRootsC H' S0 ret.toList) H' H10 :=
        hle9r.trans (hle10.anti fun _ hp => heapReach_fwd_of_leOn hle9r (fun _ x => x) hp)
      refine hQ ok rv err H10 m10 ⟨hOS10.1, hOS10.2.1⟩ (hl.invH_frUpd_id.mp hm10) fun hokT => ?_
      have ⟨hwf10, hnd10, _⟩ := hl.invH_wf hm10
      have hretSome := hretEq hokT
      subst hretSome
      exact ⟨ownedStateRetC_finish hfp0 hwf10 hnd10 hOS10, hok H10 hleAll hokT⟩
  have hInvProj : ∀ H' m', OwnedStateC S0 H0 H' [type, ty0] →
      LiveExprIn H' e (.proj sn idxN peE) → LiveNameIn H' sname sn →
      invH H' (hl.frUpd Fr (allocMapAdd ext0 data sz capB) head0
        (u64VecMem data sz sz capB ptrs ⋆ emp)) Δ lps k m' →
      mTcFail Γc tc 11#32 e 0#64 sname (fun ec =>
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
          (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' :=
    fun H' m' hOS' hde' hdSn' hm' =>
      castBFail hl hext hm' (liveExprIn_liveObjAtH hde') (Or.inl rfl)
        (liveNameIn_liveObjAtH hdSn') fun ec H8 m8 hext8 hm8 =>
          hCleanA H8 (false, 0#64, ec, ()) none m8 (ownedStateRetC_heapExt hOS' hext8)
            (fun hc => by cases hc) hm8 fun _ _ hc => by cases hc
  by_cases hind0 : ind = 0#64
  · rw [ite_eq_left hind0]
    exact castBFail hl hext hm7 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H8 m8 hext8 hm8 =>
        hCleanA H8 (false, 0#64, ec, ()) none m8 (ownedStateRetC_heapExt hOS6 hext8)
          (fun hc => by cases hc) hm8 fun _ _ hc => by cases hc
  · rw [ite_eq_right hind0]
    ecallJ hext hl.tag_ok H6 _ Δ lps k ind hdE m7 _ hm7 hdInd6 fun it m8 hm8 _ _ _ hT4 _ _ _ => ?_
    dsimp only
    by_cases hit : it ≠ 4#32
    · rw [ite_eq_left hit]; exact hInvProj H6 m8 hOS6 hde6 hdSn6 hm8
    · rw [ite_eq_right hit]
      obtain ⟨indNmE, indLs, rfl⟩ := hT4 (Decidable.of_not_not hit)
      ecallJ hext hl.ctorGet_ok H6 _ Δ lps k ind (.const indNmE indLs) 0#32 m8 _ hm8 hdInd6
        (Or.inl rfl) fun indNm m9 hm9 _ _ hindNm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdIndNm : LiveNameIn H6 indNm indNmE := hindNm rfl indNmE indLs rfl
      refine castBNameEq hl hext hm9 hdIndNm hdSn6 fun eqN m10 hm10 heqN => ?_
      by_cases heqF : eqN = false
      · rw [ite_eq_left heqF]; exact hInvProj H6 m10 hOS6 hde6 hdSn6 hm10
      · rw [ite_eq_right heqF]
        have hnmEq : indNmE = sn := heqN (bool_ne_false heqF)
        subst indNmE
        refine castBTcFindCinfo hl hext hm10 hdIndNm fun iInfo H11 m11 hext11 hm11 hiInfo => ?_
        have hOS11 := ownedStateRetC_heapExt hOS6 hext11
        have hde11 := liveExprIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hde6
        have hdSn11 := liveNameIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdSn6
        have hdPe11 := liveExprIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdPe6
        have hdTy011 := liveExprIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdTy06
        have hdType11 := liveExprIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdType6
        have hdInd11 := liveExprIn_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdInd6
        have hrelP11 := listRel_liveExpr_mono_on hext11.1.to_on (heapClosed_true H6)
          (fun _ _ => trivial) hrelP6
        dsimp only
        by_cases hi0 : iInfo = 0#64
        · rw [ite_eq_left hi0]
          exact castBFail hl hext hm11 (liveExprIn_liveObjAtH hde11) (Or.inl rfl)
            (liveNameIn_liveObjAtH (liveNameIn_mono_on hext11.1.to_on (heapClosed_true H6)
              trivial hdIndNm)) fun ec H12 m12 hext12 hm12 =>
              hCleanA H12 (false, 0#64, ec, ()) none m12 (ownedStateRetC_heapExt hOS11 hext12)
                (fun hc => by cases hc) hm12 fun _ _ hc => by cases hc
        · rw [ite_eq_right hi0]
          obtain ⟨iCinfo, hdICi, hfindI⟩ := hiInfo hi0
          ecallJ hext hl.cinfoIsInduct_ok H11 _ Δ lps k iInfo iCinfo m11 _ hm11 hdICi
            fun isi m12 hm12 hisi => ?_
          dsimp only
          by_cases hisi0 : isi = 0#32
          · rw [ite_eq_left hisi0]; exact hInvProj H11 m12 hOS11 hde11 hdSn11 hm12
          · rw [ite_eq_right hisi0]
            obtain ⟨iv, rfl⟩ := hisi hisi0
            ecallJ hext hl.cinfoVal_ok H11 _ Δ lps k iInfo (.inductInfo iv) m12 _ hm12 hdICi
              fun iVal m13 hm13 hiVal _ => ?_
            have hdIv : iv.Realizes H11 LkPersistMap.empty iVal := hiVal iv rfl
            ecallJ hext hl.indHasProjs_ok H11 _ Δ lps k iVal iv m13 _ hm13 hdIv
              fun hp m14 hm14 hhp => ?_
            dsimp only
            by_cases hhp0 : hp = 0#32
            · rw [ite_eq_left hhp0]; exact hInvProj H11 m14 hOS11 hde11 hdSn11 hm14
            · rw [ite_eq_right hhp0]
              have hprojs : iv.hasProjections = true := hhp hhp0
              obtain ⟨cNm, cv, cci, hctors, hidx0, hfindC, hcvInd, hcvNp, hcci, _, hcciUv,
                htrCvAll⟩ := heP.hasProj_wf hfindI hprojs
              ecallJ hext hl.indNparams_ok H11 _ Δ lps k iVal iv m14 _ hm14 hdIv
                fun npRaw m15 hm15 hnp => ?_
              dsimp only
              by_cases htag : (npRaw &&& 1#64) = 0#64
              · rw [ite_eq_left htag]; exact hInvProj H11 m15 hOS11 hde11 hdSn11 hm15
              · rw [ite_eq_right htag]
                have hnpVal : (npRaw >>> 1#64).toNat = iv.numParams := hnp htag
                by_cases hszNe : sz ≠ npRaw >>> 1#64
                · rw [ite_eq_left hszNe]; exact hInvProj H11 m15 hOS11 hde11 hdSn11 hm15
                · rw [ite_eq_right hszNe]
                  have hszEqNp : sz = npRaw >>> 1#64 := Decidable.of_not_not hszNe
                  ecallJ hext hl.indCtors_ok H11 _ Δ lps k iVal iv m15 _ hm15 hdIv
                    fun ctors m16 hm16 hdCtors => ?_
                  dsimp only
                  by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hctBad]; exact hInvProj H11 m16 hOS11 hde11 hdSn11 hm16
                  · rw [ite_eq_right hctBad]
                    rw [hctors] at hdCtors
                    ecallJ hext hl.listHead_ok H11 _ Δ lps k ctors m16 _ hm16
                      (Or.inr ⟨cNm, [], hdCtors⟩) fun ctorNm m17 hm17 _ hhdC => ?_
                    have hdCtorNm : LiveNameIn H11 ctorNm cNm := hhdC cNm [] hdCtors
                    refine castBTcFindCinfo hl hext hm17 hdCtorNm
                      fun cInfo H18 m18 hext18 hm18 hcInfo => ?_
                    have hext618 : LkHeapExt H6 H18 := LkHeapExt.trans hext11 hext18
                    have hOS18 := ownedStateRetC_heapExt hOS11 hext18
                    have hde18 := liveExprIn_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hde11
                    have hdSn18 := liveNameIn_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdSn11
                    have hdPe18 := liveExprIn_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdPe11
                    have hdTy018 := liveExprIn_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdTy011
                    have hdType18 := liveExprIn_mono_on hext18.1.to_on (heapClosed_true H11)
                      trivial hdType11
                    have hdInd18 := liveExprIn_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdInd11
                    have hrelP18 := listRel_liveExpr_mono_on hext18.1.to_on (heapClosed_true H11)
                      (fun _ _ => trivial) hrelP11
                    dsimp only
                    by_cases hc0 : cInfo = 0#64
                    · rw [ite_eq_left hc0]
                      exact castBFail hl hext hm18 (liveExprIn_liveObjAtH hde18) (Or.inl rfl)
                        (liveNameIn_liveObjAtH (liveNameIn_mono_on hext18.1.to_on
                          (heapClosed_true H11) trivial hdCtorNm))
                        fun ec H19 m19 hext19 hm19 =>
                          hCleanA H19 (false, 0#64, ec, ()) none m19
                            (ownedStateRetC_heapExt hOS18 hext19) (fun hc => by cases hc)
                            hm19 fun _ _ hc => by cases hc
                    · rw [ite_eq_right hc0]
                      obtain ⟨cCinfo, hdCCi, hfindC'⟩ := hcInfo hc0
                      rw [hfindC] at hfindC'; injection hfindC' with hcEq; subst hcEq
                      ecallJ hext hl.cinfoLparams_ok H18 _ Δ lps k cInfo (.ctorInfo cv) m18 _
                        hm18 hdCCi fun clp m19 hm19 hdClp => ?_
                      ecallJ hext hl.listLen_ok H18 _ Δ lps k clp m19 _ hm19 (Or.inl ⟨_, hdClp⟩)
                        fun nclp m20 hm20 hnclp _ => ?_
                      ecallJ hext hl.ctorGet_ok H18 _ Δ lps k ind (.const sn indLs) 1#32 m20 _
                        hm20 hdInd18 (Or.inr rfl)
                        fun indLvls1 m21 hm21 _ _ _ hls1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                      have hdLs1 : LiveLevelsIn H18 indLvls1 indLs := hls1 rfl sn indLs rfl
                      ecallJ hext hl.listLen_ok H18 _ Δ lps k indLvls1 m21 _ hm21
                        (Or.inr ⟨_, hdLs1⟩) fun nil m22 hm22 _ hnil => ?_
                      dsimp only
                      by_cases hlpNe : nclp ≠ nil
                      · rw [ite_eq_left hlpNe]; exact hInvProj H18 m22 hOS18 hde18 hdSn18 hm22
                      · rw [ite_eq_right hlpNe]
                        have hlpLen : indLs.length = cv.toConstantVal.levelParams.length := by
                          have heq : nclp = nil := Decidable.of_not_not hlpNe
                          rw [← hnil indLs hdLs1, ← heq, hnclp _ hdClp]; rfl
                        rw [hsp] at htrType htypeBvr
                        have hparamsBvr : ∀ a ∈ args, a.structLooseBVarRange = 0 :=
                          (lkApps_bvr_zero.mp htypeBvr).2
                        obtain ⟨hd', params', htrHd, hrelT, htyEq'⟩ :=
                          trExprCastB_lkApps_iff.mp htrType
                        cases htrHd with | const hls' =>
                        rename_i ls'
                        rw [htyEq'] at hdeqTy
                        have ⟨hls'Len, hls'Wf⟩ := lkLevelsToVLevels_wf hls'
                        have hlsUvars : ls'.length = cci.uvars :=
                          hls'Len.trans (hlpLen.trans hcciUv.symm)
                        obtain ⟨_, hHdT⟩ := vExpr_apps_head_hasType hmI params'
                          (.const (lkNameToVName sn) ls') (IsDefEqCastB.refl_r hdeqTy)
                        obtain ⟨_, _, _, hokSn⟩ := hmI.const_inv hHdT
                        obtain ⟨htrCvTy, uCv, hBuCv, hcvTyT⟩ :=
                          htrCvAll (ls'.map (VLevel.eval v)) (by simp [hlsUvars]) hokSn
                        have htrRaw : TrExprCastB InBound bud env oc lkenv lps v Δ
                            (lkExprInstantiateLParamsRaw cv.toConstantVal.type
                              cv.toConstantVal.levelParams indLs) (cci.type.instL ls') :=
                          trExprCastB_instantiateLParamsRaw hlpLen hls'
                            (heP.const_proj_instL hlpLen hls') htrCvTy
                        have hleEquiv := lkExpr_instantiateLParamsPure_levelEquiv_raw hlpLen
                          hls' (trExprCastB_levelsValid htrCvTy)
                        have hrawBvr : (lkExprInstantiateLParamsRaw cv.toConstantVal.type
                            cv.toConstantVal.levelParams indLs).structLooseBVarRange = 0 := by
                          rw [lkExprInstantiateLParamsRaw_bvr]
                          exact trExprCastB_empty_bvr_zero htrCvTy
                        have hrawBvrPure : lkExprLC (cv.toConstantVal.type.instantiateLParamsPure
                            cv.toConstantVal.levelParams indLs) :=
                          (lkExprLevelEquiv_bvr hleEquiv).trans hrawBvr
                        have hBuCv' : InBound ((uCv.inst ls').eval v) := by
                          rwa [vLevel_eval_inst_eq]
                        have hcciSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                            (cci.type.instL ls') (.sort (uCv.inst ls')) := by
                          simpa [HasTypeCastB, VExpr.instL] using
                            isDefEqCastB_append_tail (Γtail := Δ.toVCtx)
                              (isDefEqCastB_instL hls'Wf hcvTyT)
                        obtain ⟨rInit', htrPure, hdeqInit⟩ :=
                          trExprCastB_of_levelEquiv hmI hleEquiv htrRaw hcciSort
                        have ⟨hred, hdep⟩ := hl.invH_cinfo_levels_wf hm22 hdCCi
                        ecallJ hext hl.cinfoType_ok H18 _ Δ lps k cInfo (.ctorInfo cv) m22 _
                          hm22 hdCCi fun cTy m23 hm23 hdCTy => ?_
                        ecallJ hext hl.cinfoLparams_ok H18 _ Δ lps k cInfo (.ctorInfo cv) m23 _
                          hm23 hdCCi fun clp2 m24 hm24 hdClp2 => ?_
                        ecallJ hext hl.ctorGet_ok H18 _ Δ lps k ind (.const sn indLs) 1#32 m24 _
                          hm24 hdInd18 (Or.inr rfl)
                          fun indLvls2 m25 hm25 _ _ _ hls2 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                        have hdLs2 : LiveLevelsIn H18 indLvls2 indLs := hls2 rfl sn indLs rfl
                        have hoff := hl.invH_lvls_offset_lt hm25 hdLs2
                        have hnd18 := (hl.invH_wf hm25).2.1
                        have hfpCur18 : LiveFootprint H18 (withRootsC H18 S0 [type, ty0]) :=
                          liveFootprint_withRootsC hfp0 hOS18.1 hnd18 fun x hx => by
                            rcases List.mem_cons.mp hx with rfl | hx
                            · exact liveExprIn_liveObjAtH hdType18
                            · rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hdTy018
                        have hptrsIn18 : ∀ p ∈ ptrs, withRootsC H18 S0 [type, ty0] p := fun p hp =>
                          heapReach_fwd_of_leOn (hext618.1.to_on.anti fun _ _ => trivial)
                            (fun _ x => x)
                            ((hclP (withRootsC H6 S0 [type, ty0]) (withRootsC_closed H6 S0 _)
                              (withRootsC_mem List.mem_cons_self)).2 p hp)
                        ecallJ hext hl.instLParams_ok H18 (withRootsC H18 S0 [type, ty0]) _ Δ lps k
                          cTy clp2 indLvls2 cv.toConstantVal.type cv.toConstantVal.levelParams
                          indLs ls' m25 _ hfpCur18 hm25 hdCTy hdClp2 hdLs2 hls' hred hdep hoff
                          fun rRaw H26 m26 hb26 hm26 hrRaw => ?_
                        have hOS26b := ownedStateRetC_borrow hOS18 (fun _ => withRootsC_left)
                          (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb26
                        have hde26 := liveExprIn_mono_on hb26.1 (withRootsC_closed H18 S0 _)
                          (withRootsC_left hSe) hde18
                        have hdSn26 := liveNameIn_mono_on hb26.1 (withRootsC_closed H18 S0 _)
                          (withRootsC_left hSsn) hdSn18
                        have hdPe26 := liveExprIn_mono_on hb26.1 (withRootsC_closed H18 S0 _)
                          (withRootsC_left hSpe) hdPe18
                        have hdTy026 := liveExprIn_mono_on hb26.1 (withRootsC_closed H18 S0 _)
                          (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdTy018
                        have hdType26 := liveExprIn_mono_on hb26.1 (withRootsC_closed H18 S0 _)
                          (withRootsC_mem List.mem_cons_self) hdType18
                        have hrelP26 := listRel_liveExpr_mono_on hb26.1
                          (withRootsC_closed H18 S0 _) hptrsIn18 hrelP18
                        have hptrsIn26 : ∀ p ∈ ptrs, withRootsC H26 S0 [type, ty0] p := fun p hp =>
                          heapReach_fwd_of_leOn hb26.1 (fun _ x => x) (hptrsIn18 p hp)
                        refine castBAdoptExpr hl hext hm26
                          (fun ec H27 m27 hext27 hm27 =>
                            hCleanA H27 (false, 0#64, ec, ()) none m27
                              (ownedStateRetC_heapExt hOS26b hext27) (fun hc => by cases hc)
                              hm27 fun _ _ hc => by cases hc) fun hr0 => ?_
                        obtain ⟨hfRaw, hdRaw26⟩ := hrRaw hr0
                        have hOS26 : OwnedStateC S0 H0 H26 [rRaw, type, ty0] :=
                          ownedStateC_push_fresh (loc1 := []) (loc2 := [type, ty0]) hOS18
                            (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfRaw
                        have hlenT : args.length = params'.length := listRel_length hrelT
                        have hpLen : params'.length = iv.numParams := by
                          rw [← hlenT, ← hsz, hszEqNp, hnpVal]
                        have hnpParams : (npRaw >>> 1#64).toNat = params'.length := by omega
                        have hm26L : invH H26 (hl.frUpd Fr
                            (allocMapAdd ext0 data (npRaw >>> 1#64) capB) head0
                            (u64VecMem data (npRaw >>> 1#64) (npRaw >>> 1#64) capB ptrs ⋆ emp))
                            Δ lps k m26 := hszEqNp ▸ hm26
                        refine ⟨(npRaw >>> 1#64).toNat + 1,
                          inferProjParamsLoop_castB hl hmI heP hext hfp0 hSe hSsn hSpe hWhnf
                            (fun H' r' res ret m' hOS' hretEq hm' hok =>
                              castBDecOwned hl hext hfp0 hm' hOS' fun H'' m'' hle'' hOS'' hm'' =>
                                hCleanA H'' res ret m'' hOS'' hretEq (hszEqNp.symm ▸ hm'')
                                  fun H3 hle3 hok1 => by
                                    have hleSub :
                                        LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' :=
                                      hle''.anti fun _ hp => heapReach_monoC (fun _ hr =>
                                        hr.elim Or.inl fun h2 =>
                                          Or.inr (List.mem_append_right _ h2)) hp
                                    have hleComb :
                                        LkHeapLeOn (withRootsC H' S0 ret.toList) H' H3 :=
                                      hleSub.trans
                                        (hle3.anti fun _ hp =>
                                          heapReach_fwd_of_leOn hleSub (fun _ x => x) hp)
                                    exact hidxEq ▸ hok H3 hleComb hok1)
                            hidxLt hpeBvr hparamsBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC
                            hcvInd hcvNp hcci hlsUvars hls'Wf hnpParams hpLen hrelT hBuTy hdeqTy
                            ((npRaw >>> 1#64).toNat + 1) H26 0#64 rRaw (cci.type.instL ls') rInit'
                            (uCv.inst ls') m26 (by simp) (Nat.zero_le _) hOS26
                            (liveExprIn_liveObjAtH hdType26) (liveExprIn_liveObjAtH hdTy026)
                            hptrsIn26 hm26L (hidxEq ▸ hde26) hdSn26 hdPe26 hrelP26
                            ⟨_, hdRaw26, hrawBvrPure, htrPure⟩ hBuCv' hdeqInit
                            (by simpa using TrProjPeelPrefixCastB.nil)⟩

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_proj_realizes` (`SF-D4a`)**:
walks `leanTcInferProjSpec`, `leanTcInferProjAfterArgs`, `leanTcInferProjParamsLoop`, and
`leanTcInferProjFieldsLoop` directly over 19-rule `IsDefEqCastB`, `TrProjCastB`, `TrExprCastB`,
`TcCheckRuleCastB19`, `LkExprLevelsBound`/`LkExprSortBound`, literal `LiveExprIn` (ZERO
`toLevelEquivHeapDen` wrapper!), and `SF-C2`-aligned RC ownership (`ConsumeToOwnedC`). -/
theorem infer_proj_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e io sn idxN peE m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e (.proj sn idxN peE))
    (hlc : lkExprLC (.proj sn idxN peE))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.proj sn idxN peE))
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hWhnf : TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferProjSpec]
  have ⟨_, hnd0, _⟩ := hl.invH_wf hm
  let S0 := withRootsC H S [e]
  have hfp0 : LiveFootprint H S0 := liveFootprint_withRootsC hfp (LkHeapLeOn.refl S H) hnd0
    fun x hx => by rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hde
  have hSe0 : S0 e := withRootsC_mem List.mem_cons_self
  refine castB_tcStPool hl hm ?_
  ecallJ hext hl.ctorGet_ok H Fr Δ lps k e (.proj sn idxN peE) 0#32 m _ hm hde (Or.inl rfl)
    fun sname m1 hm1 hclSn _ _ _ _ _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
  have hdSn : LiveNameIn H sname sn := hsn rfl sn idxN peE rfl
  have hSsn : S0 sname := hclSn S0 hfp0.1 hSe0
  ecallJ hext hl.ctorGet_ok H Fr Δ lps k e (.proj sn idxN peE) 1#32 m1 _ hm1 hde
    (Or.inr (Or.inl rfl)) fun idxNat m2 hm2 hclIdx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hix _ => ?_
  have hdIdx : LiveNatIn H idxNat idxN := hix rfl sn idxN peE rfl
  have hSidx : S0 idxNat := hclIdx S0 hfp0.1 hSe0
  ecallJ hext hl.ctorGet_ok H Fr Δ lps k e (.proj sn idxN peE) 2#32 m2 _ hm2 hde
    (Or.inr (Or.inr rfl)) fun pe m3 hm3 hclPe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpe => ?_
  have hdPe : LiveExprIn H pe peE := hpe rfl sn idxN peE rfl
  have hSpe : S0 pe := hclPe S0 hfp0.1 hSe0
  have hpeBvr : lkExprLC peE := hlc
  have hprePe : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io peE :=
    ⟨fun hio => hpre.1 hio, fun hio => by
      obtain ⟨⟨_, _, htrP, _⟩, hSB⟩ := hpre.2 hio
      cases htrP with | proj htrPe hpeT _ => exact ⟨⟨_, _, htrPe, hpeT⟩, hSB⟩⟩
  refine cCall_intro (hInferCore (S0 := S0) (fun _ hc => by cases hc) hm3 hfp0 hSpe hdPe
    (fun _ => hpeBvr) hprePe fun ok0 ty0 err0 H4 m4 hb4 hm4 hty0 => ?_)
  have hde4 := liveExprIn_mono_on hb4.1 hfp0.1 hSe0 hde
  have hdSn4 := liveNameIn_mono_on hb4.1 hfp0.1 hSsn hdSn
  have hdIdx4 := liveNatIn_mono_on hb4.1 hSidx hdIdx
  have hdPe4 := liveExprIn_mono_on hb4.1 hfp0.1 hSpe hdPe
  dsimp only
  by_cases hok0 : ok0 = false
  · rw [ite_eq_left hok0]
    exact hQ false 0#64 err0 H4 m4 (borrowStepH_anti (fun _ => withRootsC_left) hb4) hm4
      fun hc => by cases hc
  · rw [ite_eq_right hok0]
    obtain ⟨hfTy0, ty0E, pe', ty0', uTy, hdTy0, hty0Bvr, _, htrPe, htrTy0, hpeT, hBuTy, hty0U⟩ :=
      hty0 (bool_ne_false hok0)
    have hOS4 : OwnedStateC S0 H H4 [ty0] := freshOwnedH_to_ownedStateC hfTy0
    have hnd4 := (hl.invH_wf hm4).2.1
    have hfpCur4 : LiveFootprint H4 (withRootsC H4 S0 [ty0]) :=
      liveFootprint_withRootsC hfp0 hOS4.1 hnd4 fun x hx => by
        rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hdTy0
    refine castBWhnf hl hext hWhnf (S := withRootsC H4 S0 [ty0]) hfpCur4
      (withRootsC_mem List.mem_cons_self) hm4 ⟨ty0E, hdTy0, hty0Bvr, htrTy0⟩ hty0U
      (fun ec H5 m5 hb5 hm5 =>
        castBDecOwned hl hext hfp0 hm5
          (ownedStateRetC_borrow hOS4 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5)
          fun H6 m6 _ hOS6 hm6 =>
            hQ false 0#64 ec H6 m6
              (borrowStepH_anti (fun _ => withRootsC_left) (ownedStateC_to_borrow hOS6)) hm6
              fun hc => by cases hc)
      (fun type type' H5 m5 hfType hm5 ⟨typeE, hdType, htypeBvr, htrType⟩ hdeqTy => ?_)
    have hOS5 : OwnedStateC S0 H H5 [type, ty0] :=
      ownedStateC_push_fresh (loc1 := []) (loc2 := [ty0]) hOS4 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) hfType
    have hde5 :=
      liveExprIn_mono_on hfType.1.1 (withRootsC_closed H4 S0 _) (withRootsC_left hSe0) hde4
    have hdSn5 := liveNameIn_mono_on hfType.1.1 (withRootsC_closed H4 S0 _)
      (withRootsC_left hSsn) hdSn4
    have hdIdx5 := liveNatIn_mono_on hfType.1.1 (withRootsC_left hSidx) hdIdx4
    have hdPe5 := liveExprIn_mono_on hfType.1.1 (withRootsC_closed H4 S0 _)
      (withRootsC_left hSpe) hdPe4
    have hdTy05 := liveExprIn_mono_on hfType.1.1 (withRootsC_closed H4 S0 _)
      (withRootsC_mem List.mem_cons_self) hdTy0
    ecallJ hext hl.toProjIdx_ok H5 Fr Δ lps k idxNat idxN m5 _ hm5 hdIdx5
      fun idx m6 hm6 hidx => ?_
    dsimp only
    by_cases hbadIdx : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hbadIdx]
      refine castBFail hl hext hm6 (liveExprIn_liveObjAtH hde5) (Or.inl rfl)
        (liveNameIn_liveObjAtH hdSn5) fun ec H7 m7 hext7 hm7 =>
          castBDecOwned hl hext hfp0 hm7 (ownedStateRetC_heapExt hOS5 hext7)
            fun H8 m8 _ hOS8 hm8 =>
              castBDecOwned hl hext hfp0 hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
                hQ false 0#64 ec H9 m9
                  (borrowStepH_anti (fun _ => withRootsC_left) (ownedStateC_to_borrow hOS9)) hm9
                  fun hc => by cases hc
    · rw [ite_eq_right hbadIdx]
      obtain ⟨hidxEq, hidxLt⟩ := hidx hbadIdx
      refine castBCollectAppArgs hl hext (hl.invH_frUpd_id.mpr hm6) hdType (fun m7 hm7 => ?_)
        (fun data sz capB ind ptrs hdE args m7 hnone hm7 hclP hsp hsz _ hdInd hrelP => ?_)
      · dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_left rfl]
        refine castBFail hl hext hm7 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H8 m8 hext8 hm8 => ?_
        ecallJ hext hl.u64VecFree_ok H8 Fr (hl.extOf Fr) (hl.headOf Fr) emp Δ lps k
          0#64 0#64 0#64 0 [] m8 _ (fun h => (h rfl).elim) hm8 fun m9 hm9 =>
            castBDecOwned hl hext hfp0 (hl.invH_frUpd_id.mp hm9) (ownedStateRetC_heapExt hOS5 hext8)
              fun H10 m10 _ hOS10 hm10 =>
                castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
                  hQ false 0#64 ec H11 m11
                    (borrowStepH_anti (fun _ => withRootsC_left) (ownedStateC_to_borrow hOS11)) hm11
                    fun hc => by cases hc
      · exact inferProjAfterArgs_castB hl hmI heP hext hfp0 hSe0 hSsn hSpe hWhnf
          (fun ok r err H' m' hb' hm' hok' =>
            hQ ok r err H' m' (borrowStepH_anti (fun _ => withRootsC_left) hb') hm' fun h =>
              let ⟨hf, hp⟩ := hok' h; ⟨freshOwnedH_anti (fun _ => withRootsC_left) hf, hp⟩)
          hOS5 hnone hm7 hclP hde5 hdSn5 hdPe5 hdTy05 hdType hdInd hrelP hidxEq hidxLt hpeBvr
          htypeBvr hsp hsz htrPe hpeT htrType hBuTy hdeqTy

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_proj_castB_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpProj
