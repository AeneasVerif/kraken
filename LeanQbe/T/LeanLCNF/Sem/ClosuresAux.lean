/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.PerceusLet
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers

/-!
# Higher-Order Closure Un-erasure Helpers (`ClosuresAux`)

Auxiliary lifting lemmas bridging closure-erased (`eraseCloObj`) and higher-order (`RcInvWith`)
Perceus simulation steps for `outOfBounds._redArg` RC increments and cold-drop `DecColdRel`
cascades.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public section

/-! ## 1. `outOfBounds._redArg` Higher-Order Un-erasure -/

private theorem hval_wp_oob_unerase {m : LcModule} {ct : CloTab} {Δh : HEnv}
    {rt : BitVec 64} {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {x : Nat} {ty : LcTy} {as : List LcArg} {ctx' : RcCtx} {dv : PVal}
    {Kh_e Kh : HPost} {Xh : HXPost}
    (hfind : (mkRcModEnv m).decls.find? (·.1 == "outOfBounds._redArg") = none)
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.fap "outOfBounds._redArg" as) = true)
    (hsv : valScalarWf sm ty (.fap "outOfBounds._redArg" as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.fap "outOfBounds._redArg" as) = .ok ctx')
    (hevp : ρP.evalArgs as = some [dv])
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hKe : ∀ rw σ'_e, Kh_e rw σ'_e → ∀ (σ' : HState),
      σ'_e = eraseCloState σ' →
      ((∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) →
        (∀ o' ∈ σ'.objs, o'.Wf) ∧
        (∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q') ∧
        (∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
          ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') ∧
        ValRepWith ct ty dv rw σ'.objs ∧
        ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x dv) (rf.envP.set x dv)) →
      Kh rw σ')
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.fap "outOfBounds._redArg" as)
      Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.fap "outOfBounds._redArg" as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hstep_ag := checkVal_step_agree hrc_iff.2.1 hcv hpvwf
  have hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup :=
    (checkVal_static_invs (ctxStaticInv_of hrc_iff.2.1 hcl hno hsbp) hpvwf hcv).1.1
  have hpvwf0 := hpvwf
  dsimp only [perceusValWf] at hpvwf0; simp only [hfind, Bool.and_eq_true] at hpvwf0
  rcases hpvwf0 with ⟨_, ⟨⟨⟨⟨⟨hpw, hpretw⟩, hpaw⟩, hoob_ty⟩, _⟩, _⟩⟩
  have has1 : as.length = 1 := by
    change (as.length == 1) = true at hpw; exact beq_iff_eq.mp hpw
  rcases as with _ | ⟨a0, _ | _⟩ <;> simp at has1
  have hlive : a0 = .erased ∨
      ∃ y vy, a0 = .var y ∧ rf.ctx.get? y = some vy ∧ vy.isLive = true := by
    dsimp only [checkVal] at hcv; simp only [hfind, List.length_cons, List.length_nil] at hcv
    have hsig : primRcSig "outOfBounds._redArg" 1 = some ([true], .owned) := rfl
    rw [hsig] at hcv; dsimp only [Bind.bind, Except.bind] at hcv
    cases ha : rf.ctx.applyArgs [a0] [true] with
    | error _ => rw [ha] at hcv; cases hcv
    | ok _ => exact applyArgs_var_live hrc_iff.2.1 hcl ha a0 List.mem_cons_self
  have hl_eval : ∀ a ∈ ([a0] : List LcArg), argIsLiveHo rf.ctx a := by
    intro a ha; rcases List.mem_singleton.mp ha with rfl
    rcases hlive with rfl | ⟨_, v, rfl, hgv, hlv⟩
    · trivial
    · exact ⟨v, hgv, hlv⟩
  have hevp_rf : rf.envP.evalArgs [a0] = some [dv] := by
    rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
  dsimp only [HVal.wp] at hwp ⊢
  cases hws : rf.envH.evalArgsOwn [a0] with
  | none => simp [hws] at hwp
  | some ws =>
    have hlen_w : ws.length = 1 := evalArgsOwn_len_eq hws
    rcases ws with _ | ⟨w0, _ | _⟩ <;> simp at hlen_w
    have hprim : isPrimName "outOfBounds._redArg" = true := rfl
    simp only [hws, hprim, ↓reduceIte] at hwp ⊢
    have hsp_oob : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp_oob] at hwp ⊢
    change (match w0.toBV64? with
      | none => False
      | some v =>
        (v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ (eraseCloState σ).objs, o.addr = v ∧ o.Wf) ∧
        let objs' :=
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then (eraseCloState σ).objs
          else (eraseCloState σ).objs.map fun o =>
            if o.addr = v then o.withRc (incRcVal o.rc) else o
        Kh_e w0 { eraseCloState σ with objs := objs' }) at hwp
    change (match w0.toBV64? with
      | none => False
      | some v =>
        (v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v ∧ o.Wf) ∧
        let objs' :=
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = v then o.withRc (incRcVal o.rc) else o
        Kh w0 { σ with objs := objs' })
    cases hbv : w0.toBV64? with
    | none => rw [hbv] at hwp; exact False.elim hwp
    | some v =>
      rw [hbv] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨hex_e, hk_e⟩
      have hex : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v ∧ o.Wf := by
        rcases hex_e with h0 | h1 | ⟨o_e, ho_e, hoa, _⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e
          exact Or.inr (Or.inr ⟨o, ho, (eraseCloObj_addr o) ▸ hoa, hrc_iff.1.1.2.1 o ho⟩)
      have hty_ns : ty.isScalar = false := by
        unfold perceusPrimRetWf at hpretw; rw [hsp_oob] at hpretw
        change (ty.needsRc || ty == .tagged) = true at hpretw
        cases ty <;> first | rfl | cases hpretw
      have hvr0 : ValRepWith ct ty dv w0 σ.objs := by
        obtain ⟨_, _, hep0, hew0⟩ := evalArgs_getElem_pair hevp_rf hws (i := 0) (by simp)
        simp only [List.getElem_cons_zero] at hep0 hew0
        have hhoob : ty = .tobject ∨
            (match a0 with
            | .erased => ty = .tagged
            | .var y => match rf.ctx.get? y with | some vy => vy.ty = ty | none => False) := by
          rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hoob_ty
          cases a0 with
          | erased => simpa [Bool.or_eq_true, beq_iff_eq] using hoob_ty
          | var y =>
            cases hgy' : rf.ctx.get? y <;> simpa [hgy', Bool.or_eq_true, beq_iff_eq] using hoob_ty
        rcases hlive with rfl | ⟨y, vy, rfl, hgy, hly⟩
        · simp only [PValEnv.evalArg, Option.some.injEq] at hep0; subst hep0
          simp only [HValEnv.evalArgOwn, Option.some.injEq] at hew0; subst hew0
          rw [valRepWith_iff]; simp only [hty_ns, Bool.false_eq_true, ↓reduceIte]
          refine ⟨1#64, rfl, by simp [ObjRepWith], fun h => ?_, fun _ => by decide⟩
          rcases hhoob with h1 | h2
          · exact absurd (h.symm.trans h1) (by decide)
          · exact absurd (h.symm.trans h2) (by decide)
        · have hans0 : argsNonScalar rf.ctx [.var y] = true := hpaw
          have hvy_ns : vy.ty.isScalar = false := by
            simp only [argsNonScalar, List.all_cons, List.all_nil, Bool.and_true, hgy,
              Bool.not_eq_true'] at hans0; exact hans0
          obtain ⟨pv_y, w_y, hPy, hHy, hvry, _⟩ :=
            (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hly
          rw [(RcCtx.get?_mem hgy).2] at hPy hHy
          simp only [PValEnv.evalArg, hPy, Option.some.injEq] at hep0; subst hep0
          simp only [HValEnv.evalArgOwn, hHy, Option.map_some, Option.some.injEq] at hew0
          subst hew0
          simp only [hgy] at hhoob
          rcases hhoob with rfl | hvy_ty
          · exact valRepWith_cast hvry (by rw [hvy_ns]; rfl)
              (by cases hty_v : vy.ty <;> simp [hty_v, LcTy.isScalar, LcTy.width] at hvy_ns ⊢)
              (fun h => by cases h) (fun h => by cases h)
          · exact hvy_ty ▸ hvry
      let objs' :=
        if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
        else σ.objs.map fun o => if o.addr = v then o.withRc (incRcVal o.rc) else o
      let σ' : HState := { σ with objs := objs' }
      have her_eq : ({ eraseCloState σ with
          objs := if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then (eraseCloState σ).objs
            else (eraseCloState σ).objs.map fun o =>
              if o.addr = v then o.withRc (incRcVal o.rc) else o } : HState) =
          eraseCloState σ' := by
        by_cases hc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
        · simp [σ', objs', hc, eraseCloState]
        · simp only [σ', objs', hc, ↓reduceIte, eraseCloState, List.map_map]; congr 1
          apply List.map_congr_left; intro o _
          by_cases ha : o.addr = v
          · simp [ha, eraseCloObj_addr, eraseCloObj_rc, eraseCloObj_withRc]
          · simp [ha, eraseCloObj_addr]
      refine ⟨hex, hKe w0 _ hk_e σ' her_eq fun hwf_e' => ?_⟩
      have hwf_σ' : ∀ o' ∈ σ'.objs, o'.Wf := by
        intro o' ho'
        by_cases hc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
        · simp only [σ', objs', hc, ↓reduceIte] at ho'; exact hrc_iff.1.1.2.1 o' ho'
        · simp only [σ', objs', hc, ↓reduceIte, List.mem_map] at ho'
          obtain ⟨o, ho, rfl⟩ := ho'
          by_cases ha : o.addr = v
          · simp only [ha, ↓reduceIte]
            have hnn : 0 ≤ (incRcVal o.rc).toInt := by
              have hwe := hwf_e' (eraseCloObj (o.withRc (incRcVal o.rc)))
                (List.mem_map_of_mem (by
                  simp only [σ', objs', hc, ↓reduceIte, List.mem_map]
                  exact ⟨o, ho, by simp [ha]⟩))
              have h := hwe.2.2.1; rwa [eraseCloObj_rc] at h
            exact lcnfObj_wf_withRc (hrc_iff.1.1.2.1 o ho) hnn
          · simp only [ha, ↓reduceIte]; exact hrc_iff.1.1.2.1 o ho
      have hpres : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q' := by
        intro q hq hqwf
        by_cases hc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
        · exact ⟨q, by simp [σ', objs', hc, hq], objDataEq_refl q hqwf⟩
        · by_cases ha : q.addr = v
          · have hmem' : q.withRc (incRcVal q.rc) ∈ σ'.objs := by
              simp only [σ', objs', hc, ↓reduceIte, List.mem_map]
              exact ⟨q, hq, by simp [ha]⟩
            exact ⟨q.withRc (incRcVal q.rc), hmem',
              objDataEq_withRc hqwf _ (hwf_σ' _ hmem').2.2.1⟩
          · exact ⟨q, by
              simp only [σ', objs', hc, ↓reduceIte, List.mem_map]; exact ⟨q, hq, by simp [ha]⟩,
              objDataEq_refl q hqwf⟩
      have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
          ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
        intro q hq q' hq' hdeq_e
        have hqa : q'.addr = q.addr := by
          have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
        by_cases hc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
        · simp only [σ', objs', hc, ↓reduceIte] at hq'
          rw [obj_eq_of_addr_nodup hrc_iff.1.2 hq' hq hqa]
          exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq)
        · simp only [σ', objs', hc, ↓reduceIte, List.mem_map] at hq'
          obtain ⟨q0, hq0, rfl⟩ := hq'
          by_cases ha : q0.addr = v
          · simp only [ha, ↓reduceIte] at hqa ⊢
            have hq0_eq := obj_eq_of_addr_nodup hrc_iff.1.2 hq0 hq hqa
            subst hq0_eq
            have hmem' : q0.withRc (incRcVal q0.rc) ∈ σ'.objs := by
              simp only [σ', objs', hc, ↓reduceIte, List.mem_map]
              exact ⟨q0, hq0, by simp [ha]⟩
            exact objDataEq_withRc (hrc_iff.1.1.2.1 q0 hq0) _ (hwf_σ' _ hmem').2.2.1
          · simp only [ha, ↓reduceIte] at hqa ⊢
            rw [obj_eq_of_addr_nodup hrc_iff.1.2 hq0 hq hqa]
            exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq)
      have hvr' : ValRepWith ct ty dv w0 σ'.objs :=
        valRepWith_mono_pred (fun q hq hqwf _ => hpres q hq hqwf)
          (fun _ _ _ _ _ _ _ => trivial) hvr0 (fun _ _ _ _ => trivial)
      exact ⟨hwf_σ', hpres, hdeq_lift, hvr',
        shadowOk_filter_set_same hnd_ctx' hsh fun z hz => (hstep_ag.1 z hz).2⟩

/-! ## 2. Cold-Drop `DecColdRel` & Sub-Heap `ObjRepWith` Lifting -/

private theorem rcSound_eraseCloObj_iff {root : BitVec 64} {objs : List LcnfObj} :
    RcSound root (objs.map eraseCloObj) ↔ RcSound root objs := by
  unfold RcSound
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp hrc f hf hev => ?_, fun y hy hpos => ?_⟩
    · obtain ⟨q_e, hq_e, hqa, hqrc⟩ := h1 (eraseCloObj p) (List.mem_map_of_mem hp)
        ((eraseCloObj_rc p).trans hrc) f ((eraseCloObj_childFields p).symm ▸ hf) hev
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_e
      exact ⟨q, hq, (eraseCloObj_addr q) ▸ hqa, (eraseCloObj_rc q) ▸ hqrc⟩
    · have h := h2 (eraseCloObj y) (List.mem_map_of_mem hy) ((eraseCloObj_rc y).symm ▸ hpos)
      rwa [eraseCloObj_addr, eraseCloObj_rc, nonPersistRefs_eraseCloObj] at h
  · rintro ⟨h1, h2⟩
    refine ⟨fun p_e hp_e hrc f hf hev => ?_, fun y_e hy_e hpos => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_e
      obtain ⟨q, hq, hqa, hqrc⟩ := h1 p hp ((eraseCloObj_rc p) ▸ hrc)
        f ((eraseCloObj_childFields p) ▸ hf) hev
      exact ⟨eraseCloObj q, List.mem_map_of_mem hq, (eraseCloObj_addr q).trans hqa,
        (eraseCloObj_rc q).trans hqrc⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy_e
      rw [eraseCloObj_addr, eraseCloObj_rc, nonPersistRefs_eraseCloObj]
      exact h2 y hy ((eraseCloObj_rc y) ▸ hpos)

private theorem freedObjs_eraseCloObj (objs objs' : List LcnfObj) :
    freedObjs (objs.map eraseCloObj) (objs'.map eraseCloObj) =
      (freedObjs objs objs').map eraseCloObj := by
  unfold freedObjs
  rw [map_addr_eraseCloObj]
  induction objs with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, List.filter_cons, eraseCloObj_addr]
    by_cases hc : (!(objs'.map LcnfObj.addr).contains o.addr) = true
    · rw [ite_eq_left hc, ite_eq_left hc, List.map_cons, ih]
    · rw [ite_eq_right hc, ite_eq_right hc, ih]

private theorem decColdRel_eraseCloObj {root : BitVec 64} {objs objs' : List LcnfObj}
    (hc : DecColdRel root objs objs') :
    DecColdRel root (objs.map eraseCloObj) (objs'.map eraseCloObj) := by
  rcases hc with ⟨⟨obj, hobj, hobja, hobj1⟩, hwf, hcl1, hcl2, hall', hpers', hnp', hsurv, hdrop⟩
  refine ⟨⟨eraseCloObj obj, List.mem_map_of_mem hobj, (eraseCloObj_addr obj).trans hobja,
      (eraseCloObj_rc obj).trans hobj1⟩,
    fun o_e ho_e => ?_, lcnfHeapClosed_eraseCloObj_iff.mpr hcl1,
    lcnfHeapClosed_eraseCloObj_iff.mpr hcl2, fun o'_e ho'_e => ?_,
    fun p_e hp_e hrc f hf hev => ?_, fun y_e hy_e hpos => ?_,
    fun o_e ho_e hrc => ?_, fun o_e ho_e hpos => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e; exact eraseCloObj_wf (hwf o ho)
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho'_e
    obtain ⟨hwf', hne', o, ho, hoa, hcs, hot, htg, hfun, har, hcp, has, hsl, hfd, hsd, hlm, hrc⟩ :=
      hall' o' ho'
    have hdeq : ObjDataEq o o' :=
      ⟨hoa.symm, hwf', htg, hfd, hsd, has, hsl, hlm, hcp, hot, hcs, hfun, har⟩
    obtain ⟨ha', hwf_e', htg', hfd', hsd', has', hsl', hlm', hcp', hot', hcs', hfun', har'⟩ :=
      objDataEq_eraseCloObj hdeq
    refine ⟨hwf_e', by rwa [eraseCloObj_addr], eraseCloObj o, List.mem_map_of_mem ho,
      ha'.symm, hcs', hot', htg', hfun', har', hcp', has', hsl', hfd', hsd', hlm', ?_⟩
    simpa only [eraseCloObj_rc] using hrc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_e
    obtain ⟨q, hq, hqa, hqrc⟩ := hpers' p hp ((eraseCloObj_rc p) ▸ hrc)
      f ((eraseCloObj_childFields p) ▸ hf) hev
    exact ⟨eraseCloObj q, List.mem_map_of_mem hq, (eraseCloObj_addr q).trans hqa,
      (eraseCloObj_rc q).trans hqrc⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy_e
    rw [eraseCloObj_addr, eraseCloObj_rc, nonPersistRefs_eraseCloObj]
    exact hnp' y hy ((eraseCloObj_rc y) ▸ hpos)
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e
    obtain ⟨o', ho', hoa, hrc'⟩ := hsurv o ho ((eraseCloObj_rc o) ▸ hrc)
    exact ⟨eraseCloObj o', List.mem_map_of_mem ho',
      (eraseCloObj_addr o').trans (hoa.trans (eraseCloObj_addr o).symm),
      (eraseCloObj_rc o').trans hrc'⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e
    have hpos0 : 0 < o.rc.toInt := by rwa [eraseCloObj_rc] at hpos
    obtain ⟨hkeep, hfree⟩ := hdrop o ho hpos0
    have hdrop_eq : (if (eraseCloObj o).addr = root then 1 else 0) +
        nonPersistRefs (freedObjs (objs.map eraseCloObj) (objs'.map eraseCloObj))
          (eraseCloObj o).addr =
        (if o.addr = root then 1 else 0) + nonPersistRefs (freedObjs objs objs') o.addr := by
      rw [eraseCloObj_addr, freedObjs_eraseCloObj, nonPersistRefs_eraseCloObj]
    refine ⟨fun o'_e ho'_e hoa' => ?_, fun hfm => ?_⟩
    · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho'_e
      rw [eraseCloObj_addr, eraseCloObj_addr] at hoa'
      rw [eraseCloObj_rc, eraseCloObj_rc, hdrop_eq]
      exact hkeep o' ho' hoa'
    · rw [freedObjs_eraseCloObj] at hfm
      obtain ⟨o0, ho0_f, heo⟩ := List.mem_map.mp hfm
      have ho_mem_f : o ∈ freedObjs objs objs' := by
        unfold freedObjs at ho0_f ⊢
        simp only [List.mem_filter] at ho0_f ⊢
        have ha_eq : o0.addr = o.addr := by
          have := congrArg LcnfObj.addr heo; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
        exact ⟨ho, ha_eq ▸ ho0_f.2⟩
      obtain ⟨hrc_eq, hreach⟩ := hfree ho_mem_f
      refine ⟨by rw [eraseCloObj_rc, hdrop_eq]; exact hrc_eq, ?_⟩
      rw [eraseCloObj_addr]; exact nonPersistReach_eraseCloObj_iff.mpr hreach

private theorem find_sub_objDataEq {objs objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hsub : ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o')
    {o : LcnfObj} (ho : o ∈ objs)
    (hex : ∃ o'_e ∈ objs'.map eraseCloObj, o'_e.addr = o.addr) :
    ∃ o' ∈ objs', ObjDataEq o o' := by
  obtain ⟨o'_e, hm', ha'⟩ := hex
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hm'
  rw [eraseCloObj_addr] at ha'
  obtain ⟨o0, ho0, hd0⟩ := hsub o' ho'
  have heq := obj_eq_of_addr_nodup hnd ho0 ho (hd0.1.symm.trans ha')
  exact ⟨o', ho', heq ▸ hd0⟩

private theorem erased_fields_eq_of_sub {objs objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hsub : ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o')
    {o o'_e : LcnfObj} (ho : o ∈ objs) (ho'_e : o'_e ∈ objs'.map eraseCloObj)
    (ha : o'_e.addr = o.addr) : o'_e.fields = o.fields := by
  obtain ⟨o1, ho1, rfl⟩ := List.mem_map.mp ho'_e
  rw [eraseCloObj_addr] at ha
  obtain ⟨o10, ho10, hd10⟩ := hsub o1 ho1
  have hd1 := (obj_eq_of_addr_nodup hnd ho10 ho (hd10.1.symm.trans ha)) ▸ hd10
  by_cases hct : o1.tag = closureTag <;> simp [eraseCloObj, hct, hd1.2.2.2.1]

mutual
private theorem objRepWith_of_erased_sub {ct : CloTab} {objs objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hsub : ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o') :
    ∀ (pv : PVal) (bv : BitVec 64),
      ObjRepWith ct pv bv objs →
      ObjRep (eraseCloPVal pv) bv (objs'.map eraseCloObj) →
      ObjRepWith ct pv bv objs'
  | .erased, _, h, _ => h
  | .int _, _, h, _ => False.elim h
  | .bits w v, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢
    rcases h with hsm | ⟨rfl, o, ho, hoa, _, htg, hfd, hsd⟩
    · exact Or.inl hsm
    · right
      dsimp only [eraseCloPVal, ObjRep] at he
      rcases he with ⟨hlt, _⟩ | ⟨_, o'_e, ho'_e, hoa', _⟩
      · omega
      · obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
        exact ⟨rfl, o', ho', hd.1.trans hoa, hd.2.1, hd.2.2.1.trans htg,
          hd.2.2.2.1.trans hfd, hd.2.2.2.2.1.trans hsd⟩
  | .nat n, bv, h, he => by
    dsimp only [ObjRepWith, natRep] at h ⊢
    dsimp only [eraseCloPVal, ObjRep, natRep] at he
    by_cases hlt : n < 2 ^ 63
    · simp only [hlt, ↓reduceIte] at h ⊢; exact h
    · simp only [hlt, ↓reduceIte] at h he ⊢
      obtain ⟨hev, o, ho, hoa, hmc⟩ := h
      obtain ⟨_, o'_e, ho'_e, hoa', _⟩ := he
      obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
      exact ⟨hev, o', ho', hd.1.trans hoa, objDataEq_mpzNatCanon hd hmc⟩
  | .str s, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢; dsimp only [eraseCloPVal, ObjRep] at he
    obtain ⟨o, ho, hoa, _, hsc, hpl, hsl⟩ := h
    obtain ⟨o'_e, ho'_e, hoa', _⟩ := he
    obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
    exact ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_strCanon hd hsc,
      by unfold strPayload; rw [hd.2.2.2.2.1]; exact hpl, hd.2.2.2.2.2.2.1.trans hsl⟩
  | .barr bs, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢; dsimp only [eraseCloPVal, ObjRep] at he
    obtain ⟨o, ho, hoa, _, hbc, hsd⟩ := h
    obtain ⟨o'_e, ho'_e, hoa', _⟩ := he
    obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
    exact ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_baCanon hd hbc, hd.2.2.2.2.1.trans hsd⟩
  | .ctor cidx fs sc, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢; dsimp only [eraseCloPVal, ObjRep] at he
    rcases h with hsm | ⟨hne, o, ho, hoa, _, htg, htle, hsd, hfs⟩
    · exact Or.inl hsm
    · right
      rcases he with ⟨hef, hesc, _⟩ | ⟨_, o'_e, ho'_e, hoa', _, _, _, _, hfs_e⟩
      · exact absurd ⟨eraseCloPVals_eq_nil_iff.mp hef, hesc⟩ hne
      · obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
        have hfl_eq := erased_fields_eq_of_sub hnd hsub ho ho'_e (hoa'.trans hoa.symm)
        exact ⟨hne, o', ho', hd.1.trans hoa, hd.2.1, hd.2.2.1.trans htg,
          hd.2.2.1.symm ▸ htle, hd.2.2.2.2.1.trans hsd,
          hd.2.2.2.1.symm ▸
            objFieldsRepWith_of_erased_sub hnd hsub fs o.fields hfs (hfl_eq ▸ hfs_e)⟩
  | .arr xs, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢; dsimp only [eraseCloPVal, ObjRep] at he
    obtain ⟨o, ho, hoa, _, hac, hxs⟩ := h
    obtain ⟨o'_e, ho'_e, hoa', _, _, hxs_e⟩ := he
    obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
    have hfl_eq := erased_fields_eq_of_sub hnd hsub ho ho'_e (hoa'.trans hoa.symm)
    exact ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_arrCanon hd hac,
      hd.2.2.2.1.symm ▸ objFieldsRepWith_of_erased_sub hnd hsub xs o.fields hxs (hfl_eq ▸ hxs_e)⟩
  | .clo f arity fixed, bv, h, he => by
    dsimp only [ObjRepWith] at h ⊢
    by_cases hce : ct.isEmpty = true
    · simp [hce] at h
    · simp only [hce, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨fid, hlu, hlt, har, o, ho, hoa, _, htg, hfun, haro, hfx⟩ := h
      dsimp only [eraseCloPVal, ObjRep] at he
      obtain ⟨o'_e, ho'_e, hoa', _, _, hfx_e⟩ := he
      obtain ⟨o', ho', hd⟩ := find_sub_objDataEq hnd hsub ho ⟨o'_e, ho'_e, hoa'.trans hoa.symm⟩
      have hfl_eq := erased_fields_eq_of_sub hnd hsub ho ho'_e (hoa'.trans hoa.symm)
      exact ⟨fid, hlu, hlt, har, o', ho', hd.1.trans hoa, hd.2.1, hd.2.2.1.trans htg,
        hd.funId_eq.trans hfun, hd.arity_eq.trans haro,
        hd.2.2.2.1.symm ▸
          objFieldsRepWith_of_erased_sub hnd hsub fixed o.fields hfx (hfl_eq ▸ hfx_e)⟩

private theorem objFieldsRepWith_of_erased_sub {ct : CloTab} {objs objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hsub : ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o') :
    ∀ (pvs : List PVal) (bvs : List (BitVec 64)),
      objFieldsRepWith ct pvs bvs objs →
      objFieldsRep (eraseCloPVals pvs) bvs (objs'.map eraseCloObj) →
      objFieldsRepWith ct pvs bvs objs'
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | p :: ps, b :: bs, ⟨hp, hps⟩, ⟨hpe, hpse⟩ =>
    ⟨objRepWith_of_erased_sub hnd hsub p b hp hpe,
     objFieldsRepWith_of_erased_sub hnd hsub ps bs hps hpse⟩
end

private theorem valRepWith_of_erased_sub {ct : CloTab} {objs objs' : List LcnfObj}
    {ty : LcTy} {pv : PVal} {w : Word}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hsub : ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o')
    (hvr : ValRepWith ct ty pv w objs)
    (hvr_e : ValRep ty (eraseCloPVal pv) w (objs'.map eraseCloObj)) :
    ValRepWith ct ty pv w objs' := by
  rw [valRepWith_iff] at hvr ⊢
  unfold ValRep at hvr_e
  by_cases hsc : ty.isScalar = true
  · simp only [hsc, ↓reduceIte] at hvr ⊢; exact hvr
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hvr hvr_e ⊢
    rcases hvr with ⟨bv, rfl, hobj, h1, h2⟩
    rcases hvr_e with ⟨bv', hw', hobj_e, _, _⟩
    have hbv : bv = bv' := by cases hw'; rfl
    subst hbv
    exact ⟨bv, rfl, objRepWith_of_erased_sub hnd hsub pv bv hobj hobj_e, h1, h2⟩

theorem lift_rcInvWith_sub_data {ct : CloTab} {rt : BitVec 64} {rf rf' : RcFrame}
    {σ σ' : HState} (hrc : RcInvWith ct rt rf σ) (hcln' : HeapClean rt σ')
    (hsub : ∀ o' ∈ σ'.objs, ∃ o ∈ σ.objs, ObjDataEq o o')
    (hrc_e' : RcInv rt (eraseCloFrame rf') (eraseCloState σ'))
    (henv : rf'.envP = rf.envP ∧ rf'.envH = rf.envH)
    (hctx : ∀ z, (rf'.ctx.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((rf'.ctx.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true)) :
    RcInvWith ct rt rf' σ' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  refine rcInvWith_of_rcInv_erased hcln' hrc_e' fun u hu hlu => ?_
  have hgu' : rf'.ctx.get? u.id = some u := rcCtx_get?_of_mem hrc_e'.2.1 hu
  have hl0 := (hctx u.id).2 (by rw [hgu']; simp [hlu])
  cases hg0 : rf.ctx.get? u.id with
  | none => simp [hg0] at hl0
  | some u0 =>
    simp only [hg0, Option.map_some, Option.some.injEq] at hl0
    have hty_eq : u.ty = u0.ty := Option.some.inj (by
      have ht := (hctx u.id).1; rwa [hgu', hg0] at ht)
    obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
      (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
    rw [(RcCtx.get?_mem hg0).2] at hPu hHu
    obtain ⟨pu_e, wu_e, hPu_e, hHu_e, hvru_e, _⟩ := hrc_e'.2.2.2.1 u hu hlu
    have hPu' : rf'.envP u.id = some pu := (congrFun henv.1 u.id).trans hPu
    have hHu' : rf'.envH u.id = some (u.ty, wu) := (congrFun henv.2 u.id).trans (hty_eq ▸ hHu)
    dsimp only [eraseCloFrame, eraseCloEnvP] at hPu_e hHu_e
    rw [hPu'] at hPu_e; simp only [Option.map_some, Option.some.injEq] at hPu_e; subst pu_e
    rw [hHu'] at hHu_e; simp only [Option.some.injEq, Prod.mk.injEq] at hHu_e
    obtain ⟨_, rfl⟩ := hHu_e
    exact ⟨pu, wu, hPu', hHu',
      valRepWith_of_erased_sub hrc_iff.1.2 hsub (hty_eq ▸ hvru) hvru_e⟩

theorem letVal_oob_step_ho {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x : Nat}
    {ty : LcTy} {as : List LcArg} {ctx' : RcCtx}
    {K : PResPost} {Xp : PResXPost} {Kh : HPost} {Xh : HXPost}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hfind : (mkRcModEnv m).decls.find? (·.1 == "outOfBounds._redArg") = none)
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.fap "outOfBounds._redArg" as) = true)
    (hsv : valScalarWf sm ty (.fap "outOfBounds._redArg" as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.fap "outOfBounds._redArg" as) = .ok ctx')
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty (.fap "outOfBounds._redArg" as) rem wr rcr K Xp)
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs) (hsth : SharedTargetsHeap rf)
    (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs) (hep : EntryPres rf0 σ0 rf σ)
    (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx) (hex : ExclCtorHeap rf)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {pv : PVal} {rw : Word} {rem' wr' rcr' : Nat},
      K pv rem' wr' rcr' → rf'.ctx = ctx' → rf'.extH = rf.extH → rf'.envH = rf.envH.set x ty rw →
      (∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z) →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf (letNextMask x (.fap "outOfBounds._redArg" as) sm) →
      ShadowOk (letNextMask x (.fap "outOfBounds._redArg" as) sm) rf'.ctx (ρP.set x pv) rf'.envP →
      ResStateInv σ' rem' wr' rcr' → Kh rw σ') :
    HVal.wp Δh rt rf.envH ty (.fap "outOfBounds._redArg" as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hstep_ag := checkVal_step_agree hrc_iff.2.1 hcv hpvwf
  dsimp only [PRValWp] at hpr
  cases hevp : ρP.evalArgs as with
  | none => simp [hevp] at hpr
  | some pvs =>
    simp only [hevp, beq_self_eq_true, ↓reduceIte] at hpr
    rcases pvs with _ | ⟨dv, _ | _⟩
    · exact False.elim hpr
    · rcases hpr with ⟨hrcr1, hK_oob⟩
      let Kh_e : HPost := fun rw σ'_e =>
        ∀ (σ' : HState), σ'_e = eraseCloState σ' →
          ((∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) →
            (∀ o' ∈ σ'.objs, o'.Wf) ∧
            (∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q') ∧
            (∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
              ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') ∧
            ValRepWith (modCloTab m) ty dv rw σ'.objs ∧
            ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x dv) (rf.envP.set x dv)) →
          Kh rw σ'
      have hrc_e := rcInv_erased_of_rcInvWith hrc
      have hpr_e : PRValWp (mkRcModEnv m) PResEnv.bot (eraseCloEnvP ρP) ty
          (.fap "outOfBounds._redArg" as) rem wr rcr
          (fun pv_e rem' wr' rcr' =>
            pv_e = eraseCloPVal dv ∧ rem' = rem ∧ wr' = wr ∧ rcr' = rcr - 1)
          (fun _ _ _ _ => False) := by
        dsimp only [PRValWp]; rw [eraseCloEnvP_evalArgs, hevp]
        exact ⟨hrcr1, rfl, rfl, rfl, rfl⟩
      have hwp_e : HVal.wp HEnv.bot rt rf.envH ty (.fap "outOfBounds._redArg" as)
          Kh_e (fun c _ => Xh c σ) (eraseCloState σ) := by
        refine letVal_step (m := m) (Δr := PResEnv.bot) (Δh := HEnv.bot)
          (rf0 := eraseCloFrame rf) (rf := eraseCloFrame rf)
          (σ0 := eraseCloState σ) (σ := eraseCloState σ)
          (jpsOk := []) (Jp := PResJEnv.empty) (Jh := HJEnv.empty) (jumps := [])
          hmwf (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
          hpvwf hsv hcv hpr_e (fun _ h => nomatch h) hrc_e hcl hpo hno
          (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
          (handlesInHeap_eraseCloObj_iff.mpr hhih)
          (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hrc_e.1.1.2.1 hrc_e.1.2)
          hsbv hsbp
          (fun u hu hlu hexu hnou hpsu _ _ _ hPu => by
            dsimp only [eraseCloFrame, eraseCloEnvP] at hPu
            cases h0 : rf.envP u.id <;> simp [h0] at hPu
            rename_i p0; cases p0 <;> simp [eraseCloPVal] at hPu
            exact hex u hu hlu hexu hnou hpsu _ _ _ h0)
          (shadowOk_eraseClo hsh) hsmwf (resStateInv_eraseCloState_iff.mpr hres)
          ⟨List.nodup_nil, fun _ h => nomatch h⟩ ?_ (fun hE => False.elim hE)
        intro rf'_e σ'_e sm' ρP'_e rem' wr' rcr' _ pv_e rw
          ⟨hpv_e, hrem_e, hwr_e, hrcr_e⟩ hctx1 henvH1 hrho1 hsm1
          hrc_e' hcl' hpo' hno' hpcb_e' hsth_e' hhih_e' hep_e' hsbv' hsbp' hex_e'
          hsmwf' hsh_e' hres_e' _ _ _
        intro σ' hσ'_eq hdata
        subst hσ'_eq; subst hsm1; subst hrho1; subst hpv_e
        subst hrem_e; subst hwr_e; subst hrcr_e
        obtain ⟨hwf_σ', hpres_o, hdeq_o, hvr_h, hsh'⟩ := hdata hrc_e'.1.1.2.1
        obtain ⟨vx0, hvx0_m, hvx0_id, hvx0_ty, _⟩ :=
          checkVal_nondecl_binds_x hrc_iff.2.1 hpvwf hcv
        have hx_ty : ∀ vx ∈ rf'_e.ctx.vars, vx.id = x → vx.ty = ty := by
          intro vx hvx hvx_id
          have hg1 := rcCtx_get?_of_mem hrc_e'.2.1 hvx
          have hg0 := rcCtx_get?_of_mem (hctx1 ▸ hrc_e'.2.1) hvx0_m
          rw [hvx_id] at hg1; rw [hvx0_id, ← hctx1] at hg0
          rw [hg1] at hg0; injection hg0 with hveq; rw [hveq]; exact hvx0_ty
        obtain ⟨hext', hrc', hpcb', hsth', hhih', hep', hex', hsh_f, hres'⟩ :=
          unerase_let_frame hrc hep hwf_σ' hpres_o hdeq_o (hctx1 ▸ hstep_ag.1) hx_ty henvH1
            hrc_e' hpcb_e' hsth_e' hhih_e' hep_e' hex_e' hsh_e' hres_e' hvr_h (hctx1 ▸ hsh')
        exact hcont (rf' := { rf'_e with envP := rf.envP.set x dv })
          hK_oob hctx1 hext' henvH1
          (fun z hz => ⟨by simp [PValEnv.set, hz], by
            dsimp only; rw [henvH1]; dsimp only [eraseCloFrame]; simp [HValEnv.set, hz]⟩)
          hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex' hsmwf' hsh_f hres'
      exact hval_wp_oob_unerase hfind hpvwf hsv hcv hevp hrc hcl hno hsbp hsh
        (fun _ _ h => h) hwp_e
    · exact False.elim hpr

theorem hdecN_lift_ho {σ : HState} {bv : BitVec 64} {ty : LcTy} {chk : Bool}
    {P_cont K_out : HState → Prop}
    (hnd0 : (σ.objs.map LcnfObj.addr).Nodup)
    (hK : ∀ σ1, (∀ o1 ∈ σ1.objs, o1.Wf) →
      (∀ q' ∈ σ1.objs, ∃ q ∈ σ.objs, ObjDataEq q q') →
      (∀ q ∈ σ.objs, ∀ q' ∈ σ1.objs,
        ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') →
      P_cont (eraseCloState σ1) → K_out σ1) :
    ∀ (m0 : Nat) (σ1 : HState),
      (σ1.objs.map LcnfObj.addr).Nodup →
      (∀ o1 ∈ σ1.objs, o1.Wf) →
      (∀ q' ∈ σ1.objs, ∃ q ∈ σ.objs, ObjDataEq q q') →
      (∀ q ∈ σ.objs, ∀ q' ∈ σ1.objs,
        ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') →
      (m0 = 0 ∨ ¬ty.needsRc = true ∨ (bv &&& 1#64) ≠ 0#64 ∨
        ∃ (idx : Nat) (hidx : idx < σ1.objs.length), (σ1.objs[idx]'hidx).addr = bv ∧
          ((σ1.objs[idx]'hidx).rc = 0#32 ∨ m0 ≤ (σ1.objs[idx]'hidx).rc.toNat)) →
      HDecN bv ty chk m0 P_cont (eraseCloState σ1) →
      HDecN bv ty chk m0 K_out σ1
  | 0, σ1, _, hwf1, hsub1, hdeq1, _, h0 => hK σ1 hwf1 hsub1 hdeq1 h0
  | m' + 1, σ1, hnd1, hwf1, hsub1, hdeq1, hc1, ⟨hpre_e, hrel_e⟩ => by
    rcases hc1 with h0 | hnr | hodd | ⟨idx, hidx, haddr, hrc_or⟩
    · cases h0
    · have hnr_b : (!ty.needsRc) = true := by simp [hnr]
      refine ⟨by simp [HDec1Pre, hnr_b], fun σ2 hrel2 => ?_⟩
      simp only [HDec1Rel, hnr_b, ↓reduceIte] at hrel2; rw [hrel2]
      exact hdecN_lift_ho hnd0 hK m' σ1 hnd1 hwf1 hsub1 hdeq1 (Or.inr (Or.inl hnr))
        (hrel_e (eraseCloState σ1) (by simp [HDec1Rel, hnr_b]))
    · by_cases hnr : ty.needsRc = true
      · have hnr_f : (!ty.needsRc) = false := by simp [hnr]
        dsimp only [HDecN]; unfold HDec1Pre at hpre_e ⊢
        rw [ite_eq_right (by simp [hnr_f]), ite_eq_left hodd] at hpre_e ⊢
        refine ⟨hpre_e, fun σ2 hrel2 => ?_⟩
        unfold HDec1Rel at hrel2
        rw [ite_eq_right (by simp [hnr_f]), ite_eq_left hodd] at hrel2; rw [hrel2]
        exact hdecN_lift_ho hnd0 hK m' σ1 hnd1 hwf1 hsub1 hdeq1 (Or.inr (Or.inr (Or.inl hodd)))
          (hrel_e (eraseCloState σ1) (by
            unfold HDec1Rel; rw [ite_eq_right (by simp [hnr_f]), ite_eq_left hodd]))
      · have hnr_b : (!ty.needsRc) = true := by simp [hnr]
        refine ⟨by simp [HDec1Pre, hnr_b], fun σ2 hrel2 => ?_⟩
        simp only [HDec1Rel, hnr_b, ↓reduceIte] at hrel2; rw [hrel2]
        exact hdecN_lift_ho hnd0 hK m' σ1 hnd1 hwf1 hsub1 hdeq1 (Or.inr (Or.inl hnr))
          (hrel_e (eraseCloState σ1) (by simp [HDec1Rel, hnr_b]))
    · by_cases hnr : ty.needsRc = true
      · have hnr_f : (!ty.needsRc) = false := by simp [hnr]
        have hev : ¬(bv &&& 1#64) ≠ 0#64 :=
          Classical.not_not.mpr (haddr ▸ obj_addr_and1_zero (hwf1 _ (List.getElem_mem hidx)))
        refine ⟨?_, fun σ2 hrel2 => ?_⟩
        · unfold HDec1Pre at hpre_e ⊢
          rw [ite_eq_right (by simp [hnr_f]), ite_eq_right hev] at hpre_e ⊢
          obtain ⟨o_e, ho_e, hoa_e, _, hrc1_e⟩ := hpre_e
          refine ⟨σ1.objs[idx]'hidx, List.getElem_mem hidx, haddr,
            hwf1 _ (List.getElem_mem hidx), fun h1 => ?_⟩
          have hnd1_e : ((eraseCloState σ1).objs.map LcnfObj.addr).Nodup := by
            dsimp only [eraseCloState]; rwa [map_addr_eraseCloObj]
          have ho_eq : o_e = eraseCloObj (σ1.objs[idx]'hidx) :=
            obj_eq_of_addr_nodup hnd1_e ho_e (List.mem_map_of_mem (List.getElem_mem hidx))
              (hoa_e.trans ((eraseCloObj_addr _).trans haddr).symm)
          have hrc1_o_e : o_e.rc = 1#32 := by rw [ho_eq, eraseCloObj_rc]; exact h1
          obtain ⟨hlen_e, _, hcl_e, hrcs_e⟩ := hrc1_e hrc1_o_e
          exact ⟨by simpa [eraseCloState] using hlen_e, hwf1,
            lcnfHeapClosed_eraseCloObj_iff.mp hcl_e, rcSound_eraseCloObj_iff.mp hrcs_e⟩
        · unfold HDec1Rel at hrel2
          rw [ite_eq_right (by simp [hnr_f]), ite_eq_right hev] at hrel2
          rcases hrel2 with ⟨o2, ho2, hoa2, horc0, hσ2_eq⟩ |
            ⟨idx2, hidx2, haddr2, hgt1, hσ2_eq⟩ | ⟨hpm, hrem, hscr, hlim, hnd2, hcold⟩
          · rw [hσ2_eq]
            have ho2_eq := obj_eq_of_addr_nodup hnd1 ho2 (List.getElem_mem hidx)
              (hoa2.trans haddr.symm)
            have hrel_e1 : HDec1Rel bv ty (eraseCloState σ1) (eraseCloState σ1) := by
              unfold HDec1Rel; rw [ite_eq_right (by simp [hnr_f]), ite_eq_right hev]
              exact Or.inl ⟨eraseCloObj o2, List.mem_map_of_mem ho2,
                (eraseCloObj_addr o2).trans hoa2, (eraseCloObj_rc o2).trans horc0, rfl⟩
            exact hdecN_lift_ho hnd0 hK m' σ1 hnd1 hwf1 hsub1 hdeq1
              (Or.inr (Or.inr (Or.inr ⟨idx, hidx, haddr, Or.inl (ho2_eq ▸ horc0)⟩)))
              (hrel_e _ hrel_e1)
          · rw [hσ2_eq]
            have hidx_eq : idx2 = idx :=
              nodup_map_getElem_inj hnd1 hidx2 hidx (haddr2.trans haddr.symm)
            subst hidx_eq
            let o1 := σ1.objs[idx2]'hidx2
            let rc1 := o1.rc - 1#32
            let σ2' : HState := { σ1 with objs := σ1.objs.set idx2 (o1.withRc rc1) }
            change HDecN bv ty chk m' K_out σ2'
            have ho1_gt1 : 1 < o1.rc.toNat := by
              have hnn := (hwf1 o1 (List.getElem_mem hidx2)).2.2.1
              have hgt := hgt1; dsimp only [o1] at hnn hgt ⊢
              rw [BitVec.toInt_eq_toNat_cond] at hnn hgt; split at hgt <;> omega
            have h1le : 1#32 ≤ o1.rc := by rw [BitVec.le_def]; change 1 ≤ o1.rc.toNat; omega
            have hsub1_nat : rc1.toNat = o1.rc.toNat - 1 := BitVec.toNat_sub_of_le h1le
            have hrc1_nn : 0 ≤ rc1.toInt := by
              have hnn := (hwf1 o1 (List.getElem_mem hidx2)).2.2.1
              rw [BitVec.toInt_eq_toNat_cond] at hnn ⊢; rw [hsub1_nat]
              split at hnn <;> split <;> omega
            have hnd2 : (σ2'.objs.map LcnfObj.addr).Nodup := by
              dsimp only [σ2']
              rw [list_map_addr_set_eq hidx2 (rfl : (o1.withRc rc1).addr = o1.addr)]; exact hnd1
            have hwf2 : ∀ o' ∈ σ2'.objs, o'.Wf := by
              intro o' ho'; dsimp only [σ2'] at ho'; rw [list_mem_set_iff hidx2] at ho'
              rcases ho' with rfl | ⟨j, hj, _, rfl⟩
              · exact lcnfObj_wf_withRc (hwf1 o1 (List.getElem_mem hidx2)) hrc1_nn
              · exact hwf1 _ (List.getElem_mem hj)
            have hsub2 : ∀ q' ∈ σ2'.objs, ∃ q ∈ σ.objs, ObjDataEq q q' := by
              intro q' hq'; dsimp only [σ2'] at hq'; rw [list_mem_set_iff hidx2] at hq'
              rcases hq' with rfl | ⟨j, hj, _, rfl⟩
              · obtain ⟨q, hq, hd01⟩ := hsub1 o1 (List.getElem_mem hidx2)
                exact ⟨q, hq, objDataEq_trans hd01
                  (objDataEq_withRc (hwf1 _ (List.getElem_mem hidx2)) rc1 hrc1_nn)⟩
              · exact hsub1 _ (List.getElem_mem hj)
            have hdeq2 : ∀ q ∈ σ.objs, ∀ q' ∈ σ2'.objs,
                ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
              intro q hq q' hq' hdeq_e
              obtain ⟨q0, hq0, hd0⟩ := hsub2 q' hq'
              have hqa : q'.addr = q.addr := by
                have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
              have heq := obj_eq_of_addr_nodup hnd0 hq0 hq (hd0.1.symm.trans hqa)
              exact heq ▸ hd0
            have hidx2_e : idx2 < (eraseCloState σ1).objs.length := by
              simpa [eraseCloState] using hidx2
            have hrel_e2 : HDec1Rel bv ty (eraseCloState σ1) (eraseCloState σ2') := by
              unfold HDec1Rel; rw [ite_eq_right (by simp [hnr_f]), ite_eq_right hev]
              right; left
              have hget_e : (eraseCloState σ1).objs[idx2]'hidx2_e = eraseCloObj o1 := by
                simp [eraseCloState, o1]
              refine ⟨idx2, hidx2_e, by rw [hget_e, eraseCloObj_addr]; exact haddr2,
                by rw [hget_e, eraseCloObj_rc]; exact hgt1, ?_⟩
              have hrc1_eq : ((eraseCloState σ1).objs[idx2]'hidx2_e).rc - 1#32 = rc1 := by
                rw [hget_e, eraseCloObj_rc]
              rw [hrc1_eq, hget_e, ← eraseCloObj_withRc]; simp [σ2', eraseCloState]
            have hle_m : m' ≤ rc1.toNat := by
              rcases hrc_or with h0 | hle
              · rw [h0] at ho1_gt1; simp at ho1_gt1
              · dsimp only [o1] at hsub1_nat; omega
            exact hdecN_lift_ho hnd0 hK m' σ2' hnd2 hwf2 hsub2 hdeq2
              (Or.inr (Or.inr (Or.inr ⟨idx2, by simpa [σ2'] using hidx2,
                by simp [σ2', LcnfObj.withRc, o1, haddr2],
                Or.inr (by simpa [σ2', LcnfObj.withRc] using hle_m)⟩)))
              (hrel_e _ hrel_e2)
          · obtain ⟨obj, hobj, hobja, hobj1⟩ := hcold.1
            have hoe := obj_eq_of_addr_nodup hnd1 hobj (List.getElem_mem hidx)
              (hobja.trans haddr.symm)
            have hrc1_eq : (σ1.objs[idx]'hidx).rc = 1#32 := hoe ▸ hobj1
            have hm'_zero : m' = 0 := by
              rcases hrc_or with h0 | hle
              · rw [hrc1_eq] at h0; cases h0
              · rw [hrc1_eq] at hle; simp at hle; omega
            subst hm'_zero
            have hrel_e_cold : HDec1Rel bv ty (eraseCloState σ1) (eraseCloState σ2) := by
              unfold HDec1Rel; rw [ite_eq_right (by simp [hnr_f]), ite_eq_right hev]
              right; right
              refine ⟨hpm, hrem, hscr, hlim, ?_, decColdRel_eraseCloObj hcold⟩
              dsimp only [eraseCloState]; rwa [map_addr_eraseCloObj]
            have hwf2 : ∀ o2 ∈ σ2.objs, o2.Wf := fun o2 ho2 => (hcold.2.2.2.2.1 o2 ho2).1
            have hsub2 : ∀ q' ∈ σ2.objs, ∃ q ∈ σ.objs, ObjDataEq q q' := by
              intro q' hq'
              obtain ⟨hwf', _, q1, hq1, hoa, hcs, hot, htg, hfun, har, hcp, has, hsl, hfd, hsd,
                hlm, _⟩ := hcold.2.2.2.2.1 q' hq'
              have hd12 : ObjDataEq q1 q' :=
                ⟨hoa.symm, hwf', htg, hfd, hsd, has, hsl, hlm, hcp, hot, hcs, hfun, har⟩
              obtain ⟨q, hq, hd01⟩ := hsub1 q1 hq1
              exact ⟨q, hq, objDataEq_trans hd01 hd12⟩
            have hdeq2 : ∀ q ∈ σ.objs, ∀ q' ∈ σ2.objs,
                ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
              intro q hq q' hq' hdeq_e
              obtain ⟨q0, hq0, hd0⟩ := hsub2 q' hq'
              have hqa : q'.addr = q.addr := by
                have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
              exact (obj_eq_of_addr_nodup hnd0 hq0 hq (hd0.1.symm.trans hqa)) ▸ hd0
            exact hK σ2 hwf2 hsub2 hdeq2 (hrel_e _ hrel_e_cold)
      · have hnr_b : (!ty.needsRc) = true := by simp [hnr]
        refine ⟨by simp [HDec1Pre, hnr_b], fun σ2 hrel2 => ?_⟩
        simp only [HDec1Rel, hnr_b, ↓reduceIte] at hrel2; rw [hrel2]
        exact hdecN_lift_ho hnd0 hK m' σ1 hnd1 hwf1 hsub1 hdeq1 (Or.inr (Or.inl hnr))
          (hrel_e (eraseCloState σ1) (by simp [HDec1Rel, hnr_b]))

end

end LeanQbe.T.LeanLCNF.Sem
