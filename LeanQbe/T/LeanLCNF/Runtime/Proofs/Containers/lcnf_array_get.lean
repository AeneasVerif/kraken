/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_get
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_get` (`Runtime.Proofs.Containers.lcnf_array_get`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem get_inc_ret_objs {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    {flags ret : BitVec 64} (hwfObjs : ∀ o ∈ objs, o.Wf) (hm : (lcnfHeap objs ⋆ R) m)
    (hcl : ¬ (flags &&& 1#64) ≠ 0#64 ∧ ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64 →
      ∃ o ∈ objs, o.addr = ret)
    (hnb : ¬ (flags &&& 1#64) ≠ 0#64) (hr0 : ret ≠ 0#64) (hr1 : (ret &&& 1#64) = 0#64) :
    ∃ (obj : LcnfObj) (R' : Mem 64 → Prop),
      obj.addr = ret ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R') m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R') m' →
        (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨ ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then objs
          else objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o) ⋆ R) m' := by
  obtain ⟨o, hoMem, hoAddr⟩ := hcl ⟨hnb, hr0, hr1⟩
  obtain ⟨jo, hjoLen, hjoEq⟩ := List.getElem_of_mem hoMem
  have hmObj : (lcnfObjMem o ⋆ (lcnfHeap (objs.eraseIdx jo) ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hjoLen
    rw [hjoEq, ← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  refine ⟨o, lcnfHeap (objs.eraseIdx jo) ⋆ R, hoAddr, hwfObjs o hoMem, hmObj, fun m' hm' => ?_⟩
  have hnodup := lcnfHeap_nodup_addrs hm
  have hnotOr : ¬ ((flags &&& 1#64) ≠ 0#64 ∨ ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64) := by
    intro h; rcases h with hb | h0 | h1
    · exact hnb hb
    · exact hr0 h0
    · exact hr1.symm ▸ h1 |> fun h => absurd rfl h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotOr)]
  have hsetMap := list_set_eq_map_of_nodup hnodup hjoLen
    (fun obj => obj.withRc (incRcVal obj.rc))
  rw [hjoEq, hoAddr] at hsetMap
  rw [← hsetMap]
  have hf := lcnfHeap_focus (objs.set jo (o.withRc (incRcVal o.rc)))
    (show jo < (objs.set jo _).length from by rw [List.length_set]; exact hjoLen)
  rw [← lcnfHeap_eraseIdx _, List.getElem_set_self, eraseIdx_set_eq_self] at hf
  rw [hf]
  exact sep_cast hm' (by ac_rfl)

private theorem get_handleRet_wp {Γ : Env} (hinc : Γ.Has "r2_inc_obj" r2IncObjSpec)
    {Q : Post [i64]} {X : XPost} {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    (flags ret : BitVec 64) {hcmp : Ty.bool = Ty.bool}
    (hwfObjs : ∀ o ∈ objs, o.Wf) (hm : (lcnfHeap objs ⋆ R) m)
    (hcl : ¬ (flags &&& 1#64) ≠ 0#64 ∧ ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64 →
      ∃ o ∈ objs, o.addr = ret)
    (J : Cont [])
    (hJret : ∀ m', ((flags &&& 1#64) ≠ 0#64 → m' = m) →
      (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨ ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then objs
        else objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o) ⋆ R) m' →
      J () m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool hcmp)
          (Arg.var (flags &&& 1#64), Arg.imm 0, ()))
        fun p => Expr.jnz (Arg.var p.fst)
          (Expr.call "r2_inc_obj" (as := [i64]) (bs := [])
            (Arg.var ret, ()) (fun _ => Expr.jump J ()))
          (Expr.jump J ())) m := by
  sym =>
    fsteps
    · tactic =>
        have hnb : ¬ (flags &&& 1#64) ≠ 0#64 := fun h => h (by assumption)
        refine wp_call_of_spec _ _ (hinc _ _ _ _ ?_)
        dsimp only [r2IncObjSpec, vals, Tup.map, Arg.val]
        by_cases hskip : ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
          sym =>
            fsteps
            · tactic => exact fun h => absurd h hnb
            · tactic => rwa [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hskip))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
          have hr0 : ret ≠ 0#64 := fun h => hskip (Or.inl h)
          have hr1 : (ret &&& 1#64) = 0#64 := Classical.not_not.mp fun h => hskip (Or.inr h)
          obtain ⟨obj, R', haddr, hwf, hmObj, hcont⟩ :=
            get_inc_ret_objs hwfObjs hm hcl hnb hr0 hr1
          refine ⟨obj, R', haddr, hwf, hmObj, fun m' hm' => ?_⟩
          sym =>
            fsteps
            · tactic => exact fun h => absurd h hnb
            · tactic => exact hcont m' hm'
    · tactic => exact fun _ => rfl
    · tactic =>
        have hb : (flags &&& 1#64) ≠ 0#64 := by assumption
        rwa [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hb))]

private theorem get_handleDv_neg {Q : Post [i64]} {objs : List LcnfObj} {R : Mem 64 → Prop}
    {m : Mem 64} {flags dv : BitVec 64} (hm : (lcnfHeap objs ⋆ R) m)
    (hf : (flags &&& 1#64) ≠ 0#64)
    (hkDv : ∀ m', ((flags &&& 1#64) ≠ 0#64 → m' = m) →
      (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨ dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 then objs
        else objs.map fun o => if o.addr = dv then o.withRc (incRcVal o.rc) else o) ⋆ R) m' →
      Q (dv, ()) m') :
    Q (dv, ()) m := by
  refine hkDv m (fun _ => rfl) ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hf))]
  exact hm

private theorem get_handleDv_call {Γ : Env} (hinc : Γ.Has "r2_inc_obj" r2IncObjSpec)
    {Q : Post [i64]} {X : XPost} {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    {flags dv : BitVec 64} (hwfObjs : ∀ o ∈ objs, o.Wf) (hm : (lcnfHeap objs ⋆ R) m)
    (J : Cont [])
    (hJret : ∀ (xs : Tup Val []) (m' : Mem 64),
      wp Γ Q X ((Blocks.cons (fun _ => Expr.ret (Arg.var dv, ())) Blocks.nil).get
        Member.here xs) m' → J xs m')
    (hf0 : (flags &&& 1#64) = 0#64)
    (hclDv : ¬ (flags &&& 1#64) ≠ 0#64 ∧ dv ≠ 0#64 ∧ (dv &&& 1#64) = 0#64 →
      ∃ o ∈ objs, o.addr = dv)
    (hkDv : ∀ m', ((flags &&& 1#64) ≠ 0#64 → m' = m) →
      (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨ dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 then objs
        else objs.map fun o => if o.addr = dv then o.withRc (incRcVal o.rc) else o) ⋆ R) m' →
      Q (dv, ()) m') :
    wp Γ Q X (Expr.call "r2_inc_obj" (as := [i64]) (bs := []) (Arg.var dv, ())
      fun _ => Expr.jump J ()) m := by
  have hnf : ¬ (flags &&& 1#64) ≠ 0#64 := by simp [hf0]
  refine wp_call_of_spec _ _ (hinc _ _ _ _ ?_)
  dsimp only [r2IncObjSpec, vals, Tup.map, Arg.val]
  by_cases hskip : dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
    sym =>
      fsteps
      · tactic => exact fun h => absurd h hnf
      · tactic =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hskip))]
          exact hm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
    have hdv0 : dv ≠ 0#64 := fun h => hskip (Or.inl h)
    have hdv1 : (dv &&& 1#64) = 0#64 := Classical.not_not.mp fun h => hskip (Or.inr h)
    obtain ⟨obj, R', haddr, hwf, hmObj, hcont⟩ :=
      get_inc_ret_objs hwfObjs hm hclDv hnf hdv0 hdv1
    refine ⟨obj, R', haddr, hwf, hmObj, fun m' hm' => ?_⟩
    sym =>
      fsteps
      · tactic => exact fun h => absurd h hnf
      · tactic => exact hcont m' hm'

/-- `Γ`-parametric WP soundness proof for `lcnf_array_get` against `lcnfArrayGetSpec`. -/
public theorem lcnf_array_get_wp (Γ : Env)
    (hinc : Γ.Has "r2_inc_obj" r2IncObjSpec) :
    ∀ xs m Q X, lcnfArrayGetSpec xs m Q X → Func.wp Γ lcnf_array_get_body xs m Q X := by
  intro ⟨rt, dv, arr, idx, flags, ⟨⟩⟩ m Q X
    ⟨arrObj, objs, R, harrMem, haddr, hcanon, hwfObjs, hm, hPost⟩
  subst haddr
  have hlen64 := hcanon.len_lt_64
  have hlenMod : arrObj.fields.length % 2 ^ 64 = arrObj.fields.length := Nat.mod_eq_of_lt hlen64
  obtain ⟨k, hkLen, hkEq⟩ := List.getElem_of_mem harrMem
  have hmArr : (lcnfObjMem arrObj ⋆ (lcnfHeap (objs.eraseIdx k) ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hkLen
    rw [hkEq, ← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  have hmElim := lcnfObjMem_array_elim hcanon hmArr
  dsimp only [Func.wp, lcnf_array_get_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hunb : (flags &&& 2#64) ≠ 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hunb)] at hPost
    by_cases hoob : arrObj.fields.length ≤ idx.toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hunb, hoob⟩)] at hPost
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact hPost
          | (have hlt : idx.toNat < arrObj.fields.length % 2 ^ 64 := by assumption
             rw [hlenMod] at hlt; omega)
    · have hnp : ¬ ((flags &&& 2#64) ≠ 0#64 ∧ arrObj.fields.length ≤ idx.toNat) :=
        fun ⟨_, h⟩ => hoob h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)] at hPost
      have hlt : idx.toNat < arrObj.fields.length := Nat.lt_of_not_le hoob
      rw [dite_eq_left hlt] at hPost
      rcases hPost with ⟨hcl, hk⟩
      have hmulIdx : (8#64 * idx).toNat / 8 = idx.toNat := by
        have hcap := hcanon.2.2.2.2.2.2.2
        have hlen := hcanon.2.2.2.2.2.2.1
        have hlt64 : 8 * idx.toNat < 2 ^ 64 := by unfold arrMaxCap at hcap; omega
        rw [bv64_8mul_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
      have helemEq : ∀ h, arrObj.fields[(8#64 * idx).toNat / 8]'h = arrObj.fields[idx.toNat] :=
        fun h => by congr 1
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | (rw [hlenMod] at *; omega)
          | (try refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _
                  (arr_load_elem_mid hcanon hlt hmArr) ?_
             try rw [helemEq]
             refine wp_join_group (P := fun xs m' => xs = () ∧
                ((flags &&& 1#64) ≠ 0#64 → m' = m) ∧
                (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨ arrObj.fields[idx.toNat] = 0#64 ∨
                    (arrObj.fields[idx.toNat] &&& 1#64) ≠ 0#64 then objs
                  else objs.map fun o => if o.addr = arrObj.fields[idx.toNat]
                    then o.withRc (incRcVal o.rc) else o) ⋆ R) m')
                (fun _ ⟨⟩ m' ⟨_, hb, hm'⟩ => by
                  sym =>
                    fsteps
                    · tactic => exact hb
                    · tactic => exact hm')
                (fun J hJ =>
                  get_handleRet_wp hinc flags arrObj.fields[idx.toNat] hwfObjs hm hcl J
                    (fun m' hb hm' => hJ () m' ⟨rfl, hb, hm'⟩)))
  · have hunb' : ¬ (flags &&& 2#64) ≠ 0#64 := hunb
    rw [ite_eq_right_of_eq_false _ _ (eq_false hunb')] at hPost
    have hnotUnb : ¬ ((flags &&& 2#64) ≠ 0#64 ∧ arrObj.fields.length ≤ idx.toNat) :=
      fun ⟨h, _⟩ => hunb' h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotUnb)] at hPost
    by_cases htag : (idx &&& 1#64) ≠ 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htag)] at hPost
      by_cases hlt : (idx >>> 1).toNat < arrObj.fields.length
      · rw [dite_eq_left hlt] at hPost
        rcases hPost with ⟨hcl, hk⟩
        have hlt2 : (idx >>> 1#64).toNat < arrObj.fields.length := hlt
        have hmulIdx : (8#64 * (idx >>> 1)).toNat / 8 = (idx >>> 1).toNat := by
          have hcap := hcanon.2.2.2.2.2.2.2
          have hlen := hcanon.2.2.2.2.2.2.1
          have hlt64 : 8 * (idx >>> 1).toNat < 2 ^ 64 := by
            unfold arrMaxCap at hcap; omega
          rw [bv64_8mul_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        have helemEq : ∀ h,
            arrObj.fields[(8#64 * (idx >>> 1)).toNat / 8]'h = arrObj.fields[(idx >>> 1).toNat] :=
          fun h => by congr 1
        sym =>
          fsteps_nogrp
          tactic =>
            refine wp_join_group (P := fun (_ : Tup Val []) _ => False)
              (fun _ _ _ hF => hF.elim) ?_
            intro Jdv _hJdv
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | (try rw [show (BitVec.signExtend 64 1#32 : BitVec 64) = 1#64 from rfl] at *
                   have hshEq : (idx >>> 1#64).toNat = (idx >>> 1).toNat := by
                     simp [BitVec.toNat_ushiftRight]
                   try rw [hshEq] at *
                   try rw [hlenMod] at *
                   omega)
                | (try refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _
                          (arr_load_elem_mid hcanon hlt2 hmArr) ?_
                   try rw [helemEq]
                   refine wp_join_group (P := fun (xs : Tup Val []) m' => xs = () ∧
                      ((flags &&& 1#64) ≠ 0#64 → m' = m) ∧
                      (lcnfHeap (if (flags &&& 1#64) ≠ 0#64 ∨
                          arrObj.fields[(idx >>> 1).toNat] = 0#64 ∨
                          (arrObj.fields[(idx >>> 1).toNat] &&& 1#64) ≠ 0#64 then objs
                        else objs.map fun o => if o.addr = arrObj.fields[(idx >>> 1).toNat]
                          then o.withRc (incRcVal o.rc) else o) ⋆ R) m')
                      (fun _ ⟨⟩ m' ⟨_, hb, hm'⟩ => by
                        sym =>
                          fsteps
                          · tactic => exact hb
                          · tactic => exact hm')
                      (fun J hJ =>
                        get_handleRet_wp hinc flags arrObj.fields[(idx >>> 1).toNat] hwfObjs hm hcl
                          J (fun m' hb hm' => hJ () m' ⟨rfl, hb, hm'⟩)))
      · rw [dite_eq_right hlt] at hPost
        rcases hPost with ⟨hcl, hk⟩
        sym =>
          fsteps
          · tactic =>
              exact get_handleDv_call hinc hwfObjs hm _ (by assumption) (by assumption) hcl hk
          · tactic => exact fun _ => rfl
          · tactic =>
              have hf : (flags &&& 1#64) ≠ 0#64 := ‹_›
              rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hf))]; exact hm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htag)] at hPost
      rcases hPost with ⟨hcl, hk⟩
      sym =>
        fsteps
        · tactic => exact get_handleDv_call hinc hwfObjs hm _ (by assumption) (by assumption) hcl hk
        · tactic => exact fun _ => rfl
        · tactic =>
            have hf : (flags &&& 1#64) ≠ 0#64 := ‹_›
            rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hf))]; exact hm

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
